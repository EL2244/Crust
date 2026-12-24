import Seed.Proof.KeysOpenSim
import Seed.Proof.KeysOpenSigned
/-! # The phase with a real KEM and real digests, on tails that the caller hands in -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.KeysOpen
open Classical Finset Common Seed.Keys Seed.Phase Seed.Phase.Real Seed.KeysSim Seed.Go
open scoped ENNReal
variable {K G Col I Root R C Lb Bs Sd Cn EK DK Ct Hs α β : Type} {k f : ℕ} [Fintype Bs] [Fintype EK] [Fintype Ct]
  {w : Frame (kinds Zp Bs EK Ct f) K G Col I Root R k f C} {kem : Kem Sd Cn EK DK Ct K} [Fintype R] [Fintype Col]
  [Fintype K] [Nonempty K] [Fintype G] [Nonempty G] [Fintype I] [Fintype C] [Fintype Lb] [Nonempty Bs] [Fintype Sd]
  [Nonempty Sd] [Fintype Cn] [Nonempty Cn] [Fintype Hs] [Nonempty Hs]
  {c : Code w.keys Hs} {s : Sealed Lb C} {N B q n l : ℕ} {η γ : ℝ}

theorem go_const {Q St : Type} {Rp : Q → Type} (h : (x : Q) → St → Rp x × St) (a : ℝ≥0∞) (p : Prog Q Rp α) (σ : St) :
    go h (fun _ _ => a) p σ = a := by
  induction p generalizing σ with
  | ret _ => rfl
  | draw q t ih => simp only [go, ih, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  | ask x t ih => exact ih _ _
theorem mean_real {T : Type} [Fintype T] {g : T → ℝ≥0∞} (h : ∀ t, g t ≤ 1) :
    (∑ t, (g t).toReal) / Fintype.card T = (Go.mean T g).toReal := by
  rw [Go.mean, ENNReal.toReal_div, ENNReal.toReal_sum fun t _ => ne_top_of_le_ne_top ENNReal.one_ne_top (h t)]
  rfl
theorem mean_one {T : Type} {i : Fintype T} [Nonempty T] {g : T → ℝ≥0∞} (h : ∀ t, g t ≤ 1) : @Go.mean T i g ≤ 1 :=
  Go.mean_le h
theorem ind_le (P : Prop) : Go.ind P ≤ 1 := by unfold Go.ind; split_ifs <;> simp
theorem mean_sum {T ι : Type} [Fintype T] (A : Finset ι) (g : ι → T → ℝ≥0∞) :
    Go.mean T (fun t => ∑ i ∈ A, g i t) = ∑ i ∈ A, Go.mean T (g i) := by
  simp only [Go.mean, div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_comm]
theorem pre_one {b : α → ℝ≥0∞} {g : Branch w Hs Sd Cn Lb α} (hb : ∀ a, b a ≤ 1) (hg : ∀ θ v t h, g θ v t h ≤ 1)
    (𝒜 : Adversary w Hs Sd Cn Lb α) (h) : pre s b g 𝒜 h ≤ 1 := by
  induction 𝒜 generalizing h with
  | ret a => exact hb a
  | draw q t ih =>
    exact (ENNReal.tsum_le_tsum fun a => mul_le_mul_right (ih a h) _).trans_eq (by simp [PMF.tsum_coe])
  | ask x t ih => cases x <;> first | exact hg .. | exact ih _ _

/-! ## Counts of calls -/
def Counts (q n l : ℕ) (𝒜 : Adversary w Hs Sd Cn Lb α) : Prop := 𝒜.Calls (· matches .play _) q ∧
  𝒜.Calls (· matches .play (.act (.round ..))) n ∧ 𝒜.Calls (· matches .play (.hashWeigh ..)) l
theorem Counts.ask {x} {t : Call.Reply Sd Cn x → Adversary w Hs Sd Cn Lb α} (h : Counts q n l (.ask x t)) (a) :
    Counts q n l (t a) :=
  ⟨(h.1.2 a).mono (Nat.sub_le ..), (h.2.1.2 a).mono (Nat.sub_le ..), (h.2.2.2 a).mono (Nat.sub_le ..)⟩
theorem Counts.draw {X : Type} {p : PMF X} {t : X → Adversary w Hs Sd Cn Lb α} (h : Counts q n l (.draw p t)) (a) :
    Counts q n l (t a) := ⟨h.1 a, h.2.1 a, h.2.2 a⟩
theorem rest_calls {o : Call Lb w Hs → Bool} {o' : DCall w.keys Hs → Bool} {m : ℕ} (j : ℕ)
    (h1 : ∀ u, (o' u).toNat + (o' (.peek .secret)).toNat ≤ j * (o (.play u)).toNat) {𝒜 : Adversary w Hs Sd Cn Lb α}
    (h : 𝒜.Calls o m) (v t) : (rest s v 𝒜 t).Calls o' (j * m) := by
  refine (Prog.Calls.serve (fun u st => ?_) h _).map
  have one : ∀ (u : DCall w.keys Hs) {β : Type} (g : u.Reply Sd Cn → β),
      (g <$> askD Sd Cn u).Calls o' (j * (o (.play u)).toNat) := fun u _ _ =>
    ((Prog.Calls.call u).mono ((Nat.le_add_right ..).trans (h1 u))).map
  rcases u with _ | ((_ | _ | ⟨i, y⟩ | _) | (_ | _ | _ | _ | _) | _ | _ | _) | _ <;>
    first | trivial | exact one _ _ | skip
  simp only [restAt]
  split_ifs
  · trivial
  · refine Prog.Calls.bind_le (Prog.Calls.call _) (fun a => ?_) (h1 _)
    split_ifs
    · exact (Prog.Calls.call _).map
    · trivial
theorem Counts.rest {𝒜 : Adversary w Hs Sd Cn Lb α} (h : Counts q n l 𝒜) (θ : Left R) (v t) :
    (rest s v 𝒜 t).Calls (fun _ => true) (2 * q) ∧ (rest s v 𝒜 t).Calls (isRound (w := w.game θ)) n ∧
      (rest s v 𝒜 t).Calls (isWeigh (w := w.game θ)) l :=
  ⟨rest_calls 2 (fun _ => le_rfl) h.1 v t, one_mul n ▸ rest_calls 1 (fun u => by
    rcases u with (_ | _ | _ | _) | _ | _ | _ | _ <;> exact le_rfl) h.2.1 v t, one_mul l ▸ rest_calls 1 (fun u => by
    rcases u with _ | _ | _ | _ | _ <;> exact le_rfl) h.2.2 v t⟩
theorem upTo_calls {Q : Type} {Rp : Q → Type} {o : Q → Bool} {m : ℕ} {b : β}
    {g : Left R → R → Adversary w Hs Sd Cn Lb α → Timelock.Held Lb → Prog Q Rp β}
    (hg : ∀ θ v t h, Counts q n l t → (g θ v t h).Calls o m) {𝒜 : Adversary w Hs Sd Cn Lb α} (hp : Counts q n l 𝒜) (h) :
    (upTo s b g 𝒜 h).Calls o m := by
  induction 𝒜 generalizing h with
  | ret a => trivial
  | draw p t ih => exact fun a => ih a (hp.draw a) h
  | ask x t ih => cases x <;> first | exact hg _ _ _ _ (hp.ask _) | exact ih _ (hp.ask _) _

/-! ## The three kinds of chances, as means over the part before begin -/
variable (kem s) in
def realAt (G : Tables Sd Cn w Hs → α → State Lb w Hs → ℝ≥0∞) : Branch w Hs Sd Cn Lb α := fun θ v 𝒜 h =>
  Go.mean _ fun d => go (serve kem (d, s)) (G d) 𝒜 ⟨some (θ, v), .start θ.1, h⟩
theorem play_pre (𝒜 : Adversary w Hs Sd Cn Lb α) (E) (b : Sealed Lb C → α → Prop)
    (hE : ∀ a d σ, σ.named = none → (E a d σ ↔ b d.2 a)) : play kem 𝒜 E = (Go.mean _ fun s =>
      pre s (fun a => Go.ind (b s a)) (realAt kem s fun d a σ => Go.ind (E a (d, s) σ)) 𝒜 none).toReal := by
  rw [play, chance_mean, Go.mean_inst _ (instFintypeProd _ _), Go.mean_prod, Go.mean_comm]
  refine congrArg (fun g => (Go.mean _ g).toReal) (funext fun s => ?_)
  refine (congrArg (Go.mean _) (funext fun d => go_real (b := fun a => Go.ind (b s a)) d _
    (fun a σ h => if_congr (hE a (d, s) σ h) rfl rfl) 𝒜 none)).trans ?_
  rw [pre_mean]
  simp only [Go.mean_const]
  rfl
theorem realAt_eq (E : α → Tables Sd Cn w Hs → State Lb w Hs → Prop) (θ v 𝒜 h)
    (E' : α → Host Zp (τ w.keys Hs) → Scene Zp (τ w.keys Hs) → Prop)
    (hE : ∀ a d σ h, E' a (hostAt kem d θ) σ ↔ E a d ⟨some (θ, v), σ, h⟩) :
    (realAt kem s (fun d a σ => Go.ind (E a d σ)) θ v 𝒜 h).toReal = dPlay (w := w.game θ) kem (rest s v 𝒜 h) E' := by
  rw [dPlay, chance_mean]
  exact congrArg (fun g => (Go.mean _ g).toReal) (funext fun d =>
    real_rest d θ v (fun a σ h => if_congr (hE a d σ h) rfl rfl) 𝒜 h)
variable (kem c s) in
def simAt (b : α → ℝ≥0∞) : Branch w Hs Sd Cn Lb α := fun θ v 𝒜 h =>
  Go.mean (Secrets Zp Bs Sd Cn EK f × Hashes w.keys Hs) fun y => Go.mean _ fun z => Go.mean _ fun o =>
    go (Frame.host false (z, s, o)) (fun r _ => b r.1)
      (𝒜.serve (downHost kem y.1 c y.2) (some θ.2.1, {.part none, .slice none}))
      ⟨some (θ.1, θ.2.2, v), ((fixed w kem y.1).game (θ.1, 0, θ.2.2)).init, h⟩
theorem simulated_pre (𝒜 : Adversary w Hs Sd Cn Lb α) (D : α → Bool → Prop) : simulated kem c 𝒜 D = (Go.mean _ fun s =>
    pre s (fun a => Go.ind (D a s.2.1)) (simAt kem c s fun a => Go.ind (D a s.2.1)) 𝒜 none).toReal := by
  simp only [simulated, Frame.play, chance_mean]
  refine (mean_real fun y => mean_one fun _ => go_ind_le ..).trans (congrArg ENNReal.toReal ?_)
  refine (congrArg (Go.mean _) (funext fun y => ?_)).trans ((Go.mean_comm fun y s => pre s (fun a => Go.ind (D a s.2.1))
    (fun θ v 𝒜 h => Go.mean _ fun z => Go.mean _ fun o => go (Frame.host false (z, s, o))
      (fun r _ => Go.ind (D r.1 s.2.1)) (𝒜.serve (downHost kem y.1 c y.2) (some θ.2.1, {.part none, .slice none}))
      ⟨some (θ.1, θ.2.2, v), ((fixed w kem y.1).game (θ.1, 0, θ.2.2)).init, h⟩) 𝒜 none).trans ?_)
  · rw [Go.mean_inst _ (instFintypeProd _ _), Go.mean_prod]
    simp only [Go.mean_prod (T := Sealed Lb C)]
    rw [Go.mean_comm]
    refine congrArg (Go.mean _) (funext fun s => ?_)
    simp only [down, go_map]
    refine (congrArg (Go.mean _) (funext fun z => congrArg (Go.mean _) (funext fun o =>
      go_sim (b := fun a => Go.ind (D a s.2.1)) z o 𝒜 _ none))).trans ?_
    simp only [pre_mean, Go.mean_const]
  · refine congrArg (Go.mean _) (funext fun s => ?_)
    simp only [pre_mean, Go.mean_const]
    rfl
theorem ideal_eq (θ : Left R) (p : KAdversary w.keys Sd Cn α) (D : α → Prop) : ideal (w := w.game θ) kem false p D =
    (Go.mean _ fun x => Go.mean (fixed w kem x).keys.Draws fun z => go (gameHost θ z) (fun a _ => Go.ind (D a))
      (low kem x θ p) ((fixed w kem x).game θ).init).toReal := by
  refine Eq.trans ?_ (mean_real fun x => mean_one fun _ => go_le_one (fun _ _ => ind_le _) _ _)
  refine congrArg (· / _) (sum_congr rfl fun x _ => ?_)
  exact chance_mean (gameHost (x := x) θ) ((fixed w kem x).game θ).init (low kem x θ p) fun a _ _ => D a
theorem lower_draw (θ : Left R) (x) (p : DAdversary w.keys Hs Sd Cn α) : low kem x θ (toObjects c p) =
    sample (unif (Hashes w.keys Hs)) >>= fun e =>
      low kem x θ (Prod.fst <$> p.serve (handle c e) {.part none, .slice none}) := rfl
theorem simAt_eq (D : α → Prop) (θ v 𝒜 h) : (simAt kem c s (fun a => Go.ind (D a)) θ v 𝒜 h).toReal =
    ideal (w := w.game θ) kem false (toObjects c (rest s v 𝒜 h)) D := by
  rw [ideal_eq, simAt, Go.mean_inst _ (instFintypeProd _ _), Go.mean_prod]
  refine congrArg (fun g => (Go.mean _ g).toReal) (funext fun x => ?_)
  simp only [lower_draw, go_unif]
  rw [Go.mean_comm]
  refine congrArg (Go.mean _) (funext fun e => congrArg (Go.mean _) (funext fun z => ?_))
  have := fun o => sim_rest (kem := kem) (x := x) (c := c) (e := e) (s := s) (b := fun a => Go.ind (D a)) (θ := θ)
    (z := z) o v 𝒜 {.part none, .slice none} h
  simp only [this, Go.mean_const]
variable (kem c s) in
def ccaAt (j : Link Zp f) (b : Bool) : Branch w Hs Sd Cn Lb α := fun θ v 𝒜 h =>
  Go.mean (Sd × Cn × K) fun d => go (fun t (_ : Unit) => (oracle kem d t, ())) (fun a _ => Go.ind (a = true))
    (Real.toCca (w := w.game θ) kem j (toObjects c (rest s v 𝒜 h)) (kem.keygen d.1).1 (challenge kem b d)) ()
theorem cca_pre (j : Link Zp f) (b : Bool) (𝒜 : Adversary w Hs Sd Cn Lb α) : kem.cca (toCca kem c j 𝒜) b =
    (Go.mean _ fun s => pre s (fun _ => 0) (ccaAt kem c s j b) 𝒜 none).toReal := by
  rw [Kem.cca, odds_go]
  refine congrArg ENNReal.toReal ((congrArg (Go.mean _) (funext fun d => (go_unif _ _ _).trans
    (congrArg (Go.mean _) (funext fun s => go_upTo _ _ _ _ _ 𝒜 none)))).trans ((Go.mean_comm _).trans ?_))
  refine congrArg (Go.mean _) (funext fun s => ?_)
  rw [pre_mean]
  simp only [Go.ind, Bool.false_eq_true, if_false, Go.mean_const]
  rfl
theorem ccaAt_eq (j : Link Zp f) (b : Bool) (θ v) (𝒜 : Adversary w Hs Sd Cn Lb α) (h) :
    (ccaAt kem c s j b θ v 𝒜 h).toReal =
      kem.cca (Real.toCca (w := w.game θ) kem j (toObjects c (rest s v 𝒜 h))) b := (odds_go ..).symm
theorem ccaAt_le (j : Link Zp f) (b : Bool) (θ v) (𝒜 : Adversary w Hs Sd Cn Lb α) (h) : ccaAt kem c s j b θ v 𝒜 h ≤ 1 :=
  Go.mean_le fun _ => go_le_one (fun _ _ => ind_le _) _ _
theorem loose_pre (𝒜 : Adversary w Hs Sd Cn Lb α) : play kem 𝒜 (fun _ _ σ => Loose σ) =
    (Go.mean _ fun s => pre s (fun _ => 0) (fun θ _ _ _ => Go.ind (¬ Low f θ.2.1)) 𝒜 none).toReal := by
  rw [play_pre 𝒜 _ (fun _ _ => False) fun a d σ h => by simp [Loose, h]]
  rw [show Go.ind False = 0 from if_neg id]
  refine congrArg (fun g => (Go.mean _ g).toReal) (funext fun s => congrArg (pre s _ · 𝒜 none) ?_)
  funext θ v 𝒜 h
  refine (congrArg (Go.mean _) (funext fun d => (real_rest d θ v (G' := fun _ _ => Go.ind (¬ Low f θ.2.1))
    (fun a σ h => congrArg Go.ind (by simp [Loose])) 𝒜 h).trans (go_const ..))).trans (Go.mean_const _)

/-- A bound that holds from each call begin on tails of degree f holds for the whole game. -/
theorem finish (hw : w.Ok N B η) (hγ : Spread kem γ) {𝒜 : Adversary w Hs Sd Cn Lb α} (hc : Counts q n l 𝒜)
    {b b' : Sealed Lb C → α → ℝ≥0∞} {X X' : Sealed Lb C → Branch w Hs Sd Cn Lb α} (hb : ∀ s a, b s a ≤ b' s a)
    (hb' : ∀ s a, b' s a ≤ 1) (hX : ∀ s θ v t h, X s θ v t h ≤ 1) (hX' : ∀ s θ v t h, X' s θ v t h ≤ 1)
    (hh : ∀ s θ v t h, Low f θ.2.1 → Counts q n l t → (X s θ v t h).toReal ≤ (X' s θ v t h).toReal +
      (Game.split N B η l n + collide Hs N (2 * q) n +
        signedSum (w := w.game θ) kem N (2 * q) n γ (toObjects c (rest s v t h)))) :
    (Go.mean _ fun s => pre s (b s) (X s) 𝒜 none).toReal ≤ (Go.mean _ fun s => pre s (b' s) (X' s) 𝒜 none).toReal +
      (Game.split N B η l n + added kem c N q n γ 𝒜 + play kem 𝒜 fun _ _ σ => Loose σ) := by
  have ok := hw.keys (∅, 0, ∅) (low_const 0)
  have g0 : 0 ≤ γ := le_trans (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (hγ (kem.keygen (choice ‹_›)).1 (choice ‹_›))
  have f0 : 0 ≤ kem.fails := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have s0 : 0 ≤ Game.split N B η l n := mul_nonneg (by positivity) ok.check.1
  have c0 : 0 ≤ collide Hs N (2 * q) n := by unfold collide; positivity
  set u : ℝ := kem.fails + 2 * (2 * q + 2 * (N + 1) ^ 2 * n) / Fintype.card K with hu
  set r : ℝ := Game.split N B η l n + collide Hs N (2 * q) n + 4 * q / Fintype.card Bs + 2 * q * γ with hr
  have r0 : 0 ≤ r := by positivity
  have u0 : 0 ≤ u := by positivity
  have top : ∀ {a : ℝ≥0∞}, a ≤ 1 → a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
  have key : ∀ s, pre s (b s) (X s) 𝒜 none + ∑ j ∈ links w.keys, pre s (fun _ => 0) (ccaAt kem c s j false) 𝒜 none ≤
      pre s (b' s) (X' s) 𝒜 none + (∑ j ∈ links w.keys, pre s (fun _ => 0) (ccaAt kem c s j true) 𝒜 none +
        pre s (fun _ => 0) (fun θ _ _ _ => Go.ind (¬ Low f θ.2.1)) 𝒜 none) +
        ENNReal.ofReal (r + ∑ _j ∈ links w.keys, u) := fun s => by
    rw [← pre_sum, ← pre_sum, ← pre_add, ← pre_add, ← pre_add]
    refine pre_le (Counts q n l) (fun _ _ h => h.draw) (fun _ _ h => h.ask) (fun a => ?_) (fun θ v t h ht => ?_) 𝒜 hc _
    · simpa using (hb s a).trans le_self_add
    have t1 := ENNReal.sum_ne_top.2 fun j (_ : j ∈ links w.keys) =>
      top (ccaAt_le (kem := kem) (c := c) (s := s) j true θ v t h)
    have t0 := ENNReal.sum_ne_top.2 fun j (_ : j ∈ links w.keys) =>
      top (ccaAt_le (kem := kem) (c := c) (s := s) j false θ v t h)
    have t2 := ENNReal.add_ne_top.2 ⟨top (hX' s θ v t h), ENNReal.add_ne_top.2 ⟨t1, top (ind_le (¬ Low f θ.2.1))⟩⟩
    rw [← ENNReal.toReal_le_toReal (ENNReal.add_ne_top.2 ⟨top (hX ..), t0⟩)
      (ENNReal.add_ne_top.2 ⟨t2, ENNReal.ofReal_ne_top⟩), ENNReal.toReal_add t2 ENNReal.ofReal_ne_top,
      ENNReal.toReal_add (top (hX ..)) t0, ENNReal.toReal_add (top (hX' ..)) (ENNReal.add_ne_top.1 t2).2,
      ENNReal.toReal_add t1 (top (ind_le _)), ENNReal.toReal_sum fun _ _ => top (ccaAt_le ..),
      ENNReal.toReal_sum fun _ _ => top (ccaAt_le ..), ENNReal.toReal_ofReal (by positivity)]
    simp only [ccaAt_eq]
    by_cases lo : Low f θ.2.1
    · have := hh s θ v t h lo ht
      rw [signedSum] at this
      simp only [add_assoc _ kem.fails, sum_add_distrib, sum_sub_distrib] at this
      push_cast at this
      have e : 2 * (2 * (q : ℝ)) / Fintype.card Bs = 4 * q / Fintype.card Bs := by ring
      simp only [hu, hr, sum_add_distrib]
      linarith [ENNReal.toReal_nonneg (a := Go.ind (¬ Low f θ.2.1))]
    · have := sum_le_sum fun j (_ : j ∈ links w.keys) => link_nonneg (w := w.game θ) (kem := kem) c (rest s v t h)
        (ht.rest θ v h).1 (ht.rest θ v h).2.1 ok.sizes.2.1 j
      simp only [add_assoc _ kem.fails, sum_add_distrib] at this
      push_cast at this
      rw [show Go.ind (¬ Low f θ.2.1) = 1 from if_pos lo, ENNReal.toReal_one]
      simp only [hu, sum_add_distrib]
      linarith [ENNReal.toReal_mono ENNReal.one_ne_top (hX s θ v t h), ENNReal.toReal_nonneg (a := X' s θ v t h),
        ENNReal.toReal_one]
  have m := Go.mean_mono key
  simp only [Go.mean_add, mean_sum, Go.mean_const] at m
  have p1 : ∀ {b : Sealed Lb C → α → ℝ≥0∞} {X : Sealed Lb C → Branch w Hs Sd Cn Lb α}, (∀ s a, b s a ≤ 1) →
      (∀ s θ v t h, X s θ v t h ≤ 1) → (Go.mean _ fun s => pre s (b s) (X s) 𝒜 none) ≠ ⊤ := fun h1 h2 =>
    top (Go.mean_le fun s => pre_one (h1 s) (h2 s) _ _)
  have p2 := fun a => ENNReal.sum_ne_top.2 fun j (_ : j ∈ links w.keys) => p1 (b := fun _ _ => 0)
    (X := fun s => ccaAt kem c s j a) (fun _ _ => zero_le) fun _ => ccaAt_le j a
  have p3 := p1 (b := fun _ _ => 0) (X := fun _ θ _ _ _ => Go.ind (¬ Low f θ.2.1)) (fun _ _ => zero_le)
    fun _ _ _ _ _ => ind_le _
  have p4 := ENNReal.add_ne_top.2 ⟨p1 hb' hX', ENNReal.add_ne_top.2 ⟨p2 true, p3⟩⟩
  have m' := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨p4, ENNReal.ofReal_ne_top⟩) m
  rw [ENNReal.toReal_add p4 ENNReal.ofReal_ne_top, ENNReal.toReal_add (p1 (fun s a => (hb s a).trans (hb' s a)) hX)
    (p2 false), ENNReal.toReal_add (p1 hb' hX') (ENNReal.add_ne_top.1 p4).2, ENNReal.toReal_add (p2 true) p3,
    ENNReal.toReal_sum fun j h => (ENNReal.sum_ne_top.1 (p2 true)) j h,
    ENNReal.toReal_sum fun j h => (ENNReal.sum_ne_top.1 (p2 false)) j h, ENNReal.toReal_ofReal (by positivity),
    ← loose_pre (kem := kem)] at m'
  simp only [← cca_pre] at m'
  have := sum_le_sum fun j (_ : j ∈ links w.keys) =>
    le_abs_self (kem.cca (toCca kem c j 𝒜) true - kem.cca (toCca kem c j 𝒜) false)
  simp only [added, add_assoc _ kem.fails, sum_add_distrib, sum_sub_distrib, hu, hr] at this m' ⊢
  linarith

theorem down_once (c : Code w.keys Hs) (x e) {𝒜 : Adversary w Hs Sd Cn Lb α} {m : ℕ} (h : 𝒜.Calls (fun _ => true) m) :
    (down kem x c e 𝒜).Calls (fun _ => true) m := by
  refine .map (one_mul m ▸ Prog.Calls.serve (k := 1) (fun u s => ?_) h _)
  rcases u with _ | u | _
  · exact (Prog.Calls.call_one _).map
  · rcases s with ⟨_ | T, L⟩
    · trivial
    refine Prog.Calls.map ?_
    unfold downAt
    split_ifs
    · trivial
    refine Prog.Calls.map (Prog.Calls.via (o := fun _ => true) (k := 1) (m := 1) (fun u => ?_) ?_)
    · rcases u with (_ | _ | _ | _) | (_ | _ | _ | _ | _) | _ | _ <;>
        first | exact (Prog.Calls.call_one _).map | trivial
    · rcases u with (_ | _ | _ | _) | _ | _ | _ | _
      case hashStream => rw [handle]; split; exacts [(Prog.Calls.call_one _).map, trivial]
      case hashWeigh => rw [handle]; split; exacts [(Prog.Calls.call_one _).map, trivial]
      case hash => trivial
      all_goals exact (Prog.Calls.call_one _).map
  · exact (Prog.Calls.call_one _).map
variable (w kem Hs Lb) in
theorem claim : Claim Lb w Hs kem := by
  intro N B η γ c hw hγ α 𝒜 q n l hq hn hl
  have hc : Counts q n l 𝒜 := ⟨calls_congr hq fun u => by cases u <;> rfl, calls_congr hn fun u => by
    rcases u with _ | ((_ | _ | _ | _) | _ | _ | _ | _) | _ <;> rfl, calls_congr hl fun u => by
    rcases u with _ | (_ | _ | _ | _ | _) | _ <;> rfl⟩
  have sg := fun s θ v (t : Adversary w Hs Sd Cn Lb α) h (lo : Low f θ.2.1) (ht : Counts q n l t) =>
    d_signed (w := w.game θ) (kem := kem) c (rest s v t h) (ht.rest θ v h).1 (ht.rest θ v h).2.1 (hw.keys θ lo) hγ
      (ht.rest θ v h).2.2
  have rl : ∀ s (G : Tables Sd Cn w Hs → α → State Lb w Hs → Prop) θ v t h,
      realAt kem s (fun d a σ => Go.ind (G d a σ)) θ v t h ≤ 1 := fun _ _ _ _ _ _ =>
    Go.mean_le fun _ => go_le_one (fun _ _ => ind_le _) _ _
  have sl : ∀ (s : Sealed Lb C) (D : α → Prop) θ v t h,
      simAt kem c s (fun a => Go.ind (D a)) θ v t h ≤ 1 := fun _ _ _ _ _ _ =>
    Go.mean_le fun _ => Go.mean_le fun _ => Go.mean_le fun _ => go_le_one (fun _ _ => ind_le _) _ _
  refine ⟨⟨fun j ek y => .sample_bind fun s => upTo_calls (fun θ v t h ht => ?_) hc _, fun x e _ => down_once c x e⟩,
    ?_, fun D => ?_⟩
  · refine toCca_calls (w := w.game θ) (hw.keys (∅, 0, ∅) (low_const 0)).sizes.2.1 ?_ j ek y
    apply sim_calls (w := w.game θ) (ht.rest θ v h).2.1 <;> simp [roundCall, isRound]
  · rw [play_pre 𝒜 _ (fun _ _ => False) fun a d σ h => by simp [FalseKeys, h]]
    refine (finish (c := c) (b' := fun _ _ => 0) (X' := fun _ _ _ _ _ => 0) hw hγ hc (fun _ _ => (if_neg id).le)
      (fun _ _ => zero_le) (fun s => rl s _) (fun _ _ _ _ _ => zero_le) fun s θ v t h lo ht => ?_).trans_eq ?_
    · rw [realAt_eq (fun _ d σ => FalseKeys kem d σ) θ v t h (fun _ g σ => g.FalseRoot σ) fun _ _ _ _ => by
        simp [FalseKeys], ENNReal.toReal_zero, zero_add]
      exact (sg s θ v t h lo ht).1
    · have : ∀ s, pre s (fun _ => 0) (fun _ _ _ _ => 0) 𝒜 none = 0 := fun s => le_antisymm ((pre_sum ∅ (fun _ : Unit =>
        fun _ => 0) (fun _ _ _ _ _ => 0) 𝒜 none).trans_le (by simp)) zero_le
      simp only [this, Go.mean_const, ENNReal.toReal_zero, zero_add]
  · rw [play_pre 𝒜 _ (fun s a => D a s.2.1) fun _ _ _ _ => Iff.rfl, simulated_pre]
    have e := fun s θ v t h lo ht => abs_le.1 ((sg s θ v t h lo ht).2 fun a => D a s.2.1)
    have r := fun s θ v (t : Adversary w Hs Sd Cn Lb α) h => realAt_eq (kem := kem) (s := s)
      (fun a _ _ => D a s.2.1) θ v t h (fun a _ _ => D a s.2.1) fun _ _ _ _ => Iff.rfl
    refine abs_le.2 ⟨?_, ?_⟩
    · linarith [finish (c := c) hw hγ hc (fun s a => le_rfl) (fun s a => ind_le (D a s.2.1))
        (fun s => sl s fun a => D a s.2.1) (fun s => rl s fun _ a _ => D a s.2.1) fun s θ v t h lo ht => by
          rw [simAt_eq, r]; linarith [(e s θ v t h lo ht).1]]
    · linarith [finish (c := c) hw hγ hc (fun s a => le_rfl) (fun s a => ind_le (D a s.2.1))
        (fun s => rl s fun _ a _ => D a s.2.1) (fun s => sl s fun a => D a s.2.1) fun s θ v t h lo ht => by
          rw [simAt_eq, r]; linarith [(e s θ v t h lo ht).2]]
end Seed.KeysOpen
