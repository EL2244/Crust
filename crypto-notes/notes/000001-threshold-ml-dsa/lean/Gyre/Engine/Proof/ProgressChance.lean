import Gyre.Engine.Proof.ProgressRun
import Gyre.Engine.Proof.Theta
import Gyre.Engine.Proof.Core
/-! # The chance that the coordinator's run ends well -/
noncomputable section
namespace Gyre.Engine.Progress
open Common Gyre.Circuit Classical Finset Polynomial Witness Strong Luck
open scoped ENNReal
variable {p : Setup} {α : Type} {H : Bytes → Out} {E : Rho → Mat} {J : Finset (Party p)}

section Count
variable {o : Move p → Bool} {a b : ℕ} (hh : ∀ x, (o (.hash x)).toNat ≤ a) (hd : ∀ mv, isHash mv = false → (o mv).toNat ≤ b)
include hd in
theorem calls_every (J M) {mv : ℕ → Move p} (h : ∀ n, isHash (mv n) = false) : (every J M mv).Calls o (p.N * b) :=
  .each fun _ => .ite ((Prog.Calls.call _).mono (hd _ (h _))) (.pure _ _)
include hh hd
theorem calls_lead (sid D h m n U) : (lead H E sid D h m n U).Calls o (n * (a + 2 * (p.N * b))) := by
  induction n generalizing U with
  | zero => trivial
  | succ n ih =>
    have ev := fun J {mv} => calls_every hd J sid.2 (mv := mv)
    rw [Nat.succ_mul, lead]
    split
    · exact (ev _ fun _ => rfl).bind_le (fun _ => (ev _ fun _ => rfl).bind fun _ => ih _) (by omega)
    · exact ((Prog.Calls.call _).mono (hh _)).bind_le (fun _ => (ev _ fun _ => rfl).bind fun _ => ih _) (by omega)
    · exact (ev _ fun _ => rfl).bind_le (fun _ => (ev _ fun _ => rfl).bind fun _ => ih _) (by omega)
    · exact (ev _ fun _ => rfl).bind_le (fun _ => (ev _ fun _ => rfl).bind fun _ => ih _) (by omega)
    · exact (ev _ fun _ => rfl).bind_le (fun _ => ih _) (by omega)
    · exact (ev _ fun _ => rfl).bind_le (fun _ => .pure _ 0) (by omega)
    · trivial
theorem calls_batch (base task m n) : (batchOf H E J base task m n).Calls o (3 * (p.N * b) + p.N * a + n * (a + 2 * (p.N * b))) := by
  unfold batchOf
  refine Prog.Calls.bind_le (a := p.N * b) (b := p.N * b + (p.N * a + (p.N * b + n * (a + 2 * (p.N * b)))))
    (.each fun _ => .ite ((Prog.Calls.call _).mono (hd _ rfl)) (.pure _ _)) (fun _ => ?_) (by omega)
  refine (calls_every hd _ _ fun _ => rfl).bind fun _ => ?_
  refine Prog.Calls.bind (.each fun _ => (Prog.Calls.call _).mono (hh _)) fun _ => ?_
  exact (calls_every hd _ _ fun _ => rfl).bind fun _ => (calls_lead hh hd ..).map
theorem calls_honest (w B m) :
    (honest H E J w B m).Calls o (2 * (3 * (p.N * b) + p.N * a + (40 + 4 * B) * (a + 2 * (p.N * b)))) := by
  refine (calls_batch hh hd ..).bind_le (b := 3 * (p.N * b) + p.N * a + (40 + 4 * B) * (a + 2 * (p.N * b))) (fun x => ?_) (by omega)
  dsimp only
  split
  · exact (calls_batch hh hd ..).bind_le (fun _ => .pure _ 0) le_rfl
  · trivial
end Count
theorem noDraw_lead (sid D h m n U) : Only (fun _ => True) (lead (p := p) H E sid D h m n U) := by
  induction n generalizing U with
  | zero => trivial
  | succ n ih =>
    have ev := fun J (mv : ℕ → Move p) => only_every (o := fun _ => True) J sid.2 (mv := mv) fun _ => trivial
    rw [lead]
    split
    · exact (ev _ _).bind fun _ => (ev _ _).bind fun _ => ih _
    · exact ⟨trivial, fun _ => (ev _ _).bind fun _ => ih _⟩
    · exact (ev _ _).bind fun _ => (ev _ _).bind fun _ => ih _
    · exact (ev _ _).bind fun _ => (ev _ _).bind fun _ => ih _
    · exact (ev _ _).bind fun _ => ih _
    · exact (ev _ _).bind fun _ => trivial
    · trivial
theorem noDraw_batch (base task m n) : Only (fun _ => True) (batchOf H E J base task m n) :=
  Only.bind (only_each fun _ => by split; exacts [⟨trivial, fun _ => trivial⟩, trivial]) fun _ =>
    (only_every _ _ fun _ => trivial).bind fun _ => Only.bind (only_each fun _ => ⟨trivial, fun _ => trivial⟩) fun _ =>
      (only_every _ _ fun _ => trivial).bind fun _ => (noDraw_lead ..).bind fun _ => trivial
theorem noDraw_honest (w B m) : NoDraw (honest H E J w B m) := by
  refine Only.noDraw (o := fun _ => True) ((noDraw_batch ..).bind fun x => ?_)
  dsimp only
  split
  · exact (noDraw_batch ..).bind fun _ => trivial
  · trivial

/-- A zero challenge is as rare as the calls of the hash allow. -/
theorem zero_rare (ω : Coins p) (c : Lead p α) {qG a : ℕ} (h1 : c.Calls isHash qG) (h2 : c.Calls drives a) :
    mean (Env.closed.law (aside Ask.law (c.serve (Progress.host H E ω) (blank, ())))) (fun y => Common.ind (ZeroCoin y.2.1)) ≤
      .ofReal ((qG + p.N * a) * (1 / (q : ℝ) ^ 16)) := by
  have rule := (counted.2.1 _ _ _ isHash c qG 1 (p.N * a) (1 / (q : ℝ) ^ 16) h1.law).2.2.1
  have few (x : HashIn p) : (unif (Ext Fq)).toOuterMeasure {0} ≤ .ofReal (1 / (q : ℝ) ^ 16) := by
    rw [PMF.toOuterMeasure_apply_singleton, unif, PMF.uniformOfFintype_apply, card_ext, one_div, ENNReal.ofReal_inv_of_pos (by norm_num [q]),
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast, Nat.cast_pow]
  have := (bad_le Ask.law isHash (Luck.host gyre H E ω) (blank, ()) (fun _ => {0}) (Inv := Logged) (bad := fun s => ZeroCoin s.1)
    (host_logged gyre H E ω) (fun s l hs ⟨x, hx, hz⟩ => by
      obtain ⟨V, W, e⟩ := List.append_of_mem hz
      cases hM : x.members with
      | none => rw [(hs x hx).1.1 hM] at hz; cases hz
      | some M => exact ⟨_, ((hs x hx).2 M hM).2 V 0 ⟨W, by simp [e]⟩, rfl⟩) (fun _ h => by cases h) c).trans
    (rule Unit _ _ _ _ (target Ask.law fun _ => {0}) (fun _ => .ofReal (1 / (q : ℝ) ^ 16)) (fun _ => relay isHash (Luck.host gyre H E ω) _)
      (fun _ x => ⟨trivial, few x⟩) (by simp [target]) fun _ => relay_fits gyre H E ω _ c a h2.law (fun _ => rfl) fun _ => rfl)
  rw [Env.law_map, ← mean_ind_true, mean_map] at this
  simp only [Nat.cast_one, one_mul, Nat.cast_mul] at this
  exact this

/-- Headers with no points and r rows. -/
def bare (r : ℕ) : Party p → Option (Header p) := fun _ => some ⟨none, 0, 0, r⟩
theorem tape_bare (ω : Coins p) (g) (base task) : tapeClear ω (listing J base) J (batOf ω g J base task).h =
    tapeClear ω (listing J base) J (bare (rowsOf (task, listing J base))) := by
  funext x
  simp only [tapeClear, tapePoly]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  congr 2
  funext t
  simp only [rowPoly, batOf, if_pos hi, bare, header]
theorem mean_slice {n l o : ℕ} (h : o + l ≤ n) (φ : (Fin l → Fq) → ℝ≥0∞) :
    mean (unif (Fin n → Fq)) (fun e => φ fun i => nth e (o + i)) = mean (unif (Fin l → Fq)) φ := by
  have shift (v : Fin l → Fq) : mean (unif (Fin n → Fq)) (fun e => φ fun i => nth e (o + i)) =
      mean (unif (Fin n → Fq)) fun e => φ ((fun i : Fin l => nth e (o + i)) + v) := by
    rw [← mean_unif_equiv (Equiv.addRight fun x : Fin n => if o ≤ x.val then nth v (x - o) else 0)]
    congr 1; funext e; congr 1; funext i
    have := i.isLt
    simp [nth, show o + i.val < n by omega]
  rw [← mean_const (unif (Fin l → Fq)) (mean (unif (Fin n → Fq)) _), funext shift, mean_comm]
  refine (congrArg _ (funext fun e => mean_unif_equiv (Equiv.addLeft _) φ)).trans (mean_const _ _)
/-- The values that a batch of honest dealers extracts are uniform, beside anything that reads the coins of other processes. -/
theorem tape_uniform (hp : p.Ok) (hJ : Disjoint J p.C) {base r : ℕ} (hb : base + #J ≤ p.procs) (hr : r ≤ p.rows) {β : Type}
    (a : Coins p → β) (ha : ∀ ω ω' : Coins p, (∀ m : Fin p.procs, (∀ i ∈ J, listing J base i ≠ some m.val) → ω' m = ω m) → a ω' = a ω)
    (φ : β → (Fin (r * (#J - p.f)) → Fq) → ℝ≥0∞) {c} (hφ : ∀ b, mean (unif _) (φ b) ≤ c) :
    mean (unif (Coins p)) (fun ω => φ (a ω) fun x => tapeClear ω (listing J base) J (bare r) x.val) ≤ c := by
  let T (ω : Coins p) (x : Fin (r * (#J - p.f))) := tapeClear ω (listing J base) J (bare r) x.val
  have shift (v) : mean (unif (Coins p)) (fun ω => φ (a ω) (T ω)) = mean (unif (Coins p)) fun ω => φ (a ω) (T ω + v) := by
    obtain ⟨Λ, hΛ⟩ := lift_strong hp Unit (listing J base) J (bare r) (fun i hi _ => ⟨rfl, _, if_pos hi, by
        have := card_lt_card (filter_ssubset.2 ⟨i, hi, lt_irrefl i⟩ : {j ∈ J | j < i} ⊂ J); omega⟩)
      (fun i hi hC => (disjoint_left.1 hJ hi hC).elim) (fun i hi j hj _ _ e => by
        simp only [listing, if_pos hi, if_pos hj, Option.some.injEq, add_right_inj] at e
        by_contra ne
        rcases lt_or_gt_of_ne ne with l | l
        · exact (card_lt_card (s := {k ∈ J | k < i}) ⟨fun k hk => mem_filter.2 ⟨(mem_filter.1 hk).1, (mem_filter.1 hk).2.trans l⟩,
            fun x => lt_irrefl i (mem_filter.1 (x (mem_filter.2 ⟨hi, l⟩))).2⟩).ne e
        · exact (card_lt_card (s := {k ∈ J | k < j}) ⟨fun k hk => mem_filter.2 ⟨(mem_filter.1 hk).1, (mem_filter.1 hk).2.trans l⟩,
            fun x => lt_irrefl j (mem_filter.1 (x (mem_filter.2 ⟨hj, l⟩))).2⟩).ne e.symm)
      r hr (fun _ _ _ => ⟨_, rfl, rfl⟩) 0 ((Equiv.addRight v).prodCongr (.refl _))
    rw [← mean_unif_equiv ((Equiv.prodPUnit _).symm.trans (Λ.trans (Equiv.prodPUnit _)))]
    exact congrArg _ (funext fun ω => congrArg₂ φ (ha ω _ fun m hm => (hΛ ω ()).2.1 m fun i hi _ => hm i hi)
      (congrArg Prod.fst (hΛ ω ()).1))
  change mean (unif (Coins p)) (fun ω => φ (a ω) (T ω)) ≤ _
  rw [← mean_const (unif (Fin (r * (#J - p.f)) → Fq)) (mean (unif (Coins p)) _), funext shift, mean_comm]
  refine mean_le _ fun ω _ => ?_
  rw [show (mean (unif _) fun v => φ (a ω) (T ω + v)) = _ from mean_unif_equiv (Equiv.addLeft (T ω)) (φ (a ω))]
  exact hφ _
/-- The tape of the key. -/
def keyTape (J : Finset (Party p)) (ω : Coins p) : KeyTape Fq :=
  fun i => tapeClear ω (listing J 0) J (bare (rowsOf (.keygen, listing J 0))) (2944 + i)
theorem void_rare {B} (h : Enough J B) : mean (unif (Coins p)) (fun ω => Common.ind ((keyPrepare (keyTape J ω)).run.2 = none)) ≤
    1 / 2 ^ 113 := by
  set r := rowsOf ((.keygen, listing J 0) : Sid p)
  have hn : 2944 + 11544 ≤ r * (#J - p.f) := by simpa only [r, rowsOf, count_listing] using h.key
  let φ (κ : KeyTape Fq) := Common.ind ((keyPrepare κ).run.2 = none)
  refine le_trans (le_of_eq ?_) (tape_uniform h.ok h.honest (base := 0) (r := r) (by have := h.count.2.2; omega) (min_le_left _ _)
    (fun _ => ()) (fun _ _ _ => rfl) (fun _ τ => φ fun i => nth τ (2944 + i)) fun _ => by rw [mean_slice hn, mean_ind]; exact Main.seldom.1)
  refine congrArg _ (funext fun ω => congrArg φ (funext fun i => ?_))
  have := i.isLt
  rw [nth, dif_pos (by omega)]; rfl
/-- The matrix of the key, and the event that the tape of an attempt is void. -/
def matrixOf (E : Rho → Mat) (J : Finset (Party p)) (ω : Coins p) : Mat :=
  (keyPrepare (keyTape J ω)).run.2.elim 0 fun k => E (keyFinish E k).run.2.1
def SomeVoid (E : Rho → Mat) (J : Finset (Party p)) (B : ℕ) (ω : Coins p) : Prop := ∃ a ∈ range B, (prepare (matrixOf E J ω) fun i =>
  tapeClear ω (listing J #J) J (bare (min p.rows (p.used (some B) #J))) (2944 + 137077 * a + i)).run.2 = none
theorem attempts_rare {B} (h : Enough J B) : mean (unif (Coins p)) (fun ω => Common.ind (SomeVoid E J B ω)) ≤ B * (1 / 2 ^ 18) := by
  refine (mean_ind_exists_le _ _ _).trans ((sum_le_card_nsmul _ _ (1 / 2 ^ 18) fun a ha => ?_).trans_eq (by rw [card_range, nsmul_eq_mul]))
  have hn : 2944 + 137077 * a + 137077 ≤ min p.rows (p.used (some B) #J) * (#J - p.f) := by
    have := h.attempts.1; have := mem_range.1 ha; nlinarith
  let φ (A : Mat) (τ : Tape Fq) := Common.ind ((prepare A τ).run.2 = none)
  refine le_trans (le_of_eq ?_) (tape_uniform h.ok h.honest (base := #J) (r := min p.rows (p.used (some B) #J))
    (by have := h.count.2.2; omega) (min_le_left _ _) (matrixOf E J) (fun ω ω' e => ?_)
    (fun A τ => φ A fun i => nth τ (2944 + 137077 * a + i)) fun A => by rw [mean_slice hn, mean_ind]; exact Main.seldom.2 A)
  · refine congrArg _ (funext fun ω => congrArg (φ _) (funext fun i => ?_))
    have := i.isLt
    rw [nth, dif_pos (by omega)]
  · have : keyTape J ω' = keyTape J ω := by
      unfold keyTape
      rw [tapeClear_congr (ω := ω') (ω' := ω) (M := listing J 0) (fun i hi hC => (disjoint_left.1 h.honest hi hC).elim)
        fun i hi _ => ⟨0 + #{j ∈ J | j < i}, if_pos hi, ?_⟩]
      have lt := card_lt_card (filter_ssubset.2 ⟨i, hi, lt_irrefl i⟩ : {j ∈ J | j < i} ⊂ J)
      have := h.count.2.2
      rw [Coins.of, Coins.of, nth_lt _ _ (by omega), nth_lt _ _ (by omega)]
      refine e _ fun j hj x => ?_
      simp only [listing, if_pos hj, Option.some.injEq] at x
      omega
    unfold matrixOf; rw [this]
theorem slim_length {c : Circ Fq α} {d n} (h : Slim c d n) : c.run.1.length ≤ d := by
  induction c generalizing d n with
  | ret a => exact Nat.zero_le _
  | ask x k ih => have := ih _ (h.2.2 x.value); have := h.1; simp only [Circ.run, List.length_cons]; omega
theorem together_ends (n : ℕ) (cs : List (Circ Fq α)) (h : ∀ c ∈ cs, c.run.1.length ≤ n) : ∀ c ∈ (together true n cs).run.2, Ended c := by
  induction n generalizing cs with
  | zero =>
    intro c hc
    have := h c hc
    cases c with
    | ret a => exact ⟨a, rfl⟩
    | ask => simp [Circ.run] at this
  | succ n ih =>
    by_cases hc : ∀ c ∈ cs, Ended c
    · rw [together_ended _ _ hc]; exact hc
    · rw [together_succ _ _ hc]
      simp only [Circ.run, feed_joint]
      refine ih _ fun c hc' => ?_
      obtain ⟨c₀, h₀, rfl⟩ := List.mem_map.1 hc'
      have := h c₀ h₀
      rw [stepTrue_run, List.length_tail]; omega
theorem all_ready (A : Mat) (B : ℕ) (τ : ℕ → Fq) (h : ∀ a ∈ range B, (prepare A fun i => τ (2944 + 137077 * a + i)).run.2 ≠ none) :
    (readyIn (prepareAll gyre A B τ).run.2).length = B := by
  have e := together_run_snd gyre.rounds ((List.range B).map fun a => gyre.prepare A fun i => τ (2944 + gyre.len * a + i))
  have en := together_ends gyre.rounds ((List.range B).map fun a => gyre.prepare A fun i => τ (2944 + gyre.len * a + i)) fun c hc => by
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hc
    exact slim_length (slim_prepare _ _)
  have len := congrArg List.length e
  simp only [List.length_map, List.length_range] at len
  refine Eq.trans (List.filterMap_length_eq_length.2 fun c hc => ?_) len
  obtain ⟨x, rfl⟩ := en c hc
  have mem := List.mem_map_of_mem (f := fun c : Circ Fq (Option (gyre.Ready Fq)) => c.run.2) hc
  rw [show List.map _ (prepareAll gyre A B τ).run.2 = _ from e, List.map_map] at mem
  obtain ⟨a, ha, hx⟩ := List.mem_map.1 mem
  exact Option.isSome_iff_ne_none.2 fun x0 => h a (mem_range.2 (List.mem_range.1 ha)) (hx.trans x0)

theorem pr_good {γ : Type} (c : Prog Empty (fun _ => Unit) γ) (good : γ → Prop) (f : γ → Prog Empty (fun _ => Unit) Prop) {e : ℝ}
    (hf : ∀ x, f x = pure (good x)) (bad : Env.closed.Pr (c >>= fun x => pure (¬ good x)) ≤ e) : 1 - e ≤ Env.closed.Pr (c >>= f) := by
  have h := Env.closed.pr_not (c >>= fun x => pure (good x))
  have e' : (Not <$> (c >>= fun x => pure (good x))) = c >>= fun x => pure (¬ good x) := by
    rw [← bind_pure_comp, LawfulMonad.bind_assoc]; simp only [pure_bind]
  rw [e'] at h
  rw [funext hf]; linarith
attribute [local irreducible] honest Progress.host accepts outcome node in
/-- The run ends well but for a void key, a zero challenge or an event of the coins outside which the count meets P. -/
theorem ends_le {B} (h : Enough J B) (w : ℕ) (m : Bytes) (P : ℕ → Prop) (Z : Coins p → Prop) {z : ℝ} (hz : 0 ≤ z)
    (hZ : mean (unif (Coins p)) (fun ω => Common.ind (Z ω)) ≤ .ofReal z)
    (hP : ∀ ω k, ¬ Z ω → (keyPrepare (keyTape J ω)).run.2 = some k → P (readyIn (prepareAll gyre (E (keyFinish E k).run.2.1) B
      (tapeClear ω (listing J #J) J (bare (min p.rows (p.used (some B) #J))))).run.2).length) :
    1 - (1 / 2 ^ 113 + (248 + 24 * B) * p.N ^ 2 / (q : ℝ) ^ 16 + z) ≤ (World.plain H E).Pr (endsWell H E J w B m P) := by
  let rest (ω : Coins p) (name : Name p) (n : ℕ) (s : State p) : Prop := P n ∧ ∀ j ∈ J, (s.stored j name).isSome ∧
    ∃ k ∈ listing J #J j, ∃ x ∈ s.procs[k]?, (node gyre H E ω s (.sign name w B, listing J #J) j x.view).2
  let good (x : Coins p × Option (Name p × Option Sig × Option ℕ) × State p) : Prop := ∃ name σ n, x.2.1 = some (name, σ, some n) ∧
    rest x.1 name n x.2.2 ∧ σ.elim (opened x.2.2 = n) (Valid H (name.rho, E name.rho) name.t m)
  have N1 : 1 ≤ p.N := by have := h.ok.2.1; have := h.ok.2.2.1; omega
  have c1 := calls_honest (H := H) (E := E) (J := J) (o := isHash) (a := 1) (b := 0) (fun _ => le_rfl) (fun _ e => by simp [e]) w B m
  have c2 := calls_honest (H := H) (E := E) (J := J) (o := drives) (a := 0) (b := 1) (fun _ => le_rfl) (fun _ _ => Bool.toNat_le _) w B m
  have bad : Env.closed.Pr (outcome H E (honest H E J w B m) >>= fun x => pure (¬ good x)) ≤
      1 / 2 ^ 113 + z + (248 + 24 * B) * p.N ^ 2 / (q : ℝ) ^ 16 := by
    refine Env.closed.pr_le_ofReal (by positivity) ?_
    rw [outcome_mean, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) hz]
    refine (mean_mono _ fun ω _ => ((mean_mono _ fun y hy => (ind_mono (p' := ((keyPrepare (keyTape J ω)).run.2 = none ∨ Z ω) ∨ _) ?_).trans
      (ind_or_le _ _)).trans_eq (mean_add _ _ _)).trans
      (add_le_add (mean_const _ _).le (zero_rare ω _ c1 c2))).trans ((mean_add_const _ _ _).trans_le (add_le_add
        (((mean_mono _ fun ω _ => ind_or_le _ _).trans_eq (mean_add _ _ _)).trans (add_le_add ((void_rare h).trans ?_) hZ))
        (ENNReal.ofReal_le_ofReal ?_)))
    · intro hg
      obtain ⟨g, rfl⟩ := aside_val Ask.law (noDraw_serve (noDraw_host H E ω) (noDraw_honest w B m) _) y hy
      refine or_iff_not_imp_left.2 fun hv => ?_
      obtain ⟨hv, hz'⟩ := not_or.1 hv
      obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 hv
      have hp' := hP ω k hz' hk
      unfold keyTape at hk
      rw [← tape_bare ω g 0 .keygen] at hk
      refine (honest_spec (H := H) (E := E) h w m hk).resolve_right fun ⟨name, σ, n, a, b, c, d, e⟩ => hg ⟨name, σ, n, a, ⟨?_, d⟩, e⟩
      rw [c, b, tape_bare]
      simpa only [rowsOf, count_listing] using hp'
    · rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by positivity)]; simp
    · rw [mul_one_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have : 2 * (3 * (p.N * 0) + p.N * 1 + (40 + 4 * B) * (1 + 2 * (p.N * 0))) +
          p.N * (2 * (3 * (p.N * 1) + p.N * 0 + (40 + 4 * B) * (0 + 2 * (p.N * 1)))) ≤ (248 + 24 * B) * p.N ^ 2 := by
        have h1 : p.N ≤ p.N ^ 2 := by nlinarith
        have h2 : 1 ≤ p.N ^ 2 := by nlinarith
        nlinarith [Nat.mul_le_mul_left B h2]
      exact_mod_cast this
  refine le_trans (le_of_eq (by ring)) (pr_good _ good _ (fun ⟨ω, out, s⟩ => ?_) bad)
  rcases out with _ | ⟨name, σ, _ | n⟩
  · exact congrArg pure (eq_false (p := good (ω, none, s)) (by simp [good])).symm
  · exact congrArg pure (eq_false (p := good (ω, some (name, σ, none), s)) (by simp [good])).symm
  rcases σ with _ | σ
  · exact congrArg Prog.ret (propext (show (opened s = n ∧ rest ω name n s) ↔ good (ω, some (name, none, some n), s) from
      ⟨fun ⟨a, b⟩ => ⟨_, _, _, rfl, b, a⟩, by rintro ⟨_, _, _, ⟨⟩, b, a⟩; exact ⟨a, b⟩⟩))
  · show accepts (LowerBounds.Exact.fixedHash H) 55 _ m σ >>= _ = _
    rw [accepts_eq]
    exact congrArg Prog.ret (propext (show (Valid H (name.rho, E name.rho) name.t m σ ∧ rest ω name n s) ↔
      good (ω, some (name, some σ, some n), s) from ⟨fun ⟨a, b⟩ => ⟨_, _, _, rfl, b, a⟩, by rintro ⟨_, _, _, ⟨⟩, b, a⟩; exact ⟨a, b⟩⟩))
theorem finishes : Finishes := fun p H E J w B m h => by
  refine ⟨?_, ends_le h w m _ (SomeVoid E J B) (by positivity) ((attempts_rare h).trans_eq ?_) fun ω k hz hk => ?_⟩
  · simpa using ends_le (H := H) (E := E) h w m (fun _ => True) (fun _ => False) le_rfl (by simp [Common.ind, mean]) fun _ _ _ _ => trivial
  · rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast, mul_one_div]; simp
  · refine all_ready _ _ _ fun a ha hv => hz ⟨a, ha, ?_⟩
    rw [matrixOf, hk]; exact hv
end Gyre.Engine.Progress
