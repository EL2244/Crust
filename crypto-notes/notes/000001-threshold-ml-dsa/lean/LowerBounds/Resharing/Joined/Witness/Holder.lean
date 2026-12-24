import LowerBounds.Resharing.Joined.Main
import LowerBounds.Resharing.Bytes.Witness.Keys
import Common.Ladder.Witness.Answers
import Common.Ladder.Witness.Stock
/-! # Witness: a stock key at threshold `N - 2f`

Three new parties, `f = 1`. The set-up hands a stock ML-DSA-65 key to the two parties that are not late, which is the
sharing at threshold `N - 2f = 1` that meets the bound. After step `D` the late party signs under its own key and
sends the token to party 2, which runs the stock verifier on its bytes and signs only if it passes. All premises hold,
and at 2,000 attempts the attack forges with chance at least 0.6. -/
set_option exponentiation.threshold 1100
noncomputable section
namespace LowerBounds.Resharing.Joined.Holder
open Classical Common Common.Ladder Common.Ladder.Sim Bytes
open scoped ENNReal
variable {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (L : ℕ) (m : Common.Bytes)

abbrev St := Option ((Rho × Mat) × Pair)
def hashCall (x : Common.Bytes) : Code V 1 Out := call (R := Reply V 1) (.inl (.inl x))

/-- A party with no key sends a token to party 2. A party with the key verifies a token, and signs on approval.
Public data is the late party's public key. -/
def sys : System V 1 3 Unit (Option Sig) St PK where
  steps _ s inp := match s with
    | none => (fun τ => (none, ⟨[(.new 2, τ)], [], [], none⟩)) <$> call (R := Reply V 1) (.inr (0, []))
    | some k => if m ∈ inp.oks then do
        let v ← accepts hashCall 55 inp.pub [] (orNone (inp.inbox.head?.bind (·.data)))
        (fun σ => (some k, ⟨[], [], [], σ⟩)) <$> if v then Stock.sign hashCall 55 L k.1 k.2 m else pure none
      else pure (some k, ⟨[], [], [], none⟩)
  setup t := (fun k => (.of k.1 (image k.1.2 k.2), .of (t 0).1 (t 0).2,
    ⟨fun q => if q = .new 0 then none else some k, fun _ => [], fun _ => [], [], (), 0, none⟩)) <$> sample stockKey
  init _ := none
  stopped _ := True
def idle : Schedule (sorts 3 Unit (Option Sig) St PK) := ⟨fun _ _ _ => .tick, 0⟩
def order : List (Ev (sorts 3 Unit (Option Sig) St PK)) :=
  [.act (.new 0) (fun _ _ => true) [m], .act (.new 2) (fun _ _ => true) [m]]

theorem honest_eq : (sys L m).honest ν idle (order m) oneKey L m = (do
    let k ← sample oneKey; let c ← sample stockKey
    let τ ← Stock.sign (World.romWith ν).hash 55 L (k 0).1 (k 0).2 []
    let u ← accepts (World.romWith ν).hash 55 (.of (k 0).1 (image (k 0).1.2 (k 0).2)) [] (orNone τ)
    let σ ← (if u then Stock.sign (World.romWith ν).hash 55 L c.1 c.2 m else pure none : (World.romWith ν).Prog _)
    let v ← accepts (World.romWith ν).hash 55 (.of c.1 (image c.1.2 c.2)) m (orNone σ)
    pure (True, v ∧ ∀ i, (PK.of c.1 (image c.1.2 c.2)).encode ≠ code (shown k) i)) := by
  have h (k : OwnKeys 1) : (fun x => (hashCall x : Code V 1 Out).via (signer ν L k)) = (World.romWith ν).hash :=
    funext fun x => via_call _ _
  simp [System.honest, System.untilD, sys, idle, order, scheduled, events, event, Cfg.apply, via_sign', via_accepts', h,
    Bytes.signer, Bytes.shown, apply_ite (Prog.via _), code]

/-- From a small table, a typical key signs and its signature passes. -/
theorem signs (hL : L ≤ 2 ^ 64) {a : Rho × Mat} {s : Pair} (hs : LowBits.ShortKey s)
    (light : LowBits.Light (low (image a.2 s))) (hA : Regularity.fine a.2 ≤ 1 / 2 ^ 190) {G : Sim.Tab ν} {n : ℕ}
    (few : LowBits.Few (LowBits.settlesRomWith ν) G n) (hn : n ≤ 2 ^ 70) :
    Sim.run ν (Stock.sign (World.romWith ν).hash 55 L a s m) G (fun σ G' =>
      Sim.run ν (accepts (World.romWith ν).hash 55 (.of a (image a.2 s)) m (orNone σ)) G' fun v _ => ind (¬ v)) ≤
      .ofReal 0.999 ^ L + L * .ofReal (1 / 2 ^ 189) := by
  let W : Common.World := { World.romWith ν with env := { (World.romWith ν).env with start := pure G } }
  have ok := Witness.signerIsCorrect W a s L m (worlds.2.1 Z V ν).1 hs
  have ok' : ∀ r ∈ (lawWith (World.romWith ν).env.answer (Stock.sign (World.romWith ν).hash 55 L a s m >>= fun σ =>
      σ.elim (pure True) (accepts (World.romWith ν).hash 55 (.of a (image a.2 s)) m)) G).support, r.1 := by
    have : win (World.romWith ν).env.answer (Stock.sign (World.romWith ν).hash 55 L a s m >>= fun σ =>
        σ.elim (pure True) (accepts (World.romWith ν).hash 55 (.of a (image a.2 s)) m)) G = 1 := by
      rw [← ENNReal.toReal_eq_one_iff, ← ok, World.Pr, pr_eq]
      exact congrArg _ (mean_pure G (win (World.romWith ν).env.answer _)).symm
    rwa [win_eq_measure, PMF.toOuterMeasure_apply_eq_one_iff] at this
  refine (run_mono (φ' := fun σ _ => ind (σ = none)) _ fun r hr => ?_).trans ?_
  · cases e : r.1 with
    | none => exact (run_le _ fun _ _ => ind_le_one _).trans (ind_pos rfl).ge
    | some v =>
      refine le_trans (run_mono (φ' := fun _ _ => 0) _ fun u hu => (ind_neg (not_not.2 ?_)).le) ?_
      · exact ok' u (mem_bind.2 ⟨r, hr, by rw [e]; exact hu⟩)
      · exact (run_le _ fun _ _ => le_rfl).trans zero_le
  · rw [Stock.sign, run_bind]
    refine mean_le _ fun r hr => ?_
    refine le_trans (mean_mono _ fun u _ => ?_) (LowBits.loop_fails (LowBits.lazyRomWith ν) LowBits.ballMoment
      LowBits.ballZero (LowBits.fixedChallenge Regularity.Main.pieces Regularity.Main.envY Regularity.Main.envF) hs light hA
      r.1 L (LowBits.adds_digest (LowBits.lazyRomWith ν) _ m _ n few r hr) (by omega))
    obtain ⟨x, G'⟩ := u
    cases x with
    | none => exact ind_le_one _
    | some σ => exact (ind_neg (by simp)).le.trans zero_le

theorem differs (y : Common.Bytes) :
    mean stockKey (fun c => ind ((PK.of c.1 (image c.1.2 c.2)).encode = y)) ≤ .ofReal (1 / 2 ^ 256) := by
  have head (k : PK) : k.encode.take 32 = List.ofFn k.rho := by rw [PK.encode_form]; exact List.take_left' List.length_ofFn
  simp only [stockKey, mean_bind, mean_map]
  refine (mean_mono _ (g' := fun a : Rho × Mat => ind (List.ofFn a.1 = y.take 32)) fun a _ => mean_le _ fun s _ =>
    ind_mono fun e : (PK.of a (image a.2 s)).encode = y => e ▸ (head (.of a (image a.2 s))).symm).trans ?_
  rw [← mean_map (unif (Rho × Mat)) Prod.fst fun ρ => ind (List.ofFn ρ = y.take 32), unif_fst]
  by_cases h : ∃ ρ : Rho, List.ofFn ρ = y.take 32
  · obtain ⟨ρ, e⟩ := h
    refine (mean_mono _ fun ρ' _ => ind_mono (p' := ρ' = ρ) fun e' : List.ofFn ρ' = y.take 32 => List.ofFn_injective (e'.trans e.symm)).trans ?_
    rw [mean_ind_eq, unif, PMF.uniformOfFintype_apply, one_div, ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
    simp
    norm_num
  · exact (mean_le _ fun ρ _ => (ind_neg fun e => h ⟨ρ, e⟩).le).trans zero_le

/-- A key is typical if its low part is light and its matrix regular. -/
def Typical (c : (Rho × Mat) × Pair) : Prop :=
  LowBits.Light (low (image c.1.2 c.2)) ∧ Regularity.fine c.1.2 ≤ 1 / 2 ^ 190

theorem atypical : mean stockKey (fun c => ind (¬ Typical c)) ≤ .ofReal (1 / 2 ^ 205) + .ofReal (1 / 2 ^ 205) := by
  have heavy : mean stockKey (fun c => ind (¬ LowBits.Light (low (image c.1.2 c.2)))) ≤ .ofReal (1 / 2 ^ 205) := by
    refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal LowBits.mostKeysLight)
    rw [← LowBits.mean_oneIf, LowBits.mean_bind]
    simp only [stockKey, mean_bind, mean_map]
    exact mean_snd fun A => mean Stock.key fun s => ind (¬ LowBits.Light (low (image A s)))
  have odd : mean stockKey (fun c => ind (¬ Regularity.fine c.1.2 ≤ 1 / 2 ^ 190)) ≤ .ofReal (1 / 2 ^ 205) := by
    simp only [stockKey, mean_bind, mean_map, mean_const]
    exact (mean_snd fun A => ind (¬ Regularity.fine A ≤ 1 / 2 ^ 190)).le.trans LowBits.irregular_le
  exact (mean_mono _ fun c _ => (ind_mono not_and_or.1).trans (ind_or_le _ _)).trans
    ((mean_add _ _ _).le.trans (add_le_add heavy odd))

theorem short {c} (hc : c ∈ stockKey.support) : LowBits.ShortKey c.2 := by
  obtain ⟨a, -, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 hc
  obtain ⟨s, hs, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  exact key_short s hs

/-- (P1): the honest run fails with chance at most `2 · 0.999^L + 2^-122`. -/
theorem fails (hL : L ≤ 2 ^ 64) : (World.romWith ν).env.Pr
    ((fun r => r.1 ∧ ¬ r.2) <$> (sys L m).honest ν idle (order m) oneKey L m) ≤ 2 * 0.999 ^ L + 1 / 2 ^ 122 := by
  have few : LowBits.Few (LowBits.settlesRomWith ν) (empty : Sim.Tab ν) 0 := ⟨∅, le_rfl, fun x o h => by cases h⟩
  have lz := LowBits.lazyRomWith ν
  have one : oneKey = stockKey.map fun c _ => c := by simp only [oneKey, stockKey, PMF.map_bind, PMF.map_comp]; rfl
  set e : ℝ≥0∞ := .ofReal 0.999 ^ L + L * .ofReal (1 / 2 ^ 189)
  rw [honest_eq, pr_eq_run, one]
  simp only [run_map, run_bind, run_sample, run_pure, mean_map]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((mean_le_add_bad _ (B := fun k => ¬ Typical k)
    (g' := fun _ => e + e + (.ofReal (1 / 2 ^ 256) + (.ofReal (1 / 2 ^ 205) + .ofReal (1 / 2 ^ 205))))
    (fun _ => mean_le_one _ fun _ => run_le _ fun _ _ => run_le _ fun _ _ => run_le _ fun _ _ => run_le _ fun _ _ =>
      ind_le_one _) fun k hk tk => ?_).trans ?_)
  · refine (mean_le_add_bad _ (B := fun c => (PK.of c.1 (image c.1.2 c.2)).encode = code (shown fun _ : Fin 1 => k) 0 ∨ ¬ Typical c)
      (g' := fun _ => e + e) (fun _ => run_le _ fun _ _ => run_le _ fun _ _ => run_le _ fun _ _ => run_le _ fun _ _ =>
        ind_le_one _) fun c hc good => ?_).trans ?_
    · obtain ⟨ne, tc⟩ := not_or.1 good
      rw [not_not] at tk tc
      refine le_trans ?_ (add_le_add_left (signs ν L [] hL (short hk) tk.1 tk.2 few (by omega)) e)
      rw [← run_add_const]
      refine run_mono _ fun r hr => ?_
      rw [← run_add_const]
      refine run_mono _ fun u hu => ?_
      by_cases v : u.1; swap
      · exact (run_le _ fun _ _ => run_le _ fun _ _ => ind_le_one _).trans (le_add_right (ind_pos v).ge)
      have f1 := ((LowBits.adds_digest lz _ []).bind fun mu => LowBits.adds_loop lz _ _ mu L) _ 0 few r hr
      rw [accepts_eq] at hu
      have f2 := ((LowBits.adds_digest lz _ []).bind fun _ => (lz.adds _).bind fun _ => (lz.adds _).bind fun _ =>
        LowBits.adds_pure _) _ _ f1 u hu
      rw [if_pos v]
      exact le_add_left (le_trans (run_mono _ fun _ _ => run_mono _ fun w _ => ind_mono fun h hv =>
        h.2 ⟨hv, fun i => by rwa [Subsingleton.elim i 0]⟩) (signs ν L m hL (short hc) tc.1 tc.2 f2 (by omega)))
    · rw [mean_const]
      exact add_le_add le_rfl ((mean_mono _ fun _ _ => ind_or_le _ _).trans
        ((mean_add _ _ _).le.trans (add_le_add (differs _) atypical)))
  · have hL' : (L : ℝ) * (1 / 2 ^ 189) ≤ 2 ^ 64 * (1 / 2 ^ 189) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hL) (by positivity)
    rw [mean_const]
    refine (add_le_add le_rfl atypical).trans ?_
    simp only [e]
    rw [← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : (2 * (2 ^ 64 * (1 / 2 ^ 189)) + (1 / 2 ^ 256 + 4 * (1 / 2 ^ 205)) : ℝ) ≤ 1 / 2 ^ 122 := by norm_num
    linarith

theorem run_calls {o : Ask Z 1 → Bool} {a b n : ℕ} (ha : ∀ x, (hashCall (V := V) x).Calls o a)
    (hb : (o (.inr (0, []))).toNat ≤ b) (hn : 2 * (b + (2 * L + 6) * a) ≤ n) (pub c) :
    (events (sys (V := V) L m).steps pub (order m) c).Calls o n := by
  have step (q s inp) : ((sys (V := V) L m).steps q s inp).Calls o (b + (2 * L + 6) * a) := by
    cases s with
    | none => exact ⟨hb.trans (Nat.le_add_right _ _), fun _ => trivial⟩
    | some k =>
      simp only [sys]
      split_ifs
      · refine calls_mono (calls_bind (m := (2 * L + 2) * a) (calls_accepts _ _ _ ha 55) fun v => Prog.Calls.map ?_)
          (by nlinarith)
        split_ifs
        exacts [calls_mono (Prog.Calls.sign ha 55 L _ _ m) (by nlinarith), trivial]
      · trivial
  simp only [order, events, event, bind_assoc, pure_bind]
  exact calls_mono (calls_bind (step _ _ _) fun _ => calls_bind (m := 0) (step _ _ _) fun _ => calls_pure _ 0) (by omega)

/-- **Witness.** The premises of the bound hold, and the network with party 2 forges with chance at least 0.6. -/
theorem witness (hm : m.length ≠ 768) : 0.6 ≤ (World.romWith ν).env.Pr
    (attack ν oneKey 2000 ((sys 2000 m).played idle (order m) ({0} ∪ {1})ᶜ) m) := by
  have h := resharingBytes Z V ν 1 3 Unit _ St PK (sys 2000 m) idle (order m) {0} {1} oneKey 2000 0 0 8012 2 m
    (1 - (2 * 0.999 ^ 2000 + 1 / 2 ^ 122)) 0 stockKeyFits.1 stockKeyFits.2 hm
    (fun k => ⟨fun _ => trivial, fun _ => trivial, fun x =>
      ⟨Prog.Calls.map (run_calls 2000 m (a := 1) (b := 0) (fun _ => ⟨le_rfl, fun _ => trivial⟩) le_rfl (by norm_num) _ _),
        Prog.Calls.map (run_calls 2000 m (a := 0) (b := 1) (fun _ => ⟨le_rfl, fun _ => trivial⟩) le_rfl (by norm_num) _ _)⟩⟩)
    ⟨fun p pick oks h => by
      simp only [order, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h <;> cases h
      exacts [⟨_, by decide, rfl⟩, ⟨_, by decide, rfl⟩],
    by rw [sub_sub_cancel]; exact fails ν 2000 m (by norm_num),
    fun c i _ pick oks h => by simp [Schedule.at, idle] at h,
    by
      rw [honest_eq, pr_eq_run]
      simp only [run_map, run_bind, run_sample, run_pure, ind_true]
      simp [Sim.run],
    fun k c i _ y hy => by simp at hy, fun k c i hi => by cases Finset.mem_singleton.1 hi; simp [sys]⟩
  refine le_trans ?_ h
  have hp : (0.999 : ℝ) ^ 2000 ≤ 0.38 ^ 2 := by
    rw [show 2000 = 1000 * 2 from rfl, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) 2
  have hl : loss 1 2000 0 0 8012 2 ≤ 0.01 := by
    unfold loss
    have h : (2 : ℝ) ^ 600 ≤ 2 ^ 6142 := pow_le_pow_right₀ one_le_two (by omega)
    generalize (2 : ℝ) ^ 6142 = D at h
    refine (add_le_add_left (add_le_add_left (div_le_div_of_nonneg_left (by positivity) (by positivity) h) _) _).trans ?_
    push_cast; norm_num
  have : (1 / 2 ^ 122 : ℝ) ≤ 0.01 := by norm_num
  generalize (0.999 : ℝ) ^ 2000 = x at *
  linarith

end LowerBounds.Resharing.Joined.Holder
