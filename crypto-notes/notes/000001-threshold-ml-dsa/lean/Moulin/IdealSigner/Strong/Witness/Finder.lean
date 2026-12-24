import Moulin.IdealSigner.Strong.Witness.Ranked
import Common.Threshold.Proof.Blame
/-! # The premises, the quantum adversary and the wins above the floor -/
noncomputable section
namespace Moulin.IdealSigner.Strong.Witness
open Common Classical Function Matrix
open IdealSigner.Witness (asking)
open Common.Hop (chance_on fixed_map calls_add calls_via calls_one calls_le)
open Shared.Gauss
open Shared.Gauss.Core (highOf muOf)
open Shared.Gauss.Four (ends_bind ends_pure)
open Released (fixed_mu' fixed_each)
open scoped ENNReal
attribute [local irreducible] ranked take sampleInBall w1Encode muOf okAt muAt maskedImage reduceQ Moulin.Witness.answer wins
  Mat.app scale centred size weight low modq

/-! ## Counts -/
theorem calls_asking {β : Type} {p : Reads β} {m} (h : Law.Calls (fun _ => true) p m) (c : Call → Bool) (n)
    (hc : ∀ z, (c (.oracle z)).toNat ≤ n) : Law.Calls c (asking p) (n * m) := calls_via h fun z => ⟨(hc z).trans (by simp), fun _ => trivial⟩
theorem calls_digest (pk m) : Law.Calls (fun _ => true) (digest H pk m) 2 := Proof.Chain.calls_digest (fun _ => calls_one _) ..
theorem calls_pick (A mu w) : Law.Calls (fun _ => true) (pick H A mu w) 32 := by
  rw [pick_eq _ .c32]; exact Core.calls_map _ (Proof.Chain.calls_steer (fun _ => calls_one _) ..)
attribute [local irreducible] asking pick digest
theorem calls_caller {k b f n} (h : ∀ v, Law.Calls (fun _ => true) (f v) n) :
    (∀ i, Law.Calls Call.isOracle (caller k b f i) (35 + n)) ∧ Sends Call.isOracle (caller k b f) 7 := by
  refine ⟨fun _ => calls_add ?_ fun v => calls_le (m := 0) (calls_asking (h v) _ 1 fun _ => le_rfl) (fun _ => trivial) (by omega),
    fun _ => calls_add (m := 0) ?_ fun v => calls_le (m := 0) (calls_asking (h v) _ 0 fun _ => le_rfl) (fun _ => trivial) (by omega)⟩
  · iterate 5 refine ⟨Nat.zero_le _, fun _ => ?_⟩
    refine ⟨by simp [Call.isOracle], fun _ => ?_⟩
    change Law.Calls _ (asking _ >>= _) 34
    exact calls_add (n := 1 * 2) (m := 32) (calls_asking (calls_digest ..) _ 1 fun _ => le_rfl) fun _ =>
      calls_add (n := 1 * 32) (m := 0) (calls_asking (calls_pick ..) _ 1 fun _ => le_rfl) fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  · iterate 6 refine ⟨by simp [Call.isOracle], fun _ => ?_⟩
    change Law.Calls _ (asking _ >>= _) 2
    exact calls_add (n := 0 * 2) (m := 2) (calls_asking (calls_digest ..) _ 0 fun _ => le_rfl) fun _ =>
      calls_add (n := 0 * 32) (m := 2) (calls_asking (calls_pick ..) _ 0 fun _ => le_rfl) fun _ =>
        ⟨by simp [Call.isOracle], fun _ => ⟨by simp [Call.isOracle], fun _ => trivial⟩⟩
theorem calls_finder (b) : (∀ i, Law.Calls Call.isOracle (finder b i) 5) ∧ Sends Call.isOracle (finder b) 3 := by
  have two (mu) : Law.Calls (fun _ => true) (challengeOf H mu 0) 2 := ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  refine ⟨fun _ => ?_, fun _ => ?_⟩
  · iterate 3 refine ⟨Nat.zero_le _, fun _ => ?_⟩
    refine ⟨by simp [Call.isOracle], fun _ => ?_⟩
    change Law.Calls _ (asking _ >>= _) 4
    exact calls_add (n := 1 * 2) (m := 2) (calls_asking (calls_digest ..) _ 1 fun _ => le_rfl) fun _ =>
      calls_add (n := 1 * 2) (m := 0) (calls_asking (two _) _ 1 fun _ => le_rfl) fun _ => trivial
  · iterate 4 refine ⟨by simp [Call.isOracle], fun _ => ?_⟩
    change Law.Calls _ (asking _ >>= _) 0
    exact calls_add (n := 0 * 2) (m := 0) (calls_asking (calls_digest ..) _ 0 fun _ => le_rfl) fun _ =>
      calls_add (n := 0 * 2) (m := 0) (calls_asking (two _) _ 0 fun _ => le_rfl) fun _ => trivial
theorem range : Range caps 4096 := ⟨le_rfl, le_rfl, by norm_num, by norm_num⟩
theorem meets : Meets := by
  refine ⟨range, by norm_num, fun k x j b A hA => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
  rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  any_goals refine calls_caller (n := 2) fun _ => ?_
  exacts [trivial, trivial, trivial, fun _ _ => trivial, fun _ _ => trivial, ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, trivial, trivial,
    ⟨fun i => Law.calls_mono ((calls_finder b).1 i) (by decide), fun i => Law.calls_mono ((calls_finder b).2 i) (by decide)⟩]

/-! ## The quantum adversary -/
abbrev regs : Quantum.Regs := { X := Bool, V := ZMod 2, W := Unit, K := 1 }
def start (z : regs.Basis) : ℂ := if z.2.1 0 = 0 then (√2)⁻¹ else 0
def op (o : Fin 2) : Matrix regs.Basis regs.Basis ℂ := diagonal fun z => if z.2.1 0 = (o.val : ZMod 2) then 1 else 0
theorem whole {i : DecidableEq regs.Basis} : ∑ o, (op o)ᴴ * op o = @OfNat.ofNat _ 1 (@One.toOfNat1 _ (@Matrix.one _ ℂ i _ _)) := by
  ext z z'
  simp only [op, diagonal_conjTranspose, diagonal_mul_diagonal, Fin.sum_univ_two, Matrix.add_apply, diagonal_apply, one_apply, Pi.star_apply]
  by_cases c : z = z'
  swap; · simp only [if_neg c, add_zero]
  rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (z.2.1 0) with e | e <;> simp only [if_pos c, e] <;> simp
def probe (x : Bool) : Reads (ZMod 2) := .ask (.hash [if x then 1 else 0]) fun y => .ret ((y 0).val : ZMod 2)
theorem asking_every (k b) : Quantum.every (S := (player k b).S) (fun x : Bool => (.ask (.oracle (.hash [if x then 1 else 0])) fun y =>
    .ret ((y 0).val : ZMod 2) : Prog Call Call.Reply (ZMod 2))) = asking (Quantum.every (S := regs) probe) := by unfold asking; rfl
theorem shadow_eq (k b i) : (player k b).shadow i = asking (Quantum.every (S := regs) probe) >>= fun v =>
    .draw (Quantum.born op (Quantum.shift {0} v start)) fun o => if o = b then repeater k i else .ret (⟨none, []⟩, flat [] 0) := by
  rw [← asking_every k b]
  refine congrArg (Prog.bind _) (funext fun v => congrArg (Prog.draw _) (funext fun o => ?_))
  beta_reduce; split_ifs
  exacts [(Quantum.shadow_after (repeater k i) .ret _).trans (bind_pure (repeater k i)), rfl]
theorem plays : Plays := fun k b => by
  obtain ⟨a, a'⟩ := calls_caller (k := k) (b := true) (n := 0) (f := fun v => pure ([], flat v.ct 0, flat v.ct 1)) fun _ => trivial
  refine ⟨range, le_rfl, ⟨?_, fun i => ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, le_rfl, whole, fun o => ?_⟩⟩, fun i => ?_, by norm_num,
    fun new => ?_, fun h => ⟨fun c => absurd (c.2 ()).2.1 Nat.one_pos.not_ge, fun c => absurd (c.2 ()).2.2.1 (by decide)⟩⟩
  · change ∑ z : (Fin 1 → Bool) × (Fin 1 → ZMod 2) × Unit, ‖(if z.2.1 0 = 0 then ((√2 : ℝ) : ℂ)⁻¹ else 0 : ℂ)‖ ^ 2 = 1
    simp only [Fintype.sum_prod_type, ← (Equiv.funUnique (Fin 1) (ZMod 2)).symm.sum_comp]
    simp [apply_ite]
  · beta_reduce; split_ifs
    exacts [Quantum.caps_after.2 (Law.spends_of_calls (a i) le_rfl fun _ _ _ => trivial), trivial]
  · rw [shadow_eq]
    refine calls_add (n := 0 * 2) (m := 7) (calls_asking (by exact ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩) _ 0 fun _ => le_rfl) fun _ o _ => ?_
    beta_reduce; split_ifs
    exacts [a' i, trivial]
  let h (x : Bytes) : Out := if x.length = 1 then fun _ => b.castLE (by decide) else ans
  refine pos_of (tab 0 h) ?_
  rw [shadow_eq, serve_asking strong_quiet, LawfulMonad.bind_assoc]
  refine bind_at (fun _ => (b.val : ZMod 2)) (sure_at ?_) ((PMF.mem_support_bind_iff ..).2 ⟨b, ?_, ?_⟩)
  · exact (fixed_map ..).trans ((congrArg (PMF.map _) (fixed_each _ (fun _ => (b.val : ZMod 2)) fun _ => rfl)).trans (PMF.pure_map ..))
  · let z : regs.Basis := (fun _ => false, fun _ => (b.val : ZMod 2), ())
    have nz : Quantum.shift {0} (fun _ => (b.val : ZMod 2)) start z ≠ 0 := by simp [Quantum.shift, start, z]
    refine (Quantum.mem_support_born whole (fun c => nz (congrFun c z)) b).2 fun c => nz ?_
    have := congrFun c z
    rwa [op, mulVec_diagonal, if_pos rfl, one_mul] at this
  · beta_reduce; rw [if_pos rfl]; exact both_win k new fun x c => if_neg c.ne'

/-! ## The finder -/
theorem up {α : Type} {p : PMF α} {E : α → Prop} {n m : ℕ} {φ : α → ℝ≥0∞} (h : 1 ≤ n * mean p fun a => ind (E a))
    (h' : ∀ a ∈ p.support, E a → 1 ≤ m * φ a) : 1 ≤ (n * m : ℕ) * mean p φ := by
  rw [Nat.cast_mul, mul_assoc, ← mean_mul p m]
  refine h.trans (mul_le_mul_right (mean_mono _ fun a ha => ?_) _)
  by_cases c : E a
  exacts [(ind_pos c).trans_le (h' a ha c), (ind_neg c).trans_le zero_le]
theorem all {α : Type} {p : PMF α} {m : ℝ≥0∞} {φ} (h : ∀ a, 1 ≤ m * φ a) : 1 ≤ m * mean p φ := by
  rw [← mean_mul]; exact le_mean _ fun a _ => h a
/-- With a valid key, the nonce 0 gives a valid signature with no hint. -/
theorem good_zero {H : Bytes → Out} {a t x ct} (hx : ValidKey a.2 t x) (hct : ct = take 48 (H (muAt H (.of a t) [] ++ w1Encode 0))) :
    Good H (.of a t) [] ⟨ct, scale (sampleInBall (H ct)) (modq x.1), fun _ => false⟩ := by
  refine ⟨(ok_iff ..).2 ⟨(size_ball _ hx.1.1).trans_lt (by norm_num), ?_⟩, by unfold weight; simp⟩
  have low0 : lowBits 0 = 0 := funext fun _ => show (decompose 0).2 = 0 by decide +kernel
  have : highOf H (.of a t) ⟨ct, scale (sampleInBall (H ct)) (modq x.1), fun _ => false⟩ = 0 := by
    refine (congrFun highBits_fun (a.2.app _ - scale (sampleInBall (H ct)) (scaleUp (high t)))).symm.trans ?_
    rw [verifier_point, app_scale, eq_sub_of_add_eq hx.2, scale_sub, sub_right_comm, sub_self, add_comm, ← add_sub_assoc, add_zero,
      ← zero_add (_ - _), highBits_stable]
    · exact funext fun _ => show useHint false 0 = 0 by decide +kernel
    · have := (size_sub ..).trans (add_le_add (size_challenge_low (H ct) t) (size_ball (H ct) hx.1.2))
      rw [low0, size_zero]; omega
  rw [this, ← mu_eq]; exact hct
theorem finds : Finds := fun sign new => by
  suffices h : ∀ g, 1 ≤ (7 * (2048 * 1) : ℕ) * fixed g (sample Stock.key >>= fun s =>
      (finder sign ()).serve (hostBy strong) (s, .empty, .empty) >>= fun r => plain new r.1 r.2) true by
    have := lazy_mul Oracle.law (p := pure true) _ fun g => (PMF.coe_le_one ..).trans (h g)
    rw [show lazy Oracle.law (pure true) (fun _ => none) = .pure true by simp [lazy], PMF.pure_apply_self] at this
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _)) this
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_one] at this
    rw [game, chance_on, div_le_iff₀' (by positivity)]
    exact this.trans (mul_le_mul_of_nonneg_right (by norm_num) ENNReal.toReal_nonneg)
  refine fun g : Tab => up Rates.test_chance fun s hs test => ?_
  change _ ≤ _ * fixed g ((Prog.ask (Call.mask 0 0) _).serve _ _ >>= _) true
  rw [serve_quiet strong_quiet rfl, answer, if_pos ⟨rfl, Nat.zero_le _, .inl rfl⟩]
  refine all fun _ => all fun sd => up Rates.inner_chance fun κ _ inner => ?_
  let A := g (.expandA sd.rho)
  have kept := Rates.kept_of (A := A) hs test inner
  let t := reduceQ (maskedImage A s κ)
  have valid : ValidKey A t (epsilon (ValidKey A t)) :=
    epsilon_spec ⟨s, Stock.key_short hs, (Released.Wrap.reduce_masked (Stock.key_short hs) kept.2).symm⟩
  let σ : State := ⟨[(0, ⟨0, some sd, false⟩)], true, if Moulin.Kept (testBits s) (maskedImage A s κ) then some (.of (sd.rho, A) t, t) else none, [], []⟩
  let ct := take 48 (g.hash (muAt g.hash (.of (sd.rho, A) t) [] ++ w1Encode 0))
  let sig : Sig := ⟨ct, scale (sampleInBall (g.hash ct)) (modq (epsilon (ValidKey A t)).1), fun _ => false⟩
  rw [Nat.cast_one, one_mul]
  refine ((PMF.apply_eq_one_iff ..).2 (Set.eq_singleton_iff_nonempty_unique_mem.2 ⟨PMF.support_nonempty _, ?_⟩)).ge
  refine ends_bind (P := (· = ((if sign then ⟨some ([], sig), []⟩ else ⟨none, [epsilon (ValidKey A t)]⟩, sig), s, σ, .empty)))
    (reading strong_quiet (σ := (s, σ, .empty)) (fixed_mu' (at_H g) ..) (reading strong_quiet rfl (ends_pure rfl))) ?_
  rintro _ rfl b hb
  refine (ends_at (Wrap.fixed_won (at_H g) ..) b hb).trans (decide_eq_true ⟨_, if_pos kept, ?_⟩)
  cases sign
  · exact .inr ⟨_, List.mem_singleton_self _, valid⟩
  · exact .inl ⟨_, rfl, good_zero (a := (sd.rho, A)) valid rfl, .inl (by cases new <;> exact nofun)⟩
theorem above {Y e : ℝ} (h0 : 0 ≤ Y + e) (he : e ≤ 1 / 2 ^ 100) (h : 1 / 2 ^ 14 ≤ 2.6 * (Y + e) ^ (0.9978 : ℝ) + 1 / 2 ^ 137) : 1 / 2 ^ 16 ≤ Y := by
  by_contra c
  have a := Real.rpow_le_rpow h0 (show Y + e ≤ 1 / 65535 by linarith [not_le.1 c]) (show (0 : ℝ) ≤ 0.9978 by norm_num)
  have b := Real.rpow_le_rpow_of_exponent_ge (show (0 : ℝ) < 1 / 65535 by norm_num) (by norm_num) (show (63 / 64 : ℝ) ≤ 0.9978 by norm_num)
  have d : (1 / 65535 : ℝ) ^ (63 / 64 : ℝ) ≤ 1 / 45000 := by
    rw [show (63 / 64 : ℝ) = (63 : ℕ) * ((64 : ℕ) : ℝ)⁻¹ by norm_num, Real.rpow_natCast_mul (by norm_num),
      ← Real.pow_rpow_inv_natCast (x := 1 / 45000) (n := 64) (by norm_num) (by norm_num)]
    exact Real.rpow_le_rpow (by positivity) (by norm_num) (by positivity)
  linarith
theorem silent : toLattices caps (fun _ => pure (⟨none, []⟩, flat [] 0)) = 0 := by
  have a : toMsis caps (fun _ => pure (⟨none, []⟩, flat [] 0)) = 0 := Threshold.Witness.pr_zero _ _ fun a s sd => by
    rintro ⟨h, -⟩
    have e : (0 : Vec 5 Fq) - (flat [] 0).z = 0 := sub_self _
    exact h (by simp [e, app_zero])
  have b : (World.rom.stmsis65 fun a t => (solver caps).run (fun _ => pure (⟨none, []⟩, flat [] 0)) (a, t)) = 0 :=
    Threshold.Witness.pr_zero _ _ fun a t sd o o' => by rintro ⟨h, -⟩; simp at h
  have c : (World.rom.mlwe65 fun a t => (distinguisher caps).run (fun _ => pure (⟨none, []⟩, flat [] 0)) (a, t)) = 0 := by
    unfold World.mlwe65 World.mlwe lwe
    rw [Threshold.Witness.pr_zero _ _ fun a t sd => id, Threshold.Witness.pr_zero _ _ fun a t sd => id, sub_zero]
  rw [toLattices, a, b, c]; norm_num
theorem gain (F : Figure) (P : Positive) : Gain := by
  refine ⟨fun sign => ?_, silent⟩
  let A : Quantum.Attacker Unit Call Call.Reply (Output × Sig) := ⟨regs, start, fun i => Quantum.after (finder sign i) .ret⟩
  have e : A.shadow = finder sign := funext fun i => (Quantum.shadow_after (finder sign i) .ret _).trans (bind_pure (finder sign i))
  obtain ⟨a, b⟩ := F caps A 0 0 5 3 range le_rfl ⟨(plays .small 0).2.2.1.1, fun i =>
    Quantum.caps_after.2 (Law.spends_of_calls ((calls_finder sign).1 i) le_rfl fun _ _ _ => trivial)⟩ (e ▸ (calls_finder sign).2) le_rfl (by norm_num)
  rw [e] at a b
  have f : 0 ≤ toForgery caps (finder sign) := add_nonneg (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
  have l := P caps (finder sign)
  unfold Released.late at l
  have t : (1 / 2 ^ 198 : ℝ) ≤ 2.545 * (1 / 2 ^ 199) := by norm_num
  exact ⟨above (by positivity) (by norm_num) ((finds sign .mu).trans a), above (by linarith) (by norm_num) ((finds sign .mu).trans b)⟩
end Moulin.IdealSigner.Strong.Witness
