import Quantum.Witness.TellControlClaims
import Quantum.Witness.SquaredTight
import Quantum.Proof.SquaredCore
import Common.Oracle
import Common.Dist
import Common.Tools.Mean
import Common.Prog
/-! # Controls for Squared -/
noncomputable section
namespace Quantum.Hiding.Wit
open Classical Common Finset Matrix
open scoped ENNReal
variable {m : ℕ}

theorem squaredTight : SquaredTight := by
  have e : √(1 / 16 : ℝ) = 1 / 4 := by rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨⟨Fin 16, Unit, fun _ => Bool, seeker 15, fun _ => true, seeker_meets, not_squared ?_⟩,
    Fin 16, Unit, fun _ => Bool, seeker 15, fun _ => true, seeker_meets, not_squared ?_⟩
  · simp only [Tell.sq, zero_mul, zero_add, e]; norm_num
  · simp only [Tell.sq, zero_mul, zero_add]; rw [Real.sq_sqrt (by norm_num)]; norm_num
/-- One classical ask, whose answer is the output. -/
def asker : Attacker Unit (Bool × Unit) (fun _ => Bool) Bool := ⟨regs 1, vec (flat 1), fun _ => .ask (true, ()) .ret⟩
theorem squaredNeedsAsks : SquaredNeedsAsks := by
  refine ⟨Unit, Bool, fun _ => Bool, asker, fun _ => true, ⟨mass_flat, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, fun r => ?_⟩
  have := r Unit Bool Unit (fun _ _ _ => (false, ())) (fun y _ _ => y.2) (fun y _ _ => y.2 = true) (fun _ _ => False) ()
    (fun a _ _ => a = true) (1 / 2) 0 (by norm_num) (fun y _ _ n => by simpa using n) (fun _ _ _ => Iff.rfl)
    (fun _ _ _ => by simp [filter_eq']) (fun _ _ => by simp)
  have a : Tell.chanceOn (R := fun _ : Unit => Bool) (fun _ => true) (fun (_ : Unit × Bool) _ (_ : Unit) => (false, ()))
      (fun y _ _ => y.2) () (asker.shadow ()) (fun a _ _ => a = true ∨ False) = 1 / 2 := by
    simp only [Tell.chanceOn, Telling.valued.1, Quantum.mean, Attacker.shadow, asker, Tree.shadow, lawWith, PMF.pure_bind,
      Telling.tsum_pure]
    rw [Common.mean, tsum_fintype, Fintype.sum_prod_type]
    simp [ind, Tell.asks]
  have b : Tell.chance (R := fun _ : Unit => Bool) (fun _ => true) (fun (_ : Unit) _ (_ : Unit) => (false, ())) ()
      (asker.shadow ()) (fun a _ _ => a = true) = 0 := by
    simp only [Tell.chance, Telling.valued.1, Quantum.mean, Attacker.shadow, asker, Tree.shadow, lawWith, PMF.pure_bind,
      Telling.tsum_pure]
    simp [Common.mean, ind, Tell.quiet]
  rw [a, b] at this
  simp [Tell.sq] at this
  linarith
/-- Two steps of Grover's search, a measurement, and an unflagged call at the outcome. -/
def seekerTwo (m : ℕ) : Attacker Unit (Bool × Fin (m + 1)) (fun _ => Bool) Unit := ⟨regs (m + 1), vec (flat (m + 1)), fun _ =>
  .layer {0} (fun x => single (true, x)) (.act 0 (turn (vec (flat (m + 1)))) fun _ =>
    .layer {0} (fun x => single (true, x)) (.act 0 (turn (vec (flat (m + 1)))) fun _ =>
      .act m (read (·.1 0)) fun i => .ask (false, i) fun _ => .ret ()))⟩
theorem seekerTwo_meets : (seekerTwo m).Meets (Tell.asks fun _ => true) (Stems (Tell.asks fun _ => true) (Prod.map id id) · [] 1) 2 2 0 :=
  ⟨mass_flat, fun _ => ⟨fun x => by simp [single, Stems, Tell.asks], one_le_two, one_le_two, turn_keeps mass_flat,
    fun _ => seeker_meets.2 ()⟩⟩
theorem seekerTwo_value (w : Fin (m + 1)) : Ahead.val (marks w) (fun _ s => ind (False ∨ s = some w)) ((seekerTwo m).shadow ()) none =
    .ofReal ((5 - 20 / (m + 1 : ℕ) + 16 / (m + 1 : ℕ) ^ 2) ^ 2 / (m + 1 : ℕ)) := by
  have hf (x : Fin (m + 1)) : lawWith (fun c s => PMF.pure (marks w c s)) (single (true, x)) none =
      .pure (if decide (x = w) then 1 else 0, none) := by simp only [single, lawWith, PMF.pure_bind]; rfl
  rw [Telling.valued.1, Quantum.mean]
  change ∑' a, lawWith _ ((Tree.layer (S := regs (m + 1)) {0} _ _).shadow (vec (flat (m + 1)))) none a * _ = _
  rw [lawWith_layer hf, shift_vec, lawWith_turn]
  have e : (fun x => if decide (x = w) then -flat (m + 1) x else flat (m + 1) x) = mix w 1 (-(2 * 1 + 0)) := by
    rw [← flip_mix, ← flat_eq]
  have m1 : mass (turn (vec (flat (m + 1))) 0 *ᵥ vec (mix w 1 (-(2 * 1 + 0)))) = 1 := by
    rw [mass_turn mass_flat, ← e, mass_flip, mass_flat]
  rw [e]
  rw [turn_mix] at m1 ⊢
  change ∑' a, lawWith _ ((Tree.layer (S := regs (m + 1)) {0} _ _).shadow _) none a * _ = _
  rw [lawWith_layer hf, shift_vec, lawWith_turn]
  rw [← mass_flip (fun x => decide (x = w)), ← mass_turn mass_flat 0, flip_mix, turn_mix] at m1
  rw [flip_mix, turn_mix]
  generalize hv : mix w _ _ = v at m1 ⊢
  have l : lawWith (fun c s => PMF.pure (marks w c s)) ((Tree.act m (read (S := regs (m + 1)) (·.1 0)) fun i =>
      .ask (false, i) fun _ => .ret ()).shadow (vec v)) none = (born (read (S := regs (m + 1)) (·.1 0)) (vec v)).map fun i => ((), some i) :=
    congrArg (PMF.bind _) (funext fun i => PMF.pure_bind _ _)
  rw [l, tsum_map_mul', tsum_eq_single w fun i n => by simp [ind, n],
    born_apply (read_keeps _) (mass_pos.1 (by rw [m1]; exact one_pos)), m1, mass_read, ← hv]
  simp only [ind, or_true, if_true, mul_one, div_one, mix, div_pow, Real.sq_sqrt (Nat.cast_nonneg (m + 1))]
  congr 2; ring
theorem squaredNeedsDepth : SquaredNeedsDepth := by
  refine ⟨Fin 64, Unit, fun _ => Bool, seekerTwo 63, fun _ => true, seekerTwo_meets, fun r => ?_⟩
  have one (P : Fin 64 → Prop) (a : Fin 64) (hP : ∀ w, P w → w = a) : (#{w | P w} : ℝ) ≤ 1 / 64 * Fintype.card (Fin 64) := by
    have : #{w | P w} ≤ 1 := card_le_one.2 fun x hx y hy => (hP x (mem_filter.1 hx).2).trans (hP y (mem_filter.1 hy).2).symm
    simpa using this
  have := r Unit (Fin 64) (Option (Fin 64)) (fun _ x _ => (false, some x)) (fun y _ x => decide (x = y.2)) (fun y _ x => x = y.2)
    (fun y s => s = some y.2) none (fun _ _ _ => False) (1 / 64) (1 / 64) (by norm_num) (fun y _ x n => by simp [n])
    (fun _ _ _ => Iff.rfl) (fun _ _ x => by convert one (x = ·) x fun _ => Eq.symm)
    (fun _ s => by convert one (s = some ·) (s.getD 0) fun w e => by simp [e])
  have a : Tell.chanceOn (R := fun _ : Fin 64 => Bool) (fun _ => true) (fun (_ : Unit × Fin 64) x (_ : Option (Fin 64)) => (false, some x))
      (fun y _ x => decide (x = y.2)) none ((seekerTwo 63).shadow ()) (fun _ y s => False ∨ s = some y.2) = 1442401 / 4194304 := by
    refine (congrArg (fun F => (Common.mean (unif (Unit × Fin 64)) F).toReal) (funext fun ω =>
      (seekerTwo_value ω.2).trans (show _ = ENNReal.ofReal (1442401 / 4194304) by norm_num))).trans ?_
    rw [Common.mean, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, ENNReal.toReal_ofReal (by norm_num)]
  have b : Tell.chance (R := fun _ : Fin 64 => Bool) (fun _ => true) (fun (_ : Unit) x (_ : Option (Fin 64)) => (false, some x))
      none ((seekerTwo 63).shadow ()) (fun _ _ _ => False) = 0 := by
    refine (congrArg (fun F => (Common.mean (unif Unit) F).toReal) (funext fun ω => val_zero _ _ _)).trans ?_
    simp [Common.mean]
  rw [a, b] at this
  have e : √(1 / 64 : ℝ) = 1 / 8 := by rw [show (1 / 64 : ℝ) = (1 / 8) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have s : √(1 * 2 : ℝ) ≤ 3 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have s0 := Real.sqrt_nonneg (1 * 2 : ℝ)
  simp only [Tell.sq, zero_mul, zero_add, e] at this
  have t : (2 * √(1 * 2 : ℝ) * (1 / 8) + 1 / 8) ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  linarith
end Quantum.Hiding.Wit
