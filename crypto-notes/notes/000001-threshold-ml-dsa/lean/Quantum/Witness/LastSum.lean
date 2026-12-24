import Quantum.Witness.BuiltClaims
import Quantum.Witness.GroverTop
import Quantum.Witness.MoreHost
import Quantum.Proof.BaseTop
import Common.Prog
import Common.Oracle
/-! # The witnesses on Deutsch's first vector, and the control for η -/
noncomputable section
namespace Quantum.Last
open Classical Common Matrix Quantum.More
variable {Q α : Type} {R : Q → Type}

/-- The outcome of Deutsch's measurement. -/
def outcome (v : Fin 2 → ZMod 2) : Fin 2 := if v 0 + v 1 = 1 then 1 else 0
theorem fixed_sum (g : (x : Q) → R x) {f : Fin 2 → Prog Q R (ZMod 2)} {v : Fin 2 → ZMod 2}
    (hf : ∀ x, lawWith (fun x (_ : Unit) => .pure (g x, ())) (f x) () = .pure (v x, ())) (k : Fin 2 → Tree (Wit.one 2) Q R α) :
    fixed g ((Tree.layer (S := Wit.one 2) {0} f (.act 1 Wit.signs k)).shadow (Wit.first 2)) =
      fixed g ((k (outcome v)).shadow (Wit.signs (outcome v) *ᵥ Wit.post 2 v)) := by
  rw [fixed_eq_lawWith, lawWith_layer (S := Wit.one 2) hf, ← fixed_eq_lawWith, shadow_act, fixed, Wit.born_signs, PMF.pure_bind]
  rfl
theorem told_outcome (v : Fin 2 → ZMod 2) : (if outcome v = 1 then 1 else 0 : ZMod 2) = v 0 + v 1 := by
  unfold outcome; rcases Wit.bit (v 0 + v 1) with h | h <;> simp [h]
theorem summing_meets {f : Fin 2 → Prog (Fin 2) Bit2 (ZMod 2)} {k : Fin 2 → Tree (Wit.one 2) (Fin 2) Bit2 α} {ok}
    (hf : ∀ x, ok (f x)) (hk : ∀ i, (k i).Caps all ok 0 0 0) : (summing f k).Meets all ok 1 1 0 :=
  ⟨Wit.mass_first (by norm_num), fun _ => ⟨hf, (Finset.card_singleton _).le, le_rfl,
    Wit.signs_keeps.trans (Wit.one_any _ _), hk⟩⟩

theorem follows : Follows := by
  refine ⟨summing_meets (fun x => ⟨rfl, two_pos, fun _ => ?_⟩) fun _ => trivial,
    fun h => absurd (((h.2 ()).1 (0 : Fin 2)).2.2 0).2.1 (lt_irrefl 0), fun g => ?_, ⟨fun x => if x = 0 then 1 else 0, by decide⟩⟩
  · dsimp only
    split
    exacts [⟨rfl, one_pos, fun _ => trivial⟩, trivial]
  have e := fixed_sum g (f := fun x => .ask x fun a => if x = 0 then .ask a .ret else .ret a)
    (v := fun x => if x = 0 then g (g 0) else g x) (fun x => by
      fin_cases x
      exacts [(PMF.pure_bind _ _).trans (PMF.pure_bind _ _), PMF.pure_bind _ _]) told
  refine (congrArg (fun p : PMF (ZMod 2) => p (g (g 0) + g 1)) e).trans ?_
  exact (PMF.pure_apply _ _).trans (if_pos (told_outcome fun x => if x = 0 then g (g 0) else g x).symm)
theorem masks : Masks := by
  refine ⟨fun x s _ => ⟨.ask (.inr x) fun z : ZMod 2 => .ask (.inl x) fun r : ZMod 2 => .ret (r + z), ⟨rfl, two_pos, fun _ => ⟨rfl, one_pos,
    fun _ => trivial⟩⟩, rfl⟩, usualCaps _ _ _ _ _ _ _ _ _ _ Wit.deutsch_holds.1, fun g z => ?_⟩
  have e := fixed_sum (R := Two Bit2 Bit2) (fun | .inl x => g x | .inr x => z x)
    (f := fun x => .ask (.inr x) fun z : ZMod 2 => .ask (.inl x) fun r : ZMod 2 => .ret (r + z)) (v := fun x => g x + z x)
    (fun x => (PMF.pure_bind _ _).trans (PMF.pure_bind _ _)) fun i => .ret (if i = 1 then (1 : ZMod 2) else 0)
  refine (congrArg (fun p : PMF (ZMod 2) => p (g 0 + z 0 + (g 1 + z 1))) e).trans ?_
  exact (PMF.pure_apply _ _).trans (if_pos (told_outcome fun x => g x + z x).symm)

theorem root_half : (0 : ℝ) ≤ √2 / 2 ∧ √2 / 2 ≤ (1 : ℝ) :=
  ⟨by positivity, by nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]⟩
/-- The matrices of the last operation of leaning. -/
abbrev lean (o : Fin 2) : Matrix (Wit.one 2).Basis (Wit.one 2).Basis ℂ := ((√(if o = 1 then √2 / 2 else 1 - √2 / 2) : ℝ) : ℂ) • 1
theorem lean_sq (o : Fin 2) : ‖((√(if o = 1 then √2 / 2 else 1 - √2 / 2) : ℝ) : ℂ)‖ ^ 2 = if o = 1 then √2 / 2 else 1 - √2 / 2 := by
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt]
  split <;> [exact root_half.1; exact sub_nonneg.2 root_half.2]
theorem lean_keeps : ∑ o, (lean o)ᴴ * lean o = 1 := by
  have a := Real.mul_self_sqrt root_half.1; have b := Real.mul_self_sqrt (sub_nonneg.2 root_half.2)
  simp only [lean, conjTranspose_smul, conjTranspose_one, smul_mul_smul_comm, mul_one, Fin.sum_univ_two, ← add_smul, if_true,
    show ¬ ((0 : Fin 2) = 1) by decide, if_false, Complex.star_def, Complex.conj_ofReal]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, a, b, ← Complex.ofReal_add]; simp
theorem leaning_law (g : Fin 2 → ZMod 2) :
    fixed g (leaning.shadow ()) true = if g 0 + g 1 = 1 then ENNReal.ofReal (√2 / 2) else 0 := by
  refine (congrArg (fun p : PMF Bool => p true) (fixed_sum g (f := fun x => .ask x .ret) (v := g)
    (fun x => PMF.pure_bind _ _) _)).trans ?_
  by_cases h : g 0 + g 1 = 1
  · have o : outcome g = 1 := if_pos h
    have m : mass (Wit.signs 1 *ᵥ Wit.post 2 g) = 1 := by rw [Wit.mass_signs]; simp [h]
    have pick (p : PMF (Fin 2)) : p.bind (fun o => PMF.pure (decide (o = 1))) true = p 1 := by simp [tsum_fintype]
    have one := born_apply (op := lean) (lean_keeps.trans (Wit.one_any _ _)) (mass_pos.1 (m ▸ one_pos)) 1
    rw [smul_mulVec, one_mulVec, mass_smul, m, lean_sq, if_pos rfl, mul_one, div_one] at one
    rw [o, if_pos rfl, if_pos h]
    exact (pick _).trans one
  · have o : outcome g = 0 := if_neg h
    rw [o, if_neg (by decide), if_neg h]; simp [fixed]
/-- An oracle whose two values have the sum 1. -/
def odd (x : Fin 2) : ZMod 2 := if x = 1 then 1 else 0
/-- No program with coins has the chance sqrt 2 / 2. -/
theorem not_coins (c : Common.Coin.Prog (Fin 2) Bit2 Bool) :
    (fixed (V := Bit2) odd (leaning.shadow ()) true).toReal ≠ (fixed (V := Bit2) odd (ofCoins c) true).toReal := fun e => by
  obtain ⟨r, hr⟩ := coins_rational (R := Bit2) odd c true
  rw [hr, leaning_law, if_pos (by decide), ENNReal.toReal_ofReal root_half.1] at e
  exact irrational_sqrt_two ⟨2 * r, by push_cast; linarith⟩
theorem leans : Leans := by
  refine ⟨summing_meets (fun x => ⟨x, rfl, rfl⟩) fun i => ?_, leaning_law, fun ⟨c, hc⟩ => not_coins (c ()) ?_⟩
  · split
    · exact ⟨lean_keeps.trans (Wit.one_any _ _), fun _ => trivial⟩
    · trivial
  · rw [(hc ()).fixed_eq]
theorem needsRoom : NeedsRoom := fun ⟨c, hc⟩ => not_coins c <| by
  have e := abs_nonpos_iff.1 (hc Unit (fun x _ => .pure (odd x, ())) () (Prod.fst ⁻¹' {true}))
  rw [← PMF.toOuterMeasure_map_apply, ← PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_singleton,
    PMF.toOuterMeasure_apply_singleton, sub_eq_zero] at e
  rw [fixed_eq_lawWith, fixed_eq_lawWith]; exact e
end Quantum.Last
