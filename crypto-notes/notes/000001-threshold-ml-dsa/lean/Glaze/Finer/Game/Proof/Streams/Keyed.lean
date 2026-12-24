import Glaze.Finer.Game.Statement.Streams
import Glaze.Finer.Game.Proof.Argument.Places
-- A copy of `Glaze.Game.Proof.Streams.Keyed` for cells of 11 bits and more signers.
/-! # The coins of a block with the key added -/
noncomputable section
namespace Glaze.Game.Streams
open Common hiding Vec
open Polynomial Function Classical
open Finset hiding image

theorem given_map {α β : Type} (p : PMF α) (f : α → β) (test : β → Prop) :
    (given p fun x => test (f x)).map f = given (p.map f) test := by
  have e : (p.map f).toOuterMeasure {x | test x} = p.toOuterMeasure {x | test (f x)} := PMF.toOuterMeasure_map_apply ..
  by_cases h : p.toOuterMeasure {x | test (f x)} = 0
  · rw [given_of_null h, given_of_null (e.trans h)]
  refine ext_mean fun φ => (ENNReal.mul_right_inj h (event_ne_top _ _)).1 ?_
  rw [mean_map, mul_mean_given, ← e, mul_mean_given, mean_map]
theorem each_mapped {α β : Type} {n : ℕ} (p : PMF α) (f : α → β) : (each n fun _ => p).map (fun x b => f (x b)) = each n fun _ => p.map f := by
  induction n with
  | zero => exact (PMF.pure_map ..).trans (congrArg PMF.pure (Subsingleton.elim ..))
  | succ n ih =>
    refine ext_mean fun φ => ?_
    simp only [each_succ, ← ih, mean_map, mean_bind', mean_pure']
    exact congrArg _ (funext fun a => congrArg _ (funext fun v => congrArg φ (funext fun j => by cases j using Fin.cases <;> rfl)))

/-- The columns that hold the key. -/
def keyColumns (κ : Fin 128 → ℤ) (g : Fin 224) : Fin 22 → Score := if h : g.val < 146 then
  coeffs 22 (through fun t : Fin 16 => if IsKey (⟨g, h⟩, t) then keyEntry κ (⟨g, h⟩, t) else 0) else 0
theorem keyEntry_zero (c : Spot) : keyEntry 0 c = 0 := by
  have five : ∀ k < 5, digit 5 k 0 = 0 := by decide
  have three : ∀ k < 3, digit 3 k 0 = 0 := by decide
  simp only [keyEntry, Pi.zero_apply]
  split_ifs with a b d
  · exact Int.cast_zero
  · rw [five _ (by omega), Int.cast_zero]
  · rw [three _ (Nat.mod_lt _ (by norm_num)), Int.cast_zero]
  · rfl
theorem held_keyed (κ) (col : Fin 224 → Fin 22 → Score) (c : Spot) :
    held (col + keyColumns κ) c = held col c + if IsKey c then keyEntry κ c else 0 := by
  have one {p : Score[X]} (h : p.degree ≤ (15 : ℕ)) : poly (coeffs 22 p) = p :=
    (Fin.sum_univ_eq_sum_range (fun r => monomial r (p.coeff r)) 22).trans
      (as_sum_range' p _ ((natDegree_le_of_degree_le h).trans_lt (by norm_num))).symm
  have add (a b : Fin 22 → Score) : poly (a + b) = poly a + poly b := by simp only [poly, Pi.add_apply, map_add, sum_add_distrib]
  rw [held, held, Pi.add_apply, add, eval_add, keyColumns, dif_pos (show (c.1.castLE (by norm_num : 146 ≤ 224)).val < 146 from c.1.2),
    one (Argument.through_degree (n := 15) (by norm_num) _), Argument.through_eval (by norm_num)]
  rfl
theorem fair_keyed (κ) (col : Fin 224 → Fin 22 → Score) : Game.Fair κ (col + keyColumns κ) ↔ Game.Fair 0 col := by
  have far (g : Fin 224) (h : 146 ≤ g.val) : (col + keyColumns κ) g = col g := by
    rw [Pi.add_apply, keyColumns, dif_neg (by omega), add_zero]
  have at' (n : ℕ) (h : 146 ≤ n) (h' : n < 224) : (col + keyColumns κ) (Fin.ofNat _ n) = col (Fin.ofNat _ n) :=
    far _ (h.trans_eq (Nat.mod_eq_of_lt h').symm)
  refine and_congr (forall₃_congr fun c _ _ => ?_) (and_congr (forall_congr' fun j => ?_) (forall₂_congr fun g h => by rw [far g (by omega)]))
  · rw [held_keyed, keyEntry_zero, ite_self, add_eq_right]
  · have := j.2
    rw [at' _ (by omega) (by omega), at' _ (by omega) (by omega), maskTwo, maskTwo,
      sum_congr rfl fun c hc => by rw [at' _ (by omega) (by have := mem_range.1 hc; omega)]]

theorem sealing_keyed (κ : Fin 128 → ℤ) : (sealing 0).map (·.keyed κ) = sealing κ := by
  have e : (given (Common.unif _) (Game.Fair 0)).map (· + keyColumns κ) = given (Common.unif _) (Game.Fair κ) := by
    rw [← funext fun col => propext (fair_keyed κ col), given_map _ (· + keyColumns κ)]
    exact congrArg (given · _) (unif_map_equiv (Equiv.addRight _))
  refine ext_mean fun φ => ?_
  simp only [sealing, ← e, mean_map, mean_bind', mean_pure']
  rfl
theorem each_keyed (B : ℕ) (κ : Fin 128 → ℤ) :
    (each B fun _ => sealing 0).map (fun x b => (x b).keyed κ) = each B fun _ => sealing κ := by
  rw [each_mapped (sealing 0) (·.keyed κ), sealing_keyed]
theorem sealed_ne : Sealed ≠ B24 := fun e => by
  have inj : Injective fun x : Bool × B24 => cast e ⟨0, 0, 0, fun p => if p = 0 then x.2 else if x.1 then 1 else 0⟩ := by
    rintro ⟨a, x⟩ ⟨b, y⟩ h
    have h := congrArg Sealed.salt ((cast_inj e).1 h)
    have h₀ := congrFun h 0; have h₁ := congrFun (congrFun h 1) 0
    refine Prod.ext ?_ (by simpa using h₀)
    revert h₁; cases a <;> cases b <;> simp
  have := Fintype.card_le_of_injective _ inj
  have pos : 0 < Fintype.card B24 := Fintype.card_pos
  rw [Fintype.card_prod, Fintype.card_bool] at this
  omega

end Glaze.Game.Streams
