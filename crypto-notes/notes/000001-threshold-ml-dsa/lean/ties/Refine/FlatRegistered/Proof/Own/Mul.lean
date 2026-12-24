import Refine.FlatRegistered.Proof.Same.Clmul
/-! # Products in E, and the facts on the fields that depend on the build -/
noncomputable section
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result Aggregate.Iop Refine.Aggregate Refine.Flat aggregate_flat_verify_registered
open Refine.Aggregate.Math.Field
open Aggregate.Iop.Fields (K)
open Aggregate.Registered (mod3 of3 of3_bijective)

/-- The element with three limbs, and the value of five. -/
def e3 (k₀ k₁ k₂ : K) : L := algebraMap K L k₀ + algebraMap K L k₁ * gen + algebraMap K L k₂ * gen ^ 2
@[inherit_doc e3]
def w5 (k₀ k₁ k₂ k₃ k₄ : K) : L := e3 k₀ k₁ k₂ + algebraMap K L k₃ * gen ^ 3 + algebraMap K L k₄ * gen ^ 4
theorem gen_root : gen ^ 3 + gen + 1 = 0 := by
  have h : Polynomial.aeval gen mod3 = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  rw [show Polynomial.aeval gen mod3 = gen ^ 3 + gen + 1 by
    simp only [mod3, map_add, map_pow, Polynomial.aeval_X, map_one]] at h
  exact h
theorem two_L : (2 : L) = 0 := CharTwo.two_eq_zero
theorem e3_add (a₀ a₁ a₂ b₀ b₁ b₂ : K) : e3 (a₀ + b₀) (a₁ + b₁) (a₂ + b₂) = e3 a₀ a₁ a₂ + e3 b₀ b₁ b₂ := by
  simp only [e3, map_add]; ring
theorem w5_fold (c₀ c₁ c₂ c₃ c₄ : K) : e3 (c₀ + c₃) (c₁ + c₃ + c₄) (c₂ + c₄) = w5 c₀ c₁ c₂ c₃ c₄ := by
  simp only [w5, e3, map_add]
  linear_combination (-(algebraMap K L c₃ + algebraMap K L c₄ * gen)) * gen_root +
    (algebraMap K L c₃ + algebraMap K L c₃ * gen + algebraMap K L c₄ * gen + algebraMap K L c₄ * gen ^ 2) * two_L

theorem limbs (f : ℕ → K) : ∑ l ∈ Finset.range nw, algebraMap K L (f l) * gen ^ l = e3 (f 0) (f 1) (f 2) := by
  simp only [nw, Finset.sum_range_succ, Finset.sum_range_zero, e3, zero_add, pow_zero, mul_one, pow_one]
theorem toL_limbs (x : e.E) : toL x = e3 (toK x.val[0]!) (toK x.val[1]!) (toK x.val[2]!) :=
  (toL_eq x).trans (limbs fun l => toK x.val[l]!)
theorem accL_limbs (x : e.PlainAcc) : accL x = e3 (wide128 x.val[0]!) (wide128 x.val[1]!) (wide128 x.val[2]!) :=
  (accL_eq x).trans (limbs fun l => wide128 x.val[l]!)
theorem toL_of3 (x : e.E) : toL x = of3 fun l => wd x.val[l.val]! := by
  rw [toL, ofWords, Finset.sum_range]; rfl

theorem three_limbs {T : Type} [Inhabited T] (x : Array T 3#usize) : x.val = [x.val[0]!, x.val[1]!, x.val[2]!] := by
  have h : x.val.length = 3 := by simp
  generalize x.val = l at h ⊢
  match l, h with
  | [_, _, _], _ => rfl
theorem toL_inj {a b : e.E} : toL a = toL b ↔ a = b := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  rw [toL_of3, toL_of3] at h
  have w : ∀ l : Fin 3, a.val[l.val]! = b.val[l.val]! := fun l =>
    UScalar.eq_of_val_eq (congrArg Fin.val (congrFun (of3_bijective.1 h) l))
  refine Aeneas.Std.Array.ext _ _ ?_
  rw [three_limbs a, three_limbs b]
  exact congrArg₂ _ (w 0) (congrArg₂ _ (w 1) (congrArg₂ _ (w 2) rfl))
theorem card_L : Nat.card L = 2 ^ (64 * nw) := Aggregate.Registered.card_E3
theorem WORDS_val : e.WORDS.val = nw := by unfold e.WORDS; rfl
theorem toL_ZERO : toL e.E.ZERO = 0 := by
  rw [toL_limbs]; unfold e.E.ZERO
  show e3 (toK 0#u64) (toK 0#u64) (toK 0#u64) = 0
  simp [toK_zero, e3]

@[step] theorem acc_default_spec : e.PlainAcc.Insts.CoreDefaultDefault.default ⦃ r => accL r = 0 ⦄ := by
  refine WP.spec_ok _ |>.2 ?_
  rw [accL_limbs]
  show e3 (wide128 0#u128) (wide128 0#u128) (wide128 0#u128) = 0
  simp [wide128_zero, e3]
theorem acc_add_spec (s p : e.PlainAcc) : s.add p ⦃ r => accL r = accL s + accL p ⦄ := by
  unfold e.PlainAcc.add
  simp (disch := decide) only [index_eq, lift, bind_tc_ok, WP.spec_ok]
  rw [accL_limbs, accL_limbs, accL_limbs, ← e3_add, ← wide128_xor, ← wide128_xor, ← wide128_xor]
  rfl
theorem fold_spec (c₀ c₁ c₂ c₃ c₄ : U128) : e.fold (Array.make 5#usize [c₀, c₁, c₂, c₃, c₄]) ⦃ r =>
    accL r = w5 (wide128 c₀) (wide128 c₁) (wide128 c₂) (wide128 c₃) (wide128 c₄) ⦄ := by
  unfold e.fold
  simp (disch := decide) only [index_eq, lift, bind_tc_ok, WP.spec_ok]
  rw [accL_limbs, ← w5_fold]
  show e3 (wide128 (c₀ ^^^ c₃)) (wide128 (c₁ ^^^ c₃ ^^^ c₄)) (wide128 (c₂ ^^^ c₄)) = _
  simp only [wide128_xor]
@[step] theorem add_prod_spec (s : e.PlainAcc) (a b : e.E) : s.add_prod a b ⦃ r => accL r = accL s + toL a * toL b ⦄ := by
  unfold e.PlainAcc.add_prod
  simp (disch := decide) only [index_eq, lift, bind_tc_ok]
  step as ⟨p0, e0, l0⟩
  step as ⟨p1, e1, l1⟩
  step as ⟨p2, e2, l2⟩
  step as ⟨q0, f0, m0⟩
  step as ⟨q1, f1, m1⟩
  step as ⟨q2, f2, m2⟩
  step with fold_spec as ⟨c, hc⟩
  step with acc_add_spec as ⟨r, hr⟩
  rw [hr, hc, toL_limbs, toL_limbs]
  simp only [wide128_xor, toK_xor, e0, e1, e2, f0, f1, f2, w5, e3, map_add, map_mul]
  generalize algebraMap K L (toK a.val[0]!) = a0, algebraMap K L (toK a.val[1]!) = a1, algebraMap K L (toK a.val[2]!) = a2,
    algebraMap K L (toK b.val[0]!) = b0, algebraMap K L (toK b.val[1]!) = b1, algebraMap K L (toK b.val[2]!) = b2
  linear_combination ((a0 * b0 + a1 * b1) * gen + (a0 * b0 + a2 * b2) * gen ^ 2 + (a1 * b1 + a2 * b2) * gen ^ 3) * two_L
@[step] theorem add_prod_k_spec (s : e.PlainAcc) (a : e.E) (k : U64) :
    s.add_prod_k a k ⦃ r => accL r = accL s + toL a * algebraMap K L (toK k) ⦄ := by
  unfold e.PlainAcc.add_prod_k
  simp (disch := decide) only [index_eq, bind_tc_ok]
  step as ⟨p0, e0, l0⟩
  step as ⟨p1, e1, l1⟩
  step as ⟨p2, e2, l2⟩
  step with acc_add_spec as ⟨r, hr⟩
  rw [hr, toL_limbs, accL_limbs (Array.make _ _)]
  show _ + e3 (wide128 p0) (wide128 p1) (wide128 p2) = _
  simp only [e0, e1, e2, e3, map_mul]
  ring
@[step] theorem add_square_spec (s : e.PlainAcc) (a : e.E) : s.add_square a ⦃ r => accL r = accL s + toL a ^ 2 ⦄ := by
  unfold e.PlainAcc.add_square
  simp (disch := decide) only [index_eq, bind_tc_ok]
  step as ⟨p0, e0, l0⟩
  step as ⟨p1, e1, l1⟩
  step as ⟨p2, e2, l2⟩
  step with fold_spec as ⟨c, hc⟩
  step with acc_add_spec as ⟨r, hr⟩
  rw [hr, hc, toL_limbs, e0, e1, e2, wide128_zero]
  simp only [w5, e3, map_mul, map_zero, CharTwo.add_sq]
  ring
@[step] theorem acc_reduce_spec (s : e.PlainAcc) : s.reduce ⦃ r => toL r = accL s ⦄ := by
  unfold e.PlainAcc.reduce
  simp (disch := decide) only [index_eq, bind_tc_ok]
  step as ⟨p0, e0⟩
  step as ⟨p1, e1⟩
  step as ⟨p2, e2⟩
  rw [toL_limbs, accL_limbs]
  show e3 (toK p0) (toK p1) (toK p2) = _
  rw [e0, e1, e2]
@[step] theorem add_spec (a b : e.E) : e.E.Insts.CoreOpsArithAddEE.add a b ⦃ r => toL r = toL a + toL b ⦄ := by
  unfold e.E.Insts.CoreOpsArithAddEE.add
  simp (disch := decide) only [index_eq, lift, bind_tc_ok, WP.spec_ok]
  rw [toL_limbs, toL_limbs, toL_limbs, ← e3_add, ← toK_xor, ← toK_xor, ← toK_xor]
  rfl
@[step] theorem from_k_spec (k : U64) : e.E.from_k k ⦃ r => toL r = algebraMap K L (toK k) ⦄ := by
  unfold e.E.from_k
  step as ⟨r, hr⟩
  rw [toL_limbs, hr]
  show e3 (toK k) (toK 0#u64) (toK 0#u64) = _
  simp [toK_zero, e3]
@[step] theorem times_y_spec (k : U64) : e.E.times_y k ⦃ r => toL r = algebraMap K L (toK k) * gen ⦄ := by
  unfold e.E.times_y
  step as ⟨r, hr⟩
  rw [toL_limbs, hr]
  show e3 (toK 0#u64) (toK k) (toK 0#u64) = _
  simp [toK_zero, e3]

end Refine.FlatRegistered.Code
