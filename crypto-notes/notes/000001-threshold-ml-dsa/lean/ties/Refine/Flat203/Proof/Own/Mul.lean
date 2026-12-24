import Refine.Flat203.Proof.Same.Clmul
import Refine.Aggregate.Proof.Field.MathTower
/-! # Products in E, and the facts on the fields that depend on the build -/
noncomputable section
namespace Refine.Flat203.Code
open Aeneas Aeneas.Std Result Aggregate.Iop Refine.Aggregate Refine.Flat aggregate_flat_verify_203
open Refine.Aggregate.Math.Field
open Aggregate.Iop.Fields (K)
open Aggregate.Circuit (xK)

theorem limbs (f : ℕ → K) : ∑ l ∈ Finset.range nw, algebraMap K L (f l) * gen ^ l = e4 (f 0) (f 1) (f 2) (f 3) := by
  simp only [nw, Finset.sum_range_succ, Finset.sum_range_zero, e4, zero_add, pow_zero, mul_one, pow_one]
theorem toL_limbs (x : e.E) : toL x = e4 (toK x.val[0]!) (toK x.val[1]!) (toK x.val[2]!) (toK x.val[3]!) :=
  (toL_eq x).trans (limbs fun l => toK x.val[l]!)
theorem accL_limbs (x : e.PlainAcc) :
    accL x = e4 (wide128 x.val[0]!) (wide128 x.val[1]!) (wide128 x.val[2]!) (wide128 x.val[3]!) :=
  (accL_eq x).trans (limbs fun l => wide128 x.val[l]!)
theorem toL_toE4 (x : e.E) : toL x = toE4 x := toL_limbs x

theorem four {T : Type} [Inhabited T] (x : Array T 4#usize) : x.val = [x.val[0]!, x.val[1]!, x.val[2]!, x.val[3]!] := by
  have h : x.val.length = 4 := by simp
  generalize x.val = l at h ⊢
  match l, h with
  | [_, _, _, _], _ => rfl
theorem toL_inj {a b : e.E} : toL a = toL b ↔ a = b := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  rw [toL_limbs, toL_limbs, e4_inj] at h
  have w : ∀ x y : U64, toK x = toK y → x = y := fun x y h =>
    UScalar.eq_of_val_eq ((word_inj x.hBounds y.hBounds).1 h)
  refine Aeneas.Std.Array.ext _ _ ?_
  rw [four a, four b, w _ _ h.1, w _ _ h.2.1, w _ _ h.2.2.1, w _ _ h.2.2.2]
theorem card_L : Nat.card L = 2 ^ (64 * nw) := Fields.card_E4
theorem WORDS_val : e.WORDS.val = nw := by unfold e.WORDS; rfl
theorem toL_ZERO : toL e.E.ZERO = 0 := by
  rw [toL_limbs]; unfold e.E.ZERO
  show e4 (toK 0#u64) (toK 0#u64) (toK 0#u64) (toK 0#u64) = 0
  rw [toK_zero, e4_k, map_zero]

@[step] theorem acc_default_spec : e.PlainAcc.Insts.CoreDefaultDefault.default ⦃ r => accL r = 0 ⦄ := by
  refine WP.spec_ok _ |>.2 ?_
  rw [accL_limbs]
  show e4 (wide128 0#u128) (wide128 0#u128) (wide128 0#u128) (wide128 0#u128) = 0
  rw [wide128_zero, e4_k, map_zero]
theorem acc_add_spec (s p : e.PlainAcc) : s.add p ⦃ r => accL r = accL s + accL p ⦄ := by
  unfold e.PlainAcc.add
  simp (disch := decide) only [index_eq, lift, bind_tc_ok, WP.spec_ok]
  rw [accL_limbs, accL_limbs, accL_limbs, ← e4_add, ← wide128_xor, ← wide128_xor, ← wide128_xor, ← wide128_xor]
  rfl
theorem fold_spec (c₀ c₁ c₂ c₃ c₄ c₅ c₆ : U128) (h₄ : Low c₄) (h₅ : Low c₅) (h₆ : Low c₆) :
    e.fold (Array.make 7#usize [c₀, c₁, c₂, c₃, c₄, c₅, c₆]) ⦃ r => accL r =
      w7 (wide128 c₀) (wide128 c₁) (wide128 c₂) (wide128 c₃) (wide128 c₄) (wide128 c₅) (wide128 c₆) ⦄ := by
  unfold e.fold
  simp (disch := decide) only [index_eq, lift, bind_tc_ok]
  show (do
    let u ← (c₄ ^^^ c₅ ^^^ c₆) <<< 1#i32
    let t ← (c₅ ^^^ c₆) <<< 1#i32
    let v ← c₆ <<< 1#i32
    ok (Array.make 4#usize [c₀ ^^^ (c₄ ^^^ c₅ ^^^ c₆), c₁ ^^^ c₄ ^^^ u, c₂ ^^^ c₅ ^^^ t, c₃ ^^^ c₄ ^^^ c₅ ^^^ v]) :
      Result (Array U128 4#usize)) ⦃ _ ⦄
  step with shl_one _ ((h₄.xor h₅).xor h₆) as ⟨u, hu⟩
  step with shl_one _ (h₅.xor h₆) as ⟨t, ht⟩
  step with shl_one _ h₆ as ⟨v, hv⟩
  rw [accL_limbs, ← w7_reduce_with]
  show e4 (wide128 (c₀ ^^^ (c₄ ^^^ c₅ ^^^ c₆))) (wide128 (c₁ ^^^ c₄ ^^^ u)) (wide128 (c₂ ^^^ c₅ ^^^ t))
    (wide128 (c₃ ^^^ c₄ ^^^ c₅ ^^^ v)) = _
  simp only [wide128_xor, hu, ht, hv, add_assoc]
theorem w7_congr {c₀ c₁ c₂ c₃ c₄ c₅ c₆ d₁ d₂ d₃ d₄ d₅ : K} (h₁ : c₁ = d₁) (h₂ : c₂ = d₂) (h₃ : c₃ = d₃) (h₄ : c₄ = d₄)
    (h₅ : c₅ = d₅) : w7 c₀ c₁ c₂ c₃ c₄ c₅ c₆ = w7 c₀ d₁ d₂ d₃ d₄ d₅ c₆ := by rw [h₁, h₂, h₃, h₄, h₅]
@[step] theorem add_prod_spec (s : e.PlainAcc) (a b : e.E) : s.add_prod a b ⦃ r => accL r = accL s + toL a * toL b ⦄ := by
  unfold e.PlainAcc.add_prod
  simp (disch := decide) only [index_eq, lift, bind_tc_ok]
  step as ⟨p0, e0, l0⟩
  step as ⟨p1, e1, l1⟩
  step as ⟨p2, e2, l2⟩
  step as ⟨p3, e3, l3⟩
  step as ⟨q0, f0, m0⟩
  step as ⟨q1, f1, m1⟩
  step as ⟨q2, f2, m2⟩
  step as ⟨q3, f3, m3⟩
  step as ⟨q4, f4, m4⟩
  step with fold_spec _ _ _ _ _ _ _ (((m3.xor l1).xor l3).xor l2) ((m1.xor l2).xor l3) l3 as ⟨c, hc⟩
  step with acc_add_spec as ⟨r, hr⟩
  rw [hr, hc, toL_limbs, toL_limbs]
  simp only [wide128_xor, toK_xor, e0, e1, e2, e3, f0, f1, f2, f3, f4]
  rw [← w7_wide _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl]
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  generalize toK a.val[0]! = a0, toK a.val[1]! = a1, toK a.val[2]! = a2, toK a.val[3]! = a3,
    toK b.val[0]! = b0, toK b.val[1]! = b1, toK b.val[2]! = b2, toK b.val[3]! = b3
  exact congrArg (accL s + ·) (w7_congr (by grind) (by grind) (by grind) (by grind) (by grind))
@[step] theorem add_prod_k_spec (s : e.PlainAcc) (a : e.E) (k : U64) :
    s.add_prod_k a k ⦃ r => accL r = accL s + toL a * algebraMap K L (toK k) ⦄ := by
  unfold e.PlainAcc.add_prod_k
  simp (disch := decide) only [index_eq, bind_tc_ok]
  step as ⟨p0, e0, l0⟩
  step as ⟨p1, e1, l1⟩
  step as ⟨p2, e2, l2⟩
  step as ⟨p3, e3, l3⟩
  step with acc_add_spec as ⟨r, hr⟩
  rw [hr, toL_limbs, ← w7_wide_k, ← w7_reduce_low, accL_limbs (Array.make _ _)]
  show _ + e4 (wide128 p0) (wide128 p1) (wide128 p2) (wide128 p3) = _
  rw [e0, e1, e2, e3]
@[step] theorem add_square_spec (s : e.PlainAcc) (a : e.E) : s.add_square a ⦃ r => accL r = accL s + toL a ^ 2 ⦄ := by
  unfold e.PlainAcc.add_square
  simp (disch := decide) only [index_eq, bind_tc_ok]
  step as ⟨p0, e0, l0⟩
  step as ⟨p1, e1, l1⟩
  step as ⟨p2, e2, l2⟩
  step as ⟨p3, e3, l3⟩
  step with fold_spec _ _ _ _ _ _ _ l2 low_zero l3 as ⟨c, hc⟩
  step with acc_add_spec as ⟨r, hr⟩
  rw [hr, hc, toL_limbs, e0, e1, e2, e3, wide128_zero]
  show _ + w7 (toK a.val[0]! * toK a.val[0]!) 0 (toK a.val[1]! * toK a.val[1]!) 0 (toK a.val[2]! * toK a.val[2]!) 0
    (toK a.val[3]! * toK a.val[3]!) = _
  simp only [w7, e4, map_mul, map_zero, CharTwo.add_sq]
  ring
@[step] theorem acc_reduce_spec (s : e.PlainAcc) : s.reduce ⦃ r => toL r = accL s ⦄ := by
  unfold e.PlainAcc.reduce
  simp (disch := decide) only [index_eq, bind_tc_ok]
  step as ⟨p0, e0⟩
  step as ⟨p1, e1⟩
  step as ⟨p2, e2⟩
  step as ⟨p3, e3⟩
  rw [toL_limbs, accL_limbs]
  show e4 (toK p0) (toK p1) (toK p2) (toK p3) = _
  rw [e0, e1, e2, e3]
@[step] theorem add_spec (a b : e.E) : e.E.Insts.CoreOpsArithAddEE.add a b ⦃ r => toL r = toL a + toL b ⦄ := by
  unfold e.E.Insts.CoreOpsArithAddEE.add
  simp (disch := decide) only [index_eq, lift, bind_tc_ok, WP.spec_ok]
  rw [toL_limbs, toL_limbs, toL_limbs, ← e4_add, ← toK_xor, ← toK_xor, ← toK_xor, ← toK_xor]
  rfl
@[step] theorem from_k_spec (k : U64) : e.E.from_k k ⦃ r => toL r = algebraMap K L (toK k) ⦄ := by
  unfold e.E.from_k
  step as ⟨r, hr⟩
  rw [toL_limbs, hr]
  show e4 (toK k) (toK 0#u64) (toK 0#u64) (toK 0#u64) = _
  rw [toK_zero, e4_k]
@[step] theorem times_y_spec (k : U64) : e.E.times_y k ⦃ r => toL r = algebraMap K L (toK k) * gen ⦄ := by
  unfold e.E.times_y
  step as ⟨r, hr⟩
  rw [toL_limbs, hr]
  show e4 (toK 0#u64) (toK k) (toK 0#u64) (toK 0#u64) = _
  simp [toK_zero, e4]

end Refine.Flat203.Code
