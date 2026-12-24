import Refine.SeedEngine.Proof.Tree.Base
/-! # The table of eq -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine _root_.SeedEngine Finset

namespace EqTable
/-- eq on the first i coordinates. -/
def eqUp (u : List K) (i n : ℕ) : K := ∏ j ∈ range i, (1 + u.getD j 0 + (n.testBit j).toNat)

theorem eqUp_low (u : List K) {i x : ℕ} (h : x < 2 ^ i) : eqUp u (i + 1) x = eqUp u i x + eqUp u i x * u.getD i 0 := by
  rw [eqUp, prod_range_succ, Nat.testBit_lt_two_pow h, ← eqUp]; simp; ring
theorem eqUp_high (u : List K) {i x : ℕ} (h : x < 2 ^ i) : eqUp u (i + 1) (x + 2 ^ i) = eqUp u i x * u.getD i 0 := by
  rw [eqUp, prod_range_succ, add_comm x, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow h]
  congr 1
  · exact prod_congr rfl fun j hj => by rw [Nat.testBit_two_pow_add_gt (by simpa using hj)]
  · simp only [Bool.not_false, Bool.toNat_true, Nat.cast_one]; linear_combination two_K

theorem one_shl (W : Words64) (i : Usize) (h : i.val < 64) : (1#usize <<< i : Result Usize) ⦃ r => r.val = 2 ^ i.val ⦄ := by
  refine spec_mono (Usize.ShiftLeft_spec _ _ (by rw [show System.Platform.numBits = 64 from W]; exact h)) ?_
  rintro r ⟨e, -⟩
  have : Usize.size = 2 ^ 64 := by simp [Usize.size, Usize.numBits, UScalarTy.numBits, show System.Platform.numBits = 64 from W]
  rw [e, this, Nat.shiftLeft_eq]
  simp only [UScalar.ofNatCore_val_eq, one_mul]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) h)

theorem eq_inner (W : Words64) (u : Slice k.K) (out : alloc.vec.Vec k.K) (i n : Usize) (hi : i.val < u.val.length) (h64 : i.val < 64)
    (hn : n.val = 2 ^ i.val) (hl : 2 * 2 ^ i.val ≤ out.val.length) (h : ∀ y < 2 ^ i.val, elK out.val[y]! = eqUp (elsK u.val) i.val y) :
    link.powers.eq_loop0_loop0 ⟨0#usize, n⟩ u out i ⦃ r => r.val.length = out.val.length ∧
      ∀ y < 2 * 2 ^ i.val, elK r.val[y]! = eqUp (elsK u.val) (i.val + 1) y ⦄ := by
  unfold link.powers.eq_loop0_loop0
  refine index_loop _ (fun x (v : alloc.vec.Vec k.K) => v.val.length = out.val.length ∧
    (∀ y < x, elK v.val[y]! = eqUp (elsK u.val) (i.val + 1) y ∧ elK v.val[y + 2 ^ i.val]! = eqUp (elsK u.val) (i.val + 1) (y + 2 ^ i.val)) ∧
    ∀ y, x ≤ y → y < 2 ^ i.val → elK v.val[y]! = eqUp (elsK u.val) i.val y) _ _ _ _ (by simp)
    ⟨rfl, fun y hy => by simp at hy, fun y _ hy => h y hy⟩ ?_ ?_
  · rintro x it it' v hx e ⟨h1, h2, h3⟩
    rw [hn] at hx
    have hm := out.property
    simp only [link.powers.eq_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step with one_shl W as ⟨p, hp⟩
    step as ⟨q, hq⟩
    step as ⟨_, back, _, hback⟩
    subst hback
    step as ⟨d, hd⟩
    step as ⟨f, hf⟩
    step as ⟨_, back, _, hback⟩
    subst hback
    have ea : elK a = eqUp (elsK u.val) i.val x.val := by rw [← h3 _ le_rfl hx, ha]; simp_lists
    have eb : elK b = (elsK u.val).getD i.val 0 := by rw [elsK_get hi, hb]; simp_lists
    have ed : d = a := by
      rw [hd, ha]; simp only [alloc.vec.Vec.set_val_eq]; rw [List.getElem_set_ne (by omega)]
    refine ⟨_, rfl, by simp [h1], fun y hy => ?_, fun y hy hy' => ?_⟩
    · simp only [alloc.vec.Vec.set_val_eq]
      by_cases c : y = x.val
      · subst c
        refine ⟨?_, ?_⟩
        · rw [eqUp_low _ hx, ← ea, ← eb, ← hc, ← ed, ← hf]; simp_lists
        · rw [eqUp_high _ hx, ← ea, ← eb, ← hc, ← hp, ← hq]; simp_lists
      · have := h2 y (by omega)
        rw [← this.1, ← this.2]
        constructor <;> simp_lists
    · simp only [alloc.vec.Vec.set_val_eq]
      rw [← h3 y (by omega) hy']; simp_lists
  · rintro it it' v e ⟨h1, h2, -⟩
    simp only [link.powers.eq_loop0_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h1, fun y hy => ?_⟩
    rw [hn] at h2
    by_cases c : y < 2 ^ i.val
    · exact (h2 y c).1
    · have := (h2 (y - 2 ^ i.val) (by omega)).2
      rwa [Nat.sub_add_cancel (by omega)] at this

end EqTable
open EqTable

@[step] theorem eq_spec (W : Words64) (u : Slice k.K) (h : u.val.length ≤ 48) :
    link.powers.eq u ⦃ r => elsK r.val = eqs (elsK u.val) ⦄ := by
  unfold link.powers.eq link.powers.eq_loop0
  step with one_shl W as ⟨n, hn⟩
  step with alloc.vec.from_elem_spec k.K.Insts.CoreCloneClone k.K.ONE n (cloneK _) as ⟨out, ho, hl⟩
  have hn : n.val = 2 ^ u.val.length := by simpa using hn
  refine index_loop _ (fun i (v : alloc.vec.Vec k.K) => v.val.length = 2 ^ u.val.length ∧
    ∀ y < 2 ^ i, elK v.val[y]! = eqUp (elsK u.val) i y) _ _ _ _ (by simp) ⟨by simp [ho, hn], fun y hy => ?_⟩ ?_ ?_
  · obtain rfl : y = 0 := by simpa using hy
    have : 0 < n.val := hn ▸ Nat.two_pow_pos _
    simp [ho, eqUp, this]
  · rintro i it it' v hi e ⟨h1, h2⟩
    have hi : i.val < u.val.length := by simpa using hi
    simp only [link.powers.eq_loop0.body, e, bind_tc_ok]
    step with one_shl W as ⟨p, hp⟩
    have hl : 2 * 2 ^ i.val ≤ v.val.length := by
      rw [h1, ← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) hi
    step with eq_inner W u v i p hi (by omega) hp hl h2 as ⟨r, r1, r2⟩
    exact ⟨_, rfl, r1.trans h1, fun y hy => r2 y (by rwa [pow_succ'] at hy)⟩
  · rintro it it' v e ⟨h1, h2⟩
    simp only [link.powers.eq_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [eqs, elsK_length]
    refine elsK_eq h1 fun y hy => ?_
    rw [h2 y (by simpa using hy), eqUp, eqAt]; simp
theorem eqs_holds : Eqs := ⟨fun _ _ => rfl, fun W u h => by simpa [eqs] using eq_spec W u h⟩

end Refine.SeedEngine.Proof
