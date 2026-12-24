import Refine.MoulinMajorityFull.Proof.FieldKpAt
import Refine.MoulinMajorityFull.Proof.PackedCheckGatedValue
import Refine.MoulinMajorityFull.Proof.ProgramBase
open Moulin moulin_majority_full.field
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Moulin.Proof Finset

def gateBlock (cs : List U64) (d g : ℕ) (x : Moulin.Fp) : Moulin.Fp := ∑ i ∈ range (d + 1), fpOf (cs.getD ((d + 1) * g + i) 0#u64) * x ^ i

theorem slot_inner_spec (degree : Usize) (slots : Slice field.Fp) (coefs : alloc.vec.Vec field.Fp) (s : Usize)
    (hs : s.val < slots.val.length) (hsok : ∀ y ∈ slots.val, FpOk y) (hcok : ∀ y ∈ coefs.val, FpOk y)
    (hlen : (degree.val + 1) * 16 ≤ coefs.val.length) (hmax : (degree.val + 1) * 16 ≤ Usize.max) :
    packed.check.over_slots_fitted_loop0_loop0 { start := 0#usize, «end» := 16#usize } degree slots coefs s
      (Array.repeat 16#usize field.Fp.ZERO) ⦃ r => ∀ g (hg : g < 16), FpOk (r.val[g]'(by simp [r.property]; omega)) ∧
        fpOf (r.val[g]'(by simp [r.property]; omega)) = gateBlock coefs.val degree.val g (fpOf (slots.val[s.val]'hs)) ⦄ := by
  have z := fp_zero
  unfold packed.check.over_slots_fitted_loop0_loop0
  refine Loop.range_loop _ 16 (fun j (a : Array field.Fp 16#usize) => ∀ g (hg : g < 16), FpOk (a.val[g]'(by simp [a.property]; omega)) ∧
      (g < j → fpOf (a.val[g]'(by simp [a.property]; omega)) = gateBlock coefs.val degree.val g (fpOf (slots.val[s.val]'hs))))
    _ _ _ (by simp) (Nat.zero_le _) (fun g hg => ⟨by simp only [Array.repeat_val, List.getElem_replicate]; exact z.1, fun h => absurd h (Nat.not_lt_zero _)⟩) ?_ ?_
  · rintro g it it' a hg e hI
    dsimp only
    simp only [packed.check.over_slots_fitted_loop0_loop0.body, e, bind_tc_ok]
    have hg8 : g.val < 16 := hg
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    · rw [hi]; nlinarith
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    · rw [hi2, hi3]; nlinarith
    have h14 : i1.val ≤ i4.val := by rw [hi1, hi4, hi, hi2, hi3]; nlinarith
    have h4c : i4.val ≤ coefs.val.length := by rw [hi4, hi2, hi3]; nlinarith
    step as ⟨sl, hsl⟩
    step as ⟨f, hf⟩
    step with value_at_spec sl f (by
        intro y hy; rw [hsl] at hy; simp only [List.slice] at hy
        exact hcok y (List.mem_of_mem_drop (List.mem_of_mem_take hy)))
      (by rw [hf]; exact hsok _ (List.getElem_mem _)) as ⟨v, hv1, hv2⟩
    step as ⟨a', ha'⟩
    have hsll : sl.val.length = degree.val + 1 := by
      rw [hsl]; simp only [List.slice, List.length_take, List.length_drop]; rw [hi1, hi4, hi, hi2, hi3]
      have : (degree.val + 1) * (g.val + 1) ≤ coefs.val.length := by nlinarith
      rw [Nat.mul_add, Nat.mul_one] at this ⊢; omega
    have hvv : fpOf v = gateBlock coefs.val degree.val g.val (fpOf (slots.val[s.val]'hs)) := by
      rw [hv2, hsll, gateBlock, hf]
      refine Finset.sum_congr rfl fun i hi' => ?_
      have hi'' : i < degree.val + 1 := Finset.mem_range.1 hi'
      congr 2
      rw [hsl]; simp only [List.slice]
      rw [List.getD_eq_getElem?_getD, List.getElem?_take, if_pos (by rw [hi4, hi1, hi, hi2, hi3]; rw [Nat.mul_add, Nat.mul_one]; omega),
        List.getElem?_drop, hi1, hi, ← List.getD_eq_getElem?_getD]
    refine ⟨a', rfl, fun g1 hg1 => ?_⟩
    rw [ha']
    by_cases e1 : g1 = g.val
    · subst e1
      simp only [Array.set_val_eq, List.getElem_set_self]
      exact ⟨hv1, fun _ => hvv⟩
    · simp only [Array.set_val_eq, List.getElem_set_ne (Ne.symm e1)]
      exact ⟨(hI g1 hg1).1, fun h => (hI g1 hg1).2 (by omega)⟩
  · rintro it a e hI
    dsimp only
    simp only [packed.check.over_slots_fitted_loop0_loop0.body, e, bind_tc_ok]
    exact ⟨a, rfl, fun g hg => ⟨(hI g hg).1, (hI g hg).2 hg⟩⟩
def gateProd (cs : List U64) (d : ℕ) (x : Moulin.Fp) : MoulinMajority.Check.Kp :=
  eightAt (fun g => gateBlock cs d g x) 0 * eightAt (fun g => gateBlock cs d g x) 8

theorem slot_outer_spec (degree : Usize) (slots : Slice field.Fp) (coefs : alloc.vec.Vec field.Fp)
    (hsok : ∀ y ∈ slots.val, FpOk y) (hcok : ∀ y ∈ coefs.val, FpOk y)
    (hlen : (degree.val + 1) * 16 ≤ coefs.val.length) (hmax : (degree.val + 1) * 16 ≤ Usize.max)
    (products : alloc.vec.Vec Kp) (hp : products.val = []) :
    packed.check.over_slots_fitted_loop0 { start := 0#usize, «end» := Slice.len slots } degree slots coefs products ⦃ r =>
      Check.Tab Check.Is4 r.val slots.val.length fun s => gateProd coefs.val degree.val (fpOf (slots.val.getD s 0#u64)) ⦄ := by
  have hsl : slots.val.length ≤ Usize.max := by scalar_tac
  unfold packed.check.over_slots_fitted_loop0
  refine Loop.range_loop _ slots.val.length (fun j (ps : alloc.vec.Vec Kp) =>
      Check.Tab Check.Is4 ps.val j fun s => gateProd coefs.val degree.val (fpOf (slots.val.getD s 0#u64)))
    _ _ _ (by simp [Slice.len]) (Nat.zero_le _) ⟨by simp [hp], fun i h => by simp [hp] at h⟩ ?_ ?_
  · rintro s it it' ps hs e hI
    dsimp only
    simp only [packed.check.over_slots_fitted_loop0.body, e, bind_tc_ok]
    step with slot_inner_spec degree slots coefs s hs hsok hcok hlen hmax as ⟨at1, hat⟩
    have hok : ∀ y ∈ (Array.to_slice at1).val, FpOk y := fun y hy => by
      obtain ⟨g, hg, rfl⟩ := List.getElem_of_mem (Array.val_to_slice at1 ▸ hy)
      exact (hat g (by simpa using hg)).1
    have hq (x : Kp) (i : ℕ) (hi : i < 2) (hx : ∀ c : Fin 8, cell4 x c = (Array.to_slice at1).val[8 * i + c.val]'(by
        simp; omega)) : kpOf x = eightAt (fun g => gateBlock coefs.val degree.val g (fpOf (slots.val[s.val]'hs))) (8 * i) := by
      unfold kpOf eightAt; congr 1; funext c
      refine (congrArg fpOf (hx c)).trans ?_
      simp only [Array.val_to_slice]
      exact (hat _ (by omega)).2
    simp only [lift, bind_tc_ok]
    step with kp_at_spec _ 0#usize (by simp) hok as ⟨f, hf, ef⟩
    step with kp_at_spec _ 1#usize (by simp) hok as ⟨f1, hf1, ef1⟩
    step as ⟨f8, f8_post, f8_post1⟩
    step as ⟨products1, products1_post⟩
    · refine ⟨products1, rfl, ⟨by rw [products1_post, List.length_append, hI.1]; rfl, fun i hi => ?_⟩⟩
      have hi' : i < s.val + 1 := by rw [products1_post, List.length_append, hI.1] at hi; simpa using hi
      simp only [products1_post]
      by_cases e1 : i < s.val
      · rw [List.getElem_append_left (by rw [hI.1]; exact e1)]
        exact hI.2 i (by rw [hI.1]; exact e1)
      · have ei : i = s.val := by omega
        subst ei
        rw [List.getElem_append_right (by simp [hI.1])]
        simp only [hI.1, Nat.sub_self, List.getElem_cons_zero]
        refine ⟨f8_post, ?_⟩
        rw [f8_post1, hq f 0 (by decide) ef, hq f1 1 (by decide) ef1, gateProd, List.getD_eq_getElem _ _ hs]
  · rintro it ps e hI
    dsimp only
    simp only [packed.check.over_slots_fitted_loop0.body, e, bind_tc_ok]
    exact ⟨ps, rfl, hI⟩
end Refine.MoulinMajorityFull.Packed
