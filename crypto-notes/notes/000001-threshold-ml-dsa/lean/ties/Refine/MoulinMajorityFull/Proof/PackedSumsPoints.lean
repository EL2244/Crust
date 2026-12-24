import Refine.MoulinMajorityFull.Proof.DealTakeHeld
import Refine.MoulinMajorityFull.Proof.PackedSumsCalls
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full
open Refine.MoulinMajorityFull.Turns (span_loop nextOf)
variable {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime]

def othersBefore (dl : List U8) (seat : U8) (k : ℕ) : ℕ := ((List.range k).filter (fun k' => dl.getD k' 0#u8 ≠ seat)).length
def heldB (L : Laws I m) (dl : List U8) (seat : U8) (own streams : List F) (D k g : ℕ) : ZMod m :=
  if dl.getD k 0#u8 = seat then (own.map L.val).getD g 0 else (streams.map L.val).getD (D * othersBefore dl seat k + g) 0

def HeldP (L : Laws I m) (dl : List U8) (seat : U8) (own streams : List F) (D p : ℕ)
    (st : secret.Secret (alloc.vec.Vec F) × Usize) : Prop :=
  let held : alloc.vec.Vec F := st.1
  held.val.length = D * dl.length ∧ Goods L held.val ∧
  (∀ k < dl.length, ∀ g < D, (held.val.map L.val).getD (D * k + g) 0 = if k < p then heldB L dl seat own streams D k g else 0) ∧
  st.2.val = othersBefore dl seat p

theorem othersBefore_succ (dl : List U8) (seat : U8) (k : ℕ) :
    othersBefore dl seat (k + 1) = othersBefore dl seat k + (if dl.getD k 0#u8 ≠ seat then 1 else 0) := by
  unfold othersBefore
  rw [List.range_succ, List.filter_append, List.length_append]
  by_cases h : dl.getD k 0#u8 = seat
  · rw [if_neg (not_not.2 h)]
    simp only [List.filter_cons, List.filter_nil, ne_eq, h, not_true_eq_false, decide_false]; rfl
  · rw [if_pos h]
    simp only [List.filter_cons, List.filter_nil, ne_eq, h, not_false_eq_true, decide_true]; rfl

theorem othersBefore_le (dl : List U8) (seat : U8) (k : ℕ) : othersBefore dl seat k ≤ k := by
  unfold othersBefore; exact (List.length_filter_le _ _).trans (by simp)

theorem getD_slice_map {α : Type} (f : α → ZMod m) (l : List α) (a b g : ℕ) (hg : g < b - a) :
    ((l.slice a b).map f).getD g 0 = (l.map f).getD (a + g) 0 := by
  simp only [List.slice, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_take, List.getElem?_drop]
  rw [if_pos (by omega)]

theorem othersBefore_lt (dl : List U8) (seat : U8) {j k : ℕ} (hj : j < k) (h : dl.getD j 0#u8 = seat) :
    othersBefore dl seat k + 1 ≤ k := by
  unfold othersBefore
  have : ((List.range k).filter (fun k' => dl.getD k' 0#u8 ≠ seat)).length < (List.range k).length :=
    List.length_filter_lt_length_iff_exists.2 ⟨j, List.mem_range.2 hj, by
      show ¬ decide (dl.getD j 0#u8 ≠ seat) = true; rw [h]; simp⟩
  rw [List.length_range] at this; omega

def HeldRows (L : Laws I m) (dl : List U8) (seat : U8) (own streams : List F) (D : ℕ) (held : alloc.vec.Vec F) : Prop :=
  held.val.length = D * dl.length ∧ Goods L held.val ∧
  ∀ k < dl.length, ∀ g < D, (held.val.map L.val).getD (D * k + g) 0 = heldB L dl seat own streams D k g

theorem pts_loop0_spec (L : Laws I m) (dl : alloc.vec.Vec U8) (seat : U8) (own streams : Slice F) (D : Usize)
    (hD : 0 < D.val) (hown : D.val ≤ own.val.length) (hog : Goods L own.val) (hsg : Goods L streams.val)
    (hsl : D.val * (dl.val.length - 1) ≤ streams.val.length) (hseat : seat ∈ dl.val)
    (hmax : D.val * dl.val.length ≤ Usize.max)
    (held0 : secret.Secret (alloc.vec.Vec F)) (hh : (show alloc.vec.Vec F from held0).val.length = D.val * dl.val.length)
    (hz : ∀ y ∈ (show alloc.vec.Vec F from held0).val, L.good y ∧ L.val y = 0) :
    packed.sums.Layout.points_loop0 I { start := 0#usize, «end» := alloc.vec.Vec.len dl } dl seat own streams D held0 0#usize
      ⦃ held => HeldRows L dl.val seat own.val streams.val D.val held ⦄ := by
  obtain ⟨js, hjs, hjv⟩ := List.getElem_of_mem hseat
  have hjD : dl.val.getD js 0#u8 = seat := by rw [List.getD_eq_getElem _ _ hjs, hjv]
  unfold packed.sums.Layout.points_loop0
  refine span_loop _ (HeldP L dl.val seat own.val streams.val D.val) _ _ _ _ (by simp) ?_ ?_ ?_
  · refine ⟨hh, fun y hy => (hz y hy).1, fun k hk g hg => ?_, by simp [othersBefore]⟩
    have hi : D.val * k + g < (show alloc.vec.Vec F from held0).val.length := by
      rw [hh]; have : D.val * (k + 1) ≤ D.val * dl.val.length := Nat.mul_le_mul_left _ hk; rw [Nat.mul_succ] at this; omega
    simp only [show ¬ (k < (0#usize).val) by simp, if_false, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
    exact (hz _ (List.getElem_mem hi)).2
  · rintro i it it' ⟨held, other⟩ hi en ⟨j1, j2, j3, j4⟩
    simp only [packed.sums.Layout.points_loop0.body, en, bind_tc_ok]
    have hi' : i.val < dl.val.length := by simpa using hi
    have hle : D.val * i.val + D.val ≤ D.val * dl.val.length := by
      have := Nat.mul_le_mul_left D.val (show i.val + 1 ≤ dl.val.length by omega); rw [Nat.mul_succ] at this; exact this
    dsimp only at j1 j2 j3 j4
    step as ⟨b, hb⟩
    have hbd : b = dl.val.getD i.val 0#u8 := by rw [hb, List.getD_eq_getElem _ _ hi']
    have hr : othersBefore dl.val seat (i.val + 1) = othersBefore dl.val seat i.val + (if dl.val.getD i.val 0#u8 ≠ seat then 1 else 0) :=
      othersBefore_succ _ _ _
    split
    · rename_i heq
      have hseq : dl.val.getD i.val 0#u8 = seat := by rw [← hbd]; exact heq
      have e4 : D.val * (i.val + 1) = D.val * i.val + D.val := by ring
      have b4 : D.val * (i.val + 1) ≤ Usize.max := by rw [e4]; omega
      step as ⟨v1, dmb, hv1, hdmb⟩
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step as ⟨i4, hi4⟩
      step as ⟨s, back, hs1, hs2, hs3⟩
      step as ⟨s1, hs1a, hs1b⟩
      step as ⟨s2, hs2'⟩
      · rw [hs2, hs1b, hi4, hi3, hi2, e4]; omega
      subst hv1 hdmb
      have hs2l : s2.val.length = D.val := by rw [hs2']; have := hs1b; simpa [Slice.length] using this
      refine ⟨_, rfl, ?_⟩
      simp only [HeldP]
      rw [hs3, hs2']
      have hi2' : i2.val = D.val * i.val := hi2
      refine ⟨by rw [pts_vec_setSlice_val, List.length_setSlice!, j1], ?_, fun k hk g hg => ?_, ?_⟩
      · intro y hy
        rw [pts_vec_setSlice_val] at hy
        rcases pts_mem_setSlice _ _ _ _ hy with h | h
        · exact j2 y h
        · rw [hs1a] at h; simp only [List.slice] at h; exact hog y (List.mem_of_mem_drop (List.mem_of_mem_take h))
      · rw [pts_vec_setSlice_val, hi2', pts_getD_setRow L.val 0 _ _ D.val i.val k g (by rw [← hs2']; exact hs2l)
          (by rw [j1]; exact hle) hg]
        by_cases hki : k = i.val
        · subst hki
          rw [if_pos rfl, if_pos (Nat.lt_succ_self _), heldB, if_pos hseq, hs1a, getD_slice_map L.val _ 0 D.val g (by omega)]
          simp
        · rw [if_neg hki, j3 k hk g hg]
          have e : (k < i.val + 1) ↔ (k < i.val) := by omega
          simp only [e]
      · rw [j4, hr, if_neg (not_not.2 hseq)]; rfl
    · rename_i hne
      have hsne : dl.val.getD i.val 0#u8 ≠ seat := by rw [← hbd]; exact hne
      have hij : i.val ≠ js := fun e => hsne (e ▸ hjD)
      have ho : othersBefore dl.val seat i.val + 1 ≤ dl.val.length - 1 := by
        rcases Nat.lt_or_gt_of_ne hij with h | h
        · have := othersBefore_le dl.val seat i.val; omega
        · have := othersBefore_lt dl.val seat h hjD; omega
      have e4 : D.val * (i.val + 1) = D.val * i.val + D.val := by ring
      have b4 : D.val * (i.val + 1) ≤ Usize.max := by rw [e4]; omega
      have e7 : D.val * (other.val + 1) = D.val * other.val + D.val := by ring
      have b7 : D.val * (other.val + 1) ≤ streams.val.length := by
        rw [j4]; calc D.val * (othersBefore dl.val seat i.val + 1) ≤ D.val * (dl.val.length - 1) := Nat.mul_le_mul_left _ ho
          _ ≤ streams.val.length := hsl
      have b7' : streams.val.length ≤ Usize.max := streams.property
      have b6 : other.val + 1 ≤ Usize.max := by
        have : other.val + 1 ≤ D.val * (other.val + 1) := Nat.le_mul_of_pos_left _ hD
        omega
      step as ⟨v1, dmb, hv1, hdmb⟩
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step as ⟨i4, hi4⟩
      step as ⟨s, back, hs1, hs2, hs3⟩
      step as ⟨i5, hi5⟩
      step as ⟨i6, hi6⟩
      step as ⟨i7, hi7⟩
      step as ⟨s1, hs1a, hs1b⟩
      step as ⟨s2, hs2'⟩
      · rw [hs2, hs1b, hi4, hi3, hi2, hi7, hi6, hi5, e4, e7]; omega
      step as ⟨o1, ho1⟩
      subst hv1 hdmb
      have hs2l : s2.val.length = D.val := by rw [hs2']; have := hs1b; simp [Slice.length] at this; rw [this, hi7, hi6, hi5, e7]; omega
      refine ⟨_, rfl, ?_⟩
      simp only [HeldP]
      rw [hs3, hs2']
      have hi2' : i2.val = D.val * i.val := hi2
      refine ⟨by rw [pts_vec_setSlice_val, List.length_setSlice!, j1], ?_, fun k hk g hg => ?_, ?_⟩
      · intro y hy
        rw [pts_vec_setSlice_val] at hy
        rcases pts_mem_setSlice _ _ _ _ hy with h | h
        · exact j2 y h
        · rw [hs1a] at h; simp only [List.slice] at h; exact hsg y (List.mem_of_mem_drop (List.mem_of_mem_take h))
      · rw [pts_vec_setSlice_val, hi2', pts_getD_setRow L.val 0 _ _ D.val i.val k g (by rw [← hs2']; exact hs2l)
          (by rw [j1]; exact hle) hg]
        by_cases hki : k = i.val
        · subst hki
          rw [if_pos rfl, if_pos (Nat.lt_succ_self _), heldB, if_neg hsne, hs1a, getD_slice_map L.val _ _ _ g
            (by rw [hi7, hi6, hi5, e7]; omega), hi5, j4]
        · rw [if_neg hki, j3 k hk g hg]
          have e : (k < i.val + 1) ↔ (k < i.val) := by omega
          simp only [e]
      · rw [ho1, j4, hr, if_pos hsne]
  · rintro it it' ⟨held, other⟩ en ⟨j1, j2, j3, j4⟩
    simp only [packed.sums.Layout.points_loop0.body, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, j1, j2, fun k hk g hg => ?_⟩
    rw [j3 k hk g hg, if_pos (by simpa using hk)]
end Refine.MoulinMajorityFull.Packed
