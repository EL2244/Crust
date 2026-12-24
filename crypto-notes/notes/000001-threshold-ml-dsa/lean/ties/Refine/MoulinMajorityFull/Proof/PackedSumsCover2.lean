import Refine.MoulinMajorityFull.Proof.PackedSumsStarts
import Refine.MoulinMajorityFull.Proof.PointsSpecMixAll
import Refine.MoulinMajorityFull.Proof.PointsSpecSmall
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full
open Refine.MoulinMajorityFull.Turns (span_loop nextOf)
variable {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime]

theorem range_map_set_val {α : Type} (N k : ℕ) (f : ℕ → α) (v : α) :
    ((List.range N).map f).set k v = (List.range N).map (fun x => if x = k then v else f x) := by
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    simp only [List.getElem_set, List.getElem_map, List.getElem_range]
    by_cases h : k = n
    · subst h; simp
    · simp [h, Ne.symm h]

theorem cs_inner_spec (hw64 : System.Platform.numBits = 64) (L : Laws I m) (slots : Usize) (told : Slice F)
    (mine : alloc.vec.Vec Usize) (D per s a : Usize) (hD : 0 < D.val) (hk : 2 ≤ slots.val) (hs1 : 1 ≤ s.val)
    (hs2 : s.val < slots.val) (hper : per.val = (slots.val - 1) * D.val) (ha : a.val < mine.val.length)
    (hsm : slots.val ≤ 2 ^ 20 ∧ D.val ≤ 2 ^ 30 ∧ mine.val.length ≤ 2 ^ 8)
    (htl : ∀ i ∈ mine.val, (slots.val - 1) * D.val * (i.val + 1) ≤ told.val.length) (hg : ∀ x ∈ told.val, L.good x)
    (P : ℕ → ZMod m) (rows : alloc.vec.Vec F) (hr1 : Goods L rows.val)
    (hr2 : rows.val.map L.val = (List.range (D.val * mine.val.length)).map P) :
    packed.sums.cover_sums_part_loop2_loop0_loop0 { start := 0#usize, «end» := D } slots told mine D per rows s a ⦃ rows' =>
      Goods L rows'.val ∧ rows'.val.map L.val = (List.range (D.val * mine.val.length)).map (fun q =>
        if q / D.val = a.val then (told.val.map L.val).getD ((slots.val - 1) * D.val * (mine.val[a.val]).val +
          (slots.val - 1) * (q % D.val) + s.val - 1) 0 else P q) ⦄ := by
  have hmx := usize64 hw64
  have hmi := htl _ (List.getElem_mem ha)
  unfold packed.sums.cover_sums_part_loop2_loop0_loop0
  refine span_loop _ (fun p (w : alloc.vec.Vec F) => Goods L w.val ∧ w.val.map L.val =
    (List.range (D.val * mine.val.length)).map (fun q => if q / D.val = a.val ∧ q % D.val < p then
      (told.val.map L.val).getD ((slots.val - 1) * D.val * (mine.val[a.val]).val + (slots.val - 1) * (q % D.val) + s.val - 1) 0
      else P q)) _ _ _ _ (by simp) ⟨hr1, by rw [hr2]; simp⟩ ?_ ?_
  · intro g it it' w hgd en I0
    simp only [packed.sums.cover_sums_part_loop2_loop0_loop0.body, en, bind_tc_ok]
    have hidx : (slots.val - 1) * D.val * (mine.val[a.val]).val + (slots.val - 1) * g.val + s.val - 1 < told.val.length := by
      have : (slots.val - 1) * g.val + s.val ≤ (slots.val - 1) * D.val := by
        have : (slots.val - 1) * g.val + (slots.val - 1) ≤ (slots.val - 1) * D.val := by
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hgd
        omega
      have e : (slots.val - 1) * D.val * ((mine.val[a.val]).val + 1) = (slots.val - 1) * D.val * (mine.val[a.val]).val + (slots.val - 1) * D.val := by ring
      omega
    have f1 : per.val * (mine.val[a.val]).val + per.val ≤ told.val.length := by
      rw [hper]; have e : (slots.val - 1) * D.val * ((mine.val[a.val]).val + 1) = (slots.val - 1) * D.val * (mine.val[a.val]).val + (slots.val - 1) * D.val := by ring
      omega
    have f2 : (slots.val - 1) * g.val ≤ per.val := by rw [hper]; exact Nat.mul_le_mul_left _ hgd.le
    have f3 : told.val.length ≤ Usize.max := told.property
    have f4 : D.val * a.val + g.val < D.val * mine.val.length := by
      have : D.val * a.val + D.val ≤ D.val * mine.val.length := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ ha
      omega
    have f5 : D.val * mine.val.length ≤ 2 ^ 38 := by have := hsm.2.1; have := hsm.2.2; calc D.val * mine.val.length ≤ 2 ^ 30 * 2 ^ 8 := by gcongr
        _ = 2 ^ 38 := by norm_num
    have hwl : w.val.length = D.val * mine.val.length := by have := congrArg List.length I0.2; simpa using this
    have f6 : per.val * (mine.val[a.val]).val + (slots.val - 1) * g.val + s.val ≤ told.val.length := by
      rw [hper]; rw [hper] at f1; omega
    step as ⟨i, hi⟩
    subst hi
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step as ⟨i5, hi5⟩
    step as ⟨i6, hi6⟩
    have hi6' : i6.val = (slots.val - 1) * D.val * (mine.val[a.val]).val + (slots.val - 1) * g.val + s.val - 1 := by
      rw [hi6, hi5, hi4, hi3, hi2, hi1, hper]
    step as ⟨t, ht⟩
    step as ⟨i7, hi7⟩
    step as ⟨i8, hi8⟩
    step as ⟨old, back, hold, hback⟩
    refine ⟨_, rfl, ?_, ?_⟩
    · intro y hy
      rw [hback, alloc.vec.Vec.set_val_eq] at hy
      rcases List.mem_or_eq_of_mem_set hy with hy | hy
      · exact I0.1 y hy
      · rw [hy, ht]; exact hg _ (List.getElem_mem _)
    · rw [hback, alloc.vec.Vec.set_val_eq, List.map_set, I0.2, range_map_set_val, hi8, hi7]
      congr 1; funext q
      by_cases hq : q = D.val * a.val + g.val
      · subst hq
        have h1 : (D.val * a.val + g.val) / D.val = a.val := by
          rw [Nat.add_comm, Nat.add_mul_div_left _ _ hD, Nat.div_eq_of_lt hgd, Nat.zero_add]
        have h2 : (D.val * a.val + g.val) % D.val = g.val := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hgd]
        simp only [if_true, h1, h2, Nat.lt_succ_self, and_self, ht, hi6']
        rw [List.getD_eq_getElem _ _ (by simpa using hidx), List.getElem_map]
      · have : ¬ (q / D.val = a.val ∧ q % D.val = g.val) := by
          rintro ⟨e1, e2⟩; apply hq; rw [← e1, ← e2]; exact (Nat.div_add_mod q D.val).symm
        simp only [hq, if_false]
        congr 1
        apply propext
        constructor
        · rintro ⟨e1, e2⟩; exact ⟨e1, by by_contra h; exact this ⟨e1, by omega⟩⟩
        · rintro ⟨e1, e2⟩; exact ⟨e1, by omega⟩
  · intro it it' w en I0
    simp only [packed.sums.cover_sums_part_loop2_loop0_loop0.body, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, I0.1, ?_⟩
    rw [I0.2]; congr 1; funext q
    have : q % D.val < D.val := Nat.mod_lt _ hD
    simp [this]

def toldCS (TL : List (ZMod m)) (k D : ℕ) (mineL : List ℕ) (s a g : ℕ) : ZMod m :=
  TL.getD ((k - 1) * D * mineL.getD a 0 + (k - 1) * g + s - 1) 0

theorem cs_middle_spec (hw64 : System.Platform.numBits = 64) (L : Laws I m) (slots : Usize) (told : Slice F)
    (mine : alloc.vec.Vec Usize) (D per s : Usize) (hD : 0 < D.val) (hk : 2 ≤ slots.val) (hs1 : 1 ≤ s.val)
    (hs2 : s.val < slots.val) (hper : per.val = (slots.val - 1) * D.val)
    (hsm : slots.val ≤ 2 ^ 20 ∧ D.val ≤ 2 ^ 30 ∧ mine.val.length ≤ 2 ^ 8)
    (htl : ∀ i ∈ mine.val, (slots.val - 1) * D.val * (i.val + 1) ≤ told.val.length) (hg : ∀ x ∈ told.val, L.good x)
    (rows : alloc.vec.Vec F) (hr1 : Goods L rows.val) (hrl : rows.val.length = D.val * mine.val.length) :
    packed.sums.cover_sums_part_loop2_loop0 { start := 0#usize, «end» := alloc.vec.Vec.len mine } slots told mine D per rows s
      ⦃ rows' => Goods L rows'.val ∧ rows'.val.map L.val = (List.range (D.val * mine.val.length)).map (fun q =>
        toldCS (told.val.map L.val) slots.val D.val (mine.val.map (·.val)) s.val (q / D.val) (q % D.val)) ⦄ := by
  unfold packed.sums.cover_sums_part_loop2_loop0
  refine span_loop _ (fun p (w : alloc.vec.Vec F) => Goods L w.val ∧ w.val.map L.val =
    (List.range (D.val * mine.val.length)).map (fun q => if q / D.val < p then
      toldCS (told.val.map L.val) slots.val D.val (mine.val.map (·.val)) s.val (q / D.val) (q % D.val)
      else (rows.val.map L.val).getD q 0)) _ _ _ _ (by simp) ⟨hr1, ?_⟩ ?_ ?_
  · apply List.ext_getElem
    · simp [hrl]
    · intro n h1 h2
      simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD, List.getElem?_map]
      rw [List.getElem?_eq_getElem (by simpa using h1)]; simp
  · intro a it it' w ha en I0
    simp only [packed.sums.cover_sums_part_loop2_loop0.body, en, bind_tc_ok]
    have ha' : a.val < mine.val.length := by simpa using ha
    step with cs_inner_spec hw64 L slots told mine D per s a hD hk hs1 hs2 hper ha' hsm htl hg _ w I0.1 I0.2 as ⟨w', h1, h2⟩
    refine ⟨_, rfl, h1, ?_⟩
    rw [h2]; congr 1; funext q
    by_cases hq : q / D.val = a.val
    · have : q / D.val < a.val + 1 := by omega
      rw [if_pos hq, if_pos this, hq]
      unfold toldCS
      have e : (mine.val.map (·.val)).getD a.val 0 = (mine.val[a.val]).val := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem ha']; rfl
      rw [e]
    · have e : (q / D.val < a.val + 1) ↔ (q / D.val < a.val) := by omega
      simp only [hq, if_false, e]
  · intro it it' w en I0
    simp only [packed.sums.cover_sums_part_loop2_loop0.body, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, I0.1, ?_⟩
    rw [I0.2]
    apply List.map_congr_left
    intro q hq
    rw [List.mem_range] at hq
    have : q / D.val < mine.val.length := by rw [Nat.div_lt_iff_lt_mul hD, Nat.mul_comm]; exact hq
    rw [if_pos (by simpa using this)]
end Refine.MoulinMajorityFull.Packed
