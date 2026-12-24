import Refine.MoulinMajorityFull.Proof.PackedSumsCover2
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full
open Refine.MoulinMajorityFull.Turns (span_loop nextOf)
variable {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime]

theorem cs_out_spec (hw64 : System.Platform.numBits = 64) (L : Laws I m) (slots count s : Usize) (hk : 0 < slots.val)
    (hs : s.val < slots.val) (hkc : slots.val * count.val ≤ 2 ^ 40)
    (summed : alloc.vec.Vec F) (hsl : summed.val.length = count.val) (hsg : Goods L summed.val)
    (Q : ℕ → ZMod m) (out : alloc.vec.Vec F) (ho1 : Goods L out.val)
    (ho2 : out.val.map L.val = (List.range (slots.val * count.val)).map Q) :
    packed.sums.cover_sums_part_loop2_loop1 { start := 0#usize, «end» := count } slots out summed s ⦃ out' =>
      Goods L out'.val ∧ out'.val.map L.val = (List.range (slots.val * count.val)).map (fun x =>
        if x % slots.val = s.val then (summed.val.map L.val).getD (x / slots.val) 0 else Q x) ⦄ := by
  have hmx := usize64 hw64
  unfold packed.sums.cover_sums_part_loop2_loop1
  refine span_loop _ (fun p (w : alloc.vec.Vec F) => Goods L w.val ∧ w.val.map L.val =
    (List.range (slots.val * count.val)).map (fun x => if x % slots.val = s.val ∧ x / slots.val < p then
      (summed.val.map L.val).getD (x / slots.val) 0 else Q x)) _ _ _ _ (by simp) ⟨ho1, by rw [ho2]; simp⟩ ?_ ?_
  · intro n it it' w hn en I0
    simp only [packed.sums.cover_sums_part_loop2_loop1.body, en, bind_tc_ok]
    have hwl : w.val.length = slots.val * count.val := by have := congrArg List.length I0.2; simpa using this
    have hx : slots.val * n.val + s.val < slots.val * count.val := by
      have : slots.val * n.val + slots.val ≤ slots.val * count.val := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hn
      omega
    step as ⟨t, ht⟩
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨old, back, hold, hback⟩
    refine ⟨_, rfl, ?_, ?_⟩
    · intro y hy
      rw [hback, alloc.vec.Vec.set_val_eq] at hy
      rcases List.mem_or_eq_of_mem_set hy with hy | hy
      · exact I0.1 y hy
      · rw [hy, ht]; exact hsg _ (List.getElem_mem _)
    · rw [hback, alloc.vec.Vec.set_val_eq, List.map_set, I0.2, range_map_set_val, hi1, hi]
      congr 1; funext x
      by_cases hq : x = slots.val * n.val + s.val
      · subst hq
        have h1 : (slots.val * n.val + s.val) / slots.val = n.val := by
          rw [Nat.add_comm, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt hs, Nat.zero_add]
        have h2 : (slots.val * n.val + s.val) % slots.val = s.val := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]
        simp only [if_true, h1, h2, Nat.lt_succ_self, and_self, ht]
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by rw [hsl]; exact hn)]; rfl
      · have : ¬ (x % slots.val = s.val ∧ x / slots.val = n.val) := by
          rintro ⟨e1, e2⟩; apply hq; rw [← e1, ← e2]; exact (Nat.div_add_mod x slots.val).symm
        simp only [hq, if_false]
        congr 1
        apply propext
        constructor
        · rintro ⟨e1, e2⟩; exact ⟨e1, by by_contra h; exact this ⟨e1, by omega⟩⟩
        · rintro ⟨e1, e2⟩; exact ⟨e1, by omega⟩
  · intro it it' w en I0
    simp only [packed.sums.cover_sums_part_loop2_loop1.body, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, I0.1, ?_⟩
    rw [I0.2]
    apply List.map_congr_left
    intro x hx
    rw [List.mem_range] at hx
    by_cases h : x % slots.val = s.val
    · have : x / slots.val < count.val := by rw [Nat.div_lt_iff_lt_mul hk, Nat.mul_comm]; exact hx
      simp [h, this]
    · simp [h]

def csV (dsv : List (ZMod m)) (mineL : List ℕ) (TL : List (ZMod m)) (k D wd x : ℕ) : ZMod m :=
  ((List.range mineL.length).map (fun a => dsv.getD (mineL.getD a 0) 0 ^ (x / k % wd) *
    toldCS TL k D mineL (x % k) a (x / k / wd))).sum

theorem weighL_range {K : Type} [_root_.Field K] (n : ℕ) (f g : ℕ → K) :
    weighL ((List.range n).map f) ((List.range n).map g) = ((List.range n).map (fun a => f a * g a)).sum := by
  induction n with
  | zero => simp [weighL]
  | succ n ih =>
    simp only [weighL] at ih ⊢
    rw [List.range_succ, List.map_append, List.map_append, List.zip_append (by simp), List.map_append, List.sum_append, ih,
      List.map_append, List.sum_append]
    simp

theorem colL_range {K : Type} [_root_.Field K] (D M g : ℕ) (hD : 0 < D) (hg : g < D) (h : ℕ → ℕ → K) :
    colL ((List.range (D * M)).map (fun q => h (q / D) (q % D))) D g = (List.range M).map (fun a => h a g) := by
  apply List.ext_getElem
  · rw [colL_length]; simp [Nat.mul_div_cancel_left _ hD]
  · intro n h1 h2
    have hn : n < M := by simpa using h2
    rw [← List.getD_eq_getElem _ 0, colL_getD _ _ _ _ (by simpa [Nat.mul_div_cancel_left _ hD] using hn)]
    have hx : D * n + g < D * M := by
      have : D * n + D ≤ D * M := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hn
      omega
    have h1' : (D * n + g) / D = n := by rw [Nat.add_comm, Nat.add_mul_div_left _ _ hD, Nat.div_eq_of_lt hg, Nat.zero_add]
    have h2' : (D * n + g) % D = g := by rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hg]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hx]
    simp [h1', h2']
end Refine.MoulinMajorityFull.Packed
