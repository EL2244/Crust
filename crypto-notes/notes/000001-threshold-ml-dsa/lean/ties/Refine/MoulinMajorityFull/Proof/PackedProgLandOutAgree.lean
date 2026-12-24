import Refine.MoulinMajorityFull.Proof.CircuitPure
import Refine.MoulinMajorityFull.Proof.IdentifyBase
import Refine.MoulinMajorityFull.Proof.PackedDealForm
import Refine.MoulinMajorityFull.Proof.PackedProgSendBase
import Refine.MoulinMajorityFull.Proof.PackedShapeLayout
import Refine.MoulinMajorityFull.Proof.PackedShow
import MoulinMajority.Proof.Packed.ProgSolvePlace
open MoulinMajority MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G}

theorem place_false_three (ht : Ok t) : place t false 3 = (count t false).1 := by
  simp [place, Finset.sum_range_succ, gives]
theorem place_true_three (ht : Ok t) : place t true 3 = (count t true).1 := by
  simp [place, Finset.sum_range_succ, gives]
theorem place_succ' (b : Bool) (f : ℕ) : place t b (f + 1) = place t b f + gives t b f := by
  simp [place, Finset.sum_range_succ]

theorem kindAt_square {r : Broadcast G} {f j : ℕ} (h : kindAt t r f j = .Square) : f = 3 := by
  unfold kindAt at h; split_ifs at h <;> first | assumption | cases h
theorem kindAt_mixed {r : Broadcast G} {f j : ℕ} (h : kindAt t r f j = .Mixed) : f = 5 ∧ j < polysPerVector t := by
  unfold kindAt at h; split_ifs at h with h1 h2 <;> first | exact h2 | cases h
theorem kindAt_nx {r : Broadcast G} {f j : ℕ} (h : kindAt t r f j = .Nx) : f = 6 ∧ j < polysPerVector t := by
  unfold kindAt at h; split_ifs at h with h1 h2 h3 <;> first | exact h3 | cases h
theorem kindAt_masked {r : Broadcast G} {f j : ℕ} (h : kindAt t r f j = .Masked) :
    f ≠ 3 ∧ ¬ (f = 5 ∧ j < polysPerVector t) ∧ ¬ (f = 6 ∧ j < polysPerVector t) := by
  unfold kindAt at h; split_ifs at h with h1 h2 h3 h4 h5 <;> first | exact ⟨h1, h2, h3⟩ | cases h
theorem kindAt_tie {r : Broadcast G} {f j : ℕ} (h : kindAt t r f j = .Tie) : f = 11 := by
  unfold kindAt at h; split_ifs at h with h1 h2 h3 h4 <;> first | exact h4.1 | cases h

theorem good_before (ht : Ok t) (r : Broadcast G) {f j : ℕ} (h3 : 3 ≤ f) (hf : f ≤ 10) (hj : j < openedIn t f)
    (h : kindAt t r f j = .Good) : False := by
  have hs := (sides_round ht r h3 (by omega)).1
  simp only [List.cons.injEq, and_true] at hs
  have h2 := hs.2.2
  rw [if_neg (by omega)] at h2
  have hk : 0 < t.slots := Nat.pos_of_ne_zero ht.packed
  have hmem : (kindAt t r f j, coverOf t r f j) ∈ (opensIn t r f).filter fun x => sideOf x.1 = 2 := by
    simp only [List.mem_filter, opensIn, List.mem_map, List.mem_range, h]
    exact ⟨⟨j, hj, by rw [h]⟩, by simp [sideOf]⟩
  have hle := List.le_sum_of_mem (List.mem_map_of_mem (f := fun x => replyOf t.slots x.1) hmem)
  unfold sideSum at h2
  rw [h2] at hle
  simp [replyOf, sideOf, h] at hle
  omega

theorem outsOf_agree (ht : Ok t) {V V' : Dealt} {n : ℕ} (hV : Agrees t n V V') (γ : ℕ → Broadcast G)
    {κ : moulin_majority_full.packed.reveal.Kind} {f j0 len : ℕ} (h3 : 3 ≤ f) (hfn : f < n) (hn : n ≤ 11)
    (hk : ∀ x < len, kindAt t (γ 3) f (j0 + x) = κ) (hw : j0 + len ≤ openedIn t f) (hl : 0 < len) :
    outsOf t V' γ κ f j0 len = outsOf t V γ κ f j0 len := by
  have hz := sized ht
  have hk0 : 0 < t.slots := Nat.pos_of_ne_zero ht.packed
  cases κ with
  | Square =>
    have hf3 := kindAt_square (hk 0 hl)
    subst hf3
    have hsh : openedIn t 3 = roots t := by simp [openedIn, Packed.ahead, zeroed]
    have e4 : place t false 4 = place t false 3 + 2 * roots t := by rw [place_succ']; simp [gives]
    have := place_mono t false (show 4 ≤ n by omega)
    unfold outsOf
    refine List.map_congr_left fun g hg => hV false _ ?_
    simp at hg; omega
  | Masked =>
    unfold outsOf
    refine List.map_congr_left fun x hx => hV false _ ?_
    simp only [List.mem_range] at hx
    obtain ⟨hf3, h5, h6⟩ := kindAt_masked (hk x hx)
    have hf4 : 4 ≤ f := by omega
    have hg : gives t false f = zeroed t f + if f = 5 then polysPerVector t else 0 := by
      unfold gives
      rw [if_neg (by omega), if_neg (by simp), if_neg hf3, if_pos (by simp; omega)]
    have hsh : openedIn t f = Packed.ahead t f + zeroed t f := by
      unfold openedIn; rw [if_neg (by omega)]; simp
    have e1 := place_succ' (t := t) false f
    have hmono := place_mono t false (show f + 1 ≤ n by omega)
    unfold Packed.ahead at hsh
    refine lt_of_lt_of_le ?_ hmono
    rw [e1, hg]
    by_cases hf6 : f = 6
    · subst hf6
      have hB : polysPerVector t ≤ j0 + x := by by_contra hc; exact h6 ⟨rfl, by omega⟩
      have hsh' : openedIn t 6 = polysPerVector t + zeroed t 6 := by rw [hsh]; simp
      simp only [if_true, if_neg (show (6 : ℕ) ≠ 5 by omega), Nat.add_zero]
      have hlt : j0 + x - polysPerVector t < zeroed t 6 := by omega
      calc place t false 6 + j0 + x - polysPerVector t = place t false 6 + (j0 + x - polysPerVector t) := by omega
        _ < _ := by omega
    · rw [if_neg hf6, Nat.sub_zero]
      by_cases hf5 : f = 5
      · subst hf5
        have hsh' : openedIn t 5 = polysPerVector t + zeroed t 5 := by rw [hsh]; simp
        simp only [if_true]
        omega
      · rw [if_neg hf5]
        have hsh' : openedIn t f = zeroed t f := by rw [hsh, if_neg (by omega)]; simp
        omega
  | Mixed =>
    obtain ⟨hf5, -⟩ := kindAt_mixed (hk 0 hl)
    subst hf5
    have hcnt : rest t false ≤ (count t false).1 := by simp only [count, Bool.false_eq_true, if_false]; omega
    have hp3 := place_false_three ht
    have hm3 := place_mono t false (show 3 ≤ n by omega)
    have e6 : place t false 6 = place t false 5 + (zeroed t 5 + polysPerVector t) := by
      rw [place_succ']; simp [gives]
    have hm6 := place_mono t false (show 6 ≤ n by omega)
    unfold outsOf
    refine List.map_congr_left fun x hx => ?_
    simp only [List.mem_range] at hx
    have hB := (kindAt_mixed (hk x hx)).2
    have h1 := Prog.Solve.mixAt_lt hz hB
    simp only [MoulinMajority.read, mixed, given, MoulinMajority.cell, AffineMap.coe_add, Pi.add_apply, LinearMap.coe_toAffineMap,
      LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_proj, Function.eval]
    rw [hV false _ (by omega), hV false _ (by omega)]
  | Nx =>
    obtain ⟨hf6, -⟩ := kindAt_nx (hk 0 hl)
    subst hf6
    have hcnt : rest t true ≤ (count t true).1 := by simp only [count, if_true]; omega
    have hp3 := place_true_three ht
    have hm3 := place_mono t true (show 3 ≤ n by omega)
    have e7 : place t true 7 = place t true 6 + t.slots * polysPerVector t := by
      rw [place_succ']; simp [gives]
    have hm7 := place_mono t true (show 7 ≤ n by omega)
    unfold outsOf
    refine List.map_congr_left fun y hy => ?_
    simp only [List.mem_range] at hy
    have hyk : y / t.slots < len := by rw [Nat.div_lt_iff_lt_mul hk0]; rwa [Nat.mul_comm] at hy
    have hB := (kindAt_nx (hk (y / t.slots) hyk)).2
    have hs : y % t.slots < t.slots := Nat.mod_lt _ hk0
    have h1 := Prog.Solve.tieAt_lt hz
      ((ht.facts.tiedOf6 (γ 3) (j0 + y / t.slots)).trans_le (Nat.le_add_right _ (242 * attemptGroups t))) hs
    have h2 : t.slots * (j0 + y / t.slots) + y % t.slots < t.slots * polysPerVector t := by
      have : t.slots * (j0 + y / t.slots) + t.slots ≤ t.slots * polysPerVector t := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hB
      omega
    simp only [MoulinMajority.read, nonceSlot, given, MoulinMajority.cell, AffineMap.coe_add, Pi.add_apply, LinearMap.coe_toAffineMap,
      LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_proj, Function.eval]
    rw [hV true _ (by omega), hV true _ (by omega)]
  | Tie =>
    exact absurd (kindAt_tie (hk 0 hl)) (by omega)
  | Good =>
    exact (good_before ht (γ 3) h3 (by omega) (by omega) (hk 0 hl)).elim
end Refine.MoulinMajorityFull.Packed
