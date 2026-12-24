import Refine.Serac.Proof.Terms.Base
/-! # Sums over the bits of the top, group by group -/
noncomputable section
namespace Refine.Serac.Terms.Proof
open Aeneas.Std Rust serac Refine.SeedEngine Classical Finset
open serac.profile (Profile)
open Refine.NunatakCores (block slotOf inSlot bar)
open Refine.NunatakCores.Proof (mem_inSlot inSlot_nodup)
open _root_.MoulinCores (Place)
variable {p : Profile} {s : ℕ}

theorem mem_lanes (hp : Row p) {l : ℕ} : l ∈ lanes p s ↔ l < 6144 ∧ slotOf p.cores (block p.cores) (l % block p.cores) = s := by
  obtain ⟨e, -, lo, -⟩ := hp.cores.block_eq
  simp only [lanes, List.mem_flatMap, List.mem_range, List.mem_map, mem_inSlot, stages]
  generalize block p.cores = n at *
  generalize p.cores.stages.val = t at *
  constructor
  · rintro ⟨b, hb, x, ⟨hx, hs⟩, rfl⟩
    refine ⟨?_, by rw [Nat.mul_add_mod_of_lt hx]; exact hs⟩
    have : (b + 1) * n ≤ 4 * t * n := Nat.mul_le_mul_right _ hb
    rw [Nat.mul_assoc, e, Nat.add_mul] at this
    omega
  · rintro ⟨hl, hs⟩
    refine ⟨l / n, Nat.div_lt_of_lt_mul ?_, l % n, ⟨Nat.mod_lt _ (by omega), hs⟩, Nat.div_add_mod' l n⟩
    rw [Nat.mul_comm, Nat.mul_assoc, e]; omega
theorem lanes_nodup (p : Profile) (s : ℕ) : (lanes p s).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun b _ => (inSlot_nodup ..).map (add_right_injective _), List.nodup_range.pairwise_of_forall_ne ?_⟩
  intro a _ b _ ne l ha hb
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
  obtain ⟨y, hy, e⟩ := List.mem_map.1 hb
  have hx := (mem_inSlot.1 hx).1
  have hy := (mem_inSlot.1 hy).1
  have := congrArg (· / block p.cores) e
  simp only [Nat.mul_comm _ (block p.cores), Nat.mul_add_div (by omega : block p.cores > 0), Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hy] at this
  exact ne this.symm
theorem lanes_length (hp : Row p) : (lanes p s).length ≤ 6144 := by
  simpa using ((lanes_nodup p s).subperm (l₂ := List.range 6144) fun l hl => List.mem_range.2 ((mem_lanes hp).1 hl).1).length_le
theorem num_lt (e : Place × Fin 4) : 1536 * e.2.val + e.1.val < 6144 := by have := e.1.2; have := e.2.2; omega
theorem num_mod (hp : Row p) (e : Place × Fin 4) : (1536 * e.2.val + e.1.val) % block p.cores = e.1.val % block p.cores := by
  rw [← hp.cores.block_eq.1, Nat.mul_right_comm, Nat.mul_add_mod_self_right]

theorem along_slot (hp : Row p) {g : ℕ} {e : Place × Fin 4} (h : alongBits p s g e ≠ 0) :
    slotOf p.cores (block p.cores) (e.1.val % block p.cores) = s := by
  unfold alongBits at h
  have := (ite_ne_right_iff.1 h).1.1
  rw [← num_mod hp]
  exact ((mem_lanes hp).1 (List.idxOf_lt_length_iff.1 this)).2

theorem sum_index {β : Type} [AddCommMonoid β] {L : List ℕ} (hL : L.Nodup) {m : ℕ} (hm : ∀ n ∈ L, n < m) (h : ℕ → ℕ → β) :
    ∑ n ∈ range m, (if L.idxOf n < L.length then h (L.idxOf n) n else 0) = ∑ i ∈ range L.length, h i L[i]! := by
  rw [← sum_filter]
  refine sum_bij' (fun n _ => L.idxOf n) (fun i _ => L[i]!) (fun n hn => mem_range.2 (mem_filter.1 hn).2) (fun i hi => ?_) (fun n hn => ?_)
    (fun i hi => ?_) fun n hn => ?_
  · have hi := mem_range.1 hi
    rw [getElem!_pos L i hi]
    exact mem_filter.2 ⟨mem_range.2 (hm _ (List.getElem_mem hi)), List.idxOf_lt_length_iff.2 (List.getElem_mem hi)⟩
  · rw [getElem!_pos L _ (mem_filter.1 hn).2, List.getElem_idxOf]
  · rw [getElem!_pos L i (mem_range.1 hi), hL.idxOf_getElem]
  · rw [getElem!_pos L _ (mem_filter.1 hn).2, List.getElem_idxOf]
theorem sum_blocks {β : Type} [AddCommMonoid β] (n : ℕ) (f : ℕ → β) (m : ℕ) :
    ∑ i ∈ range (n * m), f i = ∑ g ∈ range m, ∑ a ∈ range n, f (n * g + a) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]
theorem sum_num {β : Type} [AddCommMonoid β] (f : ℕ → β) : ∑ e : Place × Fin 4, f (1536 * e.2.val + e.1.val) = ∑ n ∈ range 6144, f n := by
  rw [show 6144 = 1536 * 4 by norm_num, sum_blocks, Fintype.sum_prod_type_right, sum_range]
  exact sum_congr rfl fun g _ => (sum_range (n := 6 * 256) fun a => f (1536 * g.val + a)).symm
theorem dot_range {R : Type} [CommRing R] (n : ℕ) (f g : ℕ → R) :
    dot ((List.range n).map f) ((List.range n).map g) = ∑ i ∈ range n, f i * g i := by
  rw [dot, List.zipWith_map, List.zipWith_self, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
theorem dot_bar (L : List ℕ) (w χ : ℕ → K) : dot (bar L w) ((List.range ((L.length + 255) / 256)).map χ) =
    ∑ i ∈ range L.length, χ (i / 256) * gen ^ (i % 256) * w L[i]! := by
  rw [bar, dot_range]
  have e : ∑ i ∈ range (256 * ((L.length + 255) / 256)), χ (i / 256) * gen ^ (i % 256) * L[i]?.elim 0 w =
      ∑ i ∈ range L.length, χ (i / 256) * gen ^ (i % 256) * w L[i]! := by
    refine (sum_subset (range_subset_range.2 (by omega)) fun i _ hi => ?_).symm.trans (sum_congr rfl fun i hi => ?_)
    · rw [List.getElem?_eq_none (by simpa using hi), Option.elim_none, mul_zero]
    · rw [List.getElem?_eq_getElem (mem_range.1 hi), Option.elim_some, getElem!_pos L i (mem_range.1 hi)]
  rw [← e, sum_blocks]
  refine sum_congr rfl fun g _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun a ha => ?_
  have := mem_range.1 ha
  rw [show (256 * g + a) / 256 = g by omega, show (256 * g + a) % 256 = a by omega]
  ring

theorem sum_lanes (hp : Row p) (w χ : ℕ → K) : ∑ e : Place × Fin 4, ∑ g : Fin 24, χ g.val * alongBits p s g.val e * w (1536 * e.2.val + e.1.val) =
    ∑ i ∈ range (lanes p s).length, χ (i / 256) * gen ^ (i % 256) * w (lanes p s)[i]! := by
  have len := lanes_length (s := s) hp
  rw [← sum_index (lanes_nodup p s) (fun n hn => ((mem_lanes hp).1 hn).1) fun i n => χ (i / 256) * gen ^ (i % 256) * w n, ← sum_num]
  refine sum_congr rfl fun e _ => ?_
  unfold alongBits
  generalize (lanes p s).idxOf (1536 * e.2.val + e.1.val) = i
  split_ifs with h
  · rw [sum_eq_single ⟨i / 256, by omega⟩ (fun g _ ne => by
      rw [if_neg fun x => ne (Fin.ext x.2.symm), mul_zero, zero_mul]) (by simp), if_pos ⟨h, rfl⟩]
  · exact sum_eq_zero fun g _ => by rw [if_neg fun x => h x.1, mul_zero, zero_mul]
theorem sum_along (hp : Row p) (w χ : ℕ → K) : ∑ e : Place × Fin 4, ∑ g : Fin 24, χ g.val * alongBits p s g.val e * w (1536 * e.2.val + e.1.val) =
    dot (bar (lanes p s) w) ((List.range (((lanes p s).length + 255) / 256)).map χ) := by
  rw [sum_lanes hp, dot_bar]

end Refine.Serac.Terms.Proof
