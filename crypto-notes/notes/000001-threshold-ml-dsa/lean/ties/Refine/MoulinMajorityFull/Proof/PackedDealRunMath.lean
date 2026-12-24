import Refine.MoulinMajorityFull.Proof.PackedSumsDefs
open Common Moulin
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Classical Finset Shared.Games Moulin.Proof MoulinMajority

theorem lagZ_list {ι : Type} {m : ℕ} (x : ι → ℕ) (l : List ι) (hl : l.Nodup) (f : ι → ZMod m) (d : ι) (e : ZMod m) :
    lagZ (l.map x) (fun k => f (l.getD k d)) e =
      ∑ a ∈ l.toFinset, f a * ∏ b ∈ l.toFinset.erase a, (e - (x b : ZMod m)) * ((x a : ZMod m) - x b)⁻¹ := by
  have gd : ∀ k (h : k < l.length), l.getD k d = l[k] := fun k h => List.getD_eq_getElem _ _ h
  have inj : ∀ s : Finset ℕ, (∀ k ∈ s, k < l.length) → Set.InjOn (fun k => l.getD k d) (s : Set ℕ) := by
    intro s hs a ha b hb e
    simp only [] at e
    rw [gd a (hs a ha), gd b (hs b hb)] at e
    exact (hl.getElem_inj_iff).1 e
  have himg0 : l.toFinset = (range l.length).image (fun k => l.getD k d) := by
    ext y
    simp only [List.mem_toFinset, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hy; obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy; exact ⟨k, hk, gd k hk⟩
    · rintro ⟨k, hk, rfl⟩; rw [gd k hk]; exact List.getElem_mem _
  have himg : ∀ k < l.length, l.toFinset.erase (l.getD k d) = ((range l.length).erase k).image (fun k' => l.getD k' d) := by
    intro k hk
    ext y
    simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_range, List.mem_toFinset]
    constructor
    · rintro ⟨hne, hy⟩
      obtain ⟨k', hk', rfl⟩ := List.getElem_of_mem hy
      refine ⟨k', ⟨fun e => hne (by subst e; rw [gd k' hk']), hk'⟩, gd k' hk'⟩
    · rintro ⟨k', ⟨hne, hk'⟩, rfl⟩
      rw [gd k' hk', gd k hk]
      exact ⟨fun e => hne ((hl.getElem_inj_iff).1 e), List.getElem_mem _⟩
  unfold lagZ
  rw [List.length_map, himg0, Finset.sum_image (inj _ (fun k h => Finset.mem_range.1 h))]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.1 hk
  rw [← himg0, himg k hk', Finset.prod_image (inj _ (fun k h => Finset.mem_range.1 (Finset.mem_of_mem_erase h)))]
  congr 1
  refine Finset.prod_congr rfl fun k' hk'' => ?_
  have hk3 := Finset.mem_range.1 (Finset.mem_of_mem_erase hk'')
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk3, List.getElem?_eq_getElem hk',
    Option.map_some, Option.getD_some]

theorem through_fst {ι : Type} (x : ι → ℕ) (l : List ι) (hl : l.Nodup) (v : ι → Twin) (d : ι) (e : ℕ) :
    (through x l.toFinset v e).1 = lagZ (m := Moulin.P) (l.map x) (fun k => (v (l.getD k d)).1) (e : ZMod Moulin.P) := by
  rw [lagZ_list x l hl (fun a => (v a).1) d]
  unfold through MoulinMajority.weight
  rw [Prod.fst_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [smul_eq_mul, Prod.fst_mul, Prod.fst_prod, mul_comm]
  congr 1

theorem through_snd {ι : Type} (x : ι → ℕ) (l : List ι) (hl : l.Nodup) (v : ι → Twin) (d : ι) (e : ℕ) :
    (through x l.toFinset v e).2 = lagZ (m := q) (l.map x) (fun k => (v (l.getD k d)).2) (e : ZMod q) := by
  rw [lagZ_list x l hl (fun a => (v a).2) d]
  unfold through MoulinMajority.weight
  rw [Prod.snd_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [smul_eq_mul, Prod.snd_mul, Prod.snd_prod, mul_comm]
  congr 1
end Refine.MoulinMajorityFull.Packed
