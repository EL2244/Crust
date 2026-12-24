import Refine.RangeKeys.Proof.Honest.Plan
/-! # Decoding of rows that all lie on polynomials -/
noncomputable section
namespace Refine.RangeKeys.Honest
open Common Rust Spec Bridge Classical
variable {R : Run}

theorem filterMap_ite {α β : Type} (p : α → Prop) [DecidablePred p] (f : α → β) (L : List α) :
    (L.filterMap fun l => if p l then some (f l) else none) = (L.filter fun l => decide (p l)).map f := by
  induction L with
  | nil => rfl
  | cons a L ih => by_cases c : p a <;> simp [c, ih]
theorem vectors_fill {g : Group} {T : List ℕ} {r : ℕ → Vals} {len : ℕ} (hT : g.Rising T) (h0 : 0 < len)
    (hr : ∀ l, (r l).length = len) : vectors g (fill g T fun l => pack (r l)) len = (T, T.map r) := by
  have e : (g.parties.filterMap fun l => if l ≤ (fill g T fun l => pack (r l)).length then
      (unpack (fill g T fun l => pack (r l))[l - 1]! len).toOption.map (l, ·) else none) =
      g.parties.filterMap fun l => if l ∈ T then some (l, r l) else none := List.filterMap_congr fun l hl => by
    rw [fill_length, if_pos (mem_parties.1 hl).2, fill_at _ hl]
    split
    · rw [← hr l, unpack_pack]; rfl
    · rw [unpack, if_neg fun c => by have := c.1; simp only [List.length_nil, packedLen] at this; omega]; rfl
  rw [vectors, e, filterMap_ite (· ∈ T), filter_eq hT fun _ _ => decide_eq_true_iff, List.unzip_eq_map, List.map_map, List.map_map]
  exact Prod.ext (List.map_id' _) rfl
theorem map_at {α β : Type} [Inhabited α] [Inhabited β] (f : α → β) {L : List α} {j : ℕ} (h : j < L.length) :
    (L.map f)[j]! = f L[j]! := by simp [h]

theorem zero_on {g : Group} (hg : g.Ok) {T : List ℕ} {r : ℕ → Vals} {len : ℕ} (hT : g.Rising T) (n : g.f + 1 ≤ T.length)
    (c : Curve g.f len r) : atZero (points T) (T.map r) (g.f + 1) = r 0 := by
  have nd : ((points T).take (g.f + 1)).Nodup :=
    (small_nodup (rising_nodup hT) fun a ha => (hT.2 a ha).2.trans (group_sizes hg).2.1).sublist (List.take_sublist ..)
  have tl : ((points T).take (g.f + 1)).length = g.f + 1 := by simp [points]; omega
  rw [atZero, map_at r (by omega), c.1]
  refine list_ext! (by rw [blend_length, c.1]) fun k hk => ?_
  rw [blend_length] at hk
  obtain ⟨P, hP, e⟩ := c.2 k
  rw [blend_get _ _ _ hk, lagrange_length, tl, show (r 0)[k]! = _ from e 0, Nat.cast_zero, ← lagrange_eval nd tl hP 0]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj := Finset.mem_range.1 hj
  rw [map_at r (by omega), Nat.zero_add, show (r T[j]!)[k]! = _ from e _, ← points_get]
  congr 2
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_take, if_pos hj]

theorem decodes (h : R.Fair) : R.Decodes := by
  obtain ⟨s1, s2, s3⟩ := h.sizes
  have r128 : Refine.Nilas.Rising 128 R.S := ⟨h.rising.1, fun p hp => ⟨(h.rising.2 p hp).1, (h.rising.2 p hp).2.trans s3⟩⟩
  refine ⟨fun T r len hT h0 hr => vectors_fill hT h0 hr, fun r len c => zero_on h.ok h.rising (by omega) c,
    fun T r len hT n c => zero_on h.ok hT n c, fun r len w c hw => ?_⟩
  · choose P hP e using c.2
    have row : ∀ l, r l = (List.range len).map fun k => (P k).eval (l : Fq) := fun l =>
      list_ext! (by simp [c.1]) fun k hk => by rw [range_map_get _ (c.1 l ▸ hk)]; exact e k l
    obtain ⟨v, liars, a, -, b⟩ := Bridge.decodes R.S (R.S.map r) R.g.f len w P (Finset.range R.S.length) r128 (List.length_map _)
      (fun x hx => by obtain ⟨l, -, rfl⟩ := List.mem_map.1 hx; exact c.1 l) hw hP (fun j hj => Finset.mem_range.1 hj)
      (by rw [Finset.card_range]; exact s1) (by rw [Finset.card_range]; omega)
      fun j hj => by rw [map_at r (Finset.mem_range.1 hj)]; exact row _
    obtain ⟨b1, b2⟩ := b fun j hj c => absurd (Finset.mem_range.2 hj) c
    rw [a, b1, b2, row 0, List.filter_eq_nil_iff.2 fun j hj => by simpa using List.mem_range.1 hj, Nat.cast_zero]
    rfl

end Refine.RangeKeys.Honest
