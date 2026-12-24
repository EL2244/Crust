import Refine.OwnKeys.Proof.Pack
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.OwnKeys
open Aeneas Aeneas.Std Result Rust Classical Finset Seed Seed.OwnKeys own_key_timelock
variable {N : ℕ} [X : Ext]
open Common (Bytes)

abbrev Part := Key × Value × Word
def flat (zs : List Part) : Bytes := zs.flatMap fun z => slotBytes (some z)
theorem slot_length (z : Part) : (slotBytes (some z)).length = 1632 := by
  have h1 : z.1.val.length = 1568 := z.1.property
  simp [slotBytes, pack_length, h1]
theorem slot_inj {z z' : Part} (h : slotBytes (some z) = slotBytes (some z')) : z = z' := by
  have h1 : z.1.val.length = 1568 := z.1.property
  have h2 : z'.1.val.length = 1568 := z'.1.property
  obtain ⟨h3, h4⟩ := List.append_inj h (by simp [pack_length, h1, h2])
  obtain ⟨h5, h6⟩ := List.append_inj h3 (by simp [h1, h2])
  exact Prod.ext (Aeneas.Std.Array.ext _ _ (bytes_inj.1 h5))
    (Prod.ext (pack_injective h6) (Aeneas.Std.Array.ext _ _ (bytes_inj.1 h4)))
theorem flat_length (zs : List Part) : (flat zs).length = 1632 * zs.length := by
  induction zs with
  | nil => rfl
  | cons z zs ih => simp only [flat, List.flatMap_cons, List.length_append, slot_length, List.length_cons] at *; omega
theorem flat_snoc (zs : List Part) (z : Part) : flat (zs ++ [z]) = flat zs ++ slotBytes (some z) := by simp [flat]
theorem flat_inj : ∀ {zs zs' : List Part}, flat zs = flat zs' → zs = zs'
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by have := congrArg List.length h; simp [flat_length] at this
  | z :: zs, z' :: zs', h => by
    obtain ⟨h1, h2⟩ := List.append_inj (show slotBytes (some z) ++ flat zs = slotBytes (some z') ++ flat zs' from h)
      (by simp only [slot_length])
    rw [slot_inj h1, flat_inj h2]
theorem flat_chunk : ∀ (zs : List Part) (r : Bytes) (i : ℕ) (h : i < zs.length),
    ((flat zs ++ r).drop (1632 * i)).take 1632 = slotBytes (some zs[i])
  | z :: zs, r, 0, _ => by
    show ((slotBytes (some z) ++ flat zs ++ r).drop 0).take 1632 = _
    rw [List.drop_zero, List.append_assoc, List.take_left' (slot_length z)]; rfl
  | z :: zs, r, i + 1, h => by
    show ((slotBytes (some z) ++ flat zs ++ r).drop _).take 1632 = _
    rw [List.append_assoc, show 1632 * (i + 1) = 1632 + 1632 * i by omega, ← List.drop_drop, List.drop_left' (slot_length z)]
    exact flat_chunk zs r i (by simpa using h)
theorem flatMap_slots (l : List (Option Part)) : l.flatMap slotBytes = flat (l.filterMap id) := by
  induction l with
  | nil => rfl
  | cons o l ih => cases o <;> simp [flat, slotBytes] at * <;> exact ih

theorem exists_spread {α : Type} : ∀ (sh : List Bool) (zs : List α), zs.length = sh.count true →
    ∃ l : List (Option α), l.map Option.isSome = sh ∧ l.filterMap id = zs
  | [], zs, h => ⟨[], rfl, (List.length_eq_zero_iff.1 h).symm⟩
  | false :: sh, zs, h => by
    obtain ⟨l, h1, h2⟩ := exists_spread sh zs (by simpa using h)
    exact ⟨none :: l, by simp [h1], by rw [← h2]; rfl⟩
  | true :: sh, [], h => by simp at h
  | true :: sh, z :: zs, h => by
    obtain ⟨l, h1, h2⟩ := exists_spread sh zs (by simpa using h)
    exact ⟨some z :: l, by simp [h1], by rw [← h2]; rfl⟩
theorem spread_inj {α : Type} : ∀ {l l' : List (Option α)}, l.map Option.isSome = l'.map Option.isSome →
    l.filterMap id = l'.filterMap id → l = l'
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp at h
  | o :: l, o' :: l', h, h' => by
    cases o <;> cases o' <;> simp at h h' ⊢
    · exact spread_inj h h'
    · exact ⟨h'.1, spread_inj h h'.2⟩
theorem length_spread {α : Type} (l : List (Option α)) : (l.filterMap id).length = (l.map Option.isSome).count true := by
  induction l with
  | nil => rfl
  | cons o l ih => cases o <;> simp_all
theorem count_ofFn (p : Fin N → Bool) : (List.ofFn p).count true = #{j | p j} := by
  rw [List.ofFn_eq_map, List.count_eq_countP, List.countP_map, List.countP_eq_length_filter, ← List.toFinset_card_of_nodup
    ((List.nodup_finRange N).filter _)]
  congr 1; ext j; simp

theorem parts_length {tb : table.Table} (hg : Good N tb) {b : Message N}
    (h : ∀ j, (b.1 j).isSome = ((model N tb).entry j).isSome) : ((List.ofFn b.1).filterMap id).length = tb.slots.val := by
  rw [length_spread, List.map_ofFn, count_ofFn, hg.slots]
  simp only [Function.comp, h]
theorem encode_eq (b : Message N) :
    encode b = flat ((List.ofFn b.1).filterMap id) ++ (bytes b.2.1.val ++ bytes b.2.2.val) := by
  rw [encode, flatMap_slots, List.append_assoc]
theorem shows_unique {tb : table.Table} (hg : Good N tb) {x} {b b' : Message N} (h : Shows tb x b) (h' : Shows tb x b') :
    b = b' := by
  have e := h.1.symm.trans h'.1
  rw [encode_eq, encode_eq] at e
  obtain ⟨e1, e2⟩ := List.append_inj e (by rw [flat_length, flat_length, parts_length hg h.2, parts_length hg h'.2])
  obtain ⟨e3, e4⟩ := List.append_inj e2 (by simp)
  refine Prod.ext (List.ofFn_injective (spread_inj ?_ (flat_inj e1)))
    (Prod.ext (Aeneas.Std.Array.ext _ _ (bytes_inj.1 e3)) (Aeneas.Std.Array.ext _ _ (bytes_inj.1 e4)))
  rw [List.map_ofFn, List.map_ofFn]; congr 1; funext j; exact (h.2 j).trans (h'.2 j).symm
theorem exists_shows {tb : table.Table} (hg : Good N tb) {x} (zs : List Part) (w : Word) (v : Long)
    (hz : zs.length = tb.slots.val) (hx : bytes x = flat zs ++ (bytes w.val ++ bytes v.val)) :
    ∃ b : Message N, Shows tb x b ∧ b.2 = (w, v) ∧ (List.ofFn b.1).filterMap id = zs := by
  obtain ⟨l, h1, h2⟩ := exists_spread (List.ofFn fun j => ((model N tb).entry j).isSome) zs (by rw [count_ofFn, hz, hg.slots])
  have hl : l.length = N := by simpa using congrArg List.length h1
  have e : List.ofFn (fun j : Fin N => l[j.val]'(hl ▸ j.2)) = l := by subst hl; simp
  refine ⟨(fun j => l[j.val]'(hl ▸ j.2), w, v), ⟨by rw [encode_eq, e, h2, hx], fun j => ?_⟩, rfl, by rw [e, h2]⟩
  have := congrArg (·[j.val]?) h1
  simpa [hl] using this

/-- Interpolation through the first t members of the ordered list of A. -/
theorem atZero_list (p : Fin N → Bool) (t : ℕ) (x : Fin N → ZMod 3329) (y : Fin N → Value) (g : ℕ → Fin N)
    (ht : t ≤ ((List.finRange N).filter p).length)
    (hg : ∀ i (h : i < ((List.finRange N).filter p).length), g i = ((List.finRange N).filter p)[i]) :
    atZero x (lowest t (univ.filter fun j => p j)) y =
      ∑ j ∈ range t, (∏ i ∈ (range t).erase j, x (g i) / (x (g i) - x (g j))) • y (g j) := by
  set G := (List.finRange N).filter p with hG
  have hs : G.Pairwise (· < ·) := (List.pairwise_lt_finRange N).filter _
  have mono : ∀ i j, j < G.length → i < j → g i < g j := fun i j hj h => by
    rw [hg i (by omega), hg j hj]; exact List.pairwise_iff_getElem.1 hs _ _ _ _ h
  have inj : ∀ i < G.length, ∀ j < G.length, g i = g j → i = j := fun i hi j hj e => by
    rcases lt_trichotomy i j with h | h | h
    exacts [absurd e (mono i j hj h).ne, h, absurd e.symm (mono j i hi h).ne]
  have mem : ∀ a, p a ↔ ∃ i < G.length, g i = a := fun a => by
    rw [show p a = true ↔ a ∈ G by simp [hG], List.mem_iff_getElem]
    exact ⟨fun ⟨i, hi, e⟩ => ⟨i, hi, (hg i hi).trans e⟩, fun ⟨i, hi, e⟩ => ⟨i, hi, (hg i hi).symm.trans e⟩⟩
  have cnt : ∀ j < G.length, #{a ∈ univ.filter fun j => p j | a < g j} = j := fun j hj => by
    have : {a ∈ univ.filter fun j => p j | a < g j} = (range j).image g := by
      ext a
      simp only [mem_filter, mem_univ, true_and, mem_image, mem_range, mem]
      refine ⟨fun ⟨⟨i, hi, e⟩, h⟩ => ⟨i, ?_, e⟩, fun ⟨i, hi, e⟩ => ⟨⟨i, by omega, e⟩, e ▸ mono i j hj hi⟩⟩
      by_contra c
      rcases (not_lt.1 c).eq_or_lt with rfl | c
      exacts [absurd (e ▸ h) (lt_irrefl _), absurd (e ▸ h) (mono j i hi c).not_gt]
    rw [this, card_image_of_injOn fun a ha b hb => inj a (by simp at ha; omega) b (by simp at hb; omega), card_range]
  have low : lowest t (univ.filter fun j => p j) = (range t).image g := by
    ext a
    simp only [lowest, mem_filter, mem_univ, true_and, mem_image, mem_range]
    refine ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨i, hi, e⟩ => ⟨(mem a).2 ⟨i, by omega, e⟩, ?_⟩⟩
    · obtain ⟨i, hi, rfl⟩ := (mem a).1 h1
      exact ⟨i, by have := cnt i hi; simp only [filter_filter] at this h2 ⊢; omega, rfl⟩
    · have := cnt i (by omega); subst e; simp only [filter_filter] at this ⊢; omega
  have hi : Set.InjOn g (range t) := fun a ha b hb => inj a (by simp at ha; omega) b (by simp at hb; omega)
  rw [atZero, low, sum_image hi]
  refine sum_congr rfl fun j hj => ?_
  have : ((range t).image g).erase (g j) = ((range t).erase j).image g := by
    ext a
    simp only [mem_erase, mem_image]
    exact ⟨fun ⟨h, i, hi', e⟩ => ⟨i, ⟨fun c => h (c ▸ e.symm), hi'⟩, e⟩,
      fun ⟨i, ⟨h, hi'⟩, e⟩ => ⟨fun c => h (hi hi' hj (e.trans c)), i, hi', e⟩⟩
  rw [this, prod_image (hi.mono (by simp))]
end Refine.OwnKeys
