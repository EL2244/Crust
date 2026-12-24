import Refine.Freshet.Proof.Finalization.ChoicesMore
/-! # Some choice erases false points alone -/
noncomputable section
namespace Refine.Freshet.Found
open Spec Classical

theorem card_choices (g a m : ℕ) : (choices g a m).length = (m - a).choose g := by
  induction g generalizing a with
  | zero => simp [choices]
  | succ g ih =>
    have : ∀ d a, m - a = d → (choices (g + 1) a m).length = d.choose (g + 1) := by
      intro d
      induction d with
      | zero => intro a h; rw [choices_end (by omega)]; simp
      | succ d hd =>
        intro a h
        rw [choices_step (by omega), List.length_append, List.length_map, hd (a + 1) (by omega), ih, Nat.choose_succ_succ,
          show m - (a + 1) = d by omega]
    exact this _ a rfl

theorem mem_choices {m : ℕ} : ∀ {c : List ℕ} {a : ℕ}, c.Pairwise (· < ·) → (∀ j ∈ c, a ≤ j ∧ j < m) → c ∈ choices c.length a m
  | [], _, _, _ => by simp [choices]
  | b :: l, a, h, hb => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    have := hb b (by simp)
    simp only [List.length_cons, choices, List.mem_flatMap, List.mem_map, List.mem_range'_1]
    exact ⟨b, by omega, l, mem_choices h2 fun j hj => ⟨h1 j hj, (hb j (by simp [hj])).2⟩, rfl⟩

/-- The stride meets each place, since it is a prime above m. -/
theorem stride {g m k : ℕ} (hm : m ≤ 128) (hk : k < m.choose g) : ∃ u < m.choose g, u * 10007 % m.choose g = k := by
  have prime : Nat.Prime 10007 := by norm_num
  have hg : g ≤ m := not_lt.1 fun c => by simp [Nat.choose_eq_zero_of_lt c] at hk
  have co : Nat.Coprime 10007 (m.choose g) := (Nat.Prime.coprime_iff_not_dvd prime).2 fun c => by
    have : 10007 ∣ m.factorial := Nat.choose_mul_factorial_mul_factorial hg ▸ (c.mul_right _).mul_right _
    have := prime.dvd_factorial.1 this
    omega
  obtain ⟨u, hu, e⟩ := Nat.exists_mul_mod_eq_of_coprime k co (by omega)
  exact ⟨u, hu, by rw [mul_comm, e, Nat.mod_eq_of_lt hk]⟩

theorem card_range (n : ℕ) {p : ℕ → Prop} [DecidablePred p] (b : ℕ → Bool) (h : ∀ k, p k ↔ b k) :
    ((Finset.range n).filter p).card = ((List.range n).filter b).length := by
  simp only [Finset.card, Finset.filter_val, Finset.range_val, Multiset.range, Multiset.filter_coe, Multiset.coe_card]
  congr 2; ext k; simp [h]

/-- If at most o points are bad, one of the choices leaves all points but g, and at most o - g bad ones. -/
theorem exists_choice (P : List ℕ) (bad : ℕ → Bool) {o g groups : ℕ} (hg : 0 < g) (hgr : 0 < groups)
    (hb : (P.filter bad).length ≤ o) (ho : o ≤ P.length) (hp : groups * (g - 1) < o) :
    ∃ r < groups, ∃ c ∈ choices g 0 ((P.length + groups - 1) / groups), (without P c r groups).Sublist P ∧
      (without P c r groups).length + g = P.length ∧ ((without P c r groups).filter bad).length + g ≤ o := by
  have eP : (List.range P.length).map (P[·]!) = P := List.ext_getElem (by simp) fun i h _ => by simp at h; simp [h]
  let B := (Finset.range P.length).filter fun k => bad P[k]!
  have cB : B.card ≤ o := by
    refine le_trans (le_of_eq ?_) hb
    conv_rhs => rw [← eP, List.filter_map, List.length_map]
    exact card_range _ _ fun _ => Iff.rfl
  obtain ⟨D, hBD, hD, cD⟩ := Finset.exists_subsuperset_card_eq (Finset.filter_subset _ _ : B ⊆ _) cB (by simpa using ho)
  obtain ⟨r, hr, many⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to (s := D) (t := Finset.range groups)
    (f := (· % groups)) (n := g - 1) (fun a _ => Finset.mem_range.2 (Nat.mod_lt _ hgr)) (by simpa [cD] using hp)
  obtain ⟨E, hE, cE⟩ := Finset.exists_subset_card_eq (n := g) (show g ≤ (D.filter (· % groups = r)).card by omega)
  have inE (k) (hk : k ∈ E) : k ∈ D ∧ k < P.length ∧ r + groups * (k / groups) = k := by
    obtain ⟨a, b⟩ := Finset.mem_filter.1 (hE hk)
    exact ⟨a, Finset.mem_range.1 (hD a), by rw [← b]; exact Nat.mod_add_div _ _⟩
  let c := (E.image (· / groups)).sort
  have inc (j) : j ∈ c ↔ ∃ k ∈ E, k / groups = j := by simp [c]
  have lc : c.length = g := by
    rw [Finset.length_sort, Finset.card_image_of_injOn fun a ha b hb e => ?_, cE]
    rw [← (inE a ha).2.2, ← (inE b hb).2.2, show a / groups = b / groups from e]
  have test (k) : (∀ j ∈ c, k ≠ r + groups * j) ↔ k ∉ E := by
    refine ⟨fun h hk => h _ ((inc _).2 ⟨k, hk, rfl⟩) (inE k hk).2.2.symm, fun h j hj e => ?_⟩
    obtain ⟨l, hl, rfl⟩ := (inc j).1 hj
    exact h (by rw [e, (inE l hl).2.2]; exact hl)
  have ew : without P c r groups = ((List.range P.length).filter (· ∉ E)).map (P[·]!) := by
    rw [without, if_pos fun j hj => ?_]
    · simp only [test]
    · obtain ⟨l, hl, rfl⟩ := (inc j).1 hj
      rw [(inE l hl).2.2]; exact (inE l hl).2.1
  refine ⟨r, Finset.mem_range.1 hr, c, lc ▸ mem_choices (Finset.sortedLT_sort _).pairwise fun j hj => ⟨Nat.zero_le _, ?_⟩, ?_, ?_, ?_⟩
  · obtain ⟨l, hl, rfl⟩ := (inc j).1 hj
    have := (inE l hl).2.1
    refine Nat.lt_of_lt_of_le (Nat.lt_succ_self _) ?_
    rw [Nat.succ_eq_add_one, ← Nat.add_div_right _ hgr]
    exact Nat.div_le_div_right (by omega)
  · rw [ew]
    conv_rhs => rw [← eP]
    exact List.filter_sublist.map _
  · have : ((List.range P.length).filter (· ∉ E)).length = (Finset.range P.length \ E).card := by
      rw [Finset.sdiff_eq_filter]; rfl
    rw [ew, List.length_map, this, ← cE, Finset.card_sdiff_add_card_eq_card fun k hk => Finset.mem_range.2 (inE k hk).2.1,
      Finset.card_range]
  · have : (((List.range P.length).filter (· ∉ E)).filter (bad ∘ (P[·]!))).length = (B \ E).card := by
      rw [Finset.sdiff_eq_filter, List.filter_filter, Finset.filter_filter]
      exact (card_range _ _ fun _ => by simp).symm
    rw [ew, List.filter_map, List.length_map, this, ← cD, ← cE,
      ← Finset.card_sdiff_add_card_eq_card (s := E) (t := D) fun k hk => (inE k hk).1]
    exact Nat.add_le_add_right (Finset.card_le_card (Finset.sdiff_subset_sdiff hBD subset_rfl)) _

end Refine.Freshet.Found
