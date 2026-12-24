import Obstacles.Lemmas.Statement
/-! Counting over quorums, and the thresholds for opening, correcting and hiding values on a polynomial. -/
noncomputable section
namespace Obstacles.Lemmas
open Finset Polynomial

theorem omittedForcesForged_holds : OmittedForcesForged := by
  intro ι _ S V C T hS hV
  have h1 : (S \ (V ∪ C)).card + (S ∩ (V ∪ C)).card = S.card := card_sdiff_add_card_inter _ _
  have hd : Disjoint (S ∩ (V ∪ C)) (C \ S) := by
    rw [disjoint_left]; intro x hx hx'; exact (mem_sdiff.1 hx').2 (mem_inter.1 hx).1
  have hsub : S ∩ (V ∪ C) ∪ C \ S ⊆ V ∪ C :=
    union_subset inter_subset_right (sdiff_subset.trans subset_union_right)
  have h2 := card_le_card hsub
  rw [card_union_of_disjoint hd] at h2
  omega

theorem erasedMeetsQuorum_holds : ErasedMeetsQuorum := by
  intro ι _ _ E Q f hE hQ
  have h1 := card_union_add_card_inter E Q
  have h2 : (E ∪ Q).card ≤ Fintype.card ι := card_le_univ _
  exact card_pos.1 (by omega)

variable {F : Type} [Field F]

/-- Two polynomials of degree at most `D` that agree on more than `D` points are equal. -/
theorem eq_of_agree {p q : F[X]} {D : ℕ} (s : Finset F) (hp : p.natDegree ≤ D) (hq : q.natDegree ≤ D)
    (hs : D + 1 ≤ s.card) (h : ∀ x ∈ s, p.eval x = q.eval x) : p = q := by
  have hd : (p - q).natDegree ≤ D := (natDegree_sub_le _ _).trans (max_le hp hq)
  have : p - q = 0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ s (fun x hx => by simp [h x hx]) (by omega)
  exact sub_eq_zero.1 this

/-- The polynomial that vanishes exactly on `s`. -/
def vanish (s : Finset F) : F[X] := ∏ x ∈ s, (X - C x)

theorem vanish_deg (s : Finset F) : (vanish s).natDegree = s.card := by
  rw [vanish, natDegree_prod_of_monic _ _ fun x _ => monic_X_sub_C x]; simp

theorem vanish_eval (s : Finset F) (a : F) : (vanish s).eval a = 0 ↔ a ∈ s := by
  simp [vanish, eval_prod, prod_eq_zero_iff, sub_eq_zero]

theorem corrected_iff (pts : Finset F) (D e : ℕ) (a : F) (ha : a ∉ pts) :
    Corrected pts D e a ↔ D + 2 * e + 1 ≤ pts.card := by
  classical
  constructor
  · intro h
    by_contra hlt
    obtain ⟨Z, hZ, hZc⟩ := exists_subset_card_eq (s := pts) (n := min D pts.card) (min_le_right _ _)
    obtain ⟨U, hU, hUc⟩ := exists_subset_card_eq (s := pts \ Z) (n := min e (pts \ Z).card) (min_le_right _ _)
    have hc : (pts \ Z).card = pts.card - Z.card := card_sdiff_of_subset hZ
    have hc2 : ((pts \ Z) \ U).card = (pts \ Z).card - U.card := card_sdiff_of_subset hU
    have key := h 0 (vanish Z) (fun x => if x ∈ U then (vanish Z).eval x else 0) (by simp)
      (by rw [vanish_deg]; omega)
      (le_trans (card_le_card (t := U) fun x hx => by
        by_contra hn; simp [hn] at hx) (by omega))
      (le_trans (card_le_card (t := (pts \ Z) \ U) fun x hx => by
        have hx' := mem_filter.1 hx
        by_cases hn : x ∈ U
        · simp [hn] at hx'
        · simp only [hn, if_false] at hx'
          exact mem_sdiff.2 ⟨mem_sdiff.2 ⟨hx'.1, fun hz => hx'.2 ((vanish_eval Z x).2 hz)⟩, hn⟩) (by omega))
    exact ha (hZ ((vanish_eval Z a).1 (by simpa using key.symm)))
  · intro hle p q w hp hq h1 h2
    have hsub : pts ⊆ (pts.filter fun x => p.eval x = q.eval x) ∪
        ((pts.filter fun x => p.eval x ≠ w x) ∪ pts.filter fun x => q.eval x ≠ w x) := by
      intro x hx
      by_cases hp' : p.eval x = w x <;> by_cases hq' : q.eval x = w x <;> simp [hx, hp', hq']
    have h3 := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
    have h1' : (pts.filter fun x => p.eval x ≠ w x).card ≤ e := by convert h1
    have h2' : (pts.filter fun x => q.eval x ≠ w x).card ≤ e := by convert h2
    rw [eq_of_agree (pts.filter fun x => p.eval x = q.eval x) hp hq (by omega) fun x hx => (mem_filter.1 hx).2]

theorem determined_iff (pts : Finset F) (D : ℕ) (a : F) (ha : a ∉ pts) : Determined pts D a ↔ D + 1 ≤ pts.card := by
  constructor
  · intro h
    by_contra hlt
    have key := h 0 (vanish pts) (by simp) (by rw [vanish_deg]; omega) fun x hx => by
      simp [(vanish_eval pts x).2 hx]
    exact ha ((vanish_eval pts a).1 (by simpa using key.symm))
  · intro hle p q hp hq h
    rw [eq_of_agree pts hp hq hle h]

theorem private_iff (pts slots : Finset F) (d : ℕ) (a : F) (hd : Disjoint pts slots) (ha : a ∈ slots) :
    Private pts slots d ↔ pts.card + slots.card ≤ d + 1 := by
  classical
  constructor
  · intro h
    by_contra hlt
    obtain ⟨q, hq, h1, h2⟩ := h 0 (fun x => if x = a then 1 else 0) (by simp)
    have hdis : Disjoint pts (slots.erase a) := hd.mono_right (erase_subset _ _)
    have hc : (pts ∪ slots.erase a).card = pts.card + (slots.card - 1) := by
      rw [card_union_of_disjoint hdis, card_erase_of_mem ha]
    have hpos : 0 < slots.card := card_pos.2 ⟨a, ha⟩
    have : q = 0 := eq_of_agree (D := d) (pts ∪ slots.erase a) hq (by simp) (by omega) fun x hx => by
      rcases mem_union.1 hx with hx | hx
      · exact h1 x hx
      · rw [h2 x (mem_of_mem_erase hx)]; simp [ne_of_mem_erase hx]
    have h3 := h2 a ha
    simp [this] at h3
  · intro hle p s _
    let g : F → F := fun x => if x ∈ slots then s x else p.eval x
    have hinj : Set.InjOn (id : F → F) (pts ∪ slots : Finset F) := fun _ _ _ _ h => h
    refine ⟨Lagrange.interpolate (pts ∪ slots) id g, ?_, fun x hx => ?_, fun x hx => ?_⟩
    · have h1 := Lagrange.degree_interpolate_lt g hinj
      rw [card_union_of_disjoint hd] at h1
      by_cases h0 : Lagrange.interpolate (pts ∪ slots) id g = 0
      · simp [h0]
      · have := (natDegree_lt_iff_degree_lt h0).2 h1
        omega
    · have := Lagrange.eval_interpolate_at_node g hinj (mem_union_left slots hx)
      simpa [g, disjoint_left.1 hd hx] using this
    · have := Lagrange.eval_interpolate_at_node g hinj (mem_union_right pts hx)
      simpa [g, hx] using this

theorem thresholds_holds : Thresholds := fun _ _ pts slots D e a hd ha =>
  have hn : a ∉ pts := fun h => disjoint_left.1 hd h ha
  ⟨determined_iff pts D a hn, corrected_iff pts D e a hn, private_iff pts slots D a hd ha⟩

theorem packing_holds : Packing := by
  intro F _ pts slots d f a hd ha hf hp
  have hn : a ∉ pts := fun h => disjoint_left.1 hd h ha
  obtain ⟨C, hC, hCc⟩ := exists_subset_card_eq (s := pts) (n := f) hf
  have h0 := (private_iff C slots d a (hd.mono_left hC) ha).1 (hp C hC hCc)
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := (determined_iff pts _ a hn).1 h; omega
  · obtain ⟨L, hL, hLc⟩ := exists_subset_card_eq (s := pts) (n := pts.card - f) (Nat.sub_le _ _)
    have := (determined_iff L _ a fun h' => hn (hL h')).1 (h L hL (by omega)); omega
  · have := (corrected_iff pts _ f a hn).1 h; omega

end Obstacles.Lemmas
