import Common.LowBits.Proof.Plan
/-! # A cone with a nonzero point holds a direction that few of its rows determine -/
noncomputable section
namespace Common.LowBits
open Classical Finset Module
open scoped BigOperators Matrix
variable {κ : Type}

/-- A nonzero vector orthogonal to the set `S`, if there is one. It depends on `S` alone. -/
def normalTo (S : Set (Fin 256 → ℝ)) : Fin 256 → ℝ := epsilon fun ν => ν ≠ 0 ∧ ∀ v ∈ S, v ⬝ᵥ ν = 0
/-- The vector `δ` breaks no constraint. -/
def InCone (a : κ → Fin 256 → ℝ) (up down : κ → Prop) (δ : Fin 256 → ℝ) : Prop :=
  ∀ k, ¬ ((up k ∧ a k ⬝ᵥ δ < 0) ∨ (down k ∧ 0 < a k ⬝ᵥ δ))

/-- Vectors orthogonal to a nonzero vector span what at most 255 of them span. -/
theorem exists_spanning (a : κ → Fin 256 → ℝ) (Z : Set κ) {δ : Fin 256 → ℝ} (hδ : δ ≠ 0) (hZ : ∀ k ∈ Z, a k ⬝ᵥ δ = 0) :
    ∃ S : Finset κ, #S ≤ 255 ∧ (∀ k ∈ S, k ∈ Z) ∧ ∀ ν, (∀ k ∈ S, a k ⬝ᵥ ν = 0) → ∀ k ∈ Z, a k ⬝ᵥ ν = 0 := by
  obtain ⟨b, hb, hspan, hli⟩ := exists_linearIndependent ℝ (a '' Z)
  have hfin : b.Finite := hli.set_finite_of_isNoetherian
  have orth (ν : Fin 256 → ℝ) (h : ∀ v ∈ b, v ⬝ᵥ ν = 0) :
      Submodule.span ℝ b ≤ LinearMap.ker ((dotProductBilin ℝ ℝ).flip ν) :=
    Submodule.span_le.2 fun v hv => by simpa using h v hv
  have hcard : #hfin.toFinset ≤ 255 := by
    have := hfin.fintype
    have h1 := finrank_span_set_eq_card hli
    have h2 := Submodule.finrank_mono (orth δ fun v hv => by obtain ⟨k, hk, rfl⟩ := hb hv; exact hZ k hk)
    have h3 : LinearMap.ker ((dotProductBilin ℝ ℝ).flip δ) < ⊤ := lt_top_iff_ne_top.2 fun h => by
      have : δ ∈ LinearMap.ker ((dotProductBilin ℝ ℝ).flip δ) := h ▸ Submodule.mem_top
      exact hδ (dotProduct_self_eq_zero.1 (by simpa using this))
    have h4 := Submodule.finrank_lt h3.ne
    rw [finrank_fin_fun] at h4
    have h5 : hfin.toFinset = b.toFinset := by ext; simp
    rw [h5]
    omega
  choose g hg using fun v : hfin.toFinset => hb (hfin.mem_toFinset.1 v.2)
  refine ⟨univ.image g, card_image_le.trans (by simpa using hcard), fun k hk => ?_, fun ν hν k hk => ?_⟩
  · obtain ⟨v, -, rfl⟩ := mem_image.1 hk
    exact (hg v).1
  · have := orth ν fun v hv => by
      have := hν _ (mem_image_of_mem g (mem_univ ⟨v, hfin.mem_toFinset.2 hv⟩))
      rwa [(hg _).2] at this
    rw [hspan] at this
    simpa using this (Submodule.subset_span ⟨k, hk, rfl⟩)

theorem InCone.smul {a : κ → Fin 256 → ℝ} {up down : κ → Prop} {δ : Fin 256 → ℝ} (h : InCone a up down δ) {t : ℝ}
    (ht : 0 ≤ t) : InCone a up down (t • δ) := fun k hk => by
  rw [dotProduct_smul, smul_eq_mul] at hk
  refine h k (hk.imp (fun x => ⟨x.1, ?_⟩) fun x => ⟨x.1, ?_⟩)
  · by_contra c
    exact (mul_nonneg ht (not_lt.1 c)).not_gt x.2
  · by_contra c
    exact (mul_nonpos_of_nonneg_of_nonpos ht (not_lt.1 c)).not_gt x.2

theorem exists_ray [Fintype κ] (a : κ → Fin 256 → ℝ) (up down : κ → Prop) (h : ∃ δ ≠ 0, InCone a up down δ) :
    ∃ S : Finset κ, #S ≤ 255 ∧ normalTo (a '' S) ≠ 0 ∧
      (InCone a up down (normalTo (a '' S)) ∨ InCone a up down (-normalTo (a '' S))) := by
  let loose (δ : Fin 256 → ℝ) : Finset κ := {k | (up k ∨ down k) ∧ a k ⬝ᵥ δ ≠ 0}
  obtain ⟨δ, ⟨hδ, hc⟩, hmin⟩ := (measure fun δ => #(loose δ)).wf.has_min {δ | δ ≠ 0 ∧ InCone a up down δ} h
  obtain ⟨S, hS, hSZ, hspan⟩ := exists_spanning a {k | (up k ∨ down k) ∧ a k ⬝ᵥ δ = 0} hδ fun k hk => hk.2
  obtain ⟨hν, hν'⟩ : normalTo (a '' S) ≠ 0 ∧ ∀ v ∈ a '' S, v ⬝ᵥ normalTo (a '' S) = 0 :=
    epsilon_spec (p := fun ν => ν ≠ 0 ∧ ∀ v ∈ a '' S, v ⬝ᵥ ν = 0)
      ⟨δ, hδ, by rintro _ ⟨k, hk, rfl⟩; exact (hSZ k hk).2⟩
  refine ⟨S, hS, hν, ?_⟩
  generalize normalTo (a '' S) = ν at hν hν'
  have tight : ∀ k, up k ∨ down k → a k ⬝ᵥ δ = 0 → a k ⬝ᵥ ν = 0 := fun k h1 h2 =>
    hspan ν (fun k hk => hν' _ ⟨k, hk, rfl⟩) k ⟨h1, h2⟩
  rcases (loose δ).eq_empty_or_nonempty with he | hne
  · refine .inl fun k hk => ?_
    have act : up k ∨ down k := hk.imp And.left And.left
    have : a k ⬝ᵥ δ = 0 := by
      by_contra c
      exact (eq_empty_iff_forall_notMem.1 he) k (mem_filter.2 ⟨mem_univ _, act, c⟩)
    rw [tight k act this] at hk
    simp at hk
  obtain ⟨m, hm, hle⟩ := exists_min_image (loose δ) (fun k => a k ⬝ᵥ ν / a k ⬝ᵥ δ) hne
  set t := a m ⬝ᵥ ν / a m ⬝ᵥ δ with ht
  have val (k : κ) (act : up k ∨ down k) : ∃ x, 0 ≤ x ∧ a k ⬝ᵥ (ν - t • δ) = x * a k ⬝ᵥ δ := by
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
    by_cases c : a k ⬝ᵥ δ = 0
    · exact ⟨0, le_rfl, by rw [tight k act c, c]; ring⟩
    · exact ⟨a k ⬝ᵥ ν / a k ⬝ᵥ δ - t, sub_nonneg.2 (hle k (mem_filter.2 ⟨mem_univ _, act, c⟩)), by field_simp⟩
  have par : ν = t • δ := by
    by_contra c
    refine hmin (ν - t • δ) ⟨sub_ne_zero.2 c, fun k hk => ?_⟩ (card_lt_card ⟨fun k hk => ?_, fun hs => ?_⟩)
    · obtain ⟨x, hx, e⟩ := val k (hk.imp And.left And.left)
      rw [e, ← smul_eq_mul, ← dotProduct_smul] at hk
      exact hc.smul hx k hk
    · obtain ⟨act, hk⟩ := (mem_filter.1 hk).2
      obtain ⟨x, -, e⟩ := val k act
      exact mem_filter.2 ⟨mem_univ _, act, fun z => hk (by rw [e, z, mul_zero])⟩
    · refine (mem_filter.1 (hs hm)).2.2 ?_
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, ht, div_mul_cancel₀ _ (mem_filter.1 hm).2.2, sub_self]
  rcases le_total 0 t with h0 | h0
  · exact .inl (par ▸ hc.smul h0)
  · refine .inr ?_
    rw [par, ← neg_smul]
    exact hc.smul (neg_nonneg.2 h0)

/-- A small set is the list of values of a short table. -/
theorem exists_table (S : Finset κ) {n : ℕ} (h : #S ≤ n) :
    ∃ f : Fin n → Option κ, ∀ k, k ∈ S ↔ ∃ i, f i = some k := by
  refine ⟨fun i => S.toList[i.val]?, fun k => ?_⟩
  rw [← mem_toList, List.mem_iff_getElem?]
  constructor
  · rintro ⟨i, hi⟩
    have := (List.getElem?_eq_some_iff.1 hi).1
    rw [length_toList] at this
    exact ⟨⟨i, by omega⟩, hi⟩
  · exact fun ⟨i, hi⟩ => ⟨i, hi⟩
end Common.LowBits
