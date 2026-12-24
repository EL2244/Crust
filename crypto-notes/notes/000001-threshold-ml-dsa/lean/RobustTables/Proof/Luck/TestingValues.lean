import RobustTables.Proof.Luck.Plan
import SeedEngine.Proof.SharingTools

/-! # The tests of (A2): true points -/
noncomputable section
namespace RobustTables.Luck.Tests
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open Firm
variable {p : Profile} {X : Firm p}

section Points
variable {R : Type} [CommRing R] {π : Points p.Party R} {S H : Finset p.Party} {y y' : p.Party → R} {a v : R}
/-- Points that fit, and agree with a sharing on more than `f` parties, agree with it on all. -/
theorem fits_true (hS : H ⊆ S) (hf : p.f < #H) (h' : π.Shares a Set.univ p.f y' v) (h : Fits π S y) (e : ∀ j ∈ H, y j = y' j) : ∀ j ∈ S, y j = y' j := by
  obtain ⟨v₀, h⟩ := h
  intro j hj
  rw [← h.interpolate_point (P := H) (coe_subset.2 hS) hf hj, ← h'.interpolate_point (P := H) (Set.subset_univ _) hf (Set.mem_univ j)]
  exact sum_congr rfl fun l hl => by rw [e l hl]
theorem value_true (hf : p.f < #S) (h' : π.Shares a Set.univ p.f y' v) (e : ∀ j ∈ S, y j = y' j) : valueAt π a S y = v := by
  rw [← h'.interpolate (P := S) (Set.subset_univ _) hf]
  exact sum_congr rfl fun l hl => by rw [e l hl]
theorem shares_sum {ι : Type} [Fintype ι] (c : ι → R) {y : ι → p.Party → R} {v : ι → R} (h : ∀ i, π.Shares a Set.univ p.f (y i) (v i)) :
    π.Shares a Set.univ p.f (fun j => ∑ i, c i * y i j) (∑ i, c i * v i) := Points.Shares.sum univ fun i _ => (h i).const_mul _
end Points

variable {ε : ℝ} {C' : Finset p.Party} (ok : X.Ok ε) (hC : #C' = p.f) (m : Named X.R) (n : p.Party → X.Keys) (a : Name) (x : Pair) (μ : Vec 5 Fq)
  (k : X.Keys) (w : X.Blend)
include ok hC
theorem shares_key (o : Owner p) : X.R.ptsK.Shares 0 Set.univ p.f (fun j => keyPoints C' n a k j o) (if o ∈ owners a then k o else 0) := by
  unfold keyPoints
  exact Points.Shares.ite _ (hC ▸ Points.shares_fill ok.rings.zero.1 Set.univ C' _ _) (Points.Shares.zero ..)
theorem shares_one (t : Fin 64) : ∃ v, X.R.pts₁.Shares (X.R.slot₁ m.slot) Set.univ p.f (fun j => (sums C' m n a x μ k w j).1 t) v := by
  simp only [sums]
  exact ⟨_, shares_sum (fun i => X.R.up₁ (w.1 t i)) fun i => hC ▸ Points.shares_fill (ok.rings.slots m.slot).2.1 Set.univ C' (x.1 i) (m.x₁ i)⟩
theorem shares_two (t : Fin 64) : ∃ v, X.R.pts₂.Shares (X.R.slot₂ m.slot) Set.univ p.f (fun j => (sums C' m n a x μ k w j).2.1 t) v := by
  simp only [sums]
  exact ⟨_, shares_sum (fun i => X.R.up₂ (w.2.1 t i)) fun i => hC ▸ Points.shares_fill (ok.rings.slots m.slot).2.2 Set.univ C' (x.2 i) (m.x₂ i)⟩
theorem shares_three : ∃ v, X.ptsF.Shares 0 Set.univ p.f (fun j => (sums C' m n a x μ k w j).2.2.1) v := by
  simp only [sums, Named.atZero]
  exact ⟨_, shares_sum w.2.2.1 fun i => Points.Shares.map_add (π' := X.ptsF) (a' := 0) X.emb.toAddMonoidHom (fun _ _ => map_mul X.emb _ _) (fun _ => by simp)
    (hC ▸ Points.shares_fill ok.rings.zero.2.2 Set.univ C' (μ i) (m.μ₀ · i))⟩
theorem shares_four : X.R.ptsK.Shares 0 Set.univ p.f (fun j => (sums C' m n a x μ k w j).2.2.2) (∑ o ∈ owners a, w.2.2.2 o * k o) := by
  refine (Points.Shares.sum univ fun o _ => (shares_key ok hC n a k o).const_mul (w.2.2.2 o)).congr (fun _ _ => rfl) ?_
  simp only [mul_ite, mul_zero]
  rw [sum_ite_mem, univ_inter]
/-- Sums that fit, and are true at more than `f` parties, are true at all. -/
theorem sums_true {S H : Finset p.Party} {y : p.Party → X.Sums} (hS : H ⊆ S) (hf : p.f < #H) (e : ∀ j ∈ H, y j = sums C' m n a x μ k w j)
    (h : (∀ t, Fits X.R.pts₁ S fun j => (y j).1 t) ∧ (∀ t, Fits X.R.pts₂ S fun j => (y j).2.1 t) ∧ (Fits X.ptsF S fun j => (y j).2.2.1) ∧
      Fits X.R.ptsK S fun j => (y j).2.2.2) : ∀ j ∈ S, y j = sums C' m n a x μ k w j := fun j hj => by
  refine Prod.ext (funext fun t => ?_) (Prod.ext (funext fun t => ?_) (Prod.ext ?_ ?_))
  · obtain ⟨v, s⟩ := shares_one ok hC m n a x μ k w t
    exact fits_true hS hf s (h.1 t) (fun l hl => by rw [e l hl]) j hj
  · obtain ⟨v, s⟩ := shares_two ok hC m n a x μ k w t
    exact fits_true hS hf s (h.2.1 t) (fun l hl => by rw [e l hl]) j hj
  · obtain ⟨v, s⟩ := shares_three ok hC m n a x μ k w
    exact fits_true hS hf s h.2.2.1 (fun l hl => by rw [e l hl]) j hj
  · exact fits_true hS hf (shares_four ok hC m n a x μ k w) h.2.2.2 (fun l hl => by rw [e l hl]) j hj
omit hC in
/-- A claim that meets the true sums has the weighted sums of the true values. -/
theorem meets_true {c : X.Claimed} {j : p.Party} (h : c.Meets a m.slot w j (sums C' m n a x μ k w j)) : let t := claimed C' m a x μ k j
    (∀ r, ∑ i, w.1 r i * c.shares.1 i = ∑ i, w.1 r i * t.shares.1 i) ∧ (∀ r, ∑ i, w.2.1 r i * c.shares.2 i = ∑ i, w.2.1 r i * t.shares.2 i) ∧
    ∑ i, w.2.2.1 i * X.emb (c.μ i) = ∑ i, w.2.2.1 i * X.emb (t.μ i) := by
  refine ⟨fun r => (h.1 r).trans ?_, fun r => (h.2.1 r).trans ?_, h.2.2.trans (by simp only [sums, claimed])⟩
  · simp only [sums, claimed, Named.share₁, (ok.panels a).1, mul_sum, map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← ok.rings.linear.1]; congr 1; ring
  · simp only [sums, claimed, Named.share₂, (ok.panels a).2.1, mul_sum, map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← ok.rings.linear.2.2.1]; congr 1; ring
omit ok hC in
theorem owns_left {j : p.Party} (hj : j ∈ members a) : (.inl j : Owner p) ∈ owners a := by simpa [owners] using hj
omit ok hC in
theorem owns_right {j l : p.Party} (hj : j ∈ members a) (hl : l ∈ (members a).erase j) : (.inr s(j, l) : Owner p) ∈ owners a := by
  have := mem_erase.1 hl
  simp only [owners, mem_filter, mem_univ, true_and, Sym2.mk_isDiag_iff, Sym2.mem_iff]
  exact ⟨this.1.symm, by rintro _ (rfl | rfl); exacts [hj, this.2]⟩

end RobustTables.Luck.Tests
