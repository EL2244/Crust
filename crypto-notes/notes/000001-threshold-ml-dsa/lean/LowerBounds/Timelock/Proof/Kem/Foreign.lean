import LowerBounds.Timelock.Proof.Kem.Sparse2
/-! Each view that becomes open adds a foreign key. -/

namespace LowerBounds.Timelock

open Finset
open scoped Classical

variable {K Pb : Type*} [Fintype K] [DecidableEq K] [Fintype Pb] [DecidableEq Pb] [Nonempty Pb]

def Xv (auth : ℕ → Finset Pb → Prop) (Rec : ℕ → (K → Pb) → Finset K) (L : ℕ → (K → Pb) → Finset Pb)
    (Γ : K → Pb) (v : ℕ) : Prop :=
  auth v ((Rec v Γ).image Γ ∩ L v Γ) ∧ ¬ auth v ((Rec (v - 1) Γ).image Γ ∩ L v Γ)

theorem xs_le_foreign (A : Tree K Pb (List Pb)) (auth : ℕ → Finset Pb → Prop)
    (hmono : ∀ v s t, s ⊆ t → auth v s → auth v t)
    (Rec : ℕ → (K → Pb) → Finset K) (L : ℕ → (K → Pb) → Finset Pb) (R : ℕ) (Γ : K → Pb)
    (hrec : ∀ v w, v ≤ w → Rec v Γ ⊆ Rec w Γ) (hrec0 : Rec 0 Γ = (Tree.calls Γ A).toFinset)
    (hL : ∀ v, L v Γ ⊆ (Tree.run Γ A).toFinset) :
    ((Finset.Icc 1 R).filter fun v => Xv auth Rec L Γ v).card ≤ (foreign A Γ).card := by
  have hnew : ∀ v ∈ (Finset.Icc 1 R).filter (fun v => Xv auth Rec L Γ v),
      ∃ y ∈ L v Γ, y ∈ (Rec v Γ).image Γ ∧ y ∉ (Rec (v - 1) Γ).image Γ := by
    intro v hv
    obtain ⟨h1, h2⟩ := (mem_filter.1 hv).2
    by_contra hc; push Not at hc
    apply h2; refine hmono v _ _ (fun y hy => ?_) h1
    obtain ⟨hy1, hy2⟩ := mem_inter.1 hy
    exact mem_inter.2 ⟨hc y hy2 hy1, hy2⟩
  choose! yv hyL hyR hyN using hnew
  refine card_le_card_of_injOn yv (fun v hv => ?_) ?_
  · obtain ⟨x, hx, hxe⟩ := mem_image.1 (hyR v hv)
    refine mem_filter.2 ⟨hL v (hyL v hv), x, hxe, fun hq => hyN v hv ?_⟩
    have : x ∈ Rec 0 Γ := by rw [hrec0]; exact List.mem_toFinset.2 hq
    exact mem_image.2 ⟨x, hrec 0 (v - 1) (Nat.zero_le _) this, hxe⟩
  · intro v hv w hw he
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · apply hyN w hw
      rw [← he]
      exact image_subset_image (hrec v (w - 1) (by omega)) (hyR v hv)
    · apply hyN v hv
      rw [he]
      exact image_subset_image (hrec w (v - 1) (by omega)) (hyR w hw)

theorem mean_foreign (F : (K → Pb) → ℕ) (u r : ℕ) (hr : 1 ≤ r) (hF : ∀ Γ, F Γ ≤ u) :
    (∑ Γ : K → Pb, (F Γ : ℝ)) / Fintype.card (K → Pb) ≤
      (r - 1) + u * (((univ.filter fun Γ : K → Pb => r ≤ F Γ).card : ℝ) / Fintype.card (K → Pb)) := by
  have hC : (0 : ℝ) < Fintype.card (K → Pb) := by exact_mod_cast Fintype.card_pos
  have hpt : ∀ Γ, (F Γ : ℝ) ≤ (r - 1) + u * (if r ≤ F Γ then 1 else 0) := by
    intro Γ
    split_ifs with h
    · have : (F Γ : ℝ) ≤ u := by exact_mod_cast hF Γ
      have : (1 : ℝ) ≤ r := by exact_mod_cast hr
      linarith
    · push Not at h
      have : (F Γ : ℝ) + 1 ≤ r := by exact_mod_cast h
      linarith
  have hs := sum_le_sum fun Γ (_ : Γ ∈ (univ : Finset (K → Pb))) => hpt Γ
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at hs
  simp only [sum_boole, Nat.cast_id] at hs
  rw [div_le_iff₀ hC]
  have : (u : ℝ) * (((univ.filter fun Γ : K → Pb => r ≤ F Γ).card : ℝ) / Fintype.card (K → Pb)) *
      Fintype.card (K → Pb) = u * ((univ.filter fun Γ : K → Pb => r ≤ F Γ).card : ℝ) := by field_simp
  rw [add_mul, this]; linarith

end LowerBounds.Timelock
