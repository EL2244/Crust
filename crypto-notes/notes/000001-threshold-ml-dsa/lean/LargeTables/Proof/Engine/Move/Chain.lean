import LargeTables.Proof.Rings.Wide
import LargeTables.Proof.Engine.Values
import SeedEngine.Proof.CheckRing

/-! # Ideals of the check ring -/
noncomputable section
namespace LargeTables
open Finset Function Classical Common SeedEngine IsLocalRing
open scoped ENNReal TensorProduct
namespace Kind
variable {H σ : Type} (k : Kind H σ)
theorem p_small : ¬ IsUnit (k.p : k.Λ) := (k.small _).2 dvd_rfl
theorem one_sub_unit (y : k.Λ) : IsUnit (1 - k.p * y) :=
  (isUnit_or_isUnit_one_sub_self (k.p * y : k.Λ)).resolve_left fun h => k.p_small (isUnit_of_mul_isUnit_left h)
theorem p_nil : ∃ a, (k.p : k.Λ) ^ a = 0 := by
  obtain ⟨a, b, ne, e⟩ := Finite.exists_ne_map_eq_of_infinite fun n : ℕ => (k.p : k.Λ) ^ n
  wlog lt : a < b generalizing a b
  · exact this b a ne.symm e.symm (by omega)
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt lt
  refine ⟨a, (k.one_sub_unit (k.p ^ c)).mul_left_eq_zero.1 ?_⟩
  linear_combination e
/-- Each ideal has a generator. -/
theorem principal (I : Ideal k.Λ) : ∃ g, Ideal.span {g} = I := by
  have ex : ∃ a, (k.p : k.Λ) ^ a ∈ I := let ⟨a, h⟩ := k.p_nil; ⟨a, h ▸ I.zero_mem⟩
  refine ⟨k.p ^ Nat.find ex, le_antisymm ((Ideal.span_singleton_le_iff_mem _).2 (Nat.find_spec ex)) fun x hx => Ideal.mem_span_singleton.2 ?_⟩
  have all (j : ℕ) (hj : j ≤ Nat.find ex) : (k.p : k.Λ) ^ j ∣ x := by
    induction j with
    | zero => simp
    | succ j ih =>
      obtain ⟨y, rfl⟩ := ih (by omega)
      have : ¬ IsUnit y := fun u => Nat.find_min ex (show j < Nat.find ex by omega) ((Ideal.mul_unit_mem_iff_mem I u).1 hx)
      rw [pow_succ]; exact mul_dvd_mul_left _ ((k.small y).1 this)
  exact all _ le_rfl
/-- Ideals are ordered. -/
theorem le_or_le (I J : Ideal k.Λ) : I ≤ J ∨ J ≤ I := by
  obtain ⟨g, rfl⟩ := k.principal I
  obtain ⟨h, rfl⟩ := k.principal J
  obtain ⟨e, he⟩ := k.principal (Ideal.span {g} ⊔ Ideal.span {h})
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 (he ▸ Ideal.mem_sup_left (Ideal.mem_span_singleton_self g) : g ∈ Ideal.span {e})
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 (he ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self h) : h ∈ Ideal.span {e})
  by_cases ua : IsUnit a
  · exact .inr ((Ideal.span_singleton_le_span_singleton).2 (ha ▸ hb ▸ (ua.mul_left_dvd.2 (dvd_mul_left e b))))
  by_cases ub : IsUnit b
  · exact .inl ((Ideal.span_singleton_le_span_singleton).2 (ha ▸ hb ▸ (ub.mul_left_dvd.2 (dvd_mul_left e a))))
  obtain ⟨a', rfl⟩ := (k.small a).1 ua
  obtain ⟨b', rfl⟩ := (k.small b).1 ub
  obtain ⟨x, hx, y, hy, s⟩ := Submodule.mem_sup.1 (he ▸ Ideal.mem_span_singleton_self e : e ∈ Ideal.span {g} ⊔ Ideal.span {h})
  obtain ⟨x', rfl⟩ := Ideal.mem_span_singleton'.1 hx
  obtain ⟨y', rfl⟩ := Ideal.mem_span_singleton'.1 hy
  have e0 : e = 0 := (k.one_sub_unit (x' * a' + y' * b')).mul_right_eq_zero.1 (by rw [← ha, ← hb] at s; linear_combination -s)
  left; rw [← ha, e0, mul_zero]; simp
/-- The multiples of p g. -/
def Under (g x : k.Λ) : Prop := ∃ y, x = k.p * g * y
variable {k}
theorem under_of_not_mem {g x : k.Λ} {J : Ideal k.Λ} (le : J ≤ Ideal.span {g}) (hg : g ∉ J) (hx : x ∈ J) : k.Under g x := by
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 (le hx)
  obtain ⟨z, rfl⟩ := (k.small y).1 fun u => hg ((Ideal.unit_mul_mem_iff_mem J u).1 hx)
  exact ⟨z, by ring⟩
theorem Under.self {g : k.Λ} (h : k.Under g g) : g = 0 := by
  obtain ⟨y, e⟩ := h
  exact (k.one_sub_unit y).mul_right_eq_zero.1 (by linear_combination e)
/-- The ideal of all multiples of p g. -/
theorem under_iff {g x : k.Λ} : k.Under g x ↔ x ∈ Ideal.span {(k.p : k.Λ) * g} := by
  rw [Ideal.mem_span_singleton']; exact ⟨fun ⟨y, e⟩ => ⟨y, by rw [e]; ring⟩, fun ⟨y, e⟩ => ⟨y, by rw [← e]; ring⟩⟩
/-- A line through multiples of g, along a generator, meets the multiples of p g in one residue class. -/
theorem under_rare {g x₀ x₁ : k.Λ} (h : ¬ k.Under g x₁) :
    mean (unif k.Λ) (fun u => ind (k.Under g (x₀ + u * x₁))) ≤ 1 / (residues k.Λ : ℝ≥0∞) := by
  by_cases ex : ∃ u, k.Under g (x₀ + u * x₁)
  swap
  · exact (mean_le _ fun u _ => (ind_neg fun c => ex ⟨u, c⟩).le).trans zero_le'
  obtain ⟨u₀, y₀, e₀⟩ := ex
  refine (mean_ind_mono _ (E' := fun u => residue k.Λ u ∈ ({residue k.Λ u₀} : Set _)) fun u _ ⟨y, e⟩ => ?_).trans
    (by simpa using Proof.Check.mean_residue_mem {residue k.Λ u₀} 1 (by simp))
  by_contra c
  obtain ⟨w, hw⟩ := (Proof.Check.isUnit_sub_iff u u₀).2 c
  exact h ⟨(w⁻¹ : k.Λˣ) * (y - y₀), by
    have : (w : k.Λ) * x₁ = k.p * g * (y - y₀) := by rw [hw]; linear_combination e - e₀
    rw [mul_left_comm, ← this, ← mul_assoc, Units.inv_mul, one_mul]⟩
end Kind

namespace Setting
variable {G : Setting} {ρ : G.Rg} {ι : Type}
theorem span_gen (I : Ideal (G.Λ ρ)) : Ideal.span {gen I} = I := epsilon_spec ((G.kind ρ).principal I)
theorem gen_mem (I : Ideal (G.Λ ρ)) : gen I ∈ I := (span_gen I).le (Ideal.mem_span_singleton_self _)
theorem gen_bot : gen (⊥ : Ideal (G.Λ ρ)) = 0 := Ideal.mem_bot.1 (gen_mem _)
theorem T_mem (a : ι → (G.kind ρ).Wide) (i : ι) (x : (G.kind ρ).Wide) : (G.kind ρ).T (x * a i) ∈ spanOf ρ a := by
  rw [mul_comm, Kind.T_mul]
  refine Ideal.sum_mem _ fun t _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, t, ?_⟩)
  rw [← Kind.wideDual_apply, Kind.T_dual]
theorem spanOf_le {a : ι → (G.kind ρ).Wide} {I : Ideal (G.Λ ρ)} : spanOf ρ a ≤ I ↔ ∀ i x, (G.kind ρ).T (x * a i) ∈ I :=
  ⟨fun h i x => h (T_mem a i x), fun h => Ideal.span_le.2 fun _ ⟨i, t, e⟩ => by rw [e, mul_comm]; exact h ..⟩
/-- Each element of the ideal is a sum of traces. -/
theorem mem_spanOf [Fintype ι] {a : ι → (G.kind ρ).Wide} {u : G.Λ ρ} : u ∈ spanOf ρ a ↔ ∃ ξ : ι → (G.kind ρ).Wide, ∑ i, (G.kind ρ).T (ξ i * a i) = u := by
  refine ⟨fun h => ?_, fun ⟨ξ, e⟩ => e ▸ Ideal.sum_mem _ fun i _ => T_mem a i _⟩
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, t, rfl⟩ := hx
    exact ⟨Pi.single i ((G.kind ρ).right ((G.kind ρ).dual t)), by
      rw [sum_eq_single i (fun j _ ne => by simp [Pi.single_eq_of_ne ne]) (by simp), Pi.single_eq_same, mul_comm]⟩
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨ξ, rfl⟩ := hx; obtain ⟨ξ', rfl⟩ := hy
    exact ⟨ξ + ξ', by simp [add_mul, sum_add_distrib]⟩
  | smul c x _ hx =>
    obtain ⟨ξ, rfl⟩ := hx
    exact ⟨c • ξ, by simp [mul_sum]⟩
/-- If the coordinates generate an ideal other than zero, one of them generates it. -/
theorem exists_not_under {a : ι → (G.kind ρ).Wide} {g : G.Λ ρ} (h : g ∈ spanOf ρ a) (hg : g ≠ 0) :
    ∃ i x, ¬ (G.kind ρ).Under g ((G.kind ρ).T (x * a i)) := by
  by_contra c
  push Not at c
  exact hg (Kind.Under.self (Kind.under_iff.2 (spanOf_le.2 (fun i x => Kind.under_iff.1 (c i x)) h)))
end Setting
end LargeTables
