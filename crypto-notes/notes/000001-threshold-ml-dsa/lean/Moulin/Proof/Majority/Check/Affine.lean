import MoulinMajority.Model.CheckBase
open Moulin
noncomputable section
namespace MoulinMajority.Check
open Classical Finset
variable {ι M N : Type}

section
variable [AddCommGroup M] [Module Fp M] [AddCommGroup N] [Module Fp N] {f : M → N}
theorem Affine.comb (hf : Affine f) (s : Finset ι) (w : ι → Fp) (hw : ∑ j ∈ s, w j = 1) (a : ι → M) :
    f (∑ j ∈ s, w j • a j) = ∑ j ∈ s, w j • f (a j) := by
  obtain ⟨L, c, h⟩ := hf
  simp only [h, map_sum, map_smul, smul_add, sum_add_distrib, ← sum_smul, hw, one_smul]
theorem Affine.move (hf : Affine f) (a T T' : M) (z : Fp) : f (a + z • (T' - T)) = f a + z • (f T' - f T) := by
  obtain ⟨L, c, h⟩ := hf
  simp only [h, map_add, map_smul, map_sub, add_sub_add_right_eq_sub]; abel
end

namespace Aff
variable [AddCommGroup M] [Module Fp M] [AddCommGroup N] [Module Fp N] {f g : M → N}
theorem const (c : N) : Affine fun _ : M => c := ⟨0, c, fun _ => by simp⟩
theorem add (hf : Affine f) (hg : Affine g) : Affine fun a => f a + g a := by
  obtain ⟨L, c, h⟩ := hf; obtain ⟨L', c', h'⟩ := hg
  exact ⟨L + L', c + c', fun a => by simp only [h, h', LinearMap.add_apply]; abel⟩
theorem sub (hf : Affine f) (hg : Affine g) : Affine fun a => f a - g a := by
  obtain ⟨L, c, h⟩ := hf; obtain ⟨L', c', h'⟩ := hg
  exact ⟨L - L', c - c', fun a => by simp only [h, h', LinearMap.sub_apply]; abel⟩
theorem map {K : Type} [AddCommGroup K] [Module Fp K] (hf : Affine f) (T : N →ₗ[Fp] K) : Affine fun a => T (f a) := by
  obtain ⟨L, c, h⟩ := hf
  exact ⟨T ∘ₗ L, T c, fun a => by simp only [h, map_add, LinearMap.comp_apply]⟩
theorem sum (s : Finset ι) {F : ι → M → N} (h : ∀ j ∈ s, Affine (F j)) : Affine fun a => ∑ j ∈ s, F j a := by
  induction s using Finset.induction_on with
  | empty => simpa using const (0 : N)
  | insert j s hj ih =>
    simp only [sum_insert hj]
    exact add (h j (mem_insert_self _ _)) (ih fun k hk => h k (mem_insert_of_mem hk))
theorem list_sum (s : List ι) {F : ι → M → N} (h : ∀ j, Affine (F j)) : Affine fun a => (s.map fun j => F j a).sum := by
  induction s with
  | nil => simpa using const (0 : N)
  | cons j s ih => simp only [List.map_cons, List.sum_cons]; exact add (h j) ih
theorem ite (p : Prop) [Decidable p] (hf : Affine f) (hg : Affine g) : Affine fun a => if p then f a else g a := by
  by_cases hp : p
  · simpa only [if_pos hp] using hf
  · simpa only [if_neg hp] using hg
theorem elim (o : Option ι) (c : N) {F : ι → M → N} (h : ∀ j, Affine (F j)) : Affine fun a => o.elim c fun j => F j a := by
  cases o with
  | none => exact const c
  | some j => exact h j
theorem pi {n : ℕ} {F : M → Fin n → N} (h : ∀ i, Affine fun a => F a i) : Affine F := by
  choose L c h using h
  exact ⟨LinearMap.pi L, c, fun a => funext fun i => h i a⟩
theorem mul {f : M → Kp} (w : Kp) (hf : Affine f) : Affine fun a => w • f a := map hf (LinearMap.mulLeft Fp w)
theorem thru (s : Finset ι) (x : ι → Fp) {F : ι → M → Kp} (h : ∀ j, Affine (F j)) (r : Kp) :
    Affine fun a => through s x (fun j => F j a) r := sum s fun j _ => mul _ (h j)

variable (R : Fold)
theorem folded_masks (hR : R.first < R.len) (c : InnerProduct) {ρ ρ' : ℕ → Kp} (h : ∀ m < 2 * R.len - 2, ρ' m = ρ m) (τ : Sums) (r : Kp) :
    R.folded c ρ' τ r = R.folded c ρ τ r := by
  have hz : ∀ n ∈ range (2 * R.len - 1), R.opened c ρ' τ n = R.opened c ρ τ n := fun n hn => by
    have hn := mem_range.1 hn
    simp only [Fold.opened]
    split_ifs with h1 h2
    · rw [h n (by omega)]
    · rw [sum_congr rfl fun m hm => by rw [h m (by have := (mem_Ico.1 hm).2; omega)]]
    · rw [h (n - 1) (by omega)]
  simp only [Fold.folded, through]
  rw [sum_congr rfl fun n hn => by rw [hz n hn]]
end Aff

end MoulinMajority.Check
