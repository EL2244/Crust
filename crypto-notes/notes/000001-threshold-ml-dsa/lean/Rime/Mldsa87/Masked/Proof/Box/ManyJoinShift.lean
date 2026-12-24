import Common.Tools.GaussTheta
import Rime.Mldsa87.Masked.Proof.Box.OneJoinLaw
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Core.Join
open Classical Function Shared.Games Common Finset
open Rime.Mldsa87.MaskedForm.Constants (Table)
open Rime.Mldsa87.Constants (onCoset wide centre gaussAt RealPair)
open Rime.Constants (coin)
open scoped ENNReal
variable {α β : Type}
theorem gauss_shift {s : ℝ} (hs : s ≠ 0) (u : ℝ) (k x : ℤ) : gauss s (u + k) (x + k) = gauss s u x := by
  have : Gauss.theta s (u + k) = Gauss.theta s u := by
    unfold Gauss.theta
    rw [← (Equiv.addRight k).tsum_eq]
    exact tsum_congr fun j => by simp
  rw [Gauss.gauss_apply hs, Gauss.gauss_apply hs, this]; simp
theorem pair_apply (p : PMF α) (q : PMF β) (x : α × β) : (do pure (← p, ← q) : PMF (α × β)) x = p x.1 * q x.2 := by
  change (p.bind fun a => q.bind fun b => PMF.pure (a, b)) x = _
  rw [PMF.bind_apply, tsum_eq_single x.1 fun a ha => by
    rw [PMF.bind_apply, ENNReal.tsum_eq_zero.2 fun b => by rw [PMF.pure_apply, if_neg fun h => ha (by rw [h]), mul_zero], mul_zero],
    PMF.bind_apply, tsum_eq_single x.2 fun b hb => by rw [PMF.pure_apply, if_neg fun h => hb (by rw [h]), mul_zero]]
  simp
theorem each_shift {s : ℝ} (hs : s ≠ 0) {n : ℕ} (m : Fin n → ℝ) (v x : Fin n → ℤ) :
    each n (fun i => gauss s (m i + v i)) (x + v) = each n (fun i => gauss s (m i)) x := by
  simp only [each_apply, Pi.add_apply, gauss_shift hs]
def cast (v : Pair) : RealPair := (fun i => v.1 i, fun i => v.2 i)
theorem gaussAt_shift {s₁ s₂ : ℝ} (h₁ : s₁ ≠ 0) (h₂ : s₂ ≠ 0) (m : RealPair) (v x : Pair) :
    gaussAt s₁ s₂ (m + cast v) (x + v) = gaussAt s₁ s₂ m x := by
  have a : (fun i => gauss s₁ ((m + cast v).1 i)) = fun i => gauss s₁ (m.1 i + v.1 i) := rfl
  have b : (fun i => gauss s₂ ((m + cast v).2 i)) = fun i => gauss s₂ (m.2 i + v.2 i) := rfl
  rw [gaussAt, gaussAt, pair_apply, pair_apply, a, b, Prod.fst_add, Prod.snd_add, each_shift h₁, each_shift h₂]
theorem given_equiv (e : α ≃ α) {p p' : PMF α} {E E' : α → Prop} (hp : ∀ x, p' (e x) = p x) (hE : ∀ x, E' (e x) ↔ E x) :
    (given p E).map e = given p' E' := by
  have m (q : PMF α) (y) : q.map e (e y) = q y := by
    rw [PMF.map_apply, tsum_eq_single y fun a ha => if_neg fun h => ha (e.injective h).symm, if_pos rfl]
  ext y
  obtain ⟨y, rfl⟩ := e.surjective y
  rw [m]; unfold given
  by_cases h : ∃ x ∈ {x | E x}, x ∈ p.support
  · have h' : ∃ x ∈ {x | E' x}, x ∈ p'.support := let ⟨x, a, b⟩ := h; ⟨e x, (hE x).2 a, by rwa [PMF.mem_support_iff, hp]⟩
    have i (x) : {x | E' x}.indicator p' (e x) = {x | E x}.indicator p x := by simp [Set.indicator, hE, hp]
    rw [dif_pos h, dif_pos h', PMF.filter_apply, PMF.filter_apply, i, ← e.tsum_eq fun x => {x | E' x}.indicator p' x]
    simp only [i]
  · rw [dif_neg h, dif_neg fun ⟨x, a, b⟩ => h ⟨e.symm x, (hE _).1 (by simpa using a), by
      rwa [PMF.mem_support_iff, ← hp, e.apply_symm_apply]⟩, hp]
theorem onCoset_shift {h V : ℕ} (hh : 1 ≤ h) (hV : V ≠ 0) (A : Mat) (m : RealPair) (w : Vec 8 Fq) (v : Pair) :
    (onCoset A (wide h V m) w).map (· + v) = onCoset A (wide h V (m + cast v)) (w + image A v) := by
  have : (0 : ℝ) < h := by exact_mod_cast hh
  have : (0 : ℝ) < V := by exact_mod_cast Nat.pos_of_ne_zero hV
  refine given_equiv (Equiv.addRight v) (fun x => gaussAt_shift (by positivity) (by positivity) m v x) fun x => ?_
  simp [image_add]
theorem scale_smul {S : Type} [CommRing S] {n : ℕ} (c : Fin 256 → ℤ) (a : S) (v : Vec n S) : scale c (a • v) = a • scale c v := by
  funext i; simp only [scale, ringMul, Pi.smul_apply, smul_eq_mul, mul_sum, mul_left_comm]
theorem scale_sum {S ι : Type} [CommRing S] {n : ℕ} (c : Fin 256 → ℤ) (l : Finset ι) (v : ι → Vec n S) :
    scale c (∑ i ∈ l, v i) = ∑ i ∈ l, scale c (v i) := by
  induction l using Finset.induction_on with
  | empty => simpa using scale_zero c
  | insert a l ha ih => rw [sum_insert ha, sum_insert ha, Core.scale_add, ih]
theorem centre_sum {h : ℕ} (D : ℕ) (c : Challenge) (N : Fin h → Pair) : ∑ i, centre D c (N i) = centre D c (∑ i, N i) := by
  simp only [centre, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, funext_iff, Finset.sum_apply, scale_sum, Int.cast_sum,
    sum_div, ← sum_neg_distrib, implies_true, and_self]
theorem centre_split {D : ℕ} (hD : D ≠ 0) (c : Challenge) (s e : Pair) :
    centre D c (D • scaled s + e) + cast (scale c s.1, scale c s.2) = centre D c e := by
  have hD : (D : ℝ) ≠ 0 := by exact_mod_cast hD
  have a : (D • scaled s + e).1 = (D : ℤ) • s.1 + e.1 := by funext i; simp [scaled]
  have b : (D • scaled s + e).2 = (4 * D : ℤ) • s.2 + e.2 := by funext i; simp [scaled]; ring
  simp only [centre, cast, a, b, Core.scale_add, scale_smul, Prod.ext_iff, Prod.fst_add, Prod.snd_add, funext_iff, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  constructor <;> intro i <;> push_cast <;> field_simp <;> ring
def release (D : ℕ) (c : Challenge) (e Z : Pair) : Vec 7 Fq := modq Z.1 + scale c ((D : Fq)⁻¹ • modq e.1)
theorem release_split {D : ℕ} (hD : (D : Fq) ≠ 0) (c : Challenge) (s e x : Pair) :
    release D c (D • scaled s + e) x = release D c e (x + (scale c s.1, scale c s.2)) := by
  have : Fact q.Prime := ⟨by norm_num [q]⟩
  have a : (D : Fq)⁻¹ • modq (D • scaled s + e).1 = modq s.1 + (D : Fq)⁻¹ • modq e.1 := by
    funext i; simp [scaled, modq, mul_add, ← mul_assoc, inv_mul_cancel₀ hD]
  have b : modq (x + (scale c s.1, scale c s.2)).1 = modq x.1 + scale c (modq s.1) := by
    rw [← modq_scale]; funext i; simp [modq]
  rw [release, release, a, b, Core.scale_add, add_assoc]
theorem image_scale (A : Mat) (c : Challenge) (s : Pair) : image A (scale c s.1, scale c s.2) = scale c (image A s) := by
  simp only [image, modq_scale, Ring.app_scale, Core.scale_add]
end Rime.Mldsa87.MaskedForm.Core.Join
