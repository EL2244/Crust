import Moulin.Proof.Nonce.Theorem
import Moulin.Statement.Rejection
open Moulin.Proof.Nonce Moulin.Proof.Renyi
open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal
noncomputable section
namespace Moulin.Rejection.Bridge
open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad Moulin.Proof.Nonce Common

theorem ones_eq : ∀ k x, ones x k = pop x k
  | 0, _ => rfl
  | k + 1, x => by rw [ones, pop, ones_eq k]
theorem mixer_eq (r c : Fin 11264) : Moulin.mixer r c = Hd r c := by
  rw [Moulin.mixer, Hd, ones_eq]; rfl
theorem value_eq (ω : Source) : ω.value = tv ω := rfl
def κ : ℝ := rho / √alpha
theorem alpha_eq : alpha = (variance : ℝ) := by norm_num [alpha, variance]
theorem var_pos : (0 : ℝ) < variance := by norm_num [variance]
theorem rho_pos : 0 < rho := Real.sqrt_pos.2 (by norm_num)
theorem κ_pos : 0 < κ := div_pos rho_pos (Real.sqrt_pos.2 (by rw [alpha_eq]; exact var_pos))
theorem κ_sq : κ ^ 2 * variance = rho ^ 2 := by
  rw [κ, div_pow, Real.sq_sqrt (by rw [alpha_eq]; exact var_pos.le), alpha_eq, div_mul_cancel₀ _ var_pos.ne']
theorem src_x (b : Block) (g : Fin 11264) : (srcG Proof.Nonce.law rho Proof.Nonce.mixer).x b g = κ * (b.mixed g : ℝ) := by
  rw [show (srcG Proof.Nonce.law rho Proof.Nonce.mixer).x b g = _ from nonce b.1 b.2 g, κ, Block.mixed]
  push_cast
  simp only [mixer_eq, value_eq]
  congr 2
  unfold sgn sign
  split <;> simp

def spot (j : Fin 4) : Fin (5 * 256) ⊕ Fin (6 * 256) → Fin 11264
  | .inl k => ⟨2816 * j + k, by omega⟩
  | .inr k => ⟨2816 * j + 1280 + k, by omega⟩
theorem spot_inj (j : Fin 4) : Function.Injective (spot j) := by
  rintro (a | a) (b | b) h <;> simp only [spot, Fin.mk.injEq] at h <;> first | (congr 1; ext; omega) | omega
def place (j : Fin 4) (v : RealPair) (g : Fin 11264) : ℝ := if g.val / 2816 = j then
  (if h : g.val % 2816 < 1280 then v.1 ⟨g.val % 2816, h⟩ else v.2 ⟨g.val % 2816 - 1280, by omega⟩) else 0
theorem place_spot (j : Fin 4) (v : RealPair) (k) : place j v (spot j k) = Sum.elim v.1 v.2 k := by
  rcases k with k | k
  · have h1 : (2816 * j.val + k.val) / 2816 = j := by omega
    have h2 : (2816 * j.val + k.val) % 2816 = k := by omega
    simp only [place, spot, h1, h2, if_true, Sum.elim_inl]
    rw [dif_pos (by omega)]
  · have h1 : (2816 * j.val + 1280 + k.val) / 2816 = j := by omega
    have h2 : (2816 * j.val + 1280 + k.val) % 2816 = 1280 + k := by omega
    simp only [place, spot, h1, h2, if_true, Sum.elim_inr]
    rw [dif_neg (by omega)]
    exact congrArg v.2 (Fin.ext (Nat.add_sub_cancel_left 1280 k))
theorem slice_place (j : Fin 4) (v : RealPair) : slice (place j v) j = v :=
  Prod.ext (funext fun k => place_spot j v (.inl k)) (funext fun k => place_spot j v (.inr k))
theorem sum_spot (j : Fin 4) (f : Fin 11264 → ℝ) (hf : ∀ g : Fin 11264, g.val / 2816 ≠ j → f g = 0) :
    ∑ g, f g = ∑ k, f (spot j k) := by
  rw [← sum_image (s := univ) (g := spot j) (f := f) fun a _ b _ h => spot_inj j h]
  refine (sum_subset (subset_univ _) fun g _ hg => hf g fun e => hg ?_).symm
  by_cases h : g.val % 2816 < 1280
  · exact mem_image.2 ⟨.inl ⟨g.val % 2816, h⟩, mem_univ _, by ext; simp only [spot]; omega⟩
  · exact mem_image.2 ⟨.inr ⟨g.val % 2816 - 1280, by omega⟩, mem_univ _, by ext; simp only [spot]; omega⟩
theorem dot_place (j : Fin 4) (x : Fin 11264 → ℝ) (v : RealPair) : x ⬝ᵥ place j v = dot (slice x j) v := by
  rw [dotProduct, sum_spot j _ fun g hg => by simp [place, hg], Fintype.sum_sum_type]
  simp only [place_spot]
  rfl
theorem sq_dot {ι : Type} [Fintype ι] (u : ι → ℝ) : Proof.Renyi.sq u = u ⬝ᵥ u := by
  simp only [Proof.Renyi.sq, dotProduct, pow_two]
theorem sq_place (j : Fin 4) (v : RealPair) : Proof.Renyi.sq (place j v) = dot v v := by
  rw [sq_dot, dot_place, slice_place]
theorem dot_smul (a b : ℝ) (x y : RealPair) : dot (a • x) (b • y) = a * b * dot x y := by
  simp only [dot, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_add, mul_sum]
  simp only [mul_mul_mul_comm a _ b]
theorem S_eq (j : Fin 4) (ν : RealPair) (x : Fin 11264 → ℝ) (X : Pair) (h : slice x j = κ • real X) :
    Sst (rho ^ 2) (place j (κ • ν)) x = theta ν X := by
  rw [Sst, dot_place, sq_place, h, dot_smul, dot_smul, theta, ← κ_sq]
  have := κ_pos.ne'; have := var_pos.ne'
  field_simp
  ring

def fold (y : Fin 11264 → ℝ) : RealPair := κ⁻¹ • ∑ j, slice y j
theorem measurable_slice (j : Fin 4) : Measurable fun y : Fin 11264 → ℝ => slice y j := by
  unfold slice; fun_prop
theorem measurable_fold : Measurable fold :=
  (Finset.measurable_sum (f := fun j (y : Fin 11264 → ℝ) => slice y j) univ fun j _ => measurable_slice j).const_smul κ⁻¹
theorem mem_tries (j : Fin 4) (g : Fin 11264) : g ∈ tries.I j ↔ g.val / 2816 = j.val := by
  change g ∈ univ.filter (fun g : Fin 11264 => g.val / 2816 = j.val) ↔ _
  rw [mem_filter]; exact and_iff_right (mem_univ _)
theorem mask_spot (i j : Fin 4) (y : Fin 11264 → ℝ) (k) :
    mask (tries.I j) y (spot i k) = if i = j then y (spot i k) else 0 := by
  have e : (spot i k).val / 2816 = i.val := by rcases k with k | k <;> simp only [spot] <;> omega
  by_cases h : i = j
  · rw [if_pos h]; exact if_pos ((mem_tries _ _).2 (by rw [e, h]))
  · rw [if_neg h]; exact if_neg fun m => h (Fin.ext (e.symm.trans ((mem_tries _ _).1 m)))
theorem slice_spot {S : Type} (y : Fin 11264 → S) (i : Fin 4) (k) :
    Sum.elim (slice y i).1 (slice y i).2 k = y (spot i k) := by cases k <;> rfl
theorem slice_ext {u v : RealPair} (h : ∀ k, Sum.elim u.1 u.2 k = Sum.elim v.1 v.2 k) : u = v :=
  Prod.ext (funext fun k => h (.inl k)) (funext fun k => h (.inr k))
theorem fold_mask (j : Fin 4) (y : Fin 11264 → ℝ) : fold (mask (tries.I j) y) = κ⁻¹ • slice y j := by
  have e (i : Fin 4) : slice (mask (tries.I j) y) i = if i = j then slice y i else 0 := by
    refine slice_ext fun k => ?_
    rw [slice_spot, mask_spot]
    split
    · exact (slice_spot y i k).symm
    · cases k <;> rfl
  have e2 : ∑ i : Fin 4, (if i = j then slice y i else 0) = slice y j := by
    generalize slice y = f
    simp
  unfold fold
  simp only [e]
  rw [e2]
theorem noise_eq (j : Fin 4) : (γ (Fin 11264)).map (fun z => √((variance : ℝ) / 160) • slice z j) = noise := by
  set c := √((variance : ℝ) / 160)
  have h1 : iIndepFun (fun (i : Fin 11264) (ω : Fin 11264 → ℝ) => c * ω i) (γ (Fin 11264)) :=
    iIndepFun_pi (X := fun _ x => c * x) fun _ => by fun_prop
  have h2 := (iIndepFun_iff_map_fun_eq_pi_map fun k => Measurable.aemeasurable (by fun_prop)).1 (h1.precomp (spot_inj j))
  have h3 (i : Fin 11264) : (γ (Fin 11264)).map (fun ω => c * ω i) = gaussianReal 0 (c ^ 2).toNNReal := by
    rw [show (fun ω : Fin 11264 → ℝ => c * ω i) = (c * ·) ∘ fun ω => ω i from rfl, ← Measure.map_map (by fun_prop) (by fun_prop),
      show (γ (Fin 11264)).map (fun ω => ω i) = γ1 from (measurePreserving_eval _ i).map_eq, gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext; simp [Real.coe_toNNReal _ (sq_nonneg c)]
  simp only [h3] at h2
  have h4 := (measurePreserving_sumPiEquivProdPi (X := fun _ : Fin (5 * 256) ⊕ Fin (6 * 256) => ℝ)
    fun _ => gaussianReal 0 (c ^ 2).toNNReal).map_eq
  rw [← h2, Measure.map_map (MeasurableEquiv.measurable _) (by fun_prop)] at h4
  exact h4
theorem noise_scale : κ⁻¹ * √(1 - rho ^ 2) = √((variance : ℝ) / 160) := by
  have := κ_pos; have := var_pos
  refine (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 ?_
  have h := κ_sq
  rw [mul_pow, Real.sq_sqrt (by rw [rho_sq]; norm_num), Real.sq_sqrt (by positivity), rho_sq] at *
  field_simp
  linarith
end Moulin.Rejection.Bridge
