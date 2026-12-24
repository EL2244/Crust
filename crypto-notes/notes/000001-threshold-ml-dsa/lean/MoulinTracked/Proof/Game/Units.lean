import MoulinTracked.Proof.Signs.PDefs
import MoulinTracked.Statement.Rejection
open MoulinTracked.Rejection Moulin.Proof.Renyi
open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal
noncomputable section
namespace MoulinTracked.Proof.Game
open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad MoulinTracked.Proof.Signs Common
open Moulin.Rejection (RealPair real dot Test Shown History)
variable {m H : ℕ} (hH : 2816 * m ≤ H)

def spot (j : Fin m) : Fin (5 * 256) ⊕ Fin (6 * 256) → Fin H
  | .inl k => ⟨2816 * j + k, by omega⟩
  | .inr k => ⟨2816 * j + 1280 + k, by omega⟩
def slice {S : Type} (x : Fin H → S) (j : Fin m) : Vec 5 S × Vec 6 S :=
  (fun k => x (spot hH j (.inl k)), fun k => x (spot hH j (.inr k)))
def tries : Layout (Fin H) (Fin m) where
  I j := univ.filter fun g => g.val / 2816 = j.val
  disj j j' h := by
    rw [Finset.disjoint_filter]
    intro g _ e e'
    exact h (Fin.ext (e.symm.trans e'))
  rep j := ⟨2816 * j.val, by omega⟩
  rep_mem j := by simp
theorem spot_inj (j : Fin m) : Function.Injective (spot hH j) := by
  rintro (a | a) (b | b) h <;> simp only [spot, Fin.mk.injEq] at h <;> first | (congr 1; ext; omega) | omega
def place (j : Fin m) (v : RealPair) (g : Fin H) : ℝ := if g.val / 2816 = j then
  (if h : g.val % 2816 < 1280 then v.1 ⟨g.val % 2816, h⟩ else v.2 ⟨g.val % 2816 - 1280, by omega⟩) else 0
theorem place_spot (j : Fin m) (v : RealPair) (k) : place j v (spot hH j k) = Sum.elim v.1 v.2 k := by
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
theorem slice_place (j : Fin m) (v : RealPair) : slice hH (place j v) j = v :=
  Prod.ext (funext fun k => place_spot hH j v (.inl k)) (funext fun k => place_spot hH j v (.inr k))
theorem sum_spot (j : Fin m) (f : Fin H → ℝ) (hf : ∀ g : Fin H, g.val / 2816 ≠ j → f g = 0) :
    ∑ g, f g = ∑ k, f (spot hH j k) := by
  rw [← sum_image (s := univ) (g := spot hH j) (f := f) fun a _ b _ h => spot_inj hH j h]
  refine (sum_subset (subset_univ _) fun g _ hg => hf g fun e => hg ?_).symm
  by_cases h : g.val % 2816 < 1280
  · exact mem_image.2 ⟨.inl ⟨g.val % 2816, h⟩, mem_univ _, by ext; simp only [spot]; omega⟩
  · exact mem_image.2 ⟨.inr ⟨g.val % 2816 - 1280, by omega⟩, mem_univ _, by ext; simp only [spot]; omega⟩
theorem dot_place (j : Fin m) (x : Fin H → ℝ) (v : RealPair) : x ⬝ᵥ place j v = dot (slice hH x j) v := by
  rw [dotProduct, sum_spot hH j _ fun g hg => by simp [place, hg], Fintype.sum_sum_type]
  simp only [place_spot]
  rfl
theorem sq_dot {ι : Type} [Fintype ι] (u : ι → ℝ) : _root_.Moulin.Proof.Renyi.sq u = u ⬝ᵥ u := by
  simp only [_root_.Moulin.Proof.Renyi.sq, dotProduct, pow_two]
include hH in
theorem sq_place (j : Fin m) (v : RealPair) : _root_.Moulin.Proof.Renyi.sq (place (H := H) j v) = dot v v := by
  rw [sq_dot, dot_place hH, slice_place]
theorem dot_smul (a b : ℝ) (x y : RealPair) : dot (a • x) (b • y) = a * b * dot x y := by
  simp only [dot, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_add, mul_sum]
  simp only [mul_mul_mul_comm a _ b]
theorem abs_place {D : ℝ≥0∞} {c : ℝ} (hc : 0 ≤ c) (j : Fin m) (v : RealPair)
    (h : (∀ i, ENNReal.ofReal |v.1 i| ≤ D) ∧ ∀ i, ENNReal.ofReal |v.2 i| ≤ D) (g : Fin H) :
    ENNReal.ofReal |place j (c • v) g| ≤ ENNReal.ofReal c * D := by
  have one (x : ℝ) (hx : ENNReal.ofReal |x| ≤ D) : ENNReal.ofReal |c * x| ≤ ENNReal.ofReal c * D := by
    rw [abs_mul, abs_of_nonneg hc, ENNReal.ofReal_mul hc]; gcongr
  unfold place
  split_ifs
  exacts [one _ (h.1 _), one _ (h.2 _), by simp]

def fold (κ : ℝ) (y : Fin H → ℝ) : RealPair := κ⁻¹ • ∑ j, slice hH y j
theorem measurable_slice (j : Fin m) : Measurable fun y : Fin H → ℝ => slice hH y j := by
  unfold slice; fun_prop
theorem measurable_fold (κ : ℝ) : Measurable (fold hH κ) :=
  (Finset.measurable_sum (f := fun j (y : Fin H → ℝ) => slice hH y j) univ fun j _ => measurable_slice hH j).const_smul κ⁻¹
theorem mem_tries (j : Fin m) (g : Fin H) : g ∈ (tries hH).I j ↔ g.val / 2816 = j.val := by
  change g ∈ univ.filter (fun g : Fin H => g.val / 2816 = j.val) ↔ _
  rw [mem_filter]; exact and_iff_right (mem_univ _)
theorem mask_spot (i j : Fin m) (y : Fin H → ℝ) (k) :
    mask ((tries hH).I j) y (spot hH i k) = if i = j then y (spot hH i k) else 0 := by
  have e : (spot hH i k).val / 2816 = i.val := by rcases k with k | k <;> simp only [spot] <;> omega
  by_cases h : i = j
  · rw [if_pos h]; exact if_pos ((mem_tries hH _ _).2 (by rw [e, h]))
  · rw [if_neg h]; exact if_neg fun m => h (Fin.ext (e.symm.trans ((mem_tries hH _ _).1 m)))
theorem slice_spot {S : Type} (y : Fin H → S) (i : Fin m) (k) :
    Sum.elim (slice hH y i).1 (slice hH y i).2 k = y (spot hH i k) := by cases k <;> rfl
theorem slice_ext {u v : RealPair} (h : ∀ k, Sum.elim u.1 u.2 k = Sum.elim v.1 v.2 k) : u = v :=
  Prod.ext (funext fun k => h (.inl k)) (funext fun k => h (.inr k))
theorem fold_mask (κ : ℝ) (j : Fin m) (y : Fin H → ℝ) : fold hH κ (mask ((tries hH).I j) y) = κ⁻¹ • slice hH y j := by
  have e (i : Fin m) : slice hH (mask ((tries hH).I j) y) i = if i = j then slice hH y i else 0 := by
    refine slice_ext fun k => ?_
    rw [slice_spot, mask_spot]
    split
    · exact (slice_spot hH y i k).symm
    · cases k <;> rfl
  have e2 : ∑ i : Fin m, (if i = j then slice hH y i else 0) = slice hH y j := by
    generalize slice hH y = f
    simp
  unfold fold
  simp only [e]
  rw [e2]
theorem fold_zero (κ : ℝ) : fold hH κ 0 = 0 := by
  have e (j : Fin m) : slice hH (0 : Fin H → ℝ) j = 0 := rfl
  simp only [fold, e, sum_const_zero, smul_zero]
theorem noise_eq (c : ℝ) (j : Fin m) :
    (γ (Fin H)).map (fun z => c • slice hH z j) = (normal 5 c).prod (normal 6 c) := by
  have h1 : iIndepFun (fun (i : Fin H) (ω : Fin H → ℝ) => c * ω i) (γ (Fin H)) :=
    iIndepFun_pi (X := fun _ x => c * x) fun _ => by fun_prop
  have h2 := (iIndepFun_iff_map_fun_eq_pi_map fun k => Measurable.aemeasurable (by fun_prop)).1 (h1.precomp (spot_inj hH j))
  have h3 (i : Fin H) : (γ (Fin H)).map (fun ω => c * ω i) = gaussianReal 0 (c ^ 2).toNNReal := by
    rw [show (fun ω : Fin H → ℝ => c * ω i) = (c * ·) ∘ fun ω => ω i from rfl, ← Measure.map_map (by fun_prop) (by fun_prop),
      show (γ (Fin H)).map (fun ω => ω i) = γ1 from (measurePreserving_eval _ i).map_eq, gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext; simp [Real.coe_toNNReal _ (sq_nonneg c)]
  simp only [h3] at h2
  have h4 := (measurePreserving_sumPiEquivProdPi (X := fun _ : Fin (5 * 256) ⊕ Fin (6 * 256) => ℝ)
    fun _ => gaussianReal 0 (c ^ 2).toNNReal).map_eq
  rw [← h2, Measure.map_map (MeasurableEquiv.measurable _) (by fun_prop)] at h4
  exact h4

variable {Pub Sec : Type} [Fintype Pub] [Fintype Sec]
structure Tie (N : Source Pub Sec m) (W : PSrc Pub Sec (Fin H)) (ρ : ℝ) (mixed : Pub → Sec → Fin H → ℤ) : Prop where
  fits : 2816 * m ≤ H
  var_pos : 0 < N.variance
  split_pos : 0 < N.split
  rho_pos : 0 < ρ
  rho_sq : ρ ^ 2 = N.split / (N.split + 1)
  u : ∀ a a', W.u a = W.u a'
  w : ∀ a s s', (W.S a).w s = (W.S a).w s'
  x : ∀ a s g, (W.S a).x s g = ρ / √N.variance * mixed a s g
  nonce : ∀ a s j, N.nonce a s j = slice fits (mixed a s) j
namespace Tie
variable {N : Source Pub Sec m} {W : PSrc Pub Sec (Fin H)} {ρ : ℝ} {mixed : Pub → Sec → Fin H → ℤ} (t : Tie N W ρ mixed)
include t
theorem κ_pos : 0 < ρ / √N.variance := div_pos t.rho_pos (Real.sqrt_pos.2 t.var_pos)
theorem κ_sq : (ρ / √N.variance) ^ 2 * N.variance = ρ ^ 2 := by
  rw [div_pow, Real.sq_sqrt t.var_pos.le, div_mul_cancel₀ _ t.var_pos.ne']
theorem rho_lt : ρ ^ 2 < 1 := by
  have := t.split_pos
  rw [t.rho_sq, div_lt_one (by linarith)]; linarith
theorem S_eq (j : Fin m) (ν : RealPair) (x : Fin H → ℝ) (X : Pair) (h : slice t.fits x j = (ρ / √N.variance) • real X) :
    Sst (ρ ^ 2) (place j ((ρ / √N.variance) • ν)) x = theta N ν X := by
  have e := t.κ_sq; have := t.κ_pos.ne'; have := t.var_pos.ne'
  rw [Sst, dot_place t.fits, sq_place t.fits, h, dot_smul, dot_smul, theta]
  generalize ρ / √N.variance = κ at *
  rw [← e]
  field_simp
  ring
theorem noise_scale : (ρ / √N.variance)⁻¹ * √(1 - ρ ^ 2) = √(N.variance / N.split) := by
  have h := t.κ_sq; have := t.κ_pos; have := t.var_pos; have := t.split_pos; have r := t.rho_lt
  refine (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by positivity)]
  generalize ρ / √N.variance = κ at *
  rw [t.rho_sq] at h ⊢
  field_simp at h ⊢
  linarith
end Tie
end MoulinTracked.Proof.Game
