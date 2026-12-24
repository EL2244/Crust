import Rime.Mldsa87.Proof.BoxPlan
import Rime.Proof.Box.ManyLateBase
open Rime.Constants Rime.Mldsa87.Constants
noncomputable section
namespace Rime.Mldsa87.Box.Late
open Classical Finset Function Shared.Games Common
open Rime.Core (each_pmf_map each_bind each_pmf_pure)
open Common (scale_add)
open Rime.Core.Late (mean_each_put mean_each_two mean_each_swap mean_each_fibre)
open Rime.Lemmas.GadgetBinding (piPMF prodPMF piPMF_apply prodPMF_apply)
open Rime.Lemmas.OneRound.Tok (scheme)
open Rime.Mldsa87.Constants (wide gaussAt flagLaw)
open scoped ENNReal
variable {α β ι : Type} {n : ℕ}
theorem pmf_ext {p q : PMF β} (h : ∀ G, mean p G = mean q G) : p = q := PMF.ext fun b => by
  have := h fun x => if x = b then 1 else 0
  simpa [mean] using this
theorem pi_each (p : Fin n → PMF α) : piPMF p = each n p := PMF.ext fun v => (each_apply p v).symm
theorem mean_pi [Fintype ι] (p : ι → PMF α) (G : (ι → α) → ℝ≥0∞) : mean (piPMF p) G =
    mean (each _ fun k => p ((Fintype.equivFin ι).symm k)) fun w => G fun j => w (Fintype.equivFin ι j) := by
  unfold mean
  rw [← ((Fintype.equivFin ι).arrowCongr (Equiv.refl α)).symm.tsum_eq]
  refine tsum_congr fun w => ?_
  rw [piPMF_apply, each_apply, ← (Fintype.equivFin ι).symm.prod_comp]
  simp [Equiv.arrowCongr, Function.comp_def]
theorem mean_pi_put [Fintype ι] [DecidableEq ι] (p : ι → PMF α) (i : ι) (q : PMF α) (G : (ι → α) → ℝ≥0∞) :
    mean (piPMF (update p i q)) G = mean q fun a => mean (piPMF p) fun v => G (update v i a) := by
  set e := Fintype.equivFin ι
  have h : (fun k => update p i q (e.symm k)) = update (fun k => p (e.symm k)) (e i) q := by
    funext k; by_cases c : k = e i
    · subst c; simp
    · rw [update_of_ne c, update_of_ne fun z => c (by rw [← z]; simp)]
  rw [mean_pi, h, mean_each_put]
  refine mean_congr _ fun a _ => ?_
  rw [mean_pi]
  refine mean_congr _ fun w _ => congrArg G (funext fun j => ?_)
  by_cases c : j = i
  · rw [c, update_self, update_self]
  · rw [update_of_ne c, update_of_ne (e.injective.ne c)]
theorem mean_pi_redraw [Fintype ι] [DecidableEq ι] (p : ι → PMF α) (i : ι) (G : (ι → α) → ℝ≥0∞) :
    mean (piPMF p) G = mean (p i) fun a => mean (piPMF p) fun v => G (update v i a) := by
  rw [← mean_pi_put, update_eq_self]
theorem mean_each_add {a b : ℕ} (p : Fin (a + b) → PMF α) (G : (Fin (a + b) → α) → ℝ≥0∞) : mean (each (a + b) p) G =
    mean (each a fun i => p (i.castAdd b)) fun x => mean (each b fun j => p (j.natAdd a)) fun y => G (Fin.append x y) := by
  unfold mean
  rw [← (Fin.appendEquiv a b).tsum_eq, ENNReal.tsum_prod']
  refine tsum_congr fun x => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun y => ?_
  simp only [each_apply, Fin.prod_univ_add, Fin.appendEquiv_apply, Fin.append_left, Fin.append_right, mul_assoc]; rfl
variable {ρ : Row} {Cn : Type} (O : Opener ρ Cn) (A : Mat)
theorem core_eq : Constants.wide 1 ρ.V 0 = gauss₂ √(32 * ρ.V) √ρ.V := by simp only [Constants.wide, Nat.cast_one, one_mul]; rfl
theorem free_eq : free ρ = gauss₂ √ρ.vx1 √ρ.vx2 := rfl
theorem mean_nonces (F : (Fin ρ.K → Pair × Pair) → ℝ≥0∞) : mean (each ρ.K fun _ => nonce ρ) F =
    mean (each ρ.K fun _ => Constants.wide 1 ρ.V 0) fun x => mean (each ρ.K fun _ => free ρ) fun g => F fun k => (x k, g k) :=
  mean_each_two (fun _ => Constants.wide 1 ρ.V 0) (fun _ _ => free ρ) (fun _ x g => (x, g)) F
theorem mean_bodies (gad) (F : Body ρ → ℝ≥0∞) : mean (bodies ρ true) F = mean (scheme ρ gad A).PR fun R =>
    mean (each ρ.K fun _ => nonce ρ) fun z => F ⟨fun k => (z k).1, fun k => (z k).2, R⟩ := by
  have a (k : Fin ρ.K) : ρ.width ((k.castAdd ρ.K).castAdd ρ.m : Fin ρ.slots) = (32 * ρ.V, ρ.V) := if_pos k.2
  have b (k : Fin ρ.K) : ρ.width ((k.natAdd ρ.K).castAdd ρ.m : Fin ρ.slots) = (ρ.vx1, ρ.vx2) :=
    (if_neg (by simp)).trans (if_pos (by simp))
  have c (k : Fin ρ.m) : ρ.width (k.natAdd (ρ.K + ρ.K) : Fin ρ.slots) = (ρ.vc1, ρ.vc2) :=
    (if_neg (by simp only [Fin.val_natAdd]; omega)).trans (if_neg (by simp))
  simp only [bodies, mean_map, if_true, mean_each_add, a, b, c, Fin.append_left, Fin.append_right, mean_nonces, core_eq,
    Nat.cast_mul, Nat.cast_ofNat, scheme, pi_each]
  rw [mean_comm (each ρ.m _)]
  refine mean_congr _ fun x _ => ?_
  rw [mean_comm (each ρ.m _)]; rfl
attribute [local irreducible] Constants.gaussAt gauss₂
theorem nonce_apply (z : Pair × Pair) : nonce ρ z = Constants.wide 1 ρ.V 0 z.1 * free ρ z.2 := bind_pair_apply _ (fun _ => free ρ) z.1 z.2
def Wide (ρ : Row) : Prop := 0 < ρ.V ∧ 0 < ρ.vx1 ∧ 0 < ρ.vx2
theorem nonce_ne (h : Wide ρ) (z : Pair × Pair) : nonce ρ z ≠ 0 := by
  have v : (0 : ℝ) < ρ.V := Nat.cast_pos.2 h.1
  have f1 : (0 : ℝ) < ρ.vx1 := Nat.cast_pos.2 h.2.1
  have f2 : (0 : ℝ) < ρ.vx2 := Nat.cast_pos.2 h.2.2
  rw [nonce_apply]
  refine mul_ne_zero ?_ ?_
  · unfold Constants.wide; exact Constants.gaussAt_ne_zero (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_pos.2 (by positivity)) _ _
  · unfold free; exact Constants.gaussAt_ne_zero (Real.sqrt_pos.2 f1) (Real.sqrt_pos.2 f2) _ _
theorem encode_back (d : Mldsa87.Bound 13) : encode 13 (fun i => (((d i).val * 2 ^ 13 : ℕ) : Fq)) = d := by
  funext i
  have h : (d i).val < 1024 := (d i).2
  have l : (d i).val * 2 ^ 13 < q := by unfold q; omega
  refine Fin.ext ?_
  have e : (encode 13 (fun i => (((d i).val * 2 ^ 13 : ℕ) : Fq)) i).val =
      (((d i).val * 2 ^ 13 : ℕ) : Fq).val / 2 ^ 13 % 2 ^ (23 - 13) := by rw [encode, Fin.val_ofNat]
  rw [e, ZMod.val_cast_of_lt l, Nat.mul_div_cancel _ (by norm_num)]
  exact Nat.mod_eq_of_lt h
theorem encode_reach (o : Vec 8 Fq) (d : Mldsa87.Bound 13) : ∃ v, encode 13 (v - o) = d :=
  ⟨o + fun i => (((d i).val * 2 ^ 13 : ℕ) : Fq), by rw [add_sub_cancel_left]; exact encode_back d⟩
set_option maxRecDepth 100000 in
theorem cond_cells (h : Wide ρ) (R : Fin ρ.m → Pair) (d : Tops ρ) (u : Mixes ρ) :
    (Lemmas.Hybrids.cond (scheme ρ O.gad A).P fun w => (scheme ρ O.gad A).rd1 w u = d) =
    (each ρ.K fun k => member ρ .real A ((Img.lead R d).cell O A k (u k)) 0).map fun z => (fun k => (z k).1, fun k => (z k).2) := by
  let e : (Fin ρ.K → Pair × Pair) ≃ Cores ρ × Cores ρ :=
    ⟨fun z => (fun k => (z k).1, fun k => (z k).2), fun w k => (w.1 k, w.2 k), fun _ => rfl, fun _ => rfl⟩
  have r (k : Fin ρ.K) : ∃ z : Pair × Pair, (Img.lead R d).cell O A k (u k) (image A (z.1 + z.2)) ∧ nonce ρ z ≠ 0 := by
    obtain ⟨v, hv⟩ := encode_reach (mix (u k) (O.gad A)) (d k)
    obtain ⟨x, rfl⟩ := Constants.image_surjective A v
    exact ⟨(x, 0), by rw [add_zero]; exact hv, nonce_ne h _⟩
  refine (eq_wP (c := ∏ k, (∑' y, if (Img.lead R d).cell O A k (u k) (image A (y.1 + y.2)) then nonce ρ y else 0)⁻¹)
    fun w => ?_).1.symm
  rw [show (fun z : Fin ρ.K → Pair × Pair => ((fun k => (z k).1, fun k => (z k).2) : Cores ρ × Cores ρ)) = e from rfl,
    map_equiv_apply, each_apply]
  simp only [member, if_true, given_apply (r _), prod_mul_distrib, prod_ite_zero, mem_univ, forall_const]
  refine congrArg (_ * ·) ?_
  obtain ⟨x, g⟩ := w
  have iff : (∀ k, (Img.lead R d).cell O A k (u k) (image A ((e.symm (x, g) k).1 + (e.symm (x, g) k).2))) ↔
      (scheme ρ O.gad A).rd1 (x, g) u = d := ⟨fun c => funext c, fun c k => congrFun c k⟩
  by_cases hc : (scheme ρ O.gad A).rd1 (x, g) u = d
  · rw [if_pos (iff.2 hc), if_pos hc, Lemmas.Binding.Scheme.P, prodPMF_apply]
    simp only [scheme, piPMF_apply, nonce_apply, core_eq, free_eq, prod_mul_distrib]
    rfl
  · rw [if_neg (mt iff.1 hc), if_neg hc]
end Rime.Mldsa87.Box.Late
