import Rime.Mldsa87.Proof.Commitments.RowSpec
import Rime.Mldsa87.Proof.Commitments.SlopeBase
import Rime.Mldsa87.Proof.Lemmas.Open
import Rime.Mldsa87.Proof.Lemmas.Sums
open Rime.Lemmas.Binding Rime.Lemmas.Hybrids Rime.Mldsa87 Rime.Mldsa87.Constants
set_option linter.unusedSectionVars false
noncomputable section
namespace Rime.Lemmas.OneRound.Tok
open Classical Function Rime.Mldsa87 Rime.Lemmas.OneRound.Lat
open scoped ENNReal NNReal
open Common (Vec Fq q)
open Rime.Lemmas.Binding (Ex ind Ex_le_const Ex_mono Ex_sum piPMF_map prod_pi_eq_map prod_le_pow_mul)
open Rime.Lemmas.GadgetBinding (piPMF prodPMF piPMF_apply prodPMF_apply cellLaw)
open Rime.Lemmas.Hybrids (cond)
open Rime.Lemmas.GaussianHints (Within)
open Rime.Constants (map_inj_apply map_equiv_apply eq_wP)

theorem within_pi {κ α : Type} [Fintype κ] {e : ℝ≥0∞} {p r : κ → PMF α} (h : ∀ k, GaussianHints.Within e (p k) (r k)) :
    GaussianHints.Within (e ^ Fintype.card κ) (piPMF p) (piPMF r) := fun f => by
  simp only [piPMF_apply]
  exact ⟨prod_le_pow_mul fun k => (h k _).1, prod_le_pow_mul fun k => (h k _).2⟩
theorem cond_equiv {α β : Type} [Inhabited α] [Inhabited β] (e : α ≃ β) (p : PMF α) (E : β → Prop)
    (h : ∃ a, p a ≠ 0 ∧ E (e a)) : Hybrids.cond (p.map e) E = (Hybrids.cond p fun a => E (e a)).map e := by
  have hs : Lat.share p (fun a => E (e a)) ≠ 0 := by
    obtain ⟨a, h1, h2⟩ := h
    refine ne_of_gt (lt_of_lt_of_le ?_ (le_share p _ a))
    rw [if_pos h2]; exact pos_iff_ne_zero.2 h1
  refine ((eq_wP (c := (Lat.share p fun a => E (e a))⁻¹) fun b => ?_).1).symm
  rw [map_equiv_apply, Lat.cond_apply hs, map_equiv_apply, Equiv.apply_symm_apply, mul_comm]

variable {ρ : Mldsa87.Row} (gad : Mat → Fin ρ.m → Vec 8 Fq) (w : Widths ρ) {n : ℕ} {Y Cn M : Type} [Fintype Y] [Nonempty Y]
  [Fintype Cn] [Nonempty Cn] [Fintype M] (p : Play ρ n Y Cn M)

include w in
theorem Widths.V_pos : (0 : ℝ) < ρ.V := by
  have h := w.row.1
  exact_mod_cast (by omega : 0 < ρ.V)
theorem scheme_mu (A : Mat) : (scheme ρ gad A).mu = piPMF fun _ => cellLaw (encode 13) := by
  unfold scheme
  dsimp only
theorem scheme_Px (A : Mat) : (scheme ρ gad A).Px = piPMF fun _ => gauss₂ √(32 * ρ.V) √ρ.V := by
  unfold scheme
  dsimp only
theorem hop_smooth : (hop gad w p).Smooth (cellFactor ρ) := by
  intro A hA h D u
  have e : ((cellFactor ρ : ℝ≥0) : ℝ≥0∞) =
      ENNReal.ofReal (Renyi.Resp.e1 (2 ^ (-400 : ℤ))) ^ Fintype.card (Fin ρ.K) := by
    rw [cellFactor, ENNReal.coe_pow, Fintype.card_fin]; rfl
  have hw := within_pi fun k => spreads ρ.V A (image A (h k) - Mldsa87.mix (u k) D) w.V_pos hA
  rw [← piPMF_map, ← e] at hw
  have e2 : (fun x : Fin ρ.K → Pair => ((hop gad w p).S A).rdB x h D u) =
      fun x k => encode 13 (image A (x k) + (image A (h k) - Mldsa87.mix (u k) D)) := by
    funext x k
    rw [← add_sub_assoc, ← image_add]; rfl
  rw [e2, show (hop gad w p).S A = scheme ρ gad A from rfl, scheme_mu, scheme_Px]
  exact hw
theorem hop_splits : (hop gad w p).Splits (sumFactor ρ) := by
  intro A
  obtain ⟨⟨s1, p1, -, c1, d1, -⟩, s2, p2, -, c2, d2, -⟩ := w.fits
  have e : ((sumFactor ρ : ℝ≥0) : ℝ≥0∞) = expo (2 ^ (-98.5 : ℝ)) ^ Fintype.card (Fin ρ.m) := by
    rw [expo, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul, Fintype.card_fin]; rfl
  have hw := within_pi fun _ : Fin ρ.m => sums _ _ _ _ s1 s2 p1 p2 (c1 ▸ d1) (c2 ▸ d2)
  rw [← pi_bind, ← e, ← c1, ← c2] at hw
  simp only [← piPMF_map] at hw
  exact hw
theorem hop_bad (hr : Rare) : (hop gad w p).bad ≤ 1 / 2 ^ 3799 := by
  have h := hr ρ.V (by exact_mod_cast w.row.1)
  have e : ∀ k : ℕ, ((2⁻¹ : ℝ≥0∞) ^ k).toReal = 1 / 2 ^ k := fun k => by simp
  rw [← e]
  exact ENNReal.toReal_mono (ENNReal.pow_ne_top (by simp)) h
theorem hop_lost : (hop gad w p).lost ≤ ρ.K * lostOne p := by
  have h : Ex (piPMF fun _ : Fin ρ.K => cellLaw (encode 13)) (fun d => ind (¬ ∀ k, p.serves (d k))) ≤
      ρ.K * Ex (cellLaw (encode 13)) fun d => ind (¬ p.serves d) := by
    calc _ ≤ Ex (piPMF fun _ : Fin ρ.K => cellLaw (encode 13)) fun d => ∑ k, ind (¬ p.serves (d k)) := by
          refine Ex_mono _ fun d => ?_
          by_cases hd : ∀ k, p.serves (d k)
          · rw [ind_false (not_not.2 hd)]; exact zero_le
          · obtain ⟨k, hk⟩ := not_forall.1 hd
            rw [ind_true hd, ← ind_true hk]
            exact Finset.single_le_sum (f := fun k => ind (¬ p.serves (d k))) (fun _ _ => zero_le) (Finset.mem_univ k)
      _ = _ := by
          rw [Ex_sum]
          simp only [Ex_pi_eval (fun _ : Fin ρ.K => cellLaw (encode 13)) _ fun d => ind (¬ p.serves d)]
          simp
  have ht : (ρ.K : ℝ≥0∞) * Ex (cellLaw (encode 13)) (fun d => ind (¬ p.serves d)) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (Ex_ne_top _ fun _ => ind_le_one _)
  have := ENNReal.toReal_mono ht (Ex_le_const (unif Mat) fun A => (ind_mul_le (Lat.Good ρ.V A) _).trans h)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at this

theorem gauss_ne_zero {s₁ s₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂) (x : Pair) : gauss₂ s₁ s₂ x ≠ 0 := by
  have h := gaussAt_ne_zero h₁ h₂ 0 x
  rwa [gaussAt_apply h₁ h₂, ix_zero, ← gauss_map h₁ h₂, map_inj_apply ix.injective] at h
theorem encode_surjective : Surjective (encode 13) := fun d => by
  refine ⟨fun i => ((d i).val * 2 ^ 13 : ℕ), funext fun i => Fin.ext ?_⟩
  have hd : (d i).val < 1024 := (d i).2
  have hq : (d i).val * 2 ^ 13 < q := by unfold q; omega
  show (((((d i).val * 2 ^ 13 : ℕ) : Fq).val / 2 ^ 13) % 1024) = _
  rw [ZMod.val_natCast_of_lt hq, Nat.mul_div_cancel _ (by norm_num), Nat.mod_eq_of_lt hd]
include w in
theorem cell_met (A : Mat) (o : Vec 8 Fq) (d : Bound 13) : ∃ r, prodPMF (gauss₂ √(32 * ρ.V) √ρ.V) (gauss₂ √ρ.vx1 √ρ.vx2) r ≠ 0 ∧
    encode 13 (image A (r.1 + r.2) - o) = d := by
  obtain ⟨v, hv⟩ := encode_surjective d
  obtain ⟨x, hx⟩ := image_surjective A (v + o)
  have hV := w.V_pos
  obtain ⟨⟨-, -, -, -, -, -, f1, -⟩, -, -, -, -, -, -, f2, -⟩ := w.fits
  have hc : encode 13 (image A (x + 0) - o) = d := by rw [add_zero, hx, add_sub_cancel_right, hv]
  refine ⟨(x, 0), ?_, hc⟩
  rw [prodPMF_apply]
  exact mul_ne_zero (gauss_ne_zero (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_pos.2 hV) x)
    (gauss_ne_zero (Real.sqrt_pos.2 (by linarith)) (Real.sqrt_pos.2 (by linarith)) 0)
theorem hop_far (h0 : 0 ≤ p.φ) (h1 : p.φ ≤ 1) : (hop gad w p).far ≤ ρ.K * farOne gad p := by
  refine iSup_le fun A => iSup_le fun d => iSup_le fun hd => ?_
  let P := prodPMF (gauss₂ √(32 * ρ.V) √ρ.V) (gauss₂ √ρ.vx1 √ρ.vx2)
  let cell : Pair × Pair → Digits ρ → Bound 13 := fun r u => encode 13 (image A (r.1 + r.2) - Mldsa87.mix u (gad A))
  let e := Equiv.arrowProdEquivProdArrow (Fin ρ.K) (fun _ => Pair) fun _ => Pair
  let g : (Fin ρ.K → Digits ρ) × Option (Fin ρ.K → Pair × Pair) →
      (Fin ρ.K → Digits ρ) × Option ((Fin ρ.K → Pair) × (Fin ρ.K → Pair)) := fun s => (s.1, s.2.map e)
  obtain ⟨hs1, hs2⟩ := stacked (Pair × Pair) (Digits ρ) (Bound 13) (Fin ρ.K)
  have met : ∀ k u, ∃ r, P r ≠ 0 ∧ cell r u = d k := fun k u => cell_met w A _ _
  have hl : (hop gad w p).late A d = ((piPMF fun k => late P cell p.φ (d k)).map stack).map g := by
    rw [hs1 P cell p.φ d h0 h1 met, late, PMF.map_bind, Fintype.card_fin]
    refine congrArg (PMF.bind _) (funext fun u => ?_)
    rw [Lat.mix_map, PMF.pure_map, PMF.map_comp]
    refine congrArg (mix _ _) ?_
    have hP : ((hop gad w p).S A).P = (piPMF fun _ : Fin ρ.K => P).map e := prod_pi_eq_map _ _
    rw [hP, cond_equiv e, PMF.map_comp]
    · rfl
    · choose r hr using fun k => met k (u k)
      refine ⟨r, ?_, funext fun k => (hr k).2⟩
      rw [piPMF_apply]
      exact Finset.prod_ne_zero_iff.2 fun k _ => (hr k).1
  have ho : (hop gad w p).opened A d = ((piPMF fun k => (unif Cn).map (p.op A (d k))).map stack).map g := by
    rw [← piPMF_map, pi_unif, PMF.map_comp, PMF.map_comp]; rfl
  rw [hl, ho]
  refine (Rime.tv_map _ _ _).trans ((hs2 _ _).trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ (farOne gad p) fun k _ => ?_).trans_eq (by simp)
  exact le_iSup_of_le A (le_iSup_of_le (d k) (le_iSup_of_le ⟨hd.1, hd.2 k⟩ le_rfl))
end Rime.Lemmas.OneRound.Tok
