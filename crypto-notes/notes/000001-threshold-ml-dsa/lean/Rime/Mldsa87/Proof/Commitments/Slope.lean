import Rime.Mldsa87.Proof.Commitments.SlopeMark
open Rime.Lemmas.Tokens
noncomputable section
namespace Rime.Lemmas.OneRound.Tok
open Classical Function
open scoped ENNReal NNReal
open Rime.Lemmas.Binding
open Rime.Lemmas.GadgetBinding (piPMF prodPMF piPMF_apply)
open Rime.Lemmas.GaussianHints (Within)
variable {𝒜 Rm X Gf U Y Cn Dm Dt Hn M : Type} {n : ℕ} [Fintype M] [AddCommGroup Rm] [AddCommGroup Dm] [Fintype Y]
theorem ofReal_add_rest {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (x : ℝ≥0∞) :
    ENNReal.ofReal p * x + ENNReal.ofReal (1 - p) * x = x := by
  rw [← add_mul, ← ENNReal.ofReal_add h0 (by linarith)]
  simp
namespace Hop
variable [Fintype U] [Nonempty U] [Nonempty Y] [Fintype Cn] [Nonempty Cn] [Fintype Dm] [Inhabited X] [Inhabited Gf]
  (H : Hop 𝒜 Rm X Gf U Y Cn Dm Dt Hn M n) (A : 𝒜)
local notation "T" => Tape M U Y X Hn Dm Dt

def cell (F : T → ℝ≥0∞) (m : M) (D : Dm) (d : Dt) (u : U) (o : Option (X × Hn)) : ℝ≥0∞ :=
  Ex (piPMF fun _ : M => blank) fun f => Ex (PMF.uniformOfFinset _ H.passes) fun y => F (D, d, update f m ((u, y), o))
def answer (F : T → ℝ≥0∞) (m : M) (D : Dm) (d : Dt) (u : U) (x : X) (h : Hn) : ℝ≥0∞ :=
  ENNReal.ofReal H.η₂ * H.cell F m D d u none + ENNReal.ofReal (1 - H.η₂) * H.cell F m D d u (some (x, h))
variable {H A}
theorem Ex_hit (hH : H.Fine) (F : T → ℝ≥0∞) (m D u h) :
    Ex (H.hit A m D u h) F = Ex (H.S A).Px fun x => H.answer F m D ((H.S A).rdB x h D u) u x h := by
  simp only [hit, answer, cell, Ex_bind, Ex_map, Ex_bias hH.η₂_nonneg hH.η₂_le, if_true, Bool.false_eq_true, if_false]
theorem Ex_rest (hH : H.Fine) (θ : Fin n) (m : M) (μ D d u o) :
    Ex (unif Y) (fun y => Ex (piPMF fun _ : M => blank) fun f => valueAt (H.V A) θ m μ (D, d, update f m ((u, y), o))) =
      ENNReal.ofReal H.share * H.cell (valueAt (H.V A) θ m μ) m D d u o := by
  rw [Ex_unif_share _ H.passes, cell, Ex_comm]
  · rfl
  · intro y hy
    refine Ex_zero _ fun f => valueAt_zero (hH.sound A) θ m μ _ fun h => hy ?_
    simpa using h.2
theorem real_hit (hH : H.Fine) (θ : Fin n) (m : M) (μ) (R : Rm) :
    Ex (H.kind A false R) (valueAt (H.V A) θ m μ) = ENNReal.ofReal H.share * Ex (unif U) fun u => Ex (H.S A).Pg fun g =>
      Ex (H.hit A m ((H.S A).D false R) u ((H.S A).hint R u g)) (valueAt (H.V A) θ m μ) := by
  have b1 : (blank : PMF (Entry U Y X Hn)).map (fun e => ((e.1, none) : Entry U Y X Hn)) = blank := by
    rw [blank, PMF.map_comp]; rfl
  have b2 : ∀ w : X × Gf, ((unif (U × Y)).map fun v => (v, some (w.1, (H.S A).hint R v.1 w.2))).map
      (fun e : Entry U Y X Hn => ((e.1, none) : Entry U Y X Hn)) = blank := fun w => by
    rw [blank, PMF.map_comp]; rfl
  simp only [Ex_hit hH, (H.S A).rdB_real]
  rw [kind, if_neg Bool.false_ne_true, realWith, Ex_bind, Scheme.P, Ex_prod, Ex_comm, Ex_comm (unif U), ← Ex_mul_left]
  congr 1; funext g
  rw [Ex_comm (unif U), ← Ex_mul_left]
  congr 1; funext x
  rw [Ex_mix hH.η₂_nonneg hH.η₂_le, Ex_tape_at (hH.sound A) θ m μ _ _ b1, Ex_tape_at (hH.sound A) θ m μ _ _ (b2 (x, g))]
  rw [Ex_map]
  conv_lhs => enter [1, 2]; rw [blank, Ex_map]
  simp only [Ex_unif_prod]
  have e := fun u o => Ex_rest (A := A) hH θ m μ ((H.S A).D false R) ((H.S A).rd0 (x, g)) u o
  rw [blank] at e
  simp only [blank, e, answer, Ex_add, Ex_mul_left]
  ring
theorem cell_le {b : ℝ≥0} (hS : H.Smooth b) (hA : H.Good A) (u : U) (d : Dt) :
    (H.S A).P.map (fun w => (H.S A).rd1 w u) d ≤ b * (H.S A).mu d := by
  rw [← Ex_single, Ex_map, Scheme.P, Ex_prod, Ex_comm]
  refine Ex_le_const _ fun g => le_trans (le_of_eq ?_) (hS A hA ((H.S A).hint 0 u g) ((H.S A).D true 0) u d).1
  rw [← Ex_single, Ex_map]
  simp only [(H.S A).rdB_gad]
theorem gadget_hit (hH : H.Fine) {b : ℝ≥0} (hS : H.Smooth b) (hA : H.Good A) (θ : Fin n) (m : M) (μ) (R : Rm) :
    ENNReal.ofReal H.share * Ex (unif U) (fun u => Ex (H.S A).Pg fun g =>
      Ex (H.hit A m ((H.S A).D true R) u ((H.S A).hint R u g)) (valueAt (H.V A) θ m μ)) ≤
      b * Ex (H.gadget A (H.late A) R) (valueAt (H.V A) θ m μ) := by
  have h0 := hH.η₂_nonneg
  have h1 := hH.η₂_le
  have b1 : ∀ d, ((prodPMF (H.late A d) (unif Y)).map fun p =>
      (((p.1.1, p.2), p.1.2.map fun w => (w.1, (H.S A).hint R p.1.1 w.2)) : Entry U Y X Hn)).map
      (fun e => ((e.1, none) : Entry U Y X Hn)) = blank := fun d => by
    refine pmf_ext fun F => ?_
    simp only [blank, late, Ex_map, Ex_prod, Ex_bind, Ex_mix h0 h1, Ex_pure, Ex_const, ofReal_add_rest h0 h1, Ex_unif_prod]
  have e : Ex (H.gadget A (H.late A) R) (valueAt (H.V A) θ m μ) = ENNReal.ofReal H.share * Ex (unif U) fun u =>
      Ex (H.S A).mu fun d => Ex (Hybrids.cond (H.S A).P fun w => (H.S A).rd1 w u = d) fun w =>
        H.answer (valueAt (H.V A) θ m μ) m ((H.S A).D true R) d u w.1 ((H.S A).hint R u w.2) := by
    rw [gadget, Ex_bind, Ex_comm (unif U), ← Ex_mul_left]
    congr 1; funext d
    rw [Ex_tape_at (hH.sound A) θ m μ _ _ (b1 d)]
    simp only [late, Ex_map, Ex_prod, Ex_bind, Ex_mix h0 h1, Ex_pure, Ex_rest hH, Option.map_none, Option.map_some, answer,
      Ex_add, Ex_mul_left, Ex_const]
  rw [e, mul_left_comm, ← Ex_mul_left _ (b : ℝ≥0∞)]
  refine mul_le_mul' le_rfl (Ex_mono _ fun u => le_trans (le_of_eq ?_) (Ex_le_cond (H.S A).P _ _ (cell_le hS hA u)
    fun d w => H.answer (valueAt (H.V A) θ m μ) m ((H.S A).D true R) d u w.1 ((H.S A).hint R u w.2)))
  simp only [Ex_hit hH, (H.S A).rdB_gad]
  rw [Scheme.P, Ex_prod, Ex_comm]
theorem comp_sum (K : Rm → PMF T) (s : Bool) (θ : Fin n) (κ) : H.comp A K s θ κ n = ∑ m, Ex (H.PS A) fun R =>
    Ex (H.PP A) fun R' => Ex (K (R + R')) (valueAt (H.V A) θ m (H.others A κ ((H.S A).D s R) n)) := by
  simp only [comp, W_upon_true, W_valueAt, Ex_sum]
variable (H)

theorem slopeReal : H.SlopeReal := by
  intro hH b ch hb hS J hJ A hA κ
  have hb' : (1 : ℝ≥0∞) ≤ b := by exact_mod_cast hb
  simp only [singles, Fintype.sum_prod_type, comp_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun θ _ => Finset.sum_le_sum fun m _ => ?_
  have e : (Ex (H.PS A) fun R => Ex (H.PP A) fun R' => Ex (H.kind A false (R + R'))
      (valueAt (H.V A) θ m (H.others A κ ((H.S A).D false R) n))) = ENNReal.ofReal H.share * H.joint A false κ θ m := by
    simp only [real_hit hH, joint, W_valueAt, Ex_mul_left]
  rw [e, mul_left_comm, mul_left_comm _ (ENNReal.ofReal H.share)]
  refine mul_le_mul' le_rfl ((marked_joint hH hb hS hJ hA false κ θ m).1.trans ?_)
  rw [← butOne_mul θ]
  exact mul_le_mul' (mul_le_mul' le_rfl (le_mul_of_one_le_right' hb')) le_rfl

theorem slopeGadget : H.SlopeGadget := by
  intro hH b ch hb hS J hJ A hA κ
  simp only [singles, Fintype.sum_prod_type, comp_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun θ _ => Finset.sum_le_sum fun m _ => ?_
  have e : ENNReal.ofReal H.share * H.joint A true κ θ m ≤ b * Ex (H.PS A) fun R => Ex (H.PP A) fun R' =>
      Ex (H.gadget A (H.late A) (R + R')) (valueAt (H.V A) θ m (H.others A κ ((H.S A).D true R) n)) := by
    simp only [joint, W_valueAt]
    rw [← Ex_mul_left, ← Ex_mul_left]
    refine Ex_mono _ fun R => ?_
    rw [← Ex_mul_left, ← Ex_mul_left]
    exact Ex_mono _ fun R' => gadget_hit hH hS hA θ m _ _
  calc _ ≤ ENNReal.ofReal H.share * (ch * butOne θ b * (ENNReal.ofReal H.η₁ * H.joint A true κ θ m)) :=
        mul_le_mul' le_rfl (marked_joint hH hb hS hJ hA true κ θ m).2
    _ = ch * butOne θ b * (ENNReal.ofReal H.η₁ * (ENNReal.ofReal H.share * H.joint A true κ θ m)) := by ring
    _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' le_rfl e)
    _ = _ := by rw [← butOne_mul θ]; ring
end Hop
end Rime.Lemmas.OneRound.Tok
