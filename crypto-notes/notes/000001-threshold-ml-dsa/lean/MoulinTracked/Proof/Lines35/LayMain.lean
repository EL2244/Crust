import MoulinTracked.Proof.Lines35.KernSum
import MoulinTracked.Proof.Lines35.LayGeo

open Finset
open scoped Classical

namespace MoulinTracked.Proof.Lines35.Lay

open Moulin.Proof.Renyi MoulinTracked.Proof.Lines35.Sharp MoulinTracked.Proof.Lines35.High MoulinTracked.Proof.Lines35.Quad MoulinTracked.Proof.Lines35.Kern

structure Bd where
  (f n L : ℕ)
  (t κ α β q s s' Φ0 Φ1 Φ2 : ℚ)

def Bd.θ (b : Bd) : ℚ := (1 - 35 / b.f) * b.α + 35 / b.f * b.β
def Bd.top (b : Bd) : ℚ := max (b.κ * cc * b.s ^ 2 - b.θ * b.s) (b.κ * cc * b.s' ^ 2 - b.θ * b.s')
def Bd.val (b : Bd) : ℚ := b.top - b.κ * cc * 1719569 + b.β * 35155 / b.f +
  ((1 - 35 / b.f) * (b.q + 1719569 * b.α ^ 2 / 2) + (407345 * b.Φ0 + 0 * b.Φ1 + 268495 * b.Φ2) / b.f)
def Bd.OK (b : Bd) : Prop :=
  35 ≤ b.f ∧ 0 ≤ b.t ∧ b.κ = (1 - 35 / b.f) * b.t ∧ 2 * b.t * mu < 1 ∧ qL b.t b.n ≤ b.q ∧ 0 ≤ b.β ∧ b.val ≤ b.L
def Bd.Φ (b : Bd) : ℕ → ℚ
  | 0 => b.Φ0
  | 1 => b.Φ1
  | _ => b.Φ2

instance (b : Bd) : Decidable b.OK := by unfold Bd.OK; infer_instance

def Bd.Line (b : Bd) (w : ℝ) : Prop :=
  ∀ l, avg (fun ζ => summand w 1 b.κ b.f l ζ * Real.exp (b.β * ol ζ)) ≤ Real.exp (b.Φ (lineType l))

noncomputable def pr (w : ℝ) (ζ : Point → Bool) : ℝ := ∏ l, |1 + w * DeltaW (nHat 1) l fun k => ζ (point l k)|

theorem band_at {b : Bd} {w : ℝ} (h : b.OK) (hL : b.Line w) :
    avg (fun ζ => if (b.s : ℝ) ≤ ov ζ ∧ ov ζ ≤ b.s' then pr w ζ else 0) ≤ Real.exp b.L := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have f1 : (35 : ℚ) ≤ b.f := by exact_mod_cast h1
  have k0 : 0 ≤ b.κ * cc := mul_nonneg (h3 ▸ mul_nonneg (sub_nonneg.2 ((div_le_one (by linarith)).2 f1)) h2) c_geo.2.1
  have e1 := rc (show b.κ * cc * b.s ^ 2 - b.θ * b.s ≤ b.top from le_max_left _ _)
  have e2 := rc (show b.κ * cc * b.s' ^ 2 - b.θ * b.s' ≤ b.top from le_max_right _ _)
  have e3 := rc h7
  have e4 := congrArg (Rat.cast : ℚ → ℝ) h3
  simp only [Bd.θ, Bd.val] at e1 e2 e3
  push_cast at e1 e2 e3 e4
  refine (band point (fun l : Fin H => dir l) lines_inj (fun l ζ => |1 + w * DeltaW (nHat 1) l ζ|) (fun l ζ => corr l ζ ^ 2 - uu l)
    (fun _ => ol) (fun _ _ => abs_nonneg _) ov (Φ := fun l => (b.Φ (lineType l) : ℝ)) (e := b.top) h1 (by omega)
    (by simpa only [Nat.cast_ofNat] using e4)
    (by exact_mod_cast k0) (by exact_mod_cast h6) ol_sum (quadLay b.n h2 h4 h5 b.α) hL (by simpa only [Nat.cast_ofNat] using e1)
    (by simpa only [Nat.cast_ofNat] using e2)).trans (Real.exp_le_exp.2 ?_)
  rw [sum_type fun τ => (b.Φ τ : ℝ)]
  simpa only [Nat.cast_ofNat, Bd.Φ] using e3

def Chain (B : ℕ → Bd) (n LA : ℕ) : Prop :=
  (B 0).s ≤ 0 ∧ (∀ i < n, (B i).s' = (B (i + 1)).s) ∧ 1719569 ≤ (B n).s' ∧ (∀ i < n + 1, (B i).OK ∧ (B i).L ≤ LA) ∧
    ∑ i ∈ range (n + 1), (1000 / 2718 : ℚ) ^ (LA - (B i).L) ≤ 1 / 2

instance (B : ℕ → Bd) (n LA : ℕ) : Decidable (Chain B n LA) := by unfold Chain; infer_instance

theorem gen_lay {B : ℕ → Bd} {n LA : ℕ} {w : ℝ} (h : Chain B n LA) (hL : ∀ i < n + 1, (B i).Line w) :
    genW (nHat 1) w ≤ Real.exp LA := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have key := bands (P := pr w) (S := ov) (fun ζ => prod_nonneg fun _ _ => abs_nonneg _) (fun ζ => prod_congr rfl fun l _ => by
      simpa [summand] using summand_not w 1 0 1 l fun k => ζ (point l k)) (fun ζ => by
      simp only [ov, dotProduct, ← sum_neg_distrib]
      exact sum_congr rfl fun P _ => by unfold sgn; cases h : ζ P <;> simp [h])
    (s := fun i => if i ≤ n then ((B i).s : ℝ) else (B n).s') (E := fun i => Real.exp (B i).L) (n := n)
    (by rw [if_pos n.zero_le]; exact_mod_cast h1)
    (fun ζ => by rw [if_neg (by omega)]; exact (ov_le ζ).trans (by exact_mod_cast h3)) fun i hi => by
      have e : (if i + 1 ≤ n then ((B (i + 1)).s : ℝ) else (B n).s') = (B i).s' := by
        split_ifs with g
        · rw [h2 i g]
        · rw [show i = n by omega]
      rw [if_pos (by omega : i ≤ n), e]
      exact band_at (h4 i hi).1 (hL i hi)
  have e : ∀ i ∈ range (n + 1), Real.exp (B i).L ≤ Real.exp LA * (1000 / 2718) ^ (LA - (B i).L) := fun i hi => by
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (h4 i (mem_range.1 hi)).2
    rw [hj, Nat.add_sub_cancel_left, Nat.cast_add, Real.exp_add, mul_assoc, ← mul_one (j : ℝ), Real.exp_nat_mul, ← mul_pow]
    exact le_mul_of_one_le_right (Real.exp_pos _).le (one_le_pow₀ (by linarith [Real.exp_one_gt_d9]))
  have h6 := rc h5
  push_cast at h6
  rw [genW_eq]
  refine le_trans (div_le_div_of_nonneg_right (sum_le_sum fun ζ _ => (le_abs_self _).trans (le_of_eq (abs_prod _ _)))
    (by positivity)) (key.trans ?_)
  have := (sum_le_sum e).trans ((mul_sum _ _ _).symm.le.trans (mul_le_mul_of_nonneg_left h6 (Real.exp_pos _).le))
  linarith

end MoulinTracked.Proof.Lines35.Lay
