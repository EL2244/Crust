import Refine.Pingo.Proof.Shape.Consts
import Pingo.Scores.Proof.Fixed.Centre
/-! # A passing rest at the roots -/
noncomputable section
namespace Refine.Pingo
open Finset hiding val
open Real Matrix Common.Negacyclic _root_.Pingo _root_.Pingo.Coin _root_.Pingo.Relation _root_.Pingo.Squares _root_.Pingo.Scores.Proof
open _root_.Pingo.Scores _root_.Pingo.Scores.Fixed
open _root_.Glaze (Elt avg times Checked)
open _root_.Glaze.Proof
namespace Sh

variable (r : Row) (z : Fin 11 → Fin 256 → ℤ) (D : ℤ) (κ : Fin 128 → ℤ)
def gAt (k : Fin 128) : ℤ := atRoots (load r z D) k / 2 ^ 120
def sqAt (k : Fin 128) : ℤ := inverseAt κ k ^ 2 / 2 ^ 96
def phiAt (k : Fin 128) : ℤ := sqAt κ k * 2 ^ 96 / (2 ^ 96 + isqrt ((2 ^ 96 - gAt r z D k * sqAt κ k / 2 ^ 120) * 2 ^ 96))
def partAt : Part := ⟨0, fun j t => z j t / D, κ⟩
/-- K is the inverse of kappa at the roots, and γ is Gamma. -/
structure Near (K γ : Fin 128 → ℝ) : Prop where
  range : ∀ k, 11 ≤ K k ∧ K k ≤ 1024 ∧ 0 ≤ γ k ∧ γ k * K k ^ 2 ≤ 0.99 ∧ γ k ≤ 0.0075
  value : ∀ k, |atRoots κ k - 2 ^ 120 * (varpi / K k)| ≤ 2 ^ 25
  inverse : ∀ k, |inverseAt κ k - 2 ^ 96 * K k| ≤ 2
  load : ∀ k, |gAt r z D k - 2 ^ 120 * γ k| ≤ 514
  phi : ∀ k, |phiAt r z D κ k - 2 ^ 96 * (K k ^ 2 / (1 + √(1 - γ k * K k ^ 2)))| ≤ 700 * K k ^ 2
  root : ∀ j : Fin 256, ∃ k : Fin 128, ((partAt z D κ).checked r).load j = γ k ∧ ∀ a, val a j = val a k

variable {r z D κ}
theorem varpi_ge : 6000000 ≤ varpi := by rw [varpi, le_div_iff₀ Relation.delta_pos]; linarith [delta_mem.2]
theorem near_of (hr : r ∈ rows) (D0 : 0 < D) (hs : Spread r (shaped r z D)) : ∃ K γ, Near r z D (shaped r z D) K γ := by
  obtain ⟨v1, v2⟩ := variances_ge hr
  have hw := (rowsWide_proof r hr).1
  have hB := (tuned_of hr).deviation
  set x := partAt z D (shaped r z D) with ex
  have pass : x.Passes r := (passes_of_spread 0 hB hw D0 hs).2
  obtain ⟨room, -, -, small, -⟩ := room_proof r x pass
  set R := x.checked r with eR
  have Dp : (0 : ℝ) < D := by exact_mod_cast D0
  have d2 : ∀ p, R.dev p ^ 2 = variance r (decide (5 ≤ p.val)) := fun p => (dev_sq hr x p).trans (variance_cast r p).symm
  have poly : ∀ p, R.poly p = (D : ℝ)⁻¹ • lift (z p) := fun p => funext fun t => div_eq_inv_mul _ _
  have hϖ := varpi_ge
  set γ : Fin 128 → ℝ := fun t => gamma r z D (t.castLE (by omega))
  set kv : ℕ → ℝ := fun j => val (fun t => x.kappa t) j / varpi
  have eΓ : ∀ j, R.load j = val γ j := fun j => by
    have e : gamma r z D = ∑ p, (scale r D p)⁻¹ • mul (lift (z p)) (conj (lift (z p))) := funext fun t => by
      rw [gamma, Finset.sum_apply]; exact sum_congr rfl fun p _ => div_eq_inv_mul _ _
    have := value_whole' γ j
    rw [whole_of_conj conj_gamma, e, value_sum] at this
    simp only [value_smul, value_gram] at this
    rw [Checked.load]
    refine Complex.ofReal_injective (Eq.trans ?_ this)
    rw [Complex.ofReal_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [poly, value_smul, norm_mul, d2, scale, ← Complex.ofReal_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
    congr 1; field_simp
  have eκ : ∀ j, Glaze.value R.kappa j = kv j := fun j => by
    have := conj_value pass.1 j
    rw [← Complex.conj_eq_iff_re.1 this, value_kappa]
  have facts : ∀ j : Fin 256, 2⁻¹ ^ 10 ≤ kv j ∧ kv j ≤ 0.086 ∧ 0 ≤ val γ j ∧ val γ j ≤ 0.99 * kv j ^ 2 := fun j => by
    have a := pass.2.1 j; have b := room j; have c := pass.2.2.1 j
    have ω : 0.01 ≤ R.reserve := le_max_of_le_right (by
      have := (Nat.cast_le (α := ℝ)).2 (row_widths r hr).1
      rw [le_div_iff₀ (by linarith)]; simp only [variances]; push_cast at this ⊢; linarith)
    have ω1 : R.reserve < 1 := max_lt ((div_lt_one (by linarith)).2 (by linarith)) ((div_lt_one (by linarith)).2 (by linarith))
    rw [Checked.kappaSq, div_le_iff₀ (by linarith), eΓ] at c
    rw [eκ, Complex.ofReal_re] at a b c
    exact ⟨a, by linarith, eΓ j ▸ load_nonneg R j, c.trans (by nlinarith [sq_nonneg (kv j)])⟩
  set K : Fin 128 → ℝ := fun k => (kv k)⁻¹
  have at128 : ∀ k : Fin 128, 2⁻¹ ^ 10 ≤ kv k ∧ kv k ≤ 0.086 ∧ 0 ≤ val γ k ∧ val γ k ≤ 0.99 * kv k ^ 2 := fun k =>
    facts (k.castLE (by omega))
  have hK : ∀ k : Fin 128, 0 < kv k ∧ 11 ≤ K k ∧ K k ≤ 1024 ∧ val γ k * K k ^ 2 ≤ 0.99 ∧ val γ k ≤ 0.0075 := fun k => by
    obtain ⟨a, b, c, d⟩ := at128 k
    have p : 0 < kv k := lt_of_lt_of_le (by positivity) a
    refine ⟨p, (le_inv_comm₀ (by norm_num) p).2 (by linarith), (inv_le_comm₀ p (by norm_num)).2 (by linarith), ?_, by nlinarith⟩
    rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]; exact d
  have γ0 : gamma r z D 0 ≤ 0.0075 := (passes_of_spread 0 hB hw D0 hs).1.trans (by norm_num)
  have hv : ∀ k : Fin 128, |atRoots x.kappa k - 2 ^ 120 * (varpi * kv k)| ≤ 2 ^ 25 := fun k => by
    have a := atRoots_near x.kappa k (M := 2 ^ 18) (by positivity) fun t _ => by exact_mod_cast (small hB t).le
    rw [show varpi * kv k = val (fun t => x.kappa t) k from mul_div_cancel₀ _ Squares.varpi_pos.ne']; exact a.trans_eq (by norm_num)
  have hi : ∀ k, |(inverseAt x.kappa k : ℝ) - 2 ^ 96 * K k| ≤ 2 := fun k => by
    have := inverse_near (k := kv k) (ϖ := varpi) (A := atRoots x.kappa k) (at128 k).1 (at128 k).2.1 hϖ (hv k)
    rwa [div_eq_mul_inv] at this
  refine ⟨K, fun k => val γ k, fun k => ⟨(hK k).2.1, (hK k).2.2.1, (at128 k).2.2.1, (hK k).2.2.2⟩, fun k => ?_, hi, load_floor hw D0 γ0,
    fun k => phi_near (hK k).2.1 (hK k).2.2.1 (at128 k).2.2.1 (hK k).2.2.2.1 (hi k) (load_floor hw D0 γ0 k), fun j => ?_⟩
  · rw [show varpi / K k = varpi * kv k from div_inv_eq_mul _ _]; exact hv k
  · obtain ⟨k, hk⟩ := fold_root j
    exact ⟨k, (eΓ j).trans (hk _), hk⟩

variable {K γ : Fin 128 → ℝ} (h : Near r z D κ K γ) (k : Fin 128)
include h
theorem Near.share : 0 ≤ K k ^ 2 / (1 + √(1 - γ k * K k ^ 2)) ∧ K k ^ 2 / (1 + √(1 - γ k * K k ^ 2)) ≤ K k ^ 2 / 1.1 :=
  ⟨by positivity, div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by
    have : 0.1 ≤ √(1 - γ k * K k ^ 2) := le_sqrt_of_sq_le (by linarith [(h.range k).2.2.2.1])
    linarith)⟩
theorem Near.sq : 121 ≤ K k ^ 2 ∧ K k ^ 2 ≤ 2 ^ 20 := by obtain ⟨a, b, -⟩ := h.range k; constructor <;> nlinarith
/-- The values that the last loop of shape meets. -/
theorem Near.ints : (2 ^ 100 ≤ atRoots κ k / 2 ^ 24 ∧ atRoots κ k / 2 ^ 24 ≤ 2 ^ 120) ∧ (0 ≤ inverseAt κ k ∧ inverseAt κ k ≤ 2 ^ 106 + 2) ∧
    |gAt r z D k| ≤ 2 ^ 114 ∧ gAt r z D k * sqAt κ k / 2 ^ 120 ≤ 2 ^ 96 ∧ |phiAt r z D κ k| ≤ 2 ^ 116 - 2 ^ 100 := by
  obtain ⟨a, b, c, d, e⟩ := h.range k
  have v := abs_le.1 (h.value k); have i := abs_le.1 (h.inverse k); have l := abs_le.1 (h.load k); have p := abs_le.1 (h.phi k)
  obtain ⟨s0, s1⟩ := h.share k; obtain ⟨k0, k1⟩ := h.sq k
  have w1 : varpi ≤ 2 ^ 23 := varpi_mem.2.trans (by exact_mod_cast (show vHi ≤ 2 ^ 23 by decide +kernel))
  have q0 : 5000 ≤ varpi / K k := by rw [le_div_iff₀ (by linarith)]; linarith [varpi_ge]
  have q1 : varpi / K k ≤ 2 ^ 23 := (div_le_self (by linarith [varpi_ge]) (by linarith)).trans w1
  have A0 : (2 : ℤ) ^ 125 ≤ atRoots κ k := by exact_mod_cast (show (2 : ℝ) ^ 125 ≤ atRoots κ k by norm_num at v ⊢; linarith [v.1])
  have A1 : atRoots κ k ≤ 2 ^ 144 := by exact_mod_cast (show (atRoots κ k : ℝ) ≤ 2 ^ 144 by norm_num at v q1 ⊢; linarith [v.2])
  have I0 : 0 ≤ inverseAt κ k := by exact_mod_cast (show (0 : ℝ) ≤ inverseAt κ k by linarith [i.1])
  have I1 : inverseAt κ k ≤ 2 ^ 106 + 2 := by exact_mod_cast (show (inverseAt κ k : ℝ) ≤ 2 ^ 106 + 2 by norm_num at i ⊢; linarith [i.2])
  refine ⟨⟨by omega, by omega⟩, ⟨I0, I1⟩, ?_, ?_, ?_⟩
  · exact_mod_cast (show |(gAt r z D k : ℝ)| ≤ 2 ^ 114 by rw [abs_le]; norm_num at l ⊢; constructor <;> linarith [l.1, l.2])
  · refine Int.ediv_le_of_le_mul (by positivity) ?_
    have j0 : (0 : ℝ) ≤ sqAt κ k := by exact_mod_cast Int.ediv_nonneg (sq_nonneg (inverseAt κ k)) (by positivity : (0 : ℤ) ≤ 2 ^ 96)
    have j1 : (sqAt κ k : ℝ) * 2 ^ 96 ≤ inverseAt κ k ^ 2 := by
      exact_mod_cast (show sqAt κ k * 2 ^ 96 ≤ inverseAt κ k ^ 2 from Int.ediv_mul_le _ (by positivity))
    have I0 : (0 : ℝ) ≤ inverseAt κ k := by exact_mod_cast I0
    have j2 : (inverseAt κ k : ℝ) ^ 2 ≤ (2 ^ 96 * K k + 2) ^ 2 := pow_le_pow_left₀ I0 (by linarith [i.2]) 2
    have j3 : (sqAt κ k : ℝ) ≤ 2 ^ 96 * K k ^ 2 + 4097 := by norm_num at j1 j2 ⊢; nlinarith
    have m : (gAt r z D k : ℝ) * sqAt κ k ≤ (2 ^ 120 * γ k + 514) * (2 ^ 96 * K k ^ 2 + 4097) :=
      (mul_le_mul_of_nonneg_right (by linarith [l.2]) j0).trans (mul_le_mul_of_nonneg_left j3 (by positivity))
    exact_mod_cast (show (gAt r z D k : ℝ) * sqAt κ k ≤ 2 ^ 96 * 2 ^ 120 by norm_num at m k1 ⊢; nlinarith)
  · rw [le_div_iff₀ (by norm_num)] at s1
    generalize K k ^ 2 / (1 + √(1 - γ k * K k ^ 2)) = F at *
    exact_mod_cast (show |(phiAt r z D κ k : ℝ)| ≤ 2 ^ 116 - 2 ^ 100 by rw [abs_le]; norm_num at s1; constructor <;> linarith [p.1, p.2])
end Sh

end Refine.Pingo
