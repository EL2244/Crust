import Pingo.Squares.Proof.Sizes
import Pingo.Squares.Proof.Tail

/-! # The test passes once the rounding errors are short along two directions -/
noncomputable section
namespace Pingo.Squares
open Finset Coin Relation
open scoped RealInnerProductSpace

/-- The six parts of the gap, as numbers. -/
theorem gap_numbers {b δ ϱ ρ A E₁ E₂ E₃ E₄ E₅ E₆ s n η : ℝ} (hδ : 0 < δ ∧ δ < 0.0027077) (hb : 0 ≤ b) (hρ : 0 ≤ ρ ∧ ρ ≤ 98377)
    (hA : |A| ≤ b * 1.000001) (h₁ : |E₁| ≤ b * 0.0000210001) (h₂ : |E₂| ≤ b * 7.4702) (h₃ : |E₃| ≤ b * 0.000001)
    (h₄ : |E₄| ≤ 24.02) (h₅ : |E₅| ≤ 1 / 2) (h₆ : |E₆| ≤ 1 / 2) (hs : |s| ≤ 1.001) (eρ : ρ = 2 ^ 12 * ϱ + E₆)
    (en : n = -(ϱ * A + E₃ + E₄) / 2 ^ 14 - b ^ 2 * δ / 2 ^ 29 + s)
    (eη : η = 2 ^ 63 * n + (2 ^ 34 * b ^ 2 * δ + E₅) + ρ * (2 ^ 24 * (2 ^ 13 * (A + E₁) + E₂))) :
    |η| ≤ 2 ^ 63 / δ * (δ + 0.0226 * (b * δ / 2 ^ 14) + 1 / 10 ^ 5) := by
  have e : η = 2 ^ 63 * s - 2 ^ 49 * E₃ - 2 ^ 49 * E₄ + E₅ + 2 ^ 37 * (E₆ * A) + 2 ^ 37 * (ρ * E₁) + 2 ^ 24 * (ρ * E₂) := by
    rw [eη, en, eρ]; ring
  have m₁ : |E₆ * A| ≤ 1 / 2 * (b * 1.000001) := by rw [abs_mul]; gcongr
  have m₂ : |ρ * E₁| ≤ 98377 * (b * 0.0000210001) := by rw [abs_mul, abs_of_nonneg hρ.1]; gcongr; exact hρ.2
  have m₃ : |ρ * E₂| ≤ 98377 * (b * 7.4702) := by rw [abs_mul, abs_of_nonneg hρ.1]; gcongr; exact hρ.2
  have e' : 2 ^ 63 / δ * (δ + 0.0226 * (b * δ / 2 ^ 14) + 1 / 10 ^ 5) =
      2 ^ 63 + 2 ^ 49 * 0.0226 * b + 2 ^ 63 * (1 / 10 ^ 5 / δ) := by
    have := hδ.1.ne'; field_simp
  have m₄ : 0.0036 ≤ 1 / 10 ^ 5 / δ := by rw [le_div_iff₀ hδ.1]; linarith [hδ.2]
  rw [e', e]
  rw [abs_le] at *
  constructor <;> linarith [m₁.1, m₁.2, m₂.1, m₂.2, m₃.1, m₃.2, h₃.1, h₃.2, h₄.1, h₄.2, h₅.1, h₅.2, hs.1, hs.2]

theorem tau_le : 7.47 + √257 / 2 ^ 32 ≤ (7.47001 : ℝ) := by
  have : √257 ≤ (17 : ℝ) := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  linarith

namespace Draws
variable {d : Draws} {r : Row} {P : Public} {O : Glaze.Vec 257 ≃ₗᵢ[ℝ] Glaze.Vec 257} {q : ℕ → ℝ} {n : ℤ}

/-- The secrets with any score `n`. -/
def withScore (d : Draws) (n : ℤ) (a : Fin 257 → ℤ) : Secrets := ⟨d.kappa, a, d.u, d.rho, n, d.sums⟩

/-- The premises, for a score that lies within 1.001 units of the padded score. -/
structure Core (d : Draws) (r : Row) (P : Public) (O : Glaze.Vec 257 ≃ₗᵢ[ℝ] Glaze.Vec 257) (q : ℕ → ℝ) (n : ℤ) : Prop where
  unit : |‖d.unit‖ - 1| ≤ 2⁻¹ ^ 60 ∧ ∀ t, |d.unit t| ≤ 1
  latent : ‖d.g - d.length • O d.unit‖ ≤ 2⁻¹ ^ 60
  score : |n - d.theta r P / delta| ≤ 1.001
  radius : max 8 (if d.shell P = 0 then 0 else q (d.shell P - 1)) - 2⁻¹ ^ 60 ≤ d.length ∧ d.length ≤ q (d.shell P) + 2⁻¹ ^ 60
  room : ∑ k, d.kc P k ^ 2 ≤ r.Bt ^ 2
  u : 0 ≤ d.u ∧ d.u < 2 ^ 32
  shift : 0 ≤ P.shift ∧ P.shift < 2 ^ 32
  sent : P.sent = shown n (∑ l : Fin 13, 2 ^ l.val * (d.sums l % 2) : ℤ)

theorem radius_near (d : Draws) (n : ℤ) (a : Fin 257 → ℤ) :
    2 ^ 12 * d.length - 1 / 2 < (d.withScore n a).radius ∧ (d.withScore n a).radius ≤ 2 ^ 12 * d.length + 1 / 2 := by
  have h1 : 2 ^ 100 * (d.withScore n a).radius ≤ d.rho + 2 ^ 99 := by simp only [Secrets.radius, withScore]; omega
  have h2 : d.rho - 2 ^ 99 < 2 ^ 100 * (d.withScore n a).radius := by simp only [Secrets.radius, withScore]; omega
  have h3 : (2 : ℝ) ^ 100 * (d.withScore n a).radius ≤ d.rho + 2 ^ 99 := by exact_mod_cast h1
  have h4 : (d.rho : ℝ) - 2 ^ 99 < 2 ^ 100 * (d.withScore n a).radius := by exact_mod_cast h2
  unfold length
  constructor <;> linarith

theorem Core.honest (hq : Ceilings q) (h : d.Core r P O q n) (a : Fin 257 → ℤ) : (d.withScore n a).Honest r P := by
  refine ⟨h.room, h.u, h.shift, ?_, h.sent⟩
  obtain ⟨h1, h2⟩ := d.radius_near n a
  obtain ⟨h3, h4⟩ := h.radius
  have hl : d.shell P < 16 := ((d.withScore n a).shell_mem P).1
  show (least (d.shell P) : ℤ) ≤ _ ∧ _ ≤ (Scores.ends (d.shell P) : ℤ)
  generalize (d.withScore n a).radius = ρ at *
  generalize d.shell P = l at *
  constructor
  · refine Int.lt_add_one_iff.1 (Int.cast_lt (R := ℝ) |>.1 ?_)
    unfold least
    split_ifs with h0
    · have := le_max_left (8 : ℝ) (if l = 0 then 0 else q (l - 1))
      push_cast; norm_num at h3 ⊢; linarith [h3.1]
    · have h5 := le_max_right (8 : ℝ) (if l = 0 then 0 else q (l - 1))
      rw [if_neg h0] at h3 h5
      have h6 := Int.ceil_lt_add_one (2 ^ 12 * q (l - 1))
      rw [hq _ (by omega)] at h6
      have h7 : ∀ k < 16, 1 ≤ Scores.ends k := by decide +kernel
      rw [Nat.cast_sub (h7 _ (by omega))]
      push_cast at h6 ⊢; norm_num at h3 h6 ⊢; linarith [h3.2]
  · refine Int.lt_add_one_iff.1 (Int.cast_lt (R := ℝ) |>.1 ?_)
    have h6 := Int.le_ceil (2 ^ 12 * q l)
    rw [hq _ hl] at h6
    push_cast at h6 ⊢; norm_num at h4 h6 ⊢; linarith

theorem Core.rounded_le (h : d.Core r P O q n) (w : Fin 257 → Fin (2 ^ 32)) (t : Fin 257) : |rounded d.hat w t| ≤ 2 ^ 13 := by
  have h1 : |(2 ^ 80 : ℝ)⁻¹ * d.hat t| ≤ 1 := h.unit.2 t
  rw [abs_mul, abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity), mul_one] at h1
  have h2 : |d.hat t| ≤ 2 ^ 80 := by exact_mod_cast h1
  have := (w t).2
  unfold rounded
  rw [abs_le] at h2 ⊢
  omega

theorem Core.passes (hr : Tuned r) (hq : Ceilings q) (hn : Near close P.matrix O) (h : d.Core r P O q n)
    {a : Fin 257 → ℤ} (he : ∀ t, |(a t : ℝ) - d.hat t / 2 ^ 67| < 1 + 2⁻¹ ^ 32)
    (h1 : |⟪d.unit, real a - (2 ^ 67 : ℝ)⁻¹ • real d.hat⟫| ≤ (7.47 + √257 / 2 ^ 32) * ‖d.unit‖)
    (h2 : |⟪back P.matrix (real ((d.withScore n a).key r P)), real a - (2 ^ 67 : ℝ)⁻¹ • real d.hat⟫| ≤
      (7.47 + √257 / 2 ^ 32) * ‖back P.matrix (real ((d.withScore n a).key r P))‖) : (d.withScore n a).Passes r P := by
  have hx := h.honest hq a
  obtain ⟨ρ1, ρ2⟩ := d.radius_near n a
  set x := d.withScore n a with hxd
  set e := real a - (2 ^ 67 : ℝ)⁻¹ • real d.hat with hed
  set k := real (x.key r P) with hkd
  have ea : real a = (2 ^ 13 : ℝ) • d.unit + e := by
    rw [hed, Draws.unit, smul_smul, show (2 ^ 13 : ℝ) * (2 ^ 80)⁻¹ = (2 ^ 67)⁻¹ by norm_num]; abel
  obtain ⟨u1, u2⟩ := abs_le.1 h.unit.1
  have u3 : ‖d.unit‖ ≤ 1.000001 := by norm_num at u2 ⊢; linarith
  have τ := tau_le
  -- the length of the direction
  have e2 : ‖e‖ ^ 2 ≤ 257.01 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine (sum_le_card_nsmul _ _ (1.00001 ^ 2) fun t _ => ?_).trans (by simp; norm_num)
    have : e t = a t - d.hat t / 2 ^ 67 := by simp only [hed, real, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, inv_mul_eq_div]
    rw [this]
    exact sq_le_sq' (by have := (abs_lt.1 (he t)).1; norm_num at this ⊢; linarith)
      (by have := (abs_lt.1 (he t)).2; norm_num at this ⊢; linarith)
  have es : (x.slack : ℝ) = 8200 ^ 2 - (2 ^ 26 * ‖d.unit‖ ^ 2 + 2 ^ 14 * ⟪d.unit, e⟫ + ‖e‖ ^ 2) := by
    have : ‖real a‖ ^ 2 = ∑ t, (a t : ℝ) ^ 2 := EuclideanSpace.real_norm_sq_eq _
    rw [ea, norm_add_sq_real, norm_smul, real_inner_smul_left, Real.norm_of_nonneg (by positivity)] at this
    simp only [Secrets.slack, hxd, withScore]
    push_cast; rw [← this]; ring
  have i1 : |⟪d.unit, e⟫| ≤ 7.4702 := h1.trans ((mul_le_mul τ u3 (norm_nonneg _) (by norm_num)).trans (by norm_num))
  have q1 : ‖d.unit‖ ^ 2 ≤ (1 + 2⁻¹ ^ 60) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
  have q2 : (1 - 2⁻¹ ^ 60) ^ 2 ≤ ‖d.unit‖ ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have s1 : (0 : ℝ) ≤ x.slack ∧ (x.slack : ℝ) < 2 ^ 18 := by
    rw [abs_le] at i1
    norm_num at q1 q2
    constructor <;> linarith [i1.1, i1.2, sq_nonneg ‖e‖]
  refine ⟨by exact_mod_cast s1.1, by exact_mod_cast s1.2, ?_⟩
  -- the gap
  have hb : (0 : ℝ) ≤ r.Bt := Nat.cast_nonneg _
  have nk : ‖k‖ ≤ r.Bt := Secrets.norm_key hx
  obtain ⟨r1, r2, -⟩ := Secrets.radius_mem hx
  have r3 : (0 : ℝ) ≤ x.radius ∧ (x.radius : ℝ) ≤ 98377 := ⟨by exact_mod_cast (by omega : 0 ≤ x.radius), by exact_mod_cast r2⟩
  have r4 : (2 : ℝ) ^ 15 ≤ x.radius := by exact_mod_cast r1
  have l1 : |d.length| ≤ 24.018 := abs_le.2 ⟨by linarith, by linarith [r3.2]⟩
  have cs : ∀ {v : Glaze.Vec 257} {c : ℝ}, ‖v‖ ≤ c → |⟪k, v⟫| ≤ r.Bt * c := fun hv =>
    (abs_real_inner_le_norm _ _).trans (mul_le_mul nk hv (norm_nonneg _) hb)
  have g1 : ‖d.g‖ ≤ 24.02 := by
    have := norm_add_le (d.g - d.length • O d.unit) (d.length • O d.unit)
    rw [sub_add_cancel, norm_smul, O.norm_map, Real.norm_eq_abs] at this
    have h3 := mul_le_mul l1 u3 (norm_nonneg _) (by norm_num)
    have h4 := h.latent
    norm_num at h3 h4 ⊢; linarith
  obtain ⟨p1, -, p3, p4⟩ := Secrets.pad_mem hx
  have eN : (r.Bt : ℝ) ^ 2 - ∑ j, (d.kc P j : ℝ) ^ 2 = x.room r P := by
    simp only [Secrets.room]; push_cast; rfl
  have p5 : |√(x.room r P : ℝ) - x.pad r P| ≤ 1 := by
    have a1 : (x.pad r P : ℝ) ≤ √(x.room r P : ℝ) := Real.le_sqrt_of_sq_le (by exact_mod_cast p3)
    have a2 : √(x.room r P : ℝ) ≤ x.pad r P + 1 := Real.sqrt_le_iff.2
      ⟨by exact_mod_cast (by omega : 0 ≤ x.pad r P + 1), by exact_mod_cast (by nlinarith : x.room r P ≤ (x.pad r P + 1) ^ 2)⟩
    rw [abs_le]; constructor <;> linarith
  have ek : ⟪d.padded r P, d.g⟫ = ⟪k, d.g⟫ + (√(x.room r P : ℝ) - x.pad r P) * d.g (Fin.last 256) := by
    simp only [inner_eq, Fin.sum_univ_castSucc (n := 256), padded, hkd, real, Secrets.key, Fin.snoc_castSucc, Fin.snoc_last, eN]
    rw [show x.kc P = d.kc P from rfl]; ring
  have hδ := Scores.Proof.delta_mem
  have h0 : 0 < delta := Scores.Proof.delta_pos
  have key := gap_numbers (b := r.Bt) (δ := delta) (ϱ := d.length) (ρ := x.radius) (A := ⟪k, O d.unit⟫)
    (E₁ := ⟪k, turn P.matrix d.unit - O d.unit⟫) (E₂ := ⟪back P.matrix k, e⟫) (E₃ := ⟪k, d.g - d.length • O d.unit⟫)
    (E₄ := (√(x.room r P : ℝ) - x.pad r P) * d.g (Fin.last 256)) (E₅ := r.half - 2 ^ 34 * r.Bt ^ 2 * delta)
    (E₆ := x.radius - 2 ^ 12 * d.length) (s := n - d.theta r P / delta) (n := n) (η := x.gap r P) ⟨h0, hδ.2⟩ hb r3
    (cs (by rw [O.norm_map]; exact u3))
    (cs ((hn d.unit).trans ((mul_le_mul_of_nonneg_left u3 (by unfold close; norm_num)).trans (by unfold close; norm_num))))
    (by
      have a1 := (norm_back hn (by unfold close; norm_num) k).trans (mul_le_mul_of_nonneg_left nk (by unfold close; norm_num))
      refine h2.trans ((mul_le_mul τ a1 (norm_nonneg _) (by norm_num)).trans ?_)
      unfold close; nlinarith)
    (cs (h.latent.trans (by norm_num)))
    (by
      rw [abs_mul]
      have := mul_le_mul p5 ((PiLp.norm_apply_le d.g (Fin.last 256)).trans g1) (norm_nonneg _) zero_le_one
      rwa [one_mul] at this)
    (half_near hr) (abs_le.2 ⟨by linarith, by linarith⟩) h.score (by ring)
    (by
      rw [theta, real_inner_smul_left, ek, inner_sub_right, real_inner_smul_right, dev_eq]
      unfold varpi; field_simp; ring)
    (by
      have : x.a = a := rfl
      simp only [Secrets.gap]
      push_cast
      rw [Secrets.product_eq, ← hkd, this, inner_turn, ea, inner_add_right, real_inner_smul_right, ← inner_turn, inner_sub_right k,
        show x.n = n from rfl]
      ring)
  rw [← dev_eq, ← Int.cast_abs] at key
  rw [hr.theta]
  exact Int.le_floor.2 key
end Draws

end Pingo.Squares
