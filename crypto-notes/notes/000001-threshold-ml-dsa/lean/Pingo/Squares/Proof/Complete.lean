import Pingo.Squares.Proof.Gap
import Glaze.Proof.Spectrum
import Common.Tools.RingConj

/-! # Lemma B, for the programs and for exact draws -/
noncomputable section
namespace Pingo.Squares
open Finset Common Coin Relation
open scoped RealInnerProductSpace Matrix

variable {r : Row} {P : Public} {O : Glaze.Vec 257 ≃ₗᵢ[ℝ] Glaze.Vec 257} {q : ℕ → ℝ}

namespace Draws
variable {d : Draws} {n : ℤ}

theorem Core.chance {known : Fin 13 → ℤ} (hr : Tuned r) (hq : Ceilings q) (hn : Near close P.matrix O)
    (h : d.Core r P O q n) (hk : Known known d.sums) : (direction d.hat).toOuterMeasure
      {a | ¬∃ s, (d.withScore n a).entries r P = some s ∧ Holds r P s ∧ Table known s} ≤ 2⁻¹ ^ 159 := by
  obtain ⟨t1, t2⟩ := tail_proof d.hat
  rw [← half_pow 159]
  refine le_trans ?_ (add_le_add (t1 d.unit) (t1 (back P.matrix (real ((d.withScore n 0).key r P)))))
  refine le_trans (PMF.toOuterMeasure_mono _ fun a ⟨ha, hs⟩ => ?_) (MeasureTheory.measure_union_le _ _)
  obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hs
  by_contra hc
  simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_lt] at hc
  have hp := h.passes hr hq hn (t2 w) hc.1 hc.2
  have hx := h.honest hq (rounded d.hat w)
  exact ha ⟨_, if_pos hp, (meets_proof r P _ hr.deviation hx hp).1,
    (sizes_proof r P _ O known hr hn hx (h.rounded_le w) hk hp).1⟩

theorem core (h : d.Precise r P O q) (h' : d.Ranged r P) : d.Core r P O q (scored d.X d.u₁ d.u₂ d.u₃) := by
  refine ⟨h.unit, h.latent, ?_, h.radius, h'.room, h'.u, h'.shift, h'.sent⟩
  obtain ⟨c1, c2⟩ := Scores.Proof.offset_mem
  have c3 := abs_le.1 (abs_sub_round (2 ^ 80 * Scores.offset))
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := h'.dither
  obtain ⟨s1, s2⟩ := abs_le.1 h.score
  generalize d.theta r P / delta = θ at *
  have b : 2 ^ 80 * scored d.X d.u₁ d.u₂ d.u₃ ≤ d.X + 2 ^ 70 - round (2 ^ 80 * Scores.offset) + 2 ^ 80 ∧
      d.X - 2 ^ 70 - round (2 ^ 80 * Scores.offset) - 2 ^ 80 ≤ 2 ^ 80 * scored d.X d.u₁ d.u₂ d.u₃ := by
    simp only [scored]; split_ifs <;> omega
  have b1 : (2 : ℝ) ^ 80 * scored d.X d.u₁ d.u₂ d.u₃ ≤ d.X + 2 ^ 70 - round (2 ^ 80 * Scores.offset) + 2 ^ 80 := by
    exact_mod_cast b.1
  have b2 : (d.X : ℝ) - 2 ^ 70 - round (2 ^ 80 * Scores.offset) - 2 ^ 80 ≤ 2 ^ 80 * scored d.X d.u₁ d.u₂ d.u₃ := by
    exact_mod_cast b.2
  generalize round (2 ^ 80 * Scores.offset) = R at *
  rw [abs_le]
  norm_num at s1 s2 c1 c2 c3 b1 b2 ⊢
  constructor <;> linarith [c3.1, c3.2]
end Draws

theorem rounds_proof : Rounds := by
  refine ⟨fun r P d O q hq h h' w => ⟨(Draws.core h h').honest hq _, (Draws.core h h').rounded_le w⟩, ?_⟩
  have : (2 : ℝ) ^ (-16.2 : ℝ) ≤ 1334 / 10 ^ 8 := by
    refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by norm_num) ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), show (-16.2 : ℝ) * (5 : ℕ) = ((-81 : ℤ) : ℝ) by norm_num,
      Real.rpow_intCast]
    norm_num
  unfold close; linarith

theorem complete_proof : Complete := fun _ _ _ _ _ _ hr hq hn h h' hk => (Draws.core h h').chance hr hq hn hk

theorem floor_near (k : ℕ) (y : ℝ) : 0 ≤ y - ⌊2 ^ k * y⌋ / 2 ^ k ∧ y - ⌊2 ^ k * y⌋ / 2 ^ k ≤ 2⁻¹ ^ k := by
  have h0 : (0 : ℝ) < 2 ^ k := by positivity
  have e : y - ⌊2 ^ k * y⌋ / 2 ^ k = Int.fract (2 ^ k * y) / 2 ^ k := by unfold Int.fract; field_simp
  rw [e, inv_pow, ← one_div]
  exact ⟨div_nonneg (Int.fract_nonneg _) h0.le, div_le_div_of_nonneg_right (Int.fract_lt_one _).le h0.le⟩

namespace Exact
variable {e : Exact} {m : ℕ} {p : Glaze.Party m 256}

/-- The exact draws as values of programs with the precisions of the lemma. -/
def draws (e : Exact) (O : Glaze.Vec 257 ≃ₗᵢ[ℝ] Glaze.Vec 257) : Draws :=
  ⟨e.kappa, e.hat, e.u, ⌊2 ^ 112 * e.length⌋, e.length • O e.unit, 0, 0, 0, 0, e.sums⟩

theorem kc_eq (h : p.kappa = Glaze.times (fun k => (whole e.kappa k : ℤ) / varpi) ∧ p.chal = real P.c ∧ p.len = dev r) :
    p.kc = varpi⁻¹ • real ((e.draws O).kc P) := by
  ext k
  have e1 : (e.draws O).kc P k = Negacyclic.mul (whole e.kappa) P.c k := by
    rw [Negacyclic.mul_comm']; simp only [Draws.kc, draws, spin, Negacyclic.mul, Int.cast_id]
  show (p.kappa *ᵥ p.chal) k = varpi⁻¹ * ((e.draws O).kc P k : ℝ)
  rw [e1, h.1, h.2.1]
  simp only [Negacyclic.mul, real, Matrix.mulVec, dotProduct, Glaze.times]
  push_cast
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by split_ifs <;> ring

theorem core (hq : Ceilings q) (h : e.Drawn r P O q p) : (e.draws O).Core r P O q e.n := by
  have h0 := Scores.Proof.delta_pos
  have hϖ : 0 < varpi := by unfold varpi; positivity
  have near : ‖e.unit - (e.draws O).unit‖ ≤ 2⁻¹ ^ 75 := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    rw [EuclideanSpace.real_norm_sq_eq]
    refine (sum_le_card_nsmul _ _ ((2⁻¹ ^ 80) ^ 2) fun t _ => ?_).trans (by simp; norm_num)
    have : (e.unit - (e.draws O).unit) t = e.unit t - ⌊2 ^ 80 * e.unit t⌋ / 2 ^ 80 := by
      simp only [Draws.unit, draws, hat, real, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, inv_mul_eq_div]
    rw [this]
    exact pow_le_pow_left₀ (floor_near 80 _).1 (floor_near 80 _).2 2
  have n1 : |‖(e.draws O).unit‖ - 1| ≤ 2⁻¹ ^ 75 := by
    rw [← h.unit, abs_sub_comm]; exact (abs_norm_sub_norm_le _ _).trans near
  obtain ⟨l1, l2⟩ : 0 ≤ e.length - (e.draws O).length ∧ e.length - (e.draws O).length ≤ 2⁻¹ ^ 112 := floor_near 112 e.length
  have hl : e.shell P < 16 := ((e.secrets 0).shell_mem P).1
  have l3 : 8 ≤ e.length := (le_max_left _ _).trans h.radius.1
  have l4 : e.length ≤ 25 := by
    have a1 := Int.le_ceil (2 ^ 12 * q (e.shell P))
    rw [hq _ hl] at a1
    have a2 : ∀ k < 16, Scores.ends k ≤ 98377 := by decide +kernel
    have a3 : (Scores.ends (e.shell P) : ℝ) ≤ 98377 := by exact_mod_cast a2 _ hl
    push_cast at a1; linarith [h.radius.2]
  have sq : ‖p.kc‖ ^ 2 = (varpi⁻¹) ^ 2 * ∑ k, ((e.draws O).kc P k : ℝ) ^ 2 := by
    rw [kc_eq (O := O) h.party, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, EuclideanSpace.real_norm_sq_eq]; rfl
  have len : p.len = varpi⁻¹ * r.Bt := by rw [h.party.2.2, dev, inv_mul_eq_div]
  refine ⟨⟨n1.trans (by norm_num), fun t => ?_⟩, ?_, ?_, ⟨?_, ?_⟩, ?_, h.u, h.shift, h.sent⟩
  · have a1 : |e.unit t| ≤ 1 := h.unit ▸ PiLp.norm_apply_le e.unit t
    rw [abs_le] at a1
    have a2 : -2 ^ 80 ≤ e.hat t := Int.le_floor.2 (by push_cast; linarith [a1.1])
    have a3 : (e.hat t : ℝ) ≤ 2 ^ 80 := (Int.floor_le _).trans (by linarith [a1.2])
    have a4 : (-2 ^ 80 : ℝ) ≤ e.hat t := by exact_mod_cast a2
    show |(2 ^ 80 : ℝ)⁻¹ * e.hat t| ≤ 1
    rw [abs_le]; constructor <;> norm_num at a3 a4 ⊢ <;> linarith
  · have : (e.draws O).g - (e.draws O).length • O (e.draws O).unit =
        e.length • O (e.unit - (e.draws O).unit) + (e.length - (e.draws O).length) • O (e.draws O).unit := by
      rw [map_sub, smul_sub, sub_smul]; show e.length • O e.unit - _ = _; abel
    rw [this]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, O.norm_map, O.norm_map, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg l1]
    have a1 := mul_le_mul l4 near (norm_nonneg _) (by norm_num)
    have a2 := mul_le_mul l2 (show ‖(e.draws O).unit‖ ≤ 2 by have := (abs_le.1 n1).2; norm_num at this; linarith)
      (norm_nonneg _) (by norm_num)
    norm_num at a1 a2 ⊢; linarith
  · have key : p.key = varpi⁻¹ • (e.draws O).padded r P := by
      ext i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp only [Glaze.Party.key, Draws.padded, PiLp.smul_apply, Fin.snoc_last, smul_eq_mul, Glaze.Party.pad]
        rw [sq, len, mul_pow, ← mul_sub, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      · simp only [Glaze.Party.key, Draws.padded, PiLp.smul_apply, Fin.snoc_castSucc, kc_eq (O := O) h.party, real]
    have : (e.draws O).theta r P = p.padded (e.length • O e.unit) := by
      rw [Glaze.Party.padded, key, h.party.2.2]; rfl
    rw [this, show (e.n : ℝ) - p.padded (e.length • O e.unit) / delta = (delta * e.n - p.padded (e.length • O e.unit)) / delta by
      field_simp, abs_div, abs_of_pos h0, div_le_iff₀ h0]
    exact h.score
  · have := h.radius.1
    show max 8 (if e.shell P = 0 then 0 else q (e.shell P - 1)) - _ ≤ _
    norm_num at l2 this ⊢; constructor <;> linarith [this.1, this.2]
  · show _ ≤ q (e.shell P) + _
    have : (0 : ℝ) ≤ 2⁻¹ ^ 60 := by positivity
    linarith [h.radius.2]
  · have a1 := pow_le_pow_left₀ (norm_nonneg _) h.room 2
    rw [sq, len, mul_pow] at a1
    exact_mod_cast le_of_mul_le_mul_left a1 (by positivity)
end Exact

theorem completeExact_proof : CompleteExact := by
  intro r P e O q d p known hr hq hn h hk
  have c := Exact.core hq h
  rw [show e.secrets = (e.draws O).withScore e.n from rfl, show e.hat = (e.draws O).hat from rfl]
  exact ⟨fun w => ⟨c.honest hq _, c.rounded_le w⟩, c.chance hr hq hn hk⟩

end Pingo.Squares
