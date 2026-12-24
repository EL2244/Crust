import Pingo.Squares.Main
import Pingo.Relation.Witness.Scene

/-! # The premises of lemma B can be met, and three of them are needed

The scene is that of the relation: the row 5 of 5, an admissible challenge, a `κ` with 128 nonzero coefficients and the rounded
matrix of a reflection. The rank falls in shell 2, and the radius is 16.1. -/
noncomputable section
namespace Pingo.Squares.Witness
open Finset Common Coin Relation Relation.Witness
open scoped RealInnerProductSpace

/-- The ends of the shells. -/
def q (l : ℕ) : ℝ := Scores.ends l / 2 ^ 12

/-- The party of the padded latent. -/
def party : Glaze.Party 0 256 := ⟨0, 0, Glaze.times fun k => (whole kappa k : ℤ) / varpi, real c, dev row⟩

/-- Exact draws with the direction `â`, under the rotation `O`. -/
def scene (O : Glaze.Vec 257 ≃ₗᵢ[ℝ] Glaze.Vec 257) (â : Glaze.Vec 257) : Exact :=
  ⟨kappa, â, 3000000000, 16.1, round (party.padded ((16.1 : ℝ) • O â) / delta), fun l => l.val⟩

/-- The score that the signer sends. -/
def sent (n : ℤ) : Score := shown n (∑ l : Fin 13, 2 ^ l.val * ((l.val : ℤ) % 2) : ℤ)

theorem close_mirror : Near close matrix mirror := fun v => by
  refine (Relation.rounded (1 / 2) 0 matrix (fun i t => 2 / 257 - if i = t then 1 else 0) mirror (fun i t => ?_) (fun v => ?_) v).trans
    (mul_le_mul_of_nonneg_right (by norm_num [close]) (norm_nonneg _))
  · simp only [matrix]; split_ifs <;> norm_num [abs_le]
  · rw [zero_mul, norm_le_zero_iff, sub_eq_zero, mirror, Submodule.reflection_singleton_apply]
    ext i
    simp [EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply, sub_mul, sum_sub_distrib, ← mul_sum]
    ring

theorem drawn (O : Glaze.Vec 257 ≃ₗᵢ[ℝ] Glaze.Vec 257) {â : Glaze.Vec 257} (h : ‖â‖ = 1) :
    (scene O â).Drawn row (pub (sent (scene O â).n)) O q party := by
  have h0 := Scores.Proof.delta_pos
  have hϖ : 0 < varpi := by unfold varpi; positivity
  have hp : party.kappa = Glaze.times (fun k => (whole (scene O â).kappa k : ℤ) / varpi) ∧
      party.chal = real (pub (sent (scene O â).n)).c ∧ party.len = dev row := ⟨rfl, rfl, rfl⟩
  have hl : (scene O â).shell (pub (sent (scene O â).n)) = 2 :=
    (by decide +kernel : Scores.shell (Scores.rank 3000000000 3100000000) = 2)
  refine ⟨hp, ?_, h, ?_, ?_, by norm_num [scene], by norm_num [pub], rfl⟩
  · rw [Exact.kc_eq (O := O) hp, norm_smul, Real.norm_of_nonneg (by positivity), hp.2.2, dev, div_eq_inv_mul]
    gcongr
    exact_mod_cast norm_real_le (b := row.Bt) (by positivity) (kc_sq.le.trans (by norm_num [row]))
  · rw [hl]; norm_num [scene, q, Scores.ends]
  · have := abs_sub_round (party.padded ((16.1 : ℝ) • O â) / delta)
    show |delta * round (party.padded ((16.1 : ℝ) • O â) / delta) - party.padded ((16.1 : ℝ) • O â)| ≤ _
    generalize party.padded ((16.1 : ℝ) • O â) = θ at *
    rw [show delta * round (θ / delta) - θ = -delta * (θ / delta - round (θ / delta)) by field_simp; ring, abs_mul, abs_neg,
      abs_of_pos h0]
    nlinarith

/-- **The premises for exact draws are met**, at each unit direction. -/
theorem exact_met (â : Glaze.Vec 257) (h : ‖â‖ = 1) : row ∈ rows ∧ Tuned row ∧ Ceilings q ∧ Near close matrix mirror ∧
    (scene mirror â).Drawn row (pub (sent (scene mirror â).n)) mirror q party ∧
    Known (scene mirror â).sums (scene mirror â).sums :=
  ⟨List.mem_cons_self, row_tuned, ceilings, close_mirror, drawn mirror h, fun _ => .inl rfl⟩

/-- **The premises on the programs are met**, near each unit direction and for all words of the score. -/
theorem precise_met (â : Glaze.Vec 257) (h : ‖â‖ = 1) (u₁ u₂ u₃ : ℤ) (h₁ : 0 ≤ u₁ ∧ u₁ < 2 ^ 70) (h₂ : 0 ≤ u₂ ∧ u₂ < 2 ^ 70) :
    ∃ (d : Draws) (o : Score), d.kappa = kappa ∧ d.hat = (fun t => ⌊2 ^ 80 * â t⌋) ∧ (d.u₁, d.u₂, d.u₃) = (u₁, u₂, u₃) ∧
      d.Precise row (pub o) mirror q ∧ d.Ranged row (pub o) := by
  have k := Exact.core ceilings (drawn mirror h)
  set d := (scene mirror â).draws mirror
  set X := round (2 ^ 80 * (d.theta row (pub 0) / delta))
  refine ⟨{ d with X := X, u₁ := u₁, u₂ := u₂, u₃ := u₃ }, sent (scored X u₁ u₂ u₃), rfl, rfl, rfl,
    ⟨k.unit, k.latent, ?_, k.radius⟩, ⟨k.room, k.u, k.shift, ⟨h₁, h₂⟩, rfl⟩⟩
  have : |_ - (X : ℝ)| ≤ _ := abs_sub_round (2 ^ 80 * (d.theta row (pub 0) / delta))
  show |(X : ℝ) / 2 ^ 80 - d.theta row (pub 0) / delta| ≤ _
  clear_value X
  rw [abs_le] at this ⊢
  norm_num at this ⊢
  constructor <;> linarith [this.1, this.2]

/-- The last unit vector. -/
def last : Glaze.Vec 257 := EuclideanSpace.single (Fin.last 256) 1

/-- **The matrix must lie near the rotation.** If the latent is not turned while the matrix is that of the reflection, all other
premises hold and the program refuses under all coins. -/
theorem needs_near : (scene (.refl _ _) last).Drawn row (pub (sent (scene (.refl _ _) last).n)) (.refl _ _) q party ∧
    ∀ a ∈ (direction (scene (.refl _ _) last).hat).support,
      ((scene (.refl _ _) last).secrets a).entries row (pub (sent (scene (.refl _ _) last).n)) = none := by
  have hd := drawn (.refl _ _) (â := last) (by simp [last])
  refine ⟨hd, fun a ha => if_neg fun hp => ?_⟩
  obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ha
  set e := scene (.refl _ _) last
  set P := pub (sent e.n)
  set x := e.secrets (rounded e.hat w)
  have ea : ∀ t, x.a t = if t = Fin.last 256 then 8192 else 0 := fun t => by
    have := (w t).2
    show (⌊2 ^ 80 * last t⌋ / 2 ^ 35 + (w t).val) / 2 ^ 32 = _
    rw [last, EuclideanSpace.single_apply]
    split_ifs
    · rw [mul_one, show (2 : ℝ) ^ 80 = ((2 ^ 80 : ℤ) : ℝ) by norm_num, Int.floor_intCast]; omega
    · rw [mul_zero, Int.floor_zero]; omega
  have pad : x.pad row P = 173428 := by
    rw [Secrets.pad, Secrets.room, show ∑ k, x.kc P k ^ 2 = _ from kc_sq]; decide +kernel
  have ψ : x.product row P = 8192 * (130562 * 50194 + 173428 * (130562 - 2 ^ 24)) := by
    simp only [Secrets.product, ea, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true]
    rw [Fin.sum_univ_castSucc, ← kc_sums.2.1, ← pad]
    simp only [Secrets.key, Fin.snoc_castSucc, Fin.snoc_last, P, pub, matrix, (Fin.castSucc_lt_last _).ne, if_false, if_true]
    rw [mul_add, mul_sum, mul_sum]
    exact congrArg₂ (· + ·) (sum_congr rfl fun k _ => by rw [show x.kc _ k = spin c (whole kappa) k from rfl]; ring) (by ring)
  have ρ := (Secrets.radius_mem ((Exact.core ceilings hd).honest ceilings 0)).1
  have n : x.n ≤ 1 := by
    have h0 := Scores.Proof.delta_pos
    have θ : party.padded ((16.1 : ℝ) • last) ≤ 0 := by
      rw [Glaze.Party.padded, real_inner_smul_right, last, EuclideanSpace.inner_single_right]
      rw [show party.key (Fin.last 256) = party.pad from Fin.snoc_last (α := fun _ => ℝ) party.pad party.kc.ofLp, conj_trivial, one_mul]
      have : 0 ≤ party.pad := Real.sqrt_nonneg _
      have := sq_nonneg party.len
      generalize party.pad = y at *
      generalize party.len ^ 2 = z at *
      linarith
    have := (abs_le.1 hd.score).2
    have : (e.n : ℝ) < 2 := lt_of_mul_lt_mul_left (a := delta) (by
      change delta * e.n - party.padded ((16.1 : ℝ) • last) ≤ _ at this; linarith) h0.le
    exact Int.lt_add_one_iff.1 (by exact_mod_cast this)
  have η := (abs_le.1 hp.2.2).1
  rw [Secrets.gap, ψ] at η
  simp only [row] at η
  change 2 ^ 15 ≤ x.radius at ρ
  omega

/-- A unit vector whose coefficients can all round up past the length 8,200. -/
def tilt : Glaze.Vec 257 := WithLp.toLp 2 fun t => if t = Fin.last 256 then 12 / 37 else 35 / 592

theorem tilt_norm : ‖tilt‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_castSucc]
  simp only [tilt, (Fin.castSucc_lt_last _).ne, if_false, if_true, sum_const, card_univ, Fintype.card_fin]
  norm_num

/-- **The test can fail.** Under all premises the program refuses for some coins. -/
theorem can_fail : (scene mirror tilt).Drawn row (pub (sent (scene mirror tilt).n)) mirror q party ∧
    ∃ a ∈ (direction (scene mirror tilt).hat).support,
      ((scene mirror tilt).secrets a).entries row (pub (sent (scene mirror tilt).n)) = none := by
  refine ⟨drawn mirror tilt_norm, rounded (scene mirror tilt).hat fun _ => ⟨2 ^ 32 - 1, by norm_num⟩,
    (PMF.mem_support_map_iff _ _ _).2 ⟨_, PMF.mem_support_uniformOfFintype _, rfl⟩, if_neg fun hp => ?_⟩
  have ea : ∀ t, rounded (scene mirror tilt).hat (fun _ => ⟨2 ^ 32 - 1, by norm_num⟩) t =
      if t = Fin.last 256 then 2657 else 485 := fun t => by
    show (⌊2 ^ 80 * tilt t⌋ / 2 ^ 35 + ((2 ^ 32 - 1 : ℕ) : ℤ)) / 2 ^ 32 = _
    simp only [tilt]
    split_ifs
    · rw [show ⌊(2 : ℝ) ^ 80 * (12 / 37)⌋ = 392084049604744597202003 by rw [Int.floor_eq_iff]; norm_num]; norm_num
    · rw [show ⌊(2 : ℝ) ^ 80 * (35 / 592)⌋ = 71473654875864900531615 by rw [Int.floor_eq_iff]; norm_num]; norm_num
  have h1 := hp.1
  unfold Secrets.slack at h1
  change 0 ≤ 8200 ^ 2 - ∑ t, rounded (scene mirror tilt).hat (fun _ => ⟨2 ^ 32 - 1, by norm_num⟩) t ^ 2 at h1
  simp only [ea] at h1
  rw [Fin.sum_univ_castSucc] at h1
  simp only [(Fin.castSucc_lt_last _).ne, if_false, if_true, sum_const, card_univ, Fintype.card_fin] at h1
  norm_num at h1

/-- Secrets with `κ = 0`, rank 0 and score 0. -/
def plain (a rho : ℤ) : Secrets := ⟨0, Pi.single 0 a, 0, rho, 0, 0⟩
/-- Public values that are all zero. -/
def zero : Relation.Public := ⟨0, 0, 0, 0⟩

theorem plain_shell (a rho : ℤ) : (plain a rho).shell zero = 15 :=
  (by decide +kernel : Scores.shell (Scores.rank 0 0) = 15)
theorem plain_room (a rho : ℤ) : ∑ k, (plain a rho).kc zero k ^ 2 ≤ row.Bt ^ 2 := by
  simp [Secrets.kc, spin, zero]

/-- **The test is needed.** A direction of length 8,201 is honest in all else, and its entries miss (R1). -/
theorem needs_test : (plain 8201 (90000 * 2 ^ 100)).Honest row zero ∧
    ¬Holds row zero ((plain 8201 (90000 * 2 ^ 100)).filled row zero) := by
  refine ⟨⟨plain_room _ _, by decide, by decide, by rw [plain_shell]; decide +kernel, by decide +kernel⟩, fun h => ?_⟩
  have h1 : 4 * (plain 8201 (90000 * 2 ^ 100)).slack + 1 = _ := h .r1
  have h2 : (plain 8201 (90000 * 2 ^ 100)).slack = -16401 := by decide +kernel
  have h3 : 0 ≤ right row zero ((plain 8201 (90000 * 2 ^ 100)).filled row zero) .r1 := sum_nonneg fun _ _ => sq_nonneg _
  omega

/-- **The radius must lie in its shell.** One unit above the end the test passes, and the entries miss (R4). -/
theorem needs_radius : (plain 8192 (98378 * 2 ^ 100)).Passes row zero ∧
    ¬Holds row zero ((plain 8192 (98378 * 2 ^ 100)).filled row zero) := by
  have ψ : (plain 8192 (98378 * 2 ^ 100)).product row zero = 0 := by simp [Secrets.product, zero]
  refine ⟨⟨by decide +kernel, by decide +kernel, by rw [Secrets.gap, ψ]; decide +kernel⟩, fun h => ?_⟩
  have h1 := h .r4
  have h3 : 0 ≤ right row zero ((plain 8192 (98378 * 2 ^ 100)).filled row zero) .r4 := sum_nonneg fun _ _ => sq_nonneg _
  rw [← h1, left, Shared.lastRadius, Secrets.sum_e fun l => Scores.ends l, plain_shell] at h3
  revert h3
  decide +kernel

end Pingo.Squares.Witness
