import Ml87.Glaze.Centred.Game.Proof.Figures.Sound
import Ml87.Glaze.Centred.Game.Proof.Figures.HonestLack
import Ml87.Glaze.Joined.Statement.Figures
import Ml87.Glaze.Joined.Proof.Check.Rows
-- A copy of `Glaze.Joined.Proof.Figures.Plan` at the constants of ML-DSA-87.
/-! # The parts of the proof of the three figures -/
noncomputable section
namespace Glaze.Game.Joined.Qty
open Common hiding Vec
open MeasureTheory ProbabilityTheory Real Classical JointTest Glaze.Game.Qty
open Finset hiding image
open scoped ENNReal RealInnerProductSpace

/-- What the proofs read of a line. -/
structure Facts (L : Line) : Prop where
  m₀ : (11 : ℝ) ≤ L.m₀ ∧ (L.m₀ : ℝ) ≤ 30
  b : 42000 ≤ L.b ∧ L.b ≤ 45200
  S : 605000 ≤ L.scale ∧ L.scale ≤ 1651000
  B : 0.0255 ≤ L.B ∧ L.B ≤ 0.0745
  t : 0.00015 ≤ L.t ∧ L.t ≤ 0.00057
  Ct : 0 ≤ L.Ct ∧ L.Ct ≤ 0.141
  unit : L.m₀ * unit * (2 ^ 15 * L.scale) = 1
  size : 1 ≤ L.fewest ∧ L.m ≤ 9 ∧ L.T' ≤ 25 ∧ L.level ≤ 5930 ∧ L.chain ≤ 23 ∧ 670 ≤ L.millions ∧ L.millions ≤ 1305
theorem facts {L : Line} (h : L ∈ lines) : Facts L := by
  obtain ⟨m1, m2, b1, b2, B1, B2, t1, t2, c1, c2, s⟩ := (by decide +kernel : ∀ L ∈ lines, 11 ≤ L.m₀ ∧ L.m₀ ≤ 30 ∧ 42000 ≤ L.follow.b ∧ L.follow.b ≤ 45200 ∧
    0.0255 ≤ Check.lenOf L lnLo ∧ Check.lenOf L lnHi ≤ 0.0745 ∧ 0.00015 ≤ Check.tOf L lnLo ∧ Check.tOf L lnHi ≤ 0.00057 ∧ 0 ≤ Check.ctLo L ∧ Check.ctHi L ≤ 0.141 ∧
    1 ≤ L.fewest ∧ L.m ≤ 9 ∧ L.T' ≤ 25 ∧ L.level ≤ 5930 ∧ L.chain ≤ 23 ∧ 670 ≤ L.millions ∧ L.millions ≤ 1305) L h
  have l1 := log_two_gt_d9; have l2 := log_two_lt_d9
  have m1 : (11 : ℝ) ≤ L.m₀ := by exact_mod_cast m1
  have m2 : (L.m₀ : ℝ) ≤ 30 := by exact_mod_cast m2
  have up {p q : ℚ} (h : p ≤ q) : (p : ℝ) ≤ q := Rat.cast_le.2 h
  refine ⟨⟨m1, m2⟩, Check.b_eq h ▸ ⟨b1, b2⟩, ⟨?_, ?_⟩, ⟨le_trans (by simpa using up B1) (Check.B_mem h).1, (Check.B_mem h).2.trans (by simpa using up B2)⟩,
    ⟨le_trans (by simpa using up t1) (Check.t_mem L).1, (Check.t_mem L).2.trans (by simpa using up t2)⟩,
    ⟨le_trans (by simpa using up c1) (Check.Ct_mem h).1, (Check.Ct_mem h).2.trans (by simpa using up c2)⟩, ?_, s⟩
  · rw [Line.scale, le_div_iff₀ (by positivity)]; nlinarith
  · rw [Line.scale, div_le_iff₀ (by positivity)]; nlinarith
  · have : log 2 ≠ 0 := by positivity
    have : (L.m₀ : ℝ) ≠ 0 := by positivity
    rw [Line.scale, Glaze.unit]; field_simp; ring
theorem derived : Derived := fun L h => by
  rw [Check.b_eq h, Check.C_eq h, Check.N₁_eq h, Check.start_eq h, Check.far_eq h]
  revert L; decide +kernel

def Fails : Prop := ∀ R : Rotation, R.NearHaar → ∀ L ∈ lines, ∀ κ c, Short κ → Fit c →
  ∑ t, polyMul (selfAdjoint κ) c t ^ 2 ≤ L.b ^ 2 → failure L R κ c True ≤ .ofReal (2⁻¹ ^ 161)

/-! ## The cheaters -/
/-- The tests that do not fall. -/
def Mono (F : ℝ → ℝ) : Prop := Monotone F ∧ ∀ x, 0 ≤ F x
/-- On each shell, `b H` lies above all scores `r β u - τ r²/2`, moved by `c`. -/
structure Majors (b b' τ c : ℝ) (H : ℕ → ℝ → ℝ) : Prop where
  meas : ∀ s, Measurable (H s)
  size : ∀ s < 63, ∀ u ∈ Set.Icc (-1 : ℝ) 1, |H s u| ≤ 23.6 * |u| + 3.5
  le : ∀ s < 63, ∀ r ∈ Set.Icc (lo s) (hi s), ∀ β ∈ Set.Icc b' b, ∀ u ∈ Set.Icc (-1 : ℝ) 1, r * (β * u) - τ * r ^ 2 / 2 + c ≤ b * H s u
/-- `H` at one coordinate of a uniform direction, for a shell with its due chance. -/
def shape (H : ℕ → ℝ → ℝ) : Measure ℝ := ((projLaw 256 1).prod (Glaze.unif (ZMod 32 × ZMod 32))).map fun p => H (shell p.2.1 p.2.2) p.1
/-- The exponential distribution. -/
def wait : Measure ℝ := (volume.restrict (Set.Ioi 0)).withDensity fun x => .ofReal (exp (-x))
/-- A bound on the tails of what the rounding of the matrix adds. -/
def smear (b x : ℝ) : ℝ := 23.6 * (b / 2 ^ 14) * (0.7071 * x + 0.7072)
def usual (a b : ℝ) (H : ℕ → ℝ → ℝ) : Measure ℝ := ((shape H).prod wait).map fun p => a + b * p.1 + smear b p.2
def odd (a b : ℝ) : Measure ℝ := wait.map fun x => a + (23.6 * (1 + 2⁻¹ ^ 16) * b + 0.16) + smear b x
/-- The measure that covers one cheater's extreme score. -/
def cover (a b c : ℝ) (H : ℕ → ℝ → ℝ) : Measure ℝ := (1 + 2 ^ (-21.5 : ℝ) : ℝ≥0∞) • usual (a - c) b H + (2 ^ (-169.9 : ℝ) : ℝ≥0∞) • odd (a - c) b
/-- Slack, cut and the shift in `NearHaar.tails`. -/
def margin (L : Line) (b : ℝ) : ℝ := (L.slack + 12082 * L.m₀) * unit + 23.6 * (2.1 / 10 ^ 5) * b
/-- The scales cover those of the line. -/
def Scales (L : Line) (b b' : ℝ) : Prop := 4101 / 4096 * L.B ≤ b ∧ b ≤ 0.075 ∧ b' ≤ 4084.9 / 4096 * ((L.b - 2) / L.scale)
/-- **Lemma W3** of proofs/glaze-shaped.md, for a rotation that is near Haar and tests that do not fall. -/
def Covered : Prop := ∀ R : Rotation, R.NearHaar → ∀ L ∈ lines, ∀ b b' τ c H, Scales L b b' → Majors b b' τ c H →
  ∀ (C : Finset (Party L.toRow)) (e : Party L.toRow → Option Entry) (x : Chal) (F : ℝ → ℝ), Mono F →
  (τ ≤ L.t → c ≤ 0.16 → mean (tossed _ R) (fun ω => ind (Provable L C e ω x) * .ofReal (F (most L C e ω x * unit))) ≤
    ∫⁻ y, .ofReal (F (∑ i, y i)) ∂Measure.pi fun _ : Fin #C => cover (L.C * unit + margin L b) b c H) ∧
  (τ ≤ -L.t → c ≤ 0 → mean (tossed _ R) (fun ω => ind (Provable L C e ω x) * .ofReal (F (-(least L C e ω x * unit)))) ≤
    ∫⁻ y, .ofReal (F (∑ i, y i)) ∂Measure.pi fun _ : Fin #C => cover (-(L.C * unit) + margin L b) b c H)

/-! ## The honest scores -/
/-- An uncut score with no dither, and the logarithm of its moment generating function. -/
def free (L : Line) : Measure ℝ := ((chiLaw 257).prod (sphereLaw 257)).map fun p => L.Ct - p.1 * L.B * p.2 0 - L.t * p.1 ^ 2 / 2
def logMgf (L : Line) (s : ℝ) : ℝ := s * L.Ct - 257 / 2 * log (1 + s * L.t) + s ^ 2 * L.B ^ 2 / (2 * (1 + s * L.t))
/-- The same with the dither, for `h` scores. -/
def spread (L : Line) (h : ℕ) (s : ℝ) : ℝ := h * (logMgf L s + Prem.s2 * (s ^ 2 - s) / 2)
/-- **Lemma W1 (b)** of proofs/glaze-shaped.md, on a vertical line. -/
def Transform : Prop := ∀ (L : Line) (s : ℝ), 0 ≤ L.t → 0 < 1 + s * L.t → Integrable (fun y => exp (s * y)) (free L) ∧ ∫ y, exp (s * y) ∂free L ≤ exp (logMgf L s) ∧
  ∀ w : ℝ, ‖∫ y : ℝ, Complex.exp ((s + w * Complex.I) * y) ∂free L‖ ≤
    exp (logMgf L s - L.B ^ 2 * w ^ 2 / (2 * ((1 + s * L.t) * ((1 + s * L.t) ^ 2 + (w * L.t) ^ 2))))
/-- The chance that `h` uncut scores with a normal dither reach `y`. -/
def reach (L : Line) (h : ℕ) (y : ℝ) : ℝ≥0∞ :=
  ∫⁻ θ, gaussianReal (-√(h * Prem.s2) ^ 2 / 2) (√(h * Prem.s2) ^ 2).toNNReal (Set.Ici (y - ∑ i, θ i)) ∂Measure.pi fun _ : Fin h => free L
/-- **Lemma 5 (a)** on the grid, with the widened scores. -/
def LackMass : Prop := ∀ L ∈ lines, ∀ (h : ℕ) (most least : ℤ) (lam : ℝ), 1 ≤ h → h ≤ 9 → 0 ≤ lam → lam ≤ 100 →
  ∑' v, lack L h most least v ≤ .ofReal (1 + 2⁻¹ ^ 150) *
    ((∑' K : Set.Iio (0 : ℤ), 2 ^ (-(K.1 + 1)) * mean L.tooth fun e => reach L h (L.level / 1000 - 1 / 10 ^ 10 - (K.1 * log 2 + e * unit) - most * unit)) +
      .ofReal (2.35 * 2⁻¹ ^ 78 * h * exp (most * unit - L.level / 1000)) +
      .ofReal (2⁻¹ ^ L.chain * exp (lam * (L.level / 1000 + 3.5 - L.chain * log 2 + 1 / 10 ^ 10 - least * unit) + spread L h (-lam))))
/-- A pass outside the safe case is a wrap, and Chernoff's bound on the honest scores. -/
def WrapMass : Prop := ∀ (R : Rotation), ∀ L ∈ lines, ∀ (C : Finset (Party L.toRow)) (h : ℕ) e (ω : Party L.toRow → Twist R) c (s s' : ℝ),
  h ≤ 9 → 0 ≤ s → s ≤ 100 → 0 ≤ s' → s' ≤ 100 →
  mean (total L h) (fun v => ind ((∃ p, Passes L C e ω c v.1 p) ∧ ¬ (v.2 ∧ Safe L C e ω c v.1))) ≤ ind (Provable L C e ω c) * .ofReal (1.001 *
    (exp (s * (most L C e ω c * unit - 11.4) + spread L h s) + exp (s' * (-(least L C e ω c * unit) - 12) + spread L h (-s'))))

/-! ## The mean of the lack -/
/-- The mean of `e^{t ε_J}`, and the transform of the terms `K < 0`. -/
def toothMgf (L : Line) (t : ℝ) : ℝ := (mean L.tooth fun e => .ofReal (exp (t * (e * unit)))).toReal
def lowTransform (L : Line) (t : ℝ) : ℝ := toothMgf L t * (2 ^ (1 - t) / (2 * (1 - 2 ^ (1 - t))))
/-- The integral over the size of the transform of `h` honest scores and `n` cheaters, short of the honest factor on the real line. -/
def onLine (L : Line) (h n : ℕ) (μ : Measure ℝ) (t : ℝ) : ℝ := ∫ w in Set.Ioi (0 : ℝ), exp (-(√(h * Prem.s2) * w) ^ 2 / 2) *
  (exp (-(L.B ^ 2 * w ^ 2 / (2 * ((1 + t * L.t) * ((1 + t * L.t) ^ 2 + (w * L.t) ^ 2))))) ^ h * ‖∫ y : ℝ, Complex.exp ((t + w * Complex.I) * y) ∂μ‖ ^ n)
/-- A tail is at most an integral over the size of the transform on a vertical line. -/
def Inversion : Prop := ∀ (L : Line) (μ : Measure ℝ) [IsFiniteMeasure μ] (h n : ℕ) (y t : ℝ), 0 ≤ L.t → 1 ≤ h → 0 < t → Integrable (fun y => exp (t * y)) μ →
  ∫⁻ x, reach L h (y - ∑ i, x i) ∂(Measure.pi fun _ : Fin n => μ) ≤ .ofReal (exp (spread L h t - t * y) / t / π * onLine L h n μ t)
def mgf (μ : Measure ℝ) (t : ℝ) : ℝ := ∫ y, exp (t * y) ∂μ
/-- The three parts of the mean lack, and the bound on a wrap, for `h` honest signers and `T' - h` cheaters with the covering measures `μ` above and `ν` below. -/
def lowPart (L : Line) (h : ℕ) (μ : Measure ℝ) (t : ℝ) : ℝ :=
  exp (spread L h t - t * (L.level / 1000 - 1 / 10 ^ 10)) * lowTransform L t / t / π * onLine L h (L.T' - h) μ t
def cutPart (L : Line) (h : ℕ) (μ : Measure ℝ) : ℝ := 2.35 * 2⁻¹ ^ 78 * h * exp (-(L.level / 1000)) * mgf μ 1 ^ (L.T' - h)
def highPart (L : Line) (h : ℕ) (ν : Measure ℝ) (lam : ℝ) : ℝ :=
  2⁻¹ ^ L.chain * exp (lam * (L.level / 1000 + 3.5 - L.chain * log 2 + 1 / 10 ^ 10) + spread L h (-lam)) * mgf ν lam ^ (L.T' - h)
def wrapPart (L : Line) (h : ℕ) (μ ν : Measure ℝ) (s s' : ℝ) : ℝ :=
  1.001 * (exp (-(s * 11.4) + spread L h s) * mgf μ s ^ (L.T' - h) + exp (-(s' * 12) + spread L h (-s')) * mgf ν s' ^ (L.T' - h))
/-- The computation on one line. -/
def Computed (L : Line) : Prop := ∃ b b' τ c H τ' c' H' t lam s s', Scales L b b' ∧ Majors b b' τ c H ∧ Majors b b' τ' c' H' ∧ τ ≤ L.t ∧ τ' ≤ -L.t ∧ c ≤ 0.16 ∧ c' ≤ 0 ∧
  1 < t ∧ t ≤ 200 ∧ 0 ≤ lam ∧ lam ≤ 100 ∧ 0 ≤ s ∧ s ≤ 100 ∧ 0 ≤ s' ∧ s' ≤ 100 ∧
  let μ := cover (L.C * unit + margin L b) b c H; let ν := cover (-(L.C * unit) + margin L b) b c' H'
  ∀ h, L.fewest ≤ h → h ≤ L.m →
    (1 + 2⁻¹ ^ 150) * (lowPart L h μ t + cutPart L h μ + highPart L h ν lam) ≤ 0.305 / 2 ^ 72 ∧ wrapPart L h μ ν s s' ≤ 2⁻¹ ^ 191

end Glaze.Game.Joined.Qty
