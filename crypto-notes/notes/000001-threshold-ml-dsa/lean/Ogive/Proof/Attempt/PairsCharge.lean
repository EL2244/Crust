import Ogive.Proof.Plan.AttemptForms
import Rime.Proof.Figures.Join
import Rime.Proof.Figures.Split
import Rime.Proof.Figures.Accept
import Rime.Proof.Figures.Pick
/-! # Two pairs: the price of a flag and of a release, at any deviation for steering -/
noncomputable section
namespace Ogive.Pairs
open Classical Common Real
open scoped ENNReal
open Rime (Challenge)
open Rime.Constants hiding one_le_ec chance
open Rime.Lemmas.GaussianHints (mP gP dBar)

/-- What Rime's figures read of a row. -/
def shape (ρ : Row) : Shape := ⟨ρ.V, 64 * ρ.V, ρ.lnMZ, ρ.nom, ρ.tilt, ρ.off⟩
theorem exists_rime : ∀ x ∈ rows, ∃ r ∈ Rime.rows, r.L = 1 ∧ r.V = x.1.V ∧ r.lnMZ = x.1.lnMZ ∧ r.nom = x.1.nom ∧ r.tilt = x.1.tilt ∧
    r.off = x.1.off ∧ r.nb = x.1.nb := by decide +kernel
theorem small : ∀ x ∈ rows, 1183 ^ 2 < x.1.V ∧ 2 * x.1.lnMZ ≤ 64 * x.1.V ∧ x.1.nb ≤ 6 ∧ x.1.lnMZ < 2 ^ 40 := by decide +kernel
/-- The row of Rime with the same shape, key check and test. -/
theorem twin {ρ : Row} {K : ℕ} (row : (ρ, K) ∈ rows) : ∃ r ∈ Rime.rows, r.L = 1 ∧ ofRow r = shape ρ ∧ r.nb = ρ.nb ∧
    ∀ s c, flagLaw r c (Rime.scaled s) = flag ρ s c := by
  obtain ⟨r, hr, a, b, c, d, e, f, g⟩ := exists_rime _ row
  dsimp only at b c d e f g
  have z : r.Z = 64 * ρ.V := by rw [Rime.Row.Z, a, b]; norm_num
  refine ⟨r, hr, a, by rw [ofRow, shape, z, b, c, d, e, f], g, fun s ch => funext fun y => ?_⟩
  rw [flagLaw, flag]
  refine congrArg (PMF.map · _) (funext fun u => ?_)
  rw [acceptCut, Row.accept, z, a, c, Nat.cast_one, mul_one]
theorem fine {ρ : Row} {K : ℕ} (row : (ρ, K) ∈ rows) : (shape ρ).Fine 1 := by
  obtain ⟨r, hr, a, b, -⟩ := twin row
  rw [← a, ← b]; exact rows_fine r hr
theorem M_eq (ρ : Row) : M ρ = (shape ρ).M := by simp only [M, Shape.M, shape]; push_cast; rfl
theorem figures_nonneg {s : Shape} {D : ℕ} (F : s.Fine D) {a : ℝ} (ha : 2 ≤ a) : 0 ≤ fF s a ∧ 0 ≤ gb s a ∧ 0 ≤ fR s a s.bmax := by
  have e1 := one_le_ec; have M1 := F.one_lt_M; have d0 := dMasked_le.1; have mp := mP_nonneg F rises
  have gp := (rises s.ω a s.M _ _ F.ω_pos F.ω_lt ha M1 F.bmax_pos le_rfl).2.2.2
  have en := Shape.env_nonneg F rises ha
  refine ⟨?_, by unfold gb Shape.gbar; positivity, by unfold fR Rime.Lemmas.GaussianHints.fR; rw [← ec_eq]; positivity⟩
  unfold fF Rime.Lemmas.GaussianHints.fF; exact div_nonneg (by positivity) (by linarith)

/-- Rime's lemmas on one attempt of one signer. The mean charge of a release is bounded under any steering. -/
theorem charges {ρ : Row} {K : ℕ} (row : (ρ, K) ∈ rows) {a : ℝ} (ha : 2 ≤ a) {x : Pair} (hx : ρ.Checked x) :
    ∃ charge : Challenge → ℝ, (∀ c, 0 ≤ charge c) ∧
      (∀ A, Good A → ∀ c, Picked c → ∀ w, let y := onCoset A (wide 1 ρ.V 0) w
        moment a (y.bind (flag ρ x c)) (coin (1 / M ρ)) ≤ 1 + .ofReal (fF (shape ρ) a) ∧ y.bind (flag ρ x c) true ≠ 0 ∧
        y.bind (flag ρ x c) true ≤ .ofReal (ec / M ρ) ∧
        moment a (after y (flag ρ x c) (· = true)) (onCoset A (wide 1 ρ.V (centre 1 c (Rime.scaled x))) w) ≤ 1 + .ofReal (charge c)) ∧
      ∀ g, EvenTable g → ∀ hid t C, mean (pickLaw g hid t C) (·.elim 0 fun c => .ofReal (charge c)) ≤ .ofReal (M ρ * gb (shape ρ) a) := by
  have F := fine row
  obtain ⟨r, hr, hL, hs, hnb, hf⟩ := twin row
  have acc := fun c => (accepts r hr c (Rime.scaled x)).1
  have ck := checks (shape ρ) ρ.nb (.inl ⟨r, hr, hs.symm, hnb.symm⟩) _ hx
  simp only [hf, hs, hL] at acc
  have lz : r.lnMZ = (shape ρ).L := congrArg Shape.L hs
  rw [lz] at acc
  rw [M_eq]
  set N := Rime.scaled x
  have eV : ρ.V = (shape ρ).V := rfl
  rw [eV]
  generalize shape ρ = s at *
  have e1 := one_le_ec; have M1 := F.one_lt_M; have d0 := dMasked_le.1; have mp := mP_nonneg F rises
  have ok : s.Ok 1 dMasked := F.ok d0 (by nlinarith [F.M_le, dMasked_le.2])
  have en := Shape.env_nonneg F rises ha
  set K := exp (2 * a * s.dbar dMasked) * ec * s.M with hK
  set R := a ^ 2 * dMasked ^ 2 * s.M * exp (s.bmax ^ 2) / 2 with hR
  have K0 : 0 ≤ K := by positivity
  have R0 : 0 ≤ R := by positivity
  refine ⟨fun c => K * (s.env a * exp (s.lam * (Rime.energy c N / s.nom)) + R), fun c => by positivity, fun A hA c hc w => ?_,
    fun g hg hid t C => ?_⟩
  · have E := ck.1 c hc
    have hb : s.b (Rime.energy c N) ≤ s.bmax := Shape.b_mono F E.2
    obtain ⟨s1, s2, s3, s4⟩ := split A s 1 dMasked a c N (flag ρ x c) w hA ok ha hb (acc c).1 (acc c).2
    refine ⟨s1, s2, s3, Shape.under_env F rises ha K0 (by exact_mod_cast E.1) E.2 fun b b0 b1 b2 =>
      (s4 b b0 b1 b2).trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_))⟩
    have r := rises s.ω a s.M b _ F.ω_pos F.ω_lt ha M1 b0 b2
    have h1 : dBar eps s.ω s.M dMasked b ≤ s.dbar dMasked := by
      unfold Shape.dbar dBar; rw [← ec_eq]; exact mul_le_mul_of_nonneg_left (by linarith [r.1]) (by positivity)
    have h2 : exp (b ^ 2) ≤ exp (s.bmax ^ 2) := exp_le_exp.2 (pow_le_pow_left₀ b0.le b2 2)
    have g0 := r.2.2.2
    unfold Rime.Lemmas.GaussianHints.fR; rw [← ec_eq, hK, hR]; gcongr
  · refine (Rime.Constants.mean_le Rime.Constants.picks hg hid t C (fun c => s.lam * (Rime.energy c N / s.nom)) (u := K * s.env a) (R := K * R)
      (by positivity) (by positivity) (exp_pos _).le ck.2 fun c => le_of_eq (by ring)).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    rw [hK, hR]; unfold gb Shape.gbar; ring

theorem signs : Signs := fun x hx => ⟨(small x hx).1, fun α hα => by
  obtain ⟨a, b, -⟩ := figures_nonneg (fine (ρ := x.1) (K := x.2) hx) hα
  have e1 := one_le_ec
  have l := log_nonneg e1
  have : 0 ≤ α := by linarith
  change 0 ≤ ((1 : ℕ) : ℝ) * (ec ^ α * exp (fR (shape x.1) α (shape x.1).bmax) * gb (shape x.1) α + (fF (shape x.1) α + α * log ec))
  positivity⟩
end Ogive.Pairs
