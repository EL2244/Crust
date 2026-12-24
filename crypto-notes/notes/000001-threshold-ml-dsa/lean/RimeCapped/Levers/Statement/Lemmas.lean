import RimeCapped.Levers.Statement.Constants
import RimeCapped.Levers.Statement.Simulator
import RimeCapped.Statement.Lemmas
/-! # The five lemmas of the proof for one signer set, with levers

Narrowing, Prices, Readings, KeyCheck and Slots are Lemma 1 of proofs/rime-capped-levers.md (any file) as far as it reads vectors. Rejection joins the count for any
file with Lemmas 2, 3 and 4 there (candidates, the moment under a pick, arming). -/
noncomputable section
namespace RimeCapped.Levers
open Classical Finset Function MeasureTheory Real Common Levers.Row
open scoped ENNReal
variable {ρ : Row}

def density (I : ρ.Places) (x : Centre) : ℝ := (∏ i, dens (ρ.var1 i) (x.1 i)) * ∏ p, dens (var I p) (x.2 p)
def narrowed (I : ρ.Places) (ζ' : ℝ) (v x : Centre) : ℝ := density I x / √ζ' * exp (-(1 / ζ' - 1) * Row.inner I x v ^ 2 / 2)
/-- **Narrowing.** -/
def Narrowing : Prop := ∀ ρ κ, Fit ρ κ → ∀ A, Good ρ κ A → ∀ (I : ρ.Places) (v u : Centre) (w : Vec 6 Fq), Row.inner I v v = 1 →
  ∑' y : Pair, (if image A y = w then ENNReal.ofReal (narrowed I κ.ζ' v (cast y - u)) else 0) ≤ .ofReal ((1 + κ.narrow) / q ^ 1536)
/-- **The price of a flag and of a release,** for any vector c. -/
def Prices : Prop := ∀ ρ κ, Fit ρ κ →
  (∀ f ∈ [κ.clip ρ.M, κ.flagCost ρ.M, κ.releaseCost ρ.M], MonotoneOn f (Set.Icc 0 (ρ.level ρ.Z)) ∧ 0 ≤ f 0) ∧
  ∀ A, Good ρ κ A → ∀ accept, Accepts κ.d0 accept → ∀ (I : ρ.Places) c x w, let ν := nu I c x
    let run := (onCoset 0 A 0 I w).bind fun y => (y, ·) <$> accept (theta I c x y)
    ν ≤ ρ.level ρ.Z → renyi κ.a (Prod.snd <$> run) (coin (1 / ρ.M)) ≤ .ofReal (exp (κ.flagCost ρ.M ν)) ∧
      renyi κ.a (Prod.fst <$> given run (·.2)) (onCoset 0 A (-ρ.shift c x) I w) ≤ .ofReal (exp (κ.releaseCost ρ.M ν))
/-- **Readings.** The rate in (a) is a product over both grids, and (d) covers a centred row, which lies off I. -/
def Readings : Prop := ∀ ρ κ, Fit ρ κ → ∀ A, Good ρ κ A → ∀ x ∈ [(0, ρ.Ns), (ρ.η, ρ.Ns')], ∀ (t : Vec 6 Fq) (h : Centre) (I : ρ.Places),
  let draw := ρ.coarse x.1 x.2 A t h; let rate : ℝ := ∏ p, 16 * ρ.Ls p / (q * x.2 p)
  let full : PMF (Pair × ρ.Index × Option (Vec 6 ℤ)) := (sure draw).bind fun y => (y, index (image A y - t), ·) <$> finer x.1 A t h y I
  (.ofReal (rate / κ.e1) ≤ (Option.isSome <$> draw) true ∧ (Option.isSome <$> draw) true ≤ .ofReal (κ.e1 * rate) ∧
    (∀ y ∈ (sure draw).support, point (index (image A y - t) : ρ.Index) = image A y - t) ∧
    Within κ.e1 ((·.2.1) <$> full) (unif _)) ∧
  (∀ k, let out := (·.2.2) <$> given full (·.2.1 = k)
    (∀ r, out (some r) ≤ .ofReal κ.e1 * idealFiner k I (some r) ∧ idealFiner k I (some r) ≤ .ofReal κ.e1 * out (some r)) ∧
    Within (1 + 2 ^ 22 * (κ.e1 - 1)) out (idealFiner k I)) ∧
  (∀ k r, idealFiner k I (some r) ≠ 0 →
    (fun v => (v.1.1, v.1.2 + r)) <$> given full (·.2 = (k, some r)) = onCoset x.1 A h I (point k + modq r + t)) ∧
  ∀ k r, idealFiner k I (some r) ≠ 0 →
    ((·.2.1) <$> given full fun v => low v.2.1 = low k ∧ (∀ p ∈ I.1, v.2.1 p = k p) ∧ v.2.2 = some r) k ≤
      .ofReal (κ.e1 ^ 4 * 16 ^ (ρ.nR - 1536 : ℤ))
/-- **The key check,** on uniform fit challenges. -/
def KeyCheck : Prop := ∀ ρ κ, Fit ρ κ → ∀ D : Draws ρ, D.Near κ →
  mean ρ.piece (fun x => mean D.samples fun s => ind (ρ.check x s ∧ ¬ GoodKey ρ κ x)) ≤ .ofReal ((ρ.Z + 1) / 2 ^ 130)

/-- Game 10 on the late box: the simulator with the centres of the piece 2^-10 x and the image t. -/
def ideal (w : Win) (a : Rho × Mat) (x : Pair) (t : Vec 6 Fq) (B : Core.Player ρ) : P Prop :=
  Box.run false (knows ρ x) a.2 (Sim.wins w a t B)
/-- The chance of a shift over ν_Z, times g, and ε₂ with G Q_a for each Q_a, among n calls of H. -/
def overTerm (ρ : Row) : ℝ := ρ.g * (2 * ρ.Qa * offers ρ * topRate ρ)
def oldTerm (ρ : Row) (κ : Choice) (n : ℕ) : ℝ := ρ.G * ρ.Qa * (n + ρ.G * ρ.Qa) * κ.e1 ^ 4 * 16 ^ (ρ.nR - 1536 : ℤ)
def boxFactor (ρ : Row) (κ : Choice) : ℝ := exp (2 ^ 23 * ρ.Qa * (κ.e1 - 1))
/-- ε₃ without levers. It bounds the chance that a rounding process stops, and also that a search for a fit value does. -/
def stopTerm (ρ : Row) : ℝ := ρ.Qa / 2 ^ 300
/-- **Ideal rejection under a pick.** On a good matrix, an even table and a good key, for any offsets and scores that the caller names in time. -/
def Rejection : Prop := ∀ ρ κ, Fit ρ κ → ∀ D : Draws ρ, D.Near κ → ∀ (a : Rho × Mat) g x, Good ρ κ a.2 → Even ρ g → GoodKey ρ κ x →
  ∀ w (B : Core.Player ρ) n, Law.Calls Core.Call.isHash B n →
    odds (Core.run D.exact w a x B) (preload g) ≤ overTerm ρ + oldTerm ρ κ n +
      exp (loss ρ κ / κ.a) * (odds (ideal w a x (image a.2 (whole x)) B) (preload g) + stopTerm ρ) ^ (1 - 1 / κ.a0)

def onCopy (A : Mat) (x φ : Centre) (p : Box.Player ρ Prop) (T : Bytes → Option Out) : ℝ :=
  (∫⁻ ω, law (Box.run true (copy ρ (noisy ρ x ω.1) φ ω.2) A p) T True ∂standard.prod (tapes ρ)).toReal
/-- **Slots on one noisy copy.** -/
def Slots : Prop := ∀ ρ κ, Fit ρ κ → ∀ A, Good ρ κ A → ∀ (x φ : Centre) (p : Box.Player ρ Prop) T,
  let late := odds (Box.run false (own ρ x φ) A p) T
  ∀ early ∈ [odds (Box.run true (own ρ x φ) A p) T, onCopy A x φ p T],
    late ≤ boxFactor ρ κ * (early + stopTerm ρ) ∧ early ≤ boxFactor ρ κ * late + stopTerm ρ
end RimeCapped.Levers
