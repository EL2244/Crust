import RimeCapped.Statement.Constants
import RimeCapped.Statement.Simulator
/-! # The five lemmas -/
noncomputable section
namespace RimeCapped
open Classical Finset Function MeasureTheory Real Common Row
open scoped ENNReal
variable {ρ : Row}

/-! ## Lemma 1: narrowing, and the price of a flag and of a release -/
/-- The normal density of covariance Σ(I). -/
def density (I : Places ρ.m) (x : Centre) : ℝ := (∏ i, dens ρ.V1 (x.1 i)) * ∏ p, dens (var I p) (x.2 p)
/-- The same with the variance lowered to the share ζ' in the direction v, which has length 1 under Σ(I). -/
def narrowed (I : Places ρ.m) (ζ' : ℝ) (v x : Centre) : ℝ := density I x / √ζ' * exp (-(1 / ζ' - 1) * Row.inner I x v ^ 2 / 2)
/-- **Lemma 1.** For a good matrix, the narrowed density sums to at most (1 + ε_n) q^-1536 over each shifted coset. -/
def Narrowing : Prop := ∀ ρ κ, Fit ρ κ → ∀ A, Good ρ κ A → ∀ (I : Places ρ.m) (v u : Centre) (w : Vec 6 Fq), Row.inner I v v = 1 →
  ∑' y : Pair, (if image A y = w then ENNReal.ofReal (narrowed I κ.ζ' v (cast y - u)) else 0) ≤ .ofReal ((1 + κ.narrow) / q ^ 1536)
/-- **Rime's Lemma 8 at Σ(I).** For a nonce on a coset and a shift no longer than ν_Z, the flag lies near a coin of bias 1/M, and the nonce given a set flag
near the Gaussian around minus the shift. The clipped mass and both costs do not fall. -/
def Prices : Prop := ∀ ρ κ, Fit ρ κ →
  (∀ f ∈ [κ.clip ρ.M, κ.flagCost ρ.M, κ.releaseCost ρ.M], MonotoneOn f (Set.Icc 0 (ρ.level ρ.Z)) ∧ 0 ≤ f 0) ∧
  ∀ A, Good ρ κ A → ∀ accept, Accepts κ.d0 accept → ∀ (I : Places ρ.m) c x w, let ν := nu I c x
    let run := (onCoset 0 A 0 I w).bind fun y => (y, ·) <$> accept (theta I c x y)
    ν ≤ ρ.level ρ.Z → renyi κ.a (Prod.snd <$> run) (coin (1 / ρ.M)) ≤ .ofReal (exp (κ.flagCost ρ.M ν)) ∧
      renyi κ.a (Prod.fst <$> given run (·.2)) (onCoset 0 A (-ρ.shift c x) I w) ≤ .ofReal (exp (κ.releaseCost ρ.M ν))

/-! ## Lemma 2: Gaussian rounding as a second nonce -/
/-- **Lemma 2.** The rounding process at a good matrix, for the signer's share 0 and for the simulator's share η, at any centre h and shift t. The law
full gives a kept draw y, the index k of its point and the outcome r of its refinement on I. -/
def Readings : Prop := ∀ ρ κ, Fit ρ κ → ∀ A, Good ρ κ A → ∀ x ∈ [(0, ρ.NA), (ρ.η, ρ.NA')], ∀ (t : Vec 6 Fq) (h : Centre) (I : Places ρ.m),
  let draw := ρ.coarse x.1 x.2 A t h; let rate := (16 * ρ.L / (q * x.2)) ^ 1536
  let full : PMF (Pair × ρ.Index × Option (Vec 6 ℤ)) := (sure draw).bind fun y => (y, index (image A y - t), ·) <$> finer x.1 A t h y I
  -- (a) A draw is kept at nearly a fixed rate, its point lies on the grid, and its index is nearly uniform.
  (.ofReal (rate / κ.e1) ≤ (Option.isSome <$> draw) true ∧ (Option.isSome <$> draw) true ≤ .ofReal (κ.e1 * rate) ∧
    (∀ y ∈ (sure draw).support, point (index (image A y - t) : ρ.Index) = image A y - t) ∧
    Within κ.e1 ((·.2.1) <$> full) (unif _)) ∧
  -- (b) Given the index, the outcome is nearly the ideal one.
  (∀ k, let out := (·.2.2) <$> given full (·.2.1 = k)
    (∀ r, out (some r) ≤ .ofReal κ.e1 * idealFiner k I (some r) ∧ idealFiner k I (some r) ≤ .ofReal κ.e1 * out (some r)) ∧
    Within (1 + 2 ^ 22 * (κ.e1 - 1)) out (idealFiner k I)) ∧
  -- (c) Given the index and a refinement that can occur, the refined vector is Gaussian on its coset.
  (∀ k r, idealFiner k I (some r) ≠ 0 →
    (fun v => (v.1.1, v.1.2 + r)) <$> given full (·.2 = (k, some r)) = onCoset x.1 A h I (point k + modq r + t)) ∧
  -- (d) Given the indices modulo L, the indices on I and such a refinement, the top four bits off I are nearly uniform.
  ∀ k r, idealFiner k I (some r) ≠ 0 →
    ((·.2.1) <$> given full fun v => low v.2.1 = low k ∧ (∀ p ∈ I.1, v.2.1 p = k p) ∧ v.2.2 = some r) k ≤
      .ofReal (κ.e1 ^ 4 * 16 ^ (6 * ρ.m - 1536 : ℤ))

/-! ## Lemma 3: the sampled key check -/
/-- **Lemma 3.** One exact draw passes the check and is not good with a chance of at most (Z + 1) 2^-130. -/
def KeyCheck : Prop := ∀ ρ κ, Fit ρ κ → ∀ D : Draws ρ, D.Near κ →
  mean ρ.piece (fun x => mean D.samples fun s => ind (ρ.check x s ∧ ¬ GoodKey ρ κ x)) ≤ .ofReal ((ρ.Z + 1) / 2 ^ 130)

/-! ## Lemma 4: ideal rejection under two counts -/
/-- The chance that a program returns a true value, from the table T of H. -/
def odds (p : P Prop) (T : Bytes → Option Out) : ℝ := (law p T True).toReal
/-- Game 9: the simulator on the late box, with the centres of the piece 2^-10 x and the image t. -/
def ideal (w : Win) (a : Rho × Mat) (x : Pair) (t : Vec 6 Fq) (B : Core.Player ρ) : P Prop :=
  Box.run false (knows ρ x) a.2 (Sim.wins w a t B)
/-- The chance of a shift over ν_Z, and of an old challenge input among n calls of H. -/
def overTerm (ρ : Row) : ℝ := 2 * ρ.Qa * offers ρ * topRate ρ
def oldTerm (ρ : Row) (κ : Choice) (n : ℕ) : ℝ := ρ.Qa * (n + ρ.Qa) * κ.e1 ^ 4 * 16 ^ (6 * ρ.m - 1536 : ℤ)
/-- **Lemma 4,** with Games 7 and 8. On a good matrix, a balanced table and a good key, the core with exact draws is bounded by Game 9. -/
def Rejection : Prop := ∀ ρ κ, Fit ρ κ → ∀ D : Draws ρ, D.Near κ → ∀ (a : Rho × Mat) g x, Good ρ κ a.2 → Balanced g → GoodKey ρ κ x →
  ∀ w (B : Core.Player ρ) n, Law.Calls Core.Call.isHash B n →
    odds (Core.run D.exact w a x B) (preload g) ≤ overTerm ρ + oldTerm ρ κ n +
      exp (loss ρ κ / κ.a) * odds (ideal w a x (image a.2 (whole x)) B) (preload g) ^ (1 - 1 / κ.a0)

/-! ## Lemma 5: slots on one noisy copy -/
/-- The factor for the rounding processes of all attempts, and the chance ε₃ that one of them stops. -/
def boxFactor (ρ : Row) (κ : Choice) : ℝ := exp (2 ^ 23 * ρ.Qa * (κ.e1 - 1))
def stopTerm (ρ : Row) : ℝ := ρ.Qa / 2 ^ 300
/-- The chance on the early box with a copy of x, as a mean over the noise of the copy and the tape. -/
def onCopy (A : Mat) (x φ : Centre) (p : Box.Player ρ Prop) (T : Bytes → Option Out) : ℝ :=
  (∫⁻ ω, law (Box.run true (copy ρ (noisy ρ x ω.1) φ ω.2) A p) T True ∂standard.prod (tapes ρ)).toReal
/-- **Lemma 5.** On a good matrix, for any vectors x and φ and any player, the late box lies near the early box that knows x (Game 10) and near the early
box with a copy of x (Game 11), in both orders. -/
def Slots : Prop := ∀ ρ κ, Fit ρ κ → ∀ A, Good ρ κ A → ∀ (x φ : Centre) (p : Box.Player ρ Prop) T,
  let late := odds (Box.run false (own ρ x φ) A p) T
  ∀ early ∈ [odds (Box.run true (own ρ x φ) A p) T, onCopy A x φ p T],
    late ≤ boxFactor ρ κ * (early + stopTerm ρ) ∧ early ≤ boxFactor ρ κ * late + stopTerm ρ
end RimeCapped
