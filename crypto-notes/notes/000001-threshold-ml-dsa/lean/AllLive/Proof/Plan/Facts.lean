import AllLive.Statement
import Common.Hops.Statement.Boxes
/-! # The distributions that the games draw from, and the facts on them -/
noncomputable section
namespace AllLive.Proof
open Classical Common Common.Hop Real
open Finset hiding image
open scoped ENNReal
open Rime (B Strings Challenge Cells cells gaussianSample)
variable {α β : Type}

/-! ## Smoothing -/
abbrev Ix := Fin (5 * 256) ⊕ Fin (6 * 256)
/-- The map `[A | I]` on stacked integer vectors. -/
def stacked (A : Mat) : (Ix → ℤ) →+ Vec 6 Fq where
  toFun z := image A (fun j => z (.inl j), fun j => z (.inr j))
  map_zero' := by
    funext i; simp [Common.image, Mat.app, ringMul, modq]
  map_add' x y := by
    funext i; simp only [Common.image, Mat.app, ringMul, modq, Pi.add_apply, Int.cast_add, mul_add, sum_add_distrib]; ring
/-- The matrix smooths at the widths `√32 · 1183` and `1183`. -/
def Good (A : Mat) : Prop := MomentMatching.Good (stacked A) (Sum.elim (fun _ => √32 * 1183) fun _ => 1183) εs
/-- A distribution on the coset of `w`. -/
def onCoset (A : Mat) (p : PMF Pair) (w : Vec 6 Fq) : PMF Pair := given p (image A · = w)
/-- The exact distribution of a nonce. -/
def nonceLaw (r : Row) : PMF Pair := gauss₂ √(32 * r.V) √r.V
def FewBad : Prop := (unif Mat).toOuterMeasure {A | ¬ Good A} ≤ 1 / 2 ^ 219
/-- Images of nonces and of targets are within `es` of uniform. -/
def Flat : Prop := ∀ (r : Row) A, V₀ < r.V → Good A → RatioLe (.ofReal es) ((nonceLaw r).map (image A)) (unif _) ∧
  ∀ (g : ℕ) c o, 1 ≤ g → RatioLe (.ofReal es) ((Inner.target r g c o).map (image A)) (unif _) ∧
    RatioLe (.ofReal es) (unif _) ((Inner.target r g c o).map (image A))

/-! ## Samplers -/
/-- Sample on uniform bytes, given that it does not fail. -/
def sampLaw (v₁ v₂ : ℕ × ℕ) : PMF Pair := (given ((unif Strings).map (gaussianSample v₁ v₂)) (·.isSome)).map (·.getD 0)
/-- The normal variable of deviation `ς`, rounded. -/
def rounded : PMF ℤ :=
  have : MeasureTheory.IsProbabilityMeasure (MomentMatching.γ1.map fun ξ => round (ς * ξ)) :=
    (MeasureTheory.Measure.isProbabilityMeasure_map_iff (Measurable.aemeasurable (by
      simp only [round_eq]; exact (by fun_prop : Measurable fun ξ : ℝ => ς * ξ + 1 / 2).floor))).2 inferInstance
  (MomentMatching.γ1.map fun ξ => round (ς * ξ)).toPMF
/-- The pad of attempt `k`. -/
def padOf (r : Row) (G : Fin r.padDraws → Pair) (k : Fin r.K) : ℤ :=
  r.padValues G k 0 + 2 ^ 14 * r.padValues G k 1 + 2 ^ 28 * r.padValues G k 2
/-- Accept, on the pad itself. -/
def acceptAt (r : Row) (x y : Pair) (c : Challenge) (u : ℤ × B 8) : Bool := r.accept x y c ![u.1, 0, 0] u.2
/-- The pads and coins of one Flag, given that no draw fails: from Sample, or rounded normal if `exact` holds. -/
def testLaw (r : Row) (exact : Bool) : PMF (Fin r.K → ℤ × B 8) := do
  let pad ← if exact then each r.K fun _ => rounded else (each r.padDraws fun _ => sampLaw (2 ^ 31, 1) (1, 1)).map (padOf r)
  let coin ← unif (Fin r.K → B 8)
  pure fun k => (pad k, coin k)
def maskLaw : PMF (Vec 5 Fq) := (unif _).map maskOf
/-- The moments of order `2^14` of one nonce, of the pads of one Flag, and of one mask. -/
def Samples : Prop := ∀ r : Row, r.Ok →
  moment 16384 (sampLaw (32 * r.V, 1) (r.V, 1)) (nonceLaw r) 1 ≤
    .ofReal (exp (16384 * (2816 * 2 ^ (-92.43 : ℝ) + 2 ^ (-118.1 : ℝ)))) ∧
  moment 16384 (testLaw r false) (testLaw r true) 1 ≤
    .ofReal (exp (16384 * (r.K * (3 * 2 ^ (-92.43 : ℝ) + 2 ^ (-118.1 : ℝ) + 1 / 2 ^ 91))))
def Masks : Prop := moment 16384 maskLaw (unif _) 1 ≤ .ofReal (exp (16384 * (1280 * 2 ^ (-105.1 : ℝ))))

/-! ## Accept bits and releases -/
/-- The accept bit at the nonce `y`, on a rounded normal pad and a uniform coin. -/
def flagLaw (r : Row) (x : Pair) (c : Challenge) (y : Pair) : PMF Bool :=
  rounded.bind fun pad => (unif (B 8)).map fun coin => acceptAt r x y c (pad, coin)
/-- The distribution of `x` when `(x, b)` is drawn from `p` and `k`, given that `b` is true. -/
def after (p : PMF α) (k : α → PMF Bool) : PMF α := (given (p.bind fun x => (k x).map (x, ·)) (·.2 = true)).map (·.1)
/-- A challenge that steering can pick. -/
def Picked (c : Challenge) : Prop := (∃ o, c = sampleInBall o) ∧ Filter c
abbrev bias (r : Row) : PMF Bool := MomentMatching.coin (.ofReal r.p)
section
variable (r : Row) (C : Finset r.Party) (A : Mat) (c : Challenge) (x : r.Party → Pair) (w : r.Party → Vec 6 Fq)
/-- The sum of the honest responses with no masks, given the images and that all accept. -/
def realSum : PMF (Vec 5 Fq) :=
  (each r.N fun j => if j ∈ C then pure 0 else after (onCoset A (nonceLaw r) (w j)) (flagLaw r (x j) c)).map fun y =>
    ∑ j ∈ Cᶜ, modq (y j + shift c (x j)).1
/-- The same from the target on its coset, for `t* = star` and the other honest pieces `rest`. -/
def idealSum (star : Vec 6 Fq) (rest : Pair) : PMF (Vec 5 Fq) :=
  (onCoset A (Inner.target r #Cᶜ c rest) (∑ j ∈ Cᶜ, w j + scale c star)).map fun z => modq (z + shift c rest).1
end
/-- One accept bit costs `f_F`, and it is set with a positive chance. -/
def BitCost : Prop := ∀ (r : Row) g a (F : Figures r g a) A x c w, r.Ok → 2 ≤ a → Good A → r.Passes x → Picked c →
  let b := (onCoset A (nonceLaw r) w).bind (flagLaw r x c)
  moment a b (bias r) 1 ≤ .ofReal (exp F.bit) ∧ b true ≠ 0 ∧ 0 ≤ F.bit
/-- One release costs `Ξ(g)`. -/
def SumCost : Prop := ∀ (r : Row) (C S : Finset r.Party) a (F : Figures r #Cᶜ a) A c x w, r.Ok → 2 ≤ a → 2 ≤ #Cᶜ → Good A →
  (∀ j ∉ C, r.Passes (x j)) → Picked c → Disjoint S C →
  moment a (realSum r C A c x w) (idealSum r C A c w (image A (∑ j ∈ S, x j)) (∑ j ∈ Cᶜ \ S, x j)) 1 ≤ .ofReal (exp F.release)

/-! ## Steering -/
/-- The answers of the hash at the inputs of 48 bytes. -/
abbrev Table := Seed → Out
def Table.at (g : Table) (o : Out) : Challenge := sampleInBall (g fun i => o (i.castLE (by decide)))
/-- At least this share of the entries gives a challenge that passes the filter. -/
def Balanced (g : Table) : Prop := .ofReal 0.135495 ≤ (unif Seed).toOuterMeasure {x | Filter (sampleInBall (g x))}
def FewUneven : Prop := FilterRate → (unif Table).toOuterMeasure {g | ¬ Balanced g} ≤ 1 / 2 ^ 540
/-- On a balanced table eight new values have a pick with chance 0.688 or more. -/
def Picks : Prop := ∀ (r : Row) g t X, Balanced g →
  .ofReal 0.688 ≤ (unif (Fin 8 → Out)).toOuterMeasure {o | (r.choose t X fun j => g.at (o j)).isSome}
/-- A pick passes the filter, there is one if a challenge passes, and the eight candidates differ. -/
def Steers : Prop := (∀ (r : Row) t X c, (∀ j, r.choose t X c = some j → Filter (c j)) ∧
  ((r.choose t X c).isSome ↔ ∃ j, Filter (c j))) ∧ ∀ A hid w, Function.Injective (cells A hid w).w1

/-! ## Pieces -/
/-- A piece that passes comes back from its bytes. -/
def Packs : Prop := ∀ (r : Row) x, r.Ok → r.Passes x → unpack (pack x) = x
/-- The pieces of `h` parties sum to a secret of the MLWE instance plus the spare part. -/
def Splits : Prop := ∀ (r : Row) (S : Finset r.Party), r.Ok → #S = r.h →
  (each r.N fun i => r.pieceLaw i).map (fun x => ∑ i ∈ S, x i) = conv r.secretLaw (r.spareLaw S)
end AllLive.Proof
