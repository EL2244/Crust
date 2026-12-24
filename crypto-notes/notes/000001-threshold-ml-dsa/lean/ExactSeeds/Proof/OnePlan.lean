import ExactSeeds.Proof.OneDriver
/-! # The steps of the bound for one message

Fix a strategy and a test `G` on all that shows. A draw `x = (y, w)` has a *plan*, the view that it gives if nobody lies. The
*worth* of a plan is the mean of `G` when the simulated answers follow it. A draw is *good* if both tests show nothing and at
most 55 places hint. The real value is the worth on good draws at which the strategy does not lie, and a rest. The rest moves
to the middle run, where the simulated answers give at least `1 - δ` times as much. There the good draws move back to the real
run, where they are passes of the stock signer, and the others are bounded by the draw of refused views. -/
noncomputable section
namespace ExactSeeds.Proof.One
open Classical Finset Common Common.Regularity Online
open LowerBounds.Exact (law fixedHash Plain cAt ctAt muOf chanceOf)
open scoped BigOperators ENNReal

/-- A nonce and a value in place of its image. -/
abbrev Draw := Vec 5 ℤ × Vec 6 Fq
/-- The low part `κ + e`. -/
def lowPart (w : Vec 6 Fq) (e : Vec 6 ℤ) : Vec 6 ℤ := fun k => kappa (w k) + e k
/-- No place is refused. -/
def AllPass {n : ℕ} (l : Leak n) : Prop := ∀ i, ¬ Refused (l i)
/-- At most 55 places hint. -/
def Few (t : Vec 6 Fq) (w1 : Tops) (c : Chal) (u : Vec 6 ℤ) : Prop := #{k | Hints (w1 k) (scale c (low t) k) (u k)} ≤ 55
/-- What the gate shows for the hidden summand `m`. -/
def opened (S : Setting) (t : Vec 6 Fq) (w1 : Tops) (c : Chal) (u : Vec 6 ℤ) (clear : Bool) (named : Vec 6 ℤ) (m : Gate) :
    Vec 6 ℤ × Option Band :=
  let V : Vec 6 ℤ := fun k => u k + (m k).val + named k
  let e' := scale c (low t)
  (V, if clear ∧ Banded S.B w1 e' V then some fun k => if k ∈ doubt S.B w1 e' V then some (m k) else none else none)

section Plans
variable (S : Setting) (t : Vec 6 Fq) (c : Tops → Chal) (eW : Tops → Vec 6 ℤ) (eY : Tops → Vec 5 ℤ)
/-- The plan of a draw, for the challenge `c` and the shifts `eW` and `eY` at its high bits. -/
def planOn (x : Draw) (sig : Option Sig) : Plan :=
  let w1 := tops x.2
  let lw := leakW x.2 (eW w1); let ly := leakY x.1 (eY w1)
  ⟨w1, c w1, if S.σ.low.Clear lw then none else some lw, if S.σ.ClearY ly then none else some ly, lowPart x.2 (eW w1), sig⟩
/-- Both tests show nothing, and at most 55 places hint. -/
def Good (x : Draw) : Prop := S.σ.low.Clear (leakW x.2 (eW (tops x.2))) ∧ S.σ.ClearY (leakY x.1 (eY (tops x.2))) ∧
  Few t (tops x.2) (c (tops x.2)) (lowPart x.2 (eW (tops x.2)))
/-- Twice the mass that one round of the draw of refused views gives to `Φ` on the draw `x`. -/
def refusedMass (Φ : Plan → ℝ≥0∞) (x : Draw) : ℝ≥0∞ :=
  ind (¬ Good S t c 0 0 x) * Φ (planOn S c 0 0 x none) +
    ind (AllPass (leakW x.2 0) ∧ AllPass (leakY x.1 0) ∧ S.σ.Over (leakW x.2 0) (leakY x.1 0) ∧
      ¬ Few t (tops x.2) (c (tops x.2)) (lowPart x.2 0)) * Φ ⟨tops x.2, c (tops x.2), none, none, lowPart x.2 0, none⟩
end Plans
/-- The function reads the low part of a plan only if both tests show nothing. -/
def Blind (Φ : Plan → ℝ≥0∞) : Prop := ∀ (p : Plan) (u : Vec 6 ℤ), ¬ (p.low = none ∧ p.nonce = none) → Φ { p with u := u } = Φ p
/-- The plan that a stock signature gives. -/
def planOf (H : Bytes → Out) (A : Mat) (t : Vec 6 Fq) (σ : Sig) : Plan :=
  let c := sampleInBall (H σ.ct)
  let r := A.app σ.z - scale c t
  ⟨tops r, c, none, none, fun k => kappa (r k), some σ⟩

section Keyed
variable (H : Bytes → Out) (S : Setting) (A : Mat) (s : Pair) (mu : Bytes)
/-- The shifts `c s₂` and `c s₁` at the high bits. -/
def shiftW : Tops → Vec 6 ℤ := fun w1 => scale (cAt H mu w1) s.2
def shiftY : Tops → Vec 5 ℤ := fun w1 => scale (cAt H mu w1) s.1
/-- The plan of a draw under the key. -/
abbrev keyPlan (x : Draw) (sig : Option Sig) : Plan := planOn S (cAt H mu) (shiftW H s mu) (shiftY H s mu) x sig
/-- A good draw under the key. -/
abbrev KeyGood (x : Draw) : Prop := Good S (image A s) (cAt H mu) (shiftW H s mu) (shiftY H s mu) x
/-- The signature that a good draw releases. -/
def sigOn (x : Draw) : Sig := assemble A (image A s) (tops x.2) (ctAt H mu (tops x.2)) (cAt H mu (tops x.2))
  (modq x.1 + scale (cAt H mu (tops x.2)) (modq s.1))
/-- What the true answers show to the strategy on the draw `x` and the hidden summand `m`. -/
def shownOn (σ : Strategy S.f) (x : Draw) (m : Gate) : Shown :=
  let w1 := tops x.2
  let c := cAt H mu w1
  let lw := leakW x.2 (scale ((σ.lieW w1).getD c) s.2)
  let o1 := if σ.lieW w1 = none ∧ S.σ.low.Clear lw then none else some lw
  let ly := leakY x.1 (scale ((σ.lieY w1 o1).getD c) s.1)
  let o2 := if o1.isNone ∧ σ.lieY w1 o1 = none ∧ S.σ.ClearY ly then none else some ly
  (w1, o1, o2, if o1 = none then opened S (image A s) w1 c (lowPart x.2 (scale c s.2)) o2.isNone (σ.named w1 o2) m
    else (0, none))
end Keyed
/-- The strategy does not lie at these high bits while the tests show nothing. -/
def Strategy.Honest {f : ℕ} (σ : Strategy f) (w1 : Tops) : Prop := σ.lieW w1 = none ∧ σ.lieY w1 none = none

section Worth
variable (S : Setting) (t : Vec 6 Fq) (σ : Strategy S.f) (G : Shown → Option Sig → ℝ≥0∞)
/-- The worth of a plan: the mean of `G` when the simulated answers follow the plan. -/
def worth (p : Plan) : ℝ≥0∞ :=
  let gate (o2 : Option (Leak 5)) (u : Vec 6 ℤ) (sig : Option Sig) : ℝ≥0∞ :=
    mean (unif Gate) fun m => G (p.w1, none, o2, opened S t p.w1 p.c u o2.isNone (σ.named p.w1 o2) m) sig
  let shut (lw : Leak 6) : ℝ≥0∞ := mean (nonce 5) fun y => G (p.w1, some lw, some (leakY y 0), 0, none) none
  let fresh (ly : Leak 5) : ℝ≥0∞ := mean (boxInt 6 197 523382) fun u => gate (some ly) u none
  if σ.lieW p.w1 = none then
    p.low.elim
      (if σ.lieY p.w1 none = none then p.nonce.elim (gate none p.u p.sig) fresh
        else mean (nonce 5) fun y => fresh (leakY y 0))
      shut
  else mean (given (unif (Vec 6 Fq)) fun w => tops w = p.w1) fun w => shut (leakW w 0)
end Worth
/-- The rest of the real value on a draw: all but a good draw at which the strategy does not lie. -/
def rest (H : Bytes → Out) (S : Setting) (A : Mat) (s : Pair) (mu : Bytes) (σ : Strategy S.f)
    (G : Shown → Option Sig → ℝ≥0∞) (x : Draw) : ℝ≥0∞ :=
  ind (¬ (KeyGood H S A s mu x ∧ σ.Honest (tops x.2))) * mean (unif Gate) fun m => G (shownOn H S A s mu σ x m) none
/-- The chance that the simulated view of the atomic attempt passes. -/
def passRate (H : Bytes → Out) (t : Vec 6 Fq) (mu : Bytes) : ℝ :=
  chanceOf (LowerBounds.Exact.simulate (fixedHash H) t mu) fun v => LowerBounds.Exact.Passes v.2.2

/-! ## The claims -/

/-- For a uniform `w` at which all places pass, the high bits and the low part are uniform, whatever the shift. -/
def LowBox : Prop := ∀ (e : Tops → Vec 6 ℤ) (F : Tops → Vec 6 ℤ → ℝ≥0∞), (∀ a k, |e a k| ≤ 196) →
  mean (unif (Vec 6 Fq)) (fun w => ind (AllPass (leakW w (e (tops w)))) * F (tops w) (lowPart w (e (tops w)))) =
    (523383 / 8380417) ^ 1536 * ∑ a, mean (boxInt 6 197 523382) (F a)
/-- The same where the part also overflows, for functions of the high bits. -/
def LowOver : Prop := ∀ (σ : Sorting 6) (e : Tops → Vec 6 ℤ) (F : Tops → ℝ≥0∞), (∀ a k, |e a k| ≤ 196) →
  mean (unif (Vec 6 Fq)) (fun w => ind (AllPass (leakW w (e (tops w))) ∧ σ.Over (near (leakW w (e (tops w))))) * F (tops w)) =
    (523383 / 8380417) ^ 1536 * .ofReal (σ.rate (631 / 523383)) * ∑ a, F a
/-- The leak of a nonce has one distribution for all shifts. -/
def NonceLeak : Prop := ∀ (e : Vec 5 ℤ) (F : Leak 5 → ℝ≥0∞),
  mean (nonce 5) (fun y => F (leakY y e)) = mean (nonce 5) fun y => F (leakY y 0)
/-- The rest is a function of a finer view. -/
def RestWide : Prop := ∀ (H : Bytes → Out) (S : Setting) (A : Mat) (s : Pair) (mu : Bytes) (σ : Strategy S.f)
    (G : Shown → Option Sig → ℝ≥0∞), size s.2 ≤ 4 → (∀ v o, G v o ≤ 1) →
  mean (realDraw A) (rest H S A s mu σ G) ≤ mean middleDraw (rest H S A s mu σ G) + .ofReal (wide S.B A)
/-- Whether a draw is good is a function of a finer view, and so are its high bits. -/
def GoodWide : Prop := ∀ (H : Bytes → Out) (S : Setting) (A : Mat) (s : Pair) (mu : Bytes) (F : Tops → ℝ≥0∞),
    size s.2 ≤ 4 → (∀ a, F a ≤ 1) →
  mean middleDraw (fun x => ind (KeyGood H S A s mu x) * F (tops x.2)) ≤
    mean (realDraw A) (fun x => ind (KeyGood H S A s mu x) * F (tops x.2)) + .ofReal (wide S.B A)
/-- In the middle run, fresh draws after a mark or a lie give at least `1 - δ` times the true mass. -/
def Afresh : Prop := ∀ (H : Bytes → Out) (S : Setting) (A : Mat) (s : Pair) (mu : Bytes) (σ : Strategy S.f)
    (G : Shown → Option Sig → ℝ≥0∞), size s.2 ≤ 4 → (∀ v o, G v o ≤ 1) →
  .ofReal (1 - S.σ.delta) * mean middleDraw (rest H S A s mu σ G) ≤ mean middleDraw fun x =>
    ind (¬ (KeyGood H S A s mu x ∧ σ.Honest (tops x.2))) * worth S (image A s) σ G (keyPlan H S s mu x none)
/-- In the middle run, the plans that are not good have at most the mass that the draw of refused views gives them. -/
def Keyless : Prop := ∀ (S : Setting) (t : Vec 6 Fq) (c : Tops → Chal) (eW : Tops → Vec 6 ℤ) (eY : Tops → Vec 5 ℤ)
    (Φ : Plan → ℝ≥0∞), (∀ a k, |eW a k| ≤ 196) → Blind Φ →
  mean middleDraw (fun x => ind (¬ Good S t c eW eY x) * Φ (planOn S c eW eY x none)) ≤
    mean middleDraw (refusedMass S t c Φ)
/-- One round of the draw of refused views. -/
def RoundForm : Prop := ∀ (H : Bytes → Out) (S : Setting) (t : Vec 6 Fq) (mu : Bytes) (Φ : Plan → ℝ≥0∞),
  2 * mean (law (refusedRound (fixedHash H) S t mu)) (fun o => o.elim 0 Φ) = mean middleDraw (refusedMass S t (cAt H mu) Φ)
/-- The total mass of refused views lies between 0.8 and `(1 + δ/4)(1 - a)`. -/
def Total : Prop := ∀ (H : Bytes → Out) (S : Setting) (t : Vec 6 Fq) (mu : Bytes),
  .ofReal 0.8 ≤ mean middleDraw (refusedMass S t (cAt H mu) fun _ => 1) ∧
  mean middleDraw (refusedMass S t (cAt H mu) fun _ => 1) ≤ .ofReal ((1 + S.σ.delta / 4) * (1 - passRate H t mu))
/-- A good draw of the real run is a pass of the stock signer, and its plan is read off the signature. -/
def StockPass : Prop := ∀ (H : Bytes → Out) (S : Setting) (A : Mat) (s : Pair) (mu : Bytes) (Φ : Plan → ℝ≥0∞),
    size s.1 ≤ 4 → size s.2 ≤ 4 →
  mean (realDraw A) (fun x => ind (KeyGood H S A s mu x) * Φ (keyPlan H S s mu x (some (sigOn H A s mu x)))) ≤
    mean (law (Stock.attempt (fixedHash H) 55 A s mu)) fun o => o.elim 0 fun σ => Φ (planOf H A (image A s) σ)
/-- The simulated plan covers passes of the stock signer and refused views. -/
def Tuned : Prop := ∀ (H : Bytes → Out) (S : Setting) (L : ℕ) (a : Rho × Mat) (s : Pair) (msg : Bytes) (p : Plan)
    (Φ : Plan → ℝ≥0∞), size s.1 ≤ 4 → size s.2 ≤ 4 → (∀ p, Φ p ≤ 1) →
  let mu := muOf H a (image a.2 s) msg
  (mean (law (Stock.attempt (fixedHash H) 55 a.2 s mu)) fun o => o.elim 0 fun σ => Φ (planOf H a.2 (image a.2 s) σ)) +
      mean middleDraw (refusedMass S (image a.2 s) (cAt H mu) Φ) ≤
    .ofReal (1 + S.σ.delta / 4) *
      ((mean (law ((signed H S L a s).top p msg)) fun x => Φ x.2) + .ofReal (fine a.2 / 2 + 1 / 2 ^ 299))
/-- The bound for one message, for strategies. -/
def ForStrategies : Prop := ∀ (H : Bytes → Out) (S : Setting) (L : ℕ) (a : Rho × Mat) (s : Pair) (σ : Strategy S.f)
    (G : Shown → Option Sig → ℝ≥0∞), size s.1 ≤ 4 → size s.2 ≤ 4 → S.σ.delta < 1 → (∀ v o, G v o ≤ 1) →
  (mean (law (σ.play (detached H S a s))) fun x => G x.1 (if x.1.Clear then (detached H S a s).release x.2 else none)) ≤
    .ofReal S.theta * ((mean (law (σ.play (signed H S L a s))) fun x =>
      G x.1 (if x.1.Clear then (signed H S L a s).release x.2 else none)) + oneTerm S a.2)
end ExactSeeds.Proof.One
