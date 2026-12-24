import Rime.Proof.Box.Tries
import Rime.Proof.EndProblems
import Rime.Proof.Figures.Defs
open Common
noncomputable section
namespace Rime.Core
open Classical Finset Function Shared.Games Common Rime.Constants
open scoped ENNReal
def shift (c : Challenge) (s x : Pair) : Pair := (x.1 + scale c s.1, x.2 + scale c s.2)
structure Figures where
  (Good : Mat → Prop) (Even : Table → Prop) (a e dA dE p0 cell nonce piece fF mean : ℝ)
variable (φ : Figures)
structure Figures.Common (t : Rounding) (hidden : ℕ) (dist : PieceDist) (widths : Set ℕ) : Prop where
  order : 2 ≤ φ.a
  e : 1 ≤ φ.e ∧ φ.e ≤ 2
  half : 1 / 2 ≤ φ.p0 ∧ φ.p0 ≤ 1
  signs : 0 ≤ φ.dA ∧ 0 ≤ φ.dE ∧ 0 ≤ φ.cell ∧ 0 ≤ φ.nonce ∧ 0 ≤ φ.piece ∧ 0 ≤ φ.fF ∧ 0 ≤ φ.mean
  good : chance (unif Mat) (¬ φ.Good ·) ≤ .ofReal φ.dA
  even : chance (unif Table) (¬ φ.Even ·) ≤ .ofReal φ.dE
  flat : ∀ A, φ.Good A → ∀ V ∈ widths, ∀ h, 1 ≤ h → ∀ m, Within (.ofReal φ.e) ((wide h V m).map (Common.image A)) (unif _)
  rate : ∀ g, φ.Even g → ∀ key C, .ofReal φ.p0 ≤ chance (pickLaw g hidden key C) (·.isSome)
  cell : ∀ A (off : t.Off) w1,
    chance (unif (Vec 6 Fq)) (fun w => ∃ j, (cells A hidden (t.sum off w)).w1 j = w1) ≤ .ofReal φ.cell
  nonce : ∀ V ∈ widths, moment 16384 (sampLaw (32 * V, 1) (V, 1)) (wide 1 V 0) ≤ .ofReal (Real.exp (16383 * φ.nonce))
  piece : moment 16384 dist.given dist.exact ≤ .ofReal (Real.exp (16383 * φ.piece))

inductive Fate | accept (Z : Pair) | excuse (U : B 8) | mark
def realStep (P : Place) (A : Mat) (s : Pair) (c : Challenge) (w : Vec 6 Fq) : PMF Fate := do
  let x ← onCoset A (wide 1 P.V 0) w; let xi ← xiLaw; let U ← unif (B 8); let R ← unif (B 8)
  pure (match floorRule P c (scaled s) x xi (le U) (le R) with
    | .accept => .accept (shift c s x) | .excuse => .excuse U | .mark => .mark)
def placeM (P : Place) : ℝ := Real.exp (P.lnMZ / P.Z)
def declined (P : Place) (r : ℝ) : PMF Fate := (coin r).bind fun | true => pure .mark | false => (excused P).map .excuse
def idealStep (P : Place) (r : ℝ) (A : Mat) (u : Vec 6 Fq) : PMF Fate :=
  (coin (1 / placeM P)).bind fun | true => (onCoset A (wide 1 P.V 0) u).map .accept | false => declined P r
structure Figures.HoldsOpen (ℓ : Line) (dither least : ℝ) (mark : Place → ℝ) : Prop where
  common : φ.Common (.carry ℓ.t) ℓ.hidden ℓ.dist {V | ∃ j, (ℓ.place j).V = V}
  least : 1 < least ∧ ∀ j, least ≤ placeM (ℓ.place j)
  dither : 0 ≤ dither ∧ ∀ pick, moment 16384
    ((sampLaw (2 ^ 32 - 16, 1) (2 ^ 28, 1)).map fun dv k => Rime.dither dv (live ℓ.K pick k)) (each ℓ.K fun _ => xiLaw) ≤
      .ofReal (Real.exp (16383 * dither))
  step : ∀ j s, Open.checkAt ℓ (ℓ.place j) (scaled s) → ∃ charge : Challenge → ℝ, (∀ c, 0 ≤ charge c) ∧
    (∀ A, φ.Good A → ∀ c, Picked c → ∀ w, moment φ.a (realStep (ℓ.place j) A s c w)
      (idealStep (ℓ.place j) (mark (ℓ.place j)) A (w + scale c (Common.image A s))) ≤ .ofReal (1 + φ.fF + charge c)) ∧
    ∀ g, φ.Even g → ∀ key C, avg (pickLaw g ℓ.hidden key C) (·.elim 0 fun c => .ofReal (charge c)) ≤ .ofReal φ.mean

def rowM (ρ : Row) : ℝ := Real.exp (ρ.lnMZ / ρ.Z)
structure Figures.HoldsMasked (ρ : Row) (y top : ℝ) : Prop where
  common : φ.Common (.cells ρ.t) ρ.hidden ρ.dist {ρ.V}
  above : 1 < rowM ρ ∧ 0 ≤ y ∧ 0 ≤ top
  weights : (∀ k, 1 ≤ k → k ≤ min ρ.t (ρ.n - ρ.t + 1) → k ∣ ρ.L) ∧ (ρ.L : Fq) ≠ 0
  cut : ∀ N, keyCheck ρ.nb ρ.nom ρ.tilt ρ.off N → ∀ c, Picked c → ∀ x ∈ (sampLaw (32 * ρ.V, 1) (ρ.V, 1)).support, ∀ u,
    acceptCut ρ c N x u = accept ρ.Z ρ.L ρ.lnMZ c N x u
  step : ∀ N, keyCheck ρ.nb ρ.nom ρ.tilt ρ.off N → ∃ charge : Challenge → ℝ, (∀ c, 0 ≤ charge c ∧ charge c ≤ top) ∧
    (∀ A, φ.Good A → ∀ c, Picked c → ∀ w, let x := onCoset A (wide 1 ρ.V 0) w
      moment φ.a (x.bind (flagLaw ρ c N)) (coin (1 / rowM ρ)) ≤ .ofReal (1 + φ.fF) ∧
      x.bind (flagLaw ρ c N) true ≠ 0 ∧ x.bind (flagLaw ρ c N) true ≤ .ofReal ((1 + y) / rowM ρ) ∧
      moment φ.a (after x (flagLaw ρ c N) (· = true)) (onCoset A (wide 1 ρ.V (centre ρ.L c N)) w) ≤ .ofReal (1 + charge c)) ∧
    ∀ g, φ.Even g → ∀ key C, avg (pickLaw g ρ.hidden key C) (·.elim 0 fun c => .ofReal (charge c)) ≤ .ofReal φ.mean
  peel : ∀ A, φ.Good A → ∀ h : ℕ, 1 ≤ h → ∀ (m : Fin h → RealPair) (w : Fin h → Vec 6 Fq) x,
    ((each h fun i => onCoset A (wide 1 ρ.V (m i)) (w i)).map fun r => ∑ i, r i) x ≤
      .ofReal φ.e ^ h * onCoset A (wide h ρ.V (∑ i, m i)) (∑ i, w i) x
end Rime.Core
