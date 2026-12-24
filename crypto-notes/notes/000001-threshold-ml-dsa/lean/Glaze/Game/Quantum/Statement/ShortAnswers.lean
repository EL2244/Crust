import Glaze.Game.Quantum.Statement.AllOracles

/-! # `G` in superposition: the solvers at the end, with short answers for commitments

`Statement/AllOracles` takes the adversary over ideal coins on `bundles`, where one call returns two functions on 512 bits. Here the same adversary stands on `points`, where a
fingerprint and a pad are 512 bits each. With both databases it plays the same program (`ShortSame`). So the forger and the solvers in `hardness` are circuits on these cells, with the
adversary's slots and layers and two calls a slot (`ShortSolvers`, `ShortNamed`, `ShortBorn`), and the three bounds hold at these circuits (`ShortSecure`, `ShortAssembled`, `ShortInFigures`).
The limits and the uncounted costs are those of `Statement/AllOracles` and of `WholeSolvers`, and four more stand beside them.
* Answers are short for commitments alone. A toss stays whole, about `2³³` entries, and so do the 128 matrices of a seed. These are the answers of the model's `G`, where a call of the
  specification's `G` reads one stream. Whole deals and twists are long answers too. Counts of calls do not see the size of an answer, and no claim bounds the answers of all private
  cells, so the price of these circuits rests on reading.
* `Measures`, `ClerkCosts` and `Stores` take one call a slot, and the adversary on points makes two for a commitment. `Statement/ShortCounts` counts the measurements and classical
  queries of the two databases for these circuits.
* The step from two calls a slot to single queries is `Quantum.Unrolls`, which asks for one-to-one codes of the answers in a finite group. The answers for matrices have no such code, so
  its premise fails, and four queries a slot in the usual model is an estimate.
* `ShortInFigures` leaves the remainder `spill` free. `Statement/ShortCounts` adds it to the sum at `2⁻²⁷²`. -/
noncomputable section
namespace Glaze.Game.Quantum.Tossing
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest _root_.Quantum OnEngine
open MoulinUnaided.EngineWire (Suite)
variable {Γ : Setting} {C : Finset (Party Γ.ρ)} {R : ℕ} {Φ : Suite (setup Γ C R)} {Z : Type} {V : Z → Type} (r : ℕ)

section
variable {P : Above Γ} {M : Model P.scheme} (𝒜 : Networked M Φ V) (ν : (z : Z) → PMF (V z))
/-- `raised` and `raisedLaw` on points. -/
def raisedShort : Quantal P.scheme ((holding' ν).comp (overPoints M Φ r)).V := 𝒜.through ((holding' ν).comp (overPoints M Φ r))
def raisedShortLaw := ((holding' ν).comp (overPoints M Φ r)).ν
end
variable {D : Draws Γ.ρ Γ.R} {oneKey : Bool} {k : ℕ} {n : Numbers} {Qr : ℕ} (𝒜 : Networked (All.model D oneKey k n Qr) Φ V) (ν : (z : Z) → PMF (V z))
/-- `stripped` and `strippedLaw` on points. -/
def strippedShort := recast (unseeded C (raisedShort r 𝒜 ν))
def strippedShortLaw := both (raisedShortLaw (M := All.model D oneKey k n Qr) (Φ := Φ) r ν) (Ora₄.law (ρ := Γ.ρ))

/-- **The cells of the tosses.** A fingerprint and a pad have `2⁵¹²` values, and the other two cells have the whole answers of the model's `G`. -/
def ShortCells : Prop := ∀ (G : Moulin.Engine.Setup) (Φ : Suite G),
  (∀ a r, Nat.card (Point.print (P := Φ.plan) a r).Ans = 2 ^ 512) ∧ (∀ a f, Nat.card (Point.pad (P := Φ.plan) a f).Ans = 2 ^ 512) ∧
  (∀ s m, (Point.toss (P := Φ.plan) s m).Ans = (MoulinUnaided.EngineWire.Tosses.Hash.toss (P := Φ.plan) s m).Ans) ∧
  ∀ m, (Point.crs (P := Φ.plan) m).Ans = (MoulinUnaided.EngineWire.Tosses.Hash.crs (P := Φ.plan) m).Ans
/-- **With both databases, the two forms have one distribution under every host**, for each adversary. So do the key-only forgers. -/
def ShortSame : Prop := ∀ (Γ : Setting) (D : Draws Γ.ρ Γ.R) oneKey k C R (n : Numbers) Qr (Φ : Suite (setup Γ C R)) r (Z : Type) (V : Z → Type) ν
  (𝒜 : Networked (All.model D oneKey k n Qr) Φ V),
  (∀ x, Same ((stacked n Qr C (strippedShort r 𝒜 ν)).plays (stackedLaw (strippedShortLaw (Φ := Φ) r ν)) x)
    ((stacked n Qr C (stripped r 𝒜 ν)).plays (stackedLaw (strippedLaw (Φ := Φ) r ν)) x)) ∧
  ∀ U j M, let B := wholeForger n Qr C U j (strippedShortLaw (Φ := Φ) r ν) (strippedShort r 𝒜 ν) M
    let B' := wholeForger n Qr C U j (strippedLaw (Φ := Φ) r ν) (stripped r 𝒜 ν) M
    (∀ o a, Same (B o a) (B' o a)) ∧ keyOnly (shownDeal U) B = keyOnly (shownDeal U) B' ∧ hardness U B = hardness U B'
/-- **The solvers keep the adversary's slots and layers on points**, with at most two calls a slot, of which at most one is a call of `H`. This is `WholeSolvers` at `h + 520 l`
classical calls and `2 l` moves. The count of classical calls holds those of private oracles. -/
def ShortSolvers : Prop := OnAllOracles fun Γ _ _ _ C _ n Qr Φ r U j _ _ ν 𝒜 q d h l _ => Γ.Fits n →
  ∀ (J β : Type) (pre : J → PMF (Deal Γ.ρ × Public)) (last : Bytes × Sig → Public → P β) (e : ℕ), (∀ r k, Law.Calls (fun _ => true) (last r k) e) →
  let ℬ := stacked n Qr C (strippedShort r 𝒜 ν); let μ := stackedLaw (strippedShortLaw (Φ := Φ) r ν)
  let L := (holding' μ).comp ((plain (realizer n Qr C)).comp (solver (lowered n (2 * l)) C U j pre last)); let all (_ : Bytes ⊕ L.Z) := true
  L.run ℬ.shadow = JointTest.Quantum.solver n.counts pre last (player (lowered n (2 * l)) C U j (realize C n.Qa n.Qs Qr (ℬ.plays μ))) ∧
  (ℬ.through L).Within all (fun f => Law.Plain all f 2 ∧ Law.Calls Sum.isLeft f 1) q d
    (2 * (h + 520 * l) + 2 ^ 33 * (2 * l + 1) + (64 * (n.L + 1) + 2) * n.Qa + e) ∧
  ∀ i, Same (L.run ℬ.shadow i) (aside L.ν ((ℬ.through L).shadow i))
/-- **The advantages in `AllSecure` are those of these circuits.** `WholeNamed` counts the calls of their last steps. -/
def ShortNamed : Prop := OnAllOracles fun Γ _ _ _ C _ n Qr Φ r U j _ _ ν 𝒜 _ _ _ l _ => Γ.Fits n →
  let B := wholeForger n Qr C U j (strippedLaw (Φ := Φ) r ν) (stripped r 𝒜 ν) (2 * l)
  let run := wholeCircuit n Qr C U j (strippedShortLaw (Φ := Φ) r ν) (strippedShort r 𝒜 ν) (2 * l)
  keyOnly (shownDeal U) B = keyOnly (shownDeal U) (curry (run _ _ .pure JointTest.Quantum.lastPair)) ∧ hardness U B = hardnessBy U run
/-- **The parts joined on points.** The chance of a forgery by Born's rule meets the bounds of `AllSecure` at the advantages of these circuits. -/
def ShortAssembled : Prop := OnAllOracles fun Γ P oneKey k C R n Qr Φ r U j _ _ ν 𝒜 q d h l m => ∀ e, Γ.Fits n → Γ.R.Tame → 0 ≤ e → e ≤ 2⁻¹ ^ 42 → P.Meets e →
  let L := (holding' ν).comp (gameLayer Φ (rules r) ((rest C R (All.model P.draws oneKey k n Qr)).after layout))
  let run := wholeCircuit n Qr C U j (strippedShortLaw (Φ := Φ) r ν) (strippedShort r 𝒜 ν) (2 * l)
  ∀ T : Mixture (.random (both (All.protocol P.draws oneKey k).ν L.ν)) fun _ => true,
    let Bound (x : ℝ) := byBorn T (𝒜.through L) () ≤ allTotal r (𝒜.plays ν) (.quantum q d h) m (joinedBound Γ C n Qr k e q d (h + 520 * l) l x)
    Bound (keyOnly (shownDeal U) (curry (run _ _ .pure JointTest.Quantum.lastPair))) ∧ Bound (hardnessBy U run)
/-- **Unforgeability at the forger on points**, down to key-only forgery, and to SelfTargetMSIS with MLWE. -/
def ShortSecure : Prop := OnAllOracles fun Γ P _ k C _ n Qr Φ r U j _ _ ν 𝒜 q d h l m => ∀ e, Γ.Fits n → Γ.R.Tame → 0 ≤ e → e ≤ 2⁻¹ ^ 42 → P.Meets e →
  let A := 𝒜.plays ν; let B := wholeForger n Qr C U j (strippedShortLaw (Φ := Φ) r ν) (strippedShort r 𝒜 ν) (2 * l); let h' := h + 520 * l
  OnWire.forgery r A ≤ allTotal r A (.quantum q d h) m (joinedBound Γ C n Qr k e q d h' l (keyOnly (shownDeal U) B)) ∧
  OnWire.forgery r A ≤ allTotal r A (.quantum q d h) m (joinedBound Γ C n Qr k e q d h' l (hardness U B))
/-- **Unforgeability in numbers**, at the advantages of the circuits on points. -/
def ShortInFigures : Prop := OnAllOracles fun Γ P _ k C _ n Qr Φ r U j _ _ ν 𝒜 q d h l m => k = 256 → P.Meets (2⁻¹ ^ 44) → let h' := h + 520 * l
  Sized Γ n (Fintype.card Φ.Tag) Qr r d h' l m 0 → let A := 𝒜.plays ν
  InFigures q d h' (OnWire.forgery r A) (allAdvantages r A)
    (keyRoot n (hardnessBy U (wholeCircuit n Qr C U j (strippedShortLaw (Φ := Φ) r ν) (strippedShort r 𝒜 ν) (2 * l)))) (argumentRoot n Γ.ρ.N q d h' l)
/-- **The chance of a verdict is the chance by Born's rule**, for each circuit that `ShortSolvers` names, on tables that are drawn whole. -/
def ShortBorn : Prop := OnAllOracles fun Γ _ _ _ C _ n Qr Φ r U j _ _ ν 𝒜 _ _ _ l _ => Γ.Fits n →
  ∀ (J : Type) (pre : J → PMF (Deal Γ.ρ × Public)) (last : Bytes × Sig → Public → P Prop) (e : ℕ) i, (∀ r k, Law.Calls (fun _ => true) (last r k) e) →
  let μ := strippedShortLaw (Φ := Φ) r ν; let ℬ := strippedShort r 𝒜 ν
  let L := (holding' (stackedLaw μ)).comp ((plain (realizer n Qr C)).comp (solver (lowered n (2 * l)) C U j pre last)); let E := (World.romWith L.ν).env
  Tabled E (fun _ => true) ∧ ∀ T : Mixture E fun _ => true, Pr (wholeCircuit n Qr C U j μ ℬ (2 * l) J Prop pre last i) = byBorn T ((stacked n Qr C ℬ).through L) i

end Glaze.Game.Quantum.Tossing
