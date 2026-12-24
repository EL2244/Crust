import Signer.Lattice
import Complete.Below
import Complete.Tune
/-! Good keys, the chance that an attempt is accepted, and the steps of the proof of completeness. -/
namespace MlDsa.Complete
open Skel Classical Signer Signer.Spec
open Problems (Mat polysQ abar matLaw keyLaw flatT tOf)
open Sig.Polys (Rq toq matVec)
open Orc (octets)

/-- SampleInBall on the stream b. -/
def ball (b : Bytes) : (Nat → Int) × Nat := Sig.sibLoop (fun t => (b.getD (t / 8) 0).testBit (t % 8)) (b.drop 8) 217 fun _ => 0
def chal (b : Bytes) : Sig.NP Int := .ofCoeffs (ball b).1
/-- The centred coefficients of c t₀. -/
def times (c : Sig.NP Int) (t₀ : Nat → Int) : Nat → Int := cent fun i => toq c * polysQ t₀ i
/-- The tests of an attempt with mask y and challenge c. -/
noncomputable def ok (A : Mat) (s t₀ : Nat → Int) (c : Sig.NP Int) (y : Nat → Int) : Bool :=
  let r := fun i => matVec A (polysQ y) i - toq c * polysQ s (4 + i)
  !(failZ 0 (cent fun l => polysQ y l + toq c * polysQ s l)).or && !(failR r).or && decide (hintOk (fun i => toq c * polysQ t₀ i) r)
/-- The chance that an attempt on a fresh mask and a fresh stream for c is accepted. -/
noncomputable def chance (A : Mat) (s t₀ : Nat → Int) : Rat :=
  (octets 256).E fun b => maskLaw.Pr fun y => decide (256 ≤ (ball b).2) && ok A s t₀ (chal b) y

/-- The sum of the squares of n entries from place o on. -/
def squares (v : Nat → Int) (o n : Nat) : Nat := ((List.range n).map fun j => (v (o + j)).natAbs ^ 2).sum
def low (t : Nat → Int) (n : Nat) : Int := (Rounding.power2Round (t n)).2
def Even (A : Mat) : Prop := 2 * Rejected.Lat.D (Lat.rejA A) ≤ ((1 / 2 ^ 300 : Rat) : Real)
def Small (t₀ : Nat → Int) : Prop := (∀ n < 1024, (t₀ n).natAbs ≤ 4096) ∧ squares t₀ 0 1024 ≤ cap ∧ ∀ i < 4, squares t₀ (256 * i) 256 ≤ rowCap
/-- In each slot of the transform, some entry of s₁ is not zero. -/
def Units (s : Nat → Int) : Prop := ∀ k < 256, ∃ l < 4, Sig.NP.slot Sig.Codec.ζ k (polysQ s l) ≠ 0
/-- The chances that all of z passes, and that all of LowBits of a uniform vector passes. -/
def passZ : Rat := (261987 / 262144) ^ 1024
def passR : Rat := (44 * 190307 / 8380417) ^ 1024

/-! ### The steps -/
def Weights : Prop := ∀ x ≤ xmax, (1 - e) ^ wt x * 190307 ≤ ((190307 - (x - 78) : Nat) : Rat)
def Line : Prop := ∀ v : Nat, top - slope * v ≤ below e 81 (1024 * w0 + v)
def Margin : Prop := least ≤ passZ * (passR * (top - slope * (1024 * alpha + beta * (39 * cap)) - spill - 1 / 2 ^ 400) - 1 / 2 ^ 300) ∧
  0 ≤ least ∧ least ≤ 1 ∧ (1 - least) ^ 1024 ≤ 1 / 2 ^ callBits ∧ 0 ≤ slope ∧ top ≤ 1
/-- One attempt, for a fixed challenge. -/
def Attempt : Prop := ∀ A s t₀ c, Even A → Problems.Short s → (∃ n : Nat, n ≤ 39 ∧ Sig.IsChallenge n c) →
  (∀ n < 1024, (times c t₀ n).natAbs ≤ xmax) →
  passZ * (passR * below e 81 ((List.range 1024).map fun n => wt (times c t₀ n).natAbs).sum - 1 / 2 ^ 300) ≤ maskLaw.Pr (ok A s t₀ c)
def Accept : Prop := ∀ A s t₀, Even A → Problems.Short s → Small t₀ → least ≤ chance A s t₀
def Uneven : Prop := matLaw.Pr (fun A => decide (¬ Even A)) ≤ 1 / 2 ^ 120
def Vanish : Prop := keyLaw.Pr (fun s => decide (¬ Units s)) ≤ 1 / 2 ^ slotBits
def Uniform : Prop := ∀ s, Units s → ∀ G, matLaw.E (fun A => G (tOf A s)) = flatT.E G
def Heavy : Prop := flatT.Pr (fun t => decide (¬ Small (low fun n => (t.getD n 0).val))) ≤ 1 / 2 ^ heavyBits
def Keys : Prop :=
  matLaw.E (fun A => keyLaw.Pr fun s => decide (¬ (Even A ∧ Small (low (flat (abar A (polysQ s))))))) ≤ 1 / 2 ^ keyBits - 1 / 2 ^ 200
/-- A stream of ExpandS runs out. -/
def Dry : Prop := (octets 512).Pr (fun s => decide ((Fips.halves s).length < 256)) ≤ 1 / 2 ^ 280

/-! ### On the lazily drawn oracle -/
abbrev Tab := Table XQ Problems.Y
/-- The chance of true from the table τ on. -/
noncomputable def odds (T : Orc Bool) (τ : Tab) : Rat := (T.run (lazy (FinSum.univ Problems.Y)) τ).E fun r => ind r.1
def Extends (O : XQ → Problems.Y) (τ : Tab) : Prop := ∀ p y, look τ p = some y → O p = y
/-- The loop of signing on x = K ‖ rnd ‖ μ ends without a signature. -/
noncomputable def fails (A : Mat) (s t₀ : Nat → Int) (x : Bytes) : Orc Bool := (hash .shake256 x 64).bind fun ρ =>
  (upTo Pass.stops (pass A s t₀ (x.drop (x.length - 64)) ρ) 1024 0).map fun l => !l.getLast?.any (·.accepts)
def Call : Prop := ∀ A s t₀ x (τ : Tab), Even A → least ≤ chance A s t₀ → 64 ≤ x.length → look τ (hpt x) = none →
  odds (fails A s t₀ x) τ ≤ 1 / 2 ^ callBits + ((τ.length + 2 ^ 16 : Nat) : Rat) / 2 ^ 240
/-- The private key is good, the table holds its matrix, and no point of 128 bytes in the table begins with its K. -/
def Sound (sk : Bytes) (τ : Tab) : Prop := ∃ rows : List (List Nat), ¬ Short rows ∧ Even (Fips.matrix rows) ∧
  Problems.Short (unpacked 3 2 sk 128) ∧ Small (unpacked 13 4096 sk 896) ∧
  (∀ O, Extends O τ → Gives O (Fips.expandA (sk.take 32)) rows) ∧
  ∀ p ∈ τ, p.1.2.1.length = 128 → p.1.2.1.take 32 ≠ (sk.drop 32).take 32
/-- Key generation on a fresh seed, from any table. -/
def Made : Prop := ∀ τ : Tab, (Problems.unifT Seed).E (fun ξ => ((keygen (Problems.bytesOf ξ)).run (lazy (FinSum.univ Problems.Y)) τ).E fun r =>
  ind (decide (¬ ((reply r.1).1 ≠ [] ∧ Sound (reply r.1).2 r.2)))) ≤ 1 / 2 ^ keyBits + (τ.length : Rat) / 2 ^ 240
end MlDsa.Complete
