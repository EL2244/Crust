import Graupel.Proof.WeightsSpec
import Graupel.Reshare.Statement.Sharing
/-! # Graupel's resharing: what the three zero rows bind

The public table holds three rows that encrypt zero under the opening key, here called `key`. Row `r` is (−`c1 r` ·
`key` + `e r`, `c1 r`), with a uniform half `c1 r` and an error `e r`.

Each honest new party `i` has the point `i` and holds a share `F i`. For each of forty weight vectors, it lists one
value: the weighted sum of the coefficients of its three phases `c0 r + c1 r · F i`, plus a blind. `Tested` is a joint
event on the true lists of all honest new parties: for each weight vector, their values lie on one polynomial of
degree below `t`, whose value at 0 is under 2^85. A party cannot see this event. It tests the reply of the
coordinator, and it can be shown a reply that passes while its share is false. The joint event holds once all honest
new parties have accepted one reply under the same weights (Tied in Sound). The protocol shows this state by their
tags on one handle, a step that Tied does not state.

The main claim has four premises. The halves are spread: at each slot of each prime, one of them is not zero. A party
tests this when it loads the table (the parties of Statement/Resharing do not run this test, so the claims on true
shares put it into their event). The halves are not bad: no element has three products with them whose coefficients
are all under 2^92 + 2^22, unless all three are zero. The protocol has no test for this. Each error has Euclidean norm
at most 42,200. At least `t` new parties among 1 to 128 are honest. Shares, blinds, rows and the set of honest parties
are fixed before the weights are drawn. Then the forty tests pass on shares that are not a sharing of `key` with
chance at most 2^-233.5. Sound states the same at 2^-239, and joins it with the chance of bad halves.

What is left out. This file is a set of statistical lemmas, with no game and no hardness assumption.

Below `t` honest new parties the test binds nothing: all lists pass, and any shares are a sharing of any key. At 17 of
25 this begins with nine corrupt new parties, within the 16 that signing tolerates.

The bound is for one draw of exactly uniform weights. Corrupt new parties may send their bytes last and try again, and
each classical try adds the bound once more. An honest set that is chosen after the lists multiplies the bound by the
number of candidate sets, which can pass 2^124 at 128 parties. Sound states both. For calls in superposition the loss
grows as depth times calls. TrueShares and QuantumTrueShares in Statement/Resharing count the tries inside the game
with static corruption, where halves and weights come from random oracles.

Nothing here shows that the blinds hide the errors. The claim of unforgeability across resharing bounds what the lists
give a forger, as long as each committee toward which a move was agreed has fewer corrupt parties than its threshold.
Nothing here bounds the sum of the blinds either. Sound shows that true shares pass if that sum stays under 2^85 -
2^31. Ends in Witness/Resharing shows that an honest run passes with chance at least 1 - 2^-1248, for at most 121
signers of the first committee, honest new parties and a KEM that never fails. For more signers a tail bound is
needed, and none is proved. By the specification, secrecy rests on two rules that this file does not state: a run has
a threshold of dealers or more, and each blind meets one set of weights. The dealer of Statement/Setup makes no spread
test either. -/
open Graupel.Proof
noncomputable section
namespace Graupel.Reshare.ZeroRows
open Classical Finset Polynomial Graupel.Reshare.Range Graupel.Proof.Bind
open Common (each)
open scoped ENNReal

/-- Three independent uniform halves. -/
def halves : PMF (Fin 3 → RQ) := each 3 fun _ => half
/-- The loader's test: at each slot of each prime, one of the three halves is not zero. -/
def Spread (c1 : Fin 3 → RQ) : Prop := ∀ i (φ : Slot i), ∃ r, φ (c1 r) ≠ 0
/-- The coefficients of three ring elements, one after the other. -/
def joined (x : Fin 3 → RQ) : Fin 46080 → ZMod Q := fun k => coefs (x ⟨k / 15360, by omega⟩) ⟨k % 15360, by omega⟩
/-- Uniform halves fail the loader's test with chance at most 2^-66.8. This bounds the chance that the test refuses an
honest table. It is no term of the bound on false shares. -/
def SpreadOften : Prop := chance halves (fun c1 => ¬ Spread c1) ≤ 2 ^ (-66.8 : ℝ)
/-- For spread halves, an element whose products with all three halves are zero is itself zero. -/
def Cancels : Prop := ∀ (c1 : Fin 3 → RQ) (y : RQ), Spread c1 → (∀ r, c1 r * y = 0) → y = 0
/-- Some element makes every coefficient of all three products smaller than `B` in size, with at least one product not
zero. -/
def Bad (B : ℕ) (c1 : Fin 3 → RQ) : Prop := ∃ y : RQ, (∀ r, Bind.Small B (c1 r * y)) ∧ ∃ r, c1 r * y ≠ 0
/-- For each `B` up to 2^92.01, uniform halves are bad with chance at most 2^-480000. -/
def Rare : Prop := ∀ B : ℕ, (B : ℝ) ≤ 2 ^ (92.01 : ℝ) → chance halves (Bad B) ≤ 2 ^ (-480000 : ℝ)
/-- The joint event on the true lists of the parties of `H`, with rows (`c0`, `c1`), shares `F`, blinds `b` and weights
`rho`: for each weight vector, the listed values lie on one polynomial of degree below `t` whose value at 0 passes
`accept`. -/
def Tested (accept : ZMod Q → Prop) (t : ℕ) (H : Finset ℕ) (c0 c1 : Fin 3 → RQ) (F : ℕ → RQ) (b : ℕ → Fin 40 → ZMod Q)
    (rho : Fin 40 → Fin 46080 → ℤ) : Prop :=
  ∀ l, ∃ a, accept a ∧ Shares t H (fun i => Range.inner (rho l) (joined fun r => c0 r + c1 r * F i) + b i l) a
/-- The four premises: `t` or more honest parties among 1 to 128, spread halves, halves that are not bad at 2^92 + 2^22,
and errors of norm at most 42,200. -/
structure Fits (t : ℕ) (H : Finset ℕ) (c1 : Fin 3 → RQ) (e : Fin 3 → Coefficients) : Prop where
  (parties : H ⊆ Icc 1 128 ∧ t ≤ #H) (spread : Spread c1) (good : ¬ Bad (2 ^ 92 + 2 ^ 22) c1) (short : ∀ r, Bind.norm (e r) ≤ 42200)
/-- Under the four premises, the lists pass on shares that are not a sharing of `key` with chance at most 2^-233.5, where
`accept` is the test on the value at 0. -/
def BindsAt (accept : ZMod Q → Prop) : Prop := ∀ t H key c1 e F b, Fits t H c1 e →
  chance (vectors 46080) (fun rho => Tested accept t H (fun r => -c1 r * key + ringElement (e r)) c1 F b rho ∧ ¬ Shares t H F key) ≤
    2 ^ (-233.5 : ℝ)
/-- The claim for the test of the protocol, a value under 2^85. The bound at which halves must not be bad lies within the
range of `Rare`. -/
def Binds : Prop := BindsAt (Under (2 ^ 85)) ∧ ((2 ^ 92 + 2 ^ 22 : ℕ) : ℝ) ≤ 2 ^ (92.01 : ℝ)
/-- With errors of norm at most 42,200 and weights in range, the weighted sum of the errors is at most 2^30.91 in size.
Sound ties this sum to the value at 0 of true lists. -/
def InnerProduct : Prop := ∀ (e : Fin 3 → Coefficients) (rho : Fin 3 → Coefficients), (∀ r, Bind.norm (e r) ≤ 42200) →
  (∀ r k, -128 ≤ rho r k ∧ rho r k < 128) → |((∑ r, ∑ k, rho r k * e r k : ℤ) : ℝ)| ≤ 2 ^ (30.91 : ℝ)

/-- Only the powers X^0 to X^15 appear, each with a coefficient in Z[ζ7, ζ11]. A lock secret has this form in the ring of
the opening key. -/
def Low (D : Coefficients) : Prop := ∀ k, 16 ≤ k.val % 256 → D k = 0
/-- The product of such an element with X^(16n), for `n` from 1 to 15, has no terms at X^0 to X^15. This claim is not on
resharing. The proof of signing uses it to show that the junk in a phase does not reach the lock. -/
def Misses : Prop := ∀ (D u : Coefficients) (n : ℕ), Low D → 1 ≤ n → n ≤ 15 → RingOk.element u = RingOk.element D * RingOk.X ^ (16 * n) →
  ∀ k : Fin 15360, k.val % 256 < 16 → u k = 0
/-- The six claims of this file. -/
def Claims : Prop := SpreadOften ∧ Cancels ∧ Rare ∧ Binds ∧ InnerProduct ∧ Misses
end Graupel.Reshare.ZeroRows
