import Moulin.Model.Reduction
import MoulinUnaided.Whole.Simulator
/-! # Definitions for unforgeability and consistency of keys in the game with the ideal preprocessing F_prep

This module defines the parts from which claim (U), unforgeability, and
claim (K), consistency of keys, are stated for the game in which the ideal
preprocessing F_prep does the preprocessing. `Each` gives the common
premises: a valid setup, constants that meet the premises of the bound on
the ideal signer F_sign, and an order `a` with 1 < a ≤ 2^16. `Profiles`
states how the simulator reads oracle calls and caps the calls that each
of its steps makes below. `OnCurve` and `State.Whole` say that stored
shares fit one key. `broken` is the flag of claim (K): for some key
number, no single key fits the stored shares that honest parties report
from fair runs. -/
open Common Moulin.Proof Moulin.Proof.Box
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Shared.Games Common
open Common (Gains Sends)
open Moulin.Proof.Box (Ora X)
variable {G : Setup}

def Each (claim : Setup → Chain.Constants → ℝ → Prop) : Prop :=
  ∀ G L a, G.Ok → Chain.TheoremG L → Chain.Mixes → 1 < a → a ≤ 2 ^ 16 → claim G L a
def Profiles : Prop := ∀ G : Setup, (∃ ans, (sim G).Reads Call.isOra Moulin.Proof.Box.Call.isOra (fun _ => ()) ans id) ∧
  (sim G).Steps Call.isOra (Sum.elim Moulin.Proof.Box.Call.isOra fun _ => true) (fun _ => True) 1024 ∧
  (sim G).Steps Call.isOra (onBelow (!Moulin.Proof.Box.Call.isOra ·)) (fun _ => True) 32

/-- For each index `p`, some polynomial of degree below the threshold T of committee `ρ` takes the value `k p` at 0. At
the node of each honest party `j` of `ρ`, the same polynomial takes the value `x j p`. -/
def OnCurve {F ι : Type} [CommRing F] (ρ : ℕ) (k : ι → F) (x : Party G → ι → F) : Prop := ∀ p, ∃ f : Polynomial F,
  f.degree < G.t ρ ∧ f.eval 0 = k p ∧ ∀ j ∈ G.on ρ \ G.C, f.eval (node F (some j)) = x j p
/-- Each honest party of the committee of the stored share `key` holds that share in state `s`. The key `k` lies in range,
passes the key test of the parameter row, and has the image `key.T` under the matrix `A`. For some long-term MAC key
chi, the shares `s.sh key` lie on polynomials through `whole r k chi`. The shares `s.sq key` lie on polynomials
through the first component of `k` reduced modulo q. -/
def State.Whole (s : State G) (A : Mat) (key : StoredShare) (k : Pair) : Prop := let r := (G.cls key.home).row
  (∀ j ∈ G.on key.home \ G.C, (j, key) ∈ s.stored) ∧ InRange k ∧ Passes r k ∧ Common.image A k = key.T ∧
  (∃ tk, OnCurve key.home (whole r k tk) (s.sh key)) ∧ OnCurve key.home (modq k.1) (s.sq key)
/-- The flag that counts as a win in claim (K). The flag is set when, for some key number, no key `k` makes `State.Whole`
hold for every reported stored share with that number whose run is fair. Each stored share is read with the matrix
that the oracle returns for its seed `rho`. -/
def broken (_ : Unit) (s : State G) : X Bool := do
  let l ← s.reports.mapM fun x => (x.2, ·) <$> call (Ora.a x.2.rho)
  pure (decide (∃ of, ¬ ∃ k, ∀ x ∈ l, x.1.of = of → x.1.run ∈ s.fair → s.Whole x.2 x.1 k))
end MoulinUnaided.Box
