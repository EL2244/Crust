import MoulinMajority.Adaptive.OnBytes.Counted.Statement
import MoulinMajority.Adaptive.OnBytes.Solvers.Statement
/-! # The solver against ML-KEM on bytes under corruption during the game, as a counted program

The term for ML-KEM in MoulinMajority/Adaptive/OnBytes/Statement names one solver for each ordered pair of hosts. Here it is a program of the step machine, in
the cost model of MoulinMajority/Adaptive/OnBytes/Counted/Statement, with its terms and within its limits. The program may also depend on the pair, so ML-KEM must
hold against this advice too. The claim says something only at the numbers that are proved, which are in the file KemNumbers of this folder.

The solver logs each query of the PRF at the label of pair keys, so these queries count among its own steps. In this file n bounds their number alone,
and ℓ bounds their length over all paths. The claim prices each of them at ℓ bits. So one long query, on any path, raises the price of all, and KemNumbers prints the lengths from which it voids the term. Honest inputs have under 2^15
bits (by hand). The log stays to the end, and memory is not counted. An entry of the log has 2^14.6 bits in the proof, so 2^128 logged queries keep
2^142.6 bits (computed). The other queries have their prices apart. All five oracles, H among them, are private oracles of the solver.

Here ζ is the price of a call of the game on ML-KEM, and the proved entries 32 and 33 of the table are 0. The claim has no term for the sampler, since
the solver of the proof draws no Gaussian. The game has one key and r challenges. The steps to one challenge (MoulinMajority/Adaptive/OnBytes/Single) and to
the usual game (MoulinMajority/StandardKem) are not counted. -/
noncomputable section
namespace MoulinMajority.Adaptive.OnBytes.Counted.Kem
open Classical Shared.Games Moulin.Proof Common Cost Cost.Val
open Cost.Data (code)
open MoulinMajority.Counted (Prices Caps)
open scoped ENNReal MoulinMajority.Adaptive.Counted
variable {G : Setup} (k : Kit G) (x : Caps) (y : Prices) (η : ℕ) (E : Library) (c : ℕ → ℕ)

instance : Data (ManyKeys.Ask Unit) := ⟨fun | .enc _ => code (1, ()) | .dec _ ct => code (2, ct)⟩
instance : ∀ z : ManyKeys.Ask Unit, Data z.Reply := fun z => by cases z <;> infer_instance
instance : Data (Unit → Bytes) := ⟨fun y => code (y ())⟩
abbrev Asked := ManyKeys.Ask.Reply (ι := Unit)
/-- The queries that leave the solver's state as it is. -/
def Call.passes : Call G → Bool | .prf _ w .. => w ≠ label "pair" | z => z.isOra
/-- The program that the reduction M makes of the adversary A. -/
def runs (A : Adversary G Win) (M : Reduction) : (Unit → Bytes) → Prog _ Asked Bool := (M.layer E Call.passes).run A
/-- The own steps: those of Counted.spent, c 34 calls of the game for each move and c 35 for each party, and the price at ℓ bits for each of n logged
queries. -/
def spent (n ℓ : ℕ) : ℕ := Counted.spent k x y η c + ((x.M + 1) * c 34 + G.n * c 35) * y.ζ + n * MoulinMajority.Counted.Forgery.steps y c 5 ℓ
/-- On each path there are at most n logged queries, each of at most ℓ bits, where n < 2^257 and ℓ < 2^256. -/
def Logs (A : Adversary G Win) (n ℓ : ℕ) : Prop := n < 2 ^ 257 ∧ ℓ < 2 ^ 256 ∧ ∀ i, Law.Calls (fun z => z.isOra ∧ ¬ Call.passes z) (A i) n ∧
  Law.Calls (fun z => z.isOra ∧ ¬ Call.passes z ∧ ℓ < (code z).size) (A i) 0
/-- The solver M for the pair p has length at most c 0 and takes at most T own steps. Its replies and its answers to the other queries have
bounds of the form of Counted.Timed. It has exactly the distribution of the solver of MoulinMajority/Adaptive/OnBytes/Solvers/Statement on each key of at most
4,096 bytes, and at least the advantage that the term for ML-KEM names. -/
def Solves (A : Adversary G Win) (T : ℕ) (M : Reduction) (p : Party G × Party G) : Prop := M.size ≤ c 0 ∧
  (M.Costs (Unit → Bytes) Bool Asked E Call.passes (2 ^ 14) ((c 1 + c 2 * x.B) * (x.M + 1) + c 3 * G.n) A (2 ^ 16) T fun s =>
    M.Quick (Call.Reply (G := G)) Asked E Call.passes (2 ^ 14) (2 ^ 18) (fun z => MoulinMajority.Counted.Forgery.steps y c z.kind (code z).size) s ∧
    ∀ z : Call G, ¬ z.isOra → ¬ z matches .fall _ → (code z).size ≤ x.B →
      Cost.Ends Asked E (2 ^ 14) (fun r _ => r.1.fst.size ≤ c 7) (run E M.host (pair (code z) s)) 0) ∧
  (∀ i : Unit → Bytes, (i ()).length ≤ 4096 →
    Adaptive.Counted.Within (R' := Asked) (2 ^ 14) 0 ((Solvers.kemSolver k Win p).run (onWire A) i) (runs E A M i)) ∧
  ∀ last, advantageAt k last (onWire A) p ≤ ManyKeys.cca k.K Unit k.r (runs E A M)
/-- One program for each pair of hosts serves all prices and adversaries. The term for ML-KEM in the four bounds is at most the sum over these
programs. -/
def Claims : Prop := ∀ G (k : Kit G) D x pre S, Given k x D pre → ∃ M : Party G × Party G → Reduction, ∀ y η (A : Adversary G Win) n ℓ,
  Brief x A → Logs A n ℓ → let E := library k D S y η; let T := spent k x y η c n ℓ
  (∀ p ∈ k.pairs, Solves k x y E c A T (M p) p) ∧ ∀ last q, kemTerm k last (onWire A) q ≤
    ∑ p ∈ k.pairs, (ManyKeys.cca k.K Unit k.r (runs E A (M p)) + 4 * q / 2 ^ 256)
end MoulinMajority.Adaptive.OnBytes.Counted.Kem
