import Consensus.Statement.Game
/-! # Lists of votes: what the reductions cost, and other forms of the bound

The forger and the finder run the adversary once and do the work of the honest parties: at most n key generations, one
signature for each request and one check for each signature shown. -/
noncomputable section
namespace Consensus
open Common Classical Finset

/-- The calls that ask an honest key for a signature. -/
def Call.signs : Call → Bool
  | .vote .. | .other .. => true
  | _ => false
/-- The forger asks its signer no more often than the adversary asks the honest keys for signatures. -/
def FewQueries : Prop := ∀ (G : Setting) (n i m : ℕ) (A : Adversary) (pk : Bytes), A.Calls Call.signs m →
  (forger (S G) n i (run G A) pk).Calls Sum.isRight m

/-- The forger that guesses the place of the key among n + 1. -/
def guesser (S : Suite) (n : ℕ) {α : Type} (p : Keyed α) : S.Forger := fun pk => do
  let i ← sample (unif (Fin (n + 1)))
  forger S (n + 1) i p pk
/-- Safety with one forger: the loss is the number of honest keys. -/
def SafetyByGuess : Prop := ∀ (G : Setting) (n : ℕ) (A : Adversary), 2 ≤ G.length →
  chance ((fun log => Forked G log ∨ Framed log) <$> play G (n + 1) A) ≤
    (n + 1) * (S G).euf (guesser (S G) n (run G A)) + (S G).coll (finder G (n + 1) A)

/-- Safety on average over any distribution of settings, where the adversary may depend on the setting, as a keyed hash
is drawn. The adversary, the forgers and the finder each see the whole setting, so this gives no bound that counts
queries to a random oracle. -/
def SafetyOnAverage : Prop := ∀ (ι : Type) (μ : PMF ι) (G : ι → Setting) (n : ℕ) (A : ι → Adversary),
  (∀ x, 2 ≤ (G x).length) →
  chance (do let x ← sample μ; (fun log => Forked (G x) log ∨ Framed log) <$> play (G x) n (A x)) ≤
    ∑ i ∈ range n, ∑' x, (μ x).toReal * (S (G x)).euf (forger (S (G x)) n i (run (G x) (A x))) +
      ∑' x, (μ x).toReal * (S (G x)).coll (finder (G x) n (A x))

end Consensus
