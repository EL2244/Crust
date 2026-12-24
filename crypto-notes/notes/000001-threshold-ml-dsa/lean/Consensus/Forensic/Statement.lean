import Consensus.Statement.Game
/-! # Forks name their signers

Beyond f faulty members a term can fork. `Accountable` names signers once two lists on conflicting votes of one view are
at hand, and two finalizations in different views are no such pair. The claim here is that the pair exists all the same,
among the lists that honest parties have checked, as long as fewer than a quorum of members list keys that the adversary
holds and no header of the term is taken on fewer attestations than a quorum. Nothing is asked of votes cast twice, of
other terms, or of the turn of this term. -/
noncomputable section
namespace Consensus.Forensic
open Common Classical Finset

variable (G : Setting) (log : Log) (T : Term)
/-- A voter whose key has not leaked by the end of the run, a node or a client has checked this list of a quorum in the
term. -/
def Checked (s : Subject) (c : Cert) : Prop := Passes (S G) T s c ∧ quorum T.size ≤ c.length ∧
  ((∃ i j s' g, Did log (.vote i T j s' g) ∧ ¬ Did log (.corrupt i) ∧ (s, c) ∈ g.lists) ∨
    ∃ h why, Did log (.accept T h why) ∧ (s, c) ∈ why.lists G h)
/-- Fewer than a quorum of members list a key that is not honest or has leaked. -/
def Standing : Prop := #{j ∈ range T.size | ¬ ∃ i, Holds log T j i ∧ ¬ Did log (.corrupt i)} < quorum T.size
/-- Each list of attestations on which a header was accepted in the term has a quorum of signers. -/
def Full : Prop := ∀ h c, Did log (.accept T h (.attested c)) → quorum T.size ≤ c.length
/-- Two headers that were accepted in the term lie on no common chain. -/
def Split : Prop := ∃ x y, Accepted log T x ∧ Accepted log T y ∧ ¬ Above G log x y ∧ ¬ Above G log y x
/-- Two checked lists hold evidence against N - 2f members. -/
def Named : Prop := ∃ s c s' c', Checked G log T s c ∧ Checked G log T s' c' ∧ T.size - 2 * faults T.size ≤
  #{j ∈ range T.size | ∃ sig sig', (j, sig) ∈ c ∧ (j, sig') ∈ c' ∧ Evidence (S G) T j s sig s' sig'}

/-- **Accountable safety.** A fork in a term that stands, with no evidence against N - 2f members in two lists that
honest parties have checked, needs a forgery under one of the n honest keys or a collision of the hash. -/
def ForksName : Prop := ∀ (G : Setting) (n : ℕ) (A : Adversary), 2 ≤ G.length →
  chance ((fun log => ∃ T, Standing log T ∧ Full log T ∧ Split G log T ∧ ¬ Named G log T) <$> play G n A) ≤
    ∑ i ∈ range n, (S G).euf (forger (S G) n i (run G A)) + (S G).coll (finder G n A)

end Consensus.Forensic
