import MoulinMajority.Sealed.Identify.Witness.BesideStatement
/-! # Two runs that reach the replay

A committee has four parties, and one of them is corrupt. The coordinator starts a plain batch among three parties, the corrupt one included.
The first opened square of round 3 is 0, so the batch fails. The coordinator sends End, and the disclosures pass all tests before the replay.
No honest party misses a deadline, and both runs lie within the budget and the premises of the claims.

In the first run the finding blames the corrupt party alone. It exists at all values of the hashes, tags, run keys, seeds and streams of the layer.
In the proof the corrupt party deals and discloses as an honest party does, and its sum in round 3 is false and cancels the honest sums at the
first place. In the second run the finding is empty, so the event that Identify/Complete bounds can occur. It exists at each table whose streams
of pairs are 0, and in the proof the corrupt party says what an honest party would say. No run shows an empty finding from a row of the audit.

H, ExpandA, the hash of the tie weights and the draws of the set-up, pair keys, hedges, salt and audit are chosen. The words of the corrupt party
are chosen for the table and these draws, and no program that computes them is written. The claims bound no chance from below, beyond 0. The limits
of BesideStatement hold too. -/
noncomputable section
namespace MoulinMajority.Sealed.Identify
open Classical Finset Common Common.Threshold
variable {G : Setup} {V : Type} {D : Form G V}

/-- The program Cheaters.joined, with all logs of the coordinator in its output. -/
def withLogs (B : Cheaters D) (dec : Reader G) (n : ℕ) : Threshold.Adversary (layered D) (RunSummary G × Held G) := fun z =>
  (B.opened dec n z).via fun | .inl x => call x | .inr _ => sample (unif Dig)
/-- Some table meets T. At each such table, the one batch fails after three rounds, its disclosures reach the replay, and the finding and the selector blame
the parties that named gives for the corrupt party j. -/
def Replays (T : ∀ G, ((z : Oracle G) → Oracle.Ans G z) → Prop) (named : ∀ G, Party G → List (Party G)) : Prop :=
  ∃ (G : Setup) (D : Form G Unit) (dec : Reader G) (a : Answer G) (g : (z : Moulin.Proof.Box.Ora) → z.Ans) (j : Party G) (S : List (Party G)),
  G.n = 4 ∧ G.corrupt = {j} ∧ #S.toFinset = 3 ∧ j ∈ S ∧ Premises D dec a ∧ (∃ o, (∀ z, o (.inl z) = g z) ∧ T G o) ∧
  ∀ o : (z : Oracle G) → Oracle.Ans G z, (∀ z, o (.inl z) = g z) → T G o → ∃ W, ∃ y ∈ (fixed o ((model D).play G.corrupt (withLogs (beside D a W) dec 1))).support,
    let ((key, p, l, missed), h) := y.1
    key ∈ y.2.log.pub.1 ∧ Budget y.2.log ∧ l = [(S, { blamed := named G j })] ∧ p.blamed = named G j ∧ missed ⊆ {j} ∧
      ∃ x ∈ h.shown, x.t = .batch S.toFinset key 4 ∧ ∃ u v r, x.h.log.rounds = [u, v, r] ∧ (r.2.broadcast.sum 0).1 = 0
/-- The replay names the corrupt party alone. -/
def Replayed : Prop := Replays (fun _ _ => True) fun _ j => [j]
/-- Where all streams of pairs are 0, the finding is empty. -/
def Unnamed : Prop := Replays (fun _ o => ∀ k i j, o (.inr (.streams k i j)) = 0) fun _ _ => []
/-- With random oracles and within the premises, the event of Identify/Complete has a chance above 0 for some words. -/
def SilentOccurs : Prop := ∃ (G : Setup) (D : Form G Unit) (dec : Reader G) (a : Answer G) (W : Words G),
  Premises D dec a ∧ 0 < odds dec (beside D a W) 1 Silent
end MoulinMajority.Sealed.Identify
