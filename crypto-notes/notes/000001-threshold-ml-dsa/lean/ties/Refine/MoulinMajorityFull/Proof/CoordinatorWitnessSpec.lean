import Refine.MoulinMajorityFull.Proof.CoordinatorCode
/-! # Witnesses that the claims on the coordinator are not empty

KitMet meets the premises of CodedOnCode but the word size. The other witnesses are plays on words of 64 bits that are
neither off nor broke and meet no stop, so the bound of Carried has no stop to add there. Their answers are fixed
values that stand for the cheaters and the game. The proofs take a stand-in for ML-KEM-1024 that has its lengths, one
fixed ciphertext and no security. No witness shows a batch that passes its first round. -/
open MoulinMajority moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Shared.Games Moulin.Proof Common

/-- The premises of CodedOnCode but the word size hold together. -/
def KitMet : Prop := ∃ (G : Setup) (k : Kit G) (X : Rust.Ext) (_ : Party G), k.Ok ∧ (∀ pk, X.valid pk = true ↔ k.K.key pk) ∧ ring.HeldLaws X
/-- On words of 64 bits, some kit and tables meet these premises, and under some answers at the tables each play on the
code for at most n batches returns a result in good. No play on the model under these answers asks a Bad point or two
points that clash. -/
def PlayMet (n : ℕ) (good : (G : Setup) → Driven G → Prop) : Prop := System.Platform.numBits = 64 →
  ∃ (G : Setup) (k : Kit G) (X : Rust.Ext) (j₀ : Party G) (σ : Type) (ans : _) (s : σ),
    k.Ok ∧ (∀ pk, X.valid pk = true ↔ k.K.key pk) ∧ ring.HeldLaws X ∧ AtTables X.toTables ans ∧
    (∀ e ∈ (distOn ans (coded k (code j₀) n) s).support, ∃ r, e.1.1 = .ok r ∧ good G r) ∧
    ∀ e ∈ (distOn ans (logged (modelled k n) []) s).support, ¬ (∃ z ∈ e.1.2, Bad X.toTables z) ∧ ¬ Clash X.toTables e.1.2
/-- A play with no batch returns the empty selector, no finding and no run identifier. -/
def StartMet : Prop := PlayMet 0 fun _ r => r.2 = ({}, [], [])
/-- A play with one batch, whose finding lists each party of a nonempty set as silent and nothing else, and after which
the selector's queue is that set. In the proof each party misses the first deadline. -/
def SilentMet : Prop := PlayMet 1 fun G r => ∃ S, S ≠ [] ∧ r.2.2.1 = [(S, { silent := S.map G.point })] ∧ r.2.1.queue = S
/-- A play with one batch, whose finding blames one corrupt party of the set and lists the others as silent, and after
which the selector has blamed that party alone. In the proof that party sends a malformed message in the first round. -/
def BlameMet : Prop := PlayMet 1 fun G r => ∃ S, ∃ c ∈ S, c ∈ G.corrupt ∧ r.2.1.blamed = [c] ∧
  r.2.2.1 = [(S, { blamed := [G.point c], silent := (S.filter (· ≠ c)).map G.point })]
/-- A play with one packed batch. Its parties are the set to which each first pick widens, with k of 2 or more, and its
finding lists them as silent. -/
def PacksMet : Prop := PlayMet 1 fun G r => ∃ S, r.2.2.1 = [(S, { silent := S.map G.point })] ∧ ∀ z, let p := ({} : Selector G).pick r.1.committee z
  ∃ W ∈ p.2, (p.1.widen r.1.committee W).1 = S ∧ 2 ≤ (p.1.widen r.1.committee W).2.1
end Refine.MoulinMajorityFull.Coordinator
