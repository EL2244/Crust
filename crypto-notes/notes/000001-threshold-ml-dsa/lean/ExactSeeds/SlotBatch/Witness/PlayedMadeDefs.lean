import ExactSeeds.SlotBatch.Witness.PlayedSuiteWins
import ExactSeeds.SlotBatch.Statement.Played
import ExactSeeds.SlotBatch.Proof.Joined.KeysDefs
/-! # The first phase of the coordinator: a key is made -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Witness.Keygen
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Setting (real)
open Proof.Keys (truePoints)

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} (H : Bytes → Out) (C : Finset G.H) (p : S.E.Plan)
/-- The points that honest code gives holder `l` on the known streams, under the name `rid` and the replies `a`. -/
def pointsOn (rid : S.E.Dg) (a : S.E.Replies) (l : G.H) : G.Wires := S.spread fun s x =>
  ((p.prog.out s x).map fun u => p.prog.wire u.wire (some (S.holder l)) ⟨p.known.src rid, fun _ _ => none, 0, 0⟩ a).getD 0
/-- The coordinator runs key generation. It returns the name of the key, and the points of the corrupt holders. -/
def make : S.Caller (S.Kid × (G.H → G.Wires)) :=
  (fun y => ((y.1.1, (S.K.decode y.1.2.1).rho, (S.K.decode y.1.2.1).t.getD 0), pointsOn p y.1.1 y.1.2.1)) <$>
    (upTo S.X p).serve mirror ⟨0, 0, fun _ _ => none, fun _ _ => Classical.arbitrary _⟩
/-- All honest parties hold true points of one short key, the coordinator has those of the corrupt ones, and nothing ran under a key. -/
def Gave (a : S.Kid × (G.H → G.Wires)) (m : S.Memory) (w : S.Worlds) : Prop :=
  w = (fun _ => none) ∧ ∃ (s : Pair) (named : G.H → G.Wires), size s.1 ≤ 4 ∧ size s.2 ≤ 4 ∧ a.1.2.2 = image (S.K.expandA a.1.2.1) s ∧
    (∀ i ∉ C, m.keys i a.1 = some (truePoints a.1.J (S.K.expandA a.1.2.1) s named i)) ∧
    ∀ j ∈ C, a.2 j = named j ∧ a.2 j = truePoints a.1.J (S.K.expandA a.1.2.1) s named j
/-- The chance that the phase fails, with the program `B` in place of `make`. -/
def fails (B : S.Caller (S.Kid × (G.H → G.Wires))) : ENNReal :=
  mean ((real S.X).law (B.serve (host call C (apart H C)) (⟨0, fun _ => [], fun _ _ => none⟩, fun _ => none)))
    fun r => ind (¬ Gave C r.1 r.2.1 r.2.2)
end ExactSeeds.SlotBatch.Joined.Witness.Keygen
