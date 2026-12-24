import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Signer.Whole.AlgRingRoot
import MoulinHelped.Proof.Packed.SizeForms
import MoulinHelped.Proof.Simulation.ShapeDigest
import MoulinHelped.Witness.PackedOnBytes.PassPack
open MoulinHelped.Approvals
noncomputable section
namespace MoulinHelped.ByteMove.PkWit.Pass
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped
open MoulinHelped.ByteMove.PkWit.R5 (Tri Sit kit at' namedOf Keys rosterOf)
open MoulinHelped.ByteMove.PkWit.R5.OnBytes (Sup yOf)
open MoulinHelped.Approvals (hashOf keyOf Does)

def packParts (y name kh : Bytes) : List Bytes :=
  [text "moulin-h-1", [4], [4], y, counted [1, 2, 3, 4, 5], name, counted [1, 2, 3], [2, 3], kh]

def PkStarts : Prop := ∀ (σ : Type) (o : Oracles) (h : Bytes → Dig) (L : Low2 σ o h) (w : Wires Tri) (s : σ) (j : Sit) (key : KeyInfo)
    (name : Bytes) (keys : Sit → ℕ) (b : Message Tri) (z : GameState Tri),
  Keys w.pk → w.committees = [(0, rosterOf w.pk, yOf h w.pk)] → name.length = 64 → key.committee = 0 →
  w.stored.find? (fun y => y.2.1 = name ∧ y.2.2.1.committee = 0 ∧ (j ∈ (univ : Finset Sit) → y.1 = j)) = some (j, name, key, keys) →
  Does o (.start j (tP key)) (L.core s) (.sent b) z →
  ∃ y l s', let c := (L.core s).1.runs.length
    L.Makes (.start j (encode (packParts (yOf h w.pk) name (Approvals.keyOf o h key.rho key.t)))) (w, s) (some y)
      ({ w with links := w.links ++ [l] }, s') ∧ L.core s' = z ∧ L.Keeps 0 s s' ∧
    l.party = j ∧ l.task = tP key ∧ l.parts = packParts (yOf h w.pk) name (Approvals.keyOf o h key.rho key.t) ∧ l.runBelow = .inl c ∧ l.first = c ∧
    l.n = 0 ∧ l.attempts = 0 ∧ l.start = 0 ∧ l.last = b ∧ l.isOpen ∧ l.nonce.length = 64 ∧ l.keys = keys ∧
    l.seeds.length = (if j ∈ (tP key).rounders then (tP key).candidates else 0) ∧ ∀ x ∈ l.seeds, L.named s' x

namespace PkScript
variable (S : PkScript)
def past : ℕ → List (Broadcast Tri) | 0 => [] | n + 1 => S.got n :: past n
def RunAt (z : GameState Tri) (j : Sit) (n c : ℕ) : Prop := n ≤ 17 ∧ ∃ x ∈ z.1.runs[c]?, x.party = j ∧ x.transcript = ⟨tP S.key, S.past n⟩ ∧
  x.own = (⟨if 1 ≤ n then namedOf S.T j else fun _ => none, S.held j n, ∅⟩, if 2 ≤ n then dithP (tP S.key) j else 0) ∧
  ∃ m k, S.p n j = .send m k ∧ x.wait = some k ∧ x.log.head? = some (m, S.B n j)
end PkScript

def PkBegin : Prop := ∀ (S : PkScript), S.Ok → ∀ (z : GameState Tri) (j : Sit) (c : ℕ), z.1.runs[c]? = some
    ⟨j, ⟨tP S.key, []⟩, (⟨fun _ => none, 0, ∅⟩, 0), [({}, {})], ((tP S.key).plan.party (tP S.key) j).cont, none⟩ →
  S.B 0 j = {} ∧ S.RunAt z j 0 c
def PkEarly : Prop := ∀ (S : PkScript), S.Ok → ∀ (z : GameState Tri) (j : Sit) (n c : ℕ), n < 17 → z.1.tables = [] → S.RunAt z j n c →
  ∃ z', Sup S.g ((StepCall.reply c (S.got n) { S.mine n j with named := if n = 0 then namedOf S.T j else fun _ => none }
      (if n = 1 then dithP (tP S.key) j else 0) 0).answer z) (.sent (S.B (n + 1) j), z') ∧
    z'.1.tables = [] ∧ R5.OnBytes.Frame (.inl c) z z' ∧ z'.2.runs.length = z.2.runs.length ∧ z'.2.stored = z.2.stored ∧ S.RunAt z' j (n + 1) c
def PkLock : Prop := ∀ (S : PkScript), S.Ok → ∀ (z : GameState Tri) (j : Sit) (c : ℕ), j ∈ (tP S.key).holders → z.1.tables = [] →
  S.RunAt z j 17 c → ∃ z' b, Sup S.g ((StepCall.reply c (S.got 17) (S.mine 17 j) 0 0).answer z) (.sent b, z') ∧
    z'.1.tables = [] ∧ R5.OnBytes.Frame (.inl c) z z' ∧ z'.2.runs.length = z.2.runs.length + 1 ∧ z'.2.stored = z.2.stored
def PkStop : Prop := ∀ (S : PkScript) (z : GameState Tri) (j : Sit) (c : ℕ), S.Ok → S.RunAt z j 16 c →
  ∃ keys d z', Does S.g (.abort c) z (.disclosed keys d) z'
end MoulinHelped.ByteMove.PkWit.Pass
