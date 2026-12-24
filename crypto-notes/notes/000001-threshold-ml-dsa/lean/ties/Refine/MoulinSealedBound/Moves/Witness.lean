import Refine.MoulinSealedBound.Moves.Statement
import MoulinMajority.Sealed.OnBytes.Moves.Witness
/-! # Witnesses and a control for the sealed game on the code with key generation and resharing

The premises can be met by two committees with a corrupt member each, and at full size. On the bytes of a fit resharing the code starts at each new party, and at each old party for some share under the name in the task.
A key that stands twice among the two committees ends the first call of a new party. One start on a public part that nobody stored ends each goal.

A network that sends fixed strings of bytes takes three honest machines through key generation on the code and then through a resharing to three others, which store records with the same public key, with a chance above 0.
The claim reads the public part beside each share and not its points. At the end of such a run the goal on secrets is met by naming the share of an honest new party.

Limits. No run of this file has a batch, an online phase, a signature or a corrupt machine, and the goal on forgery is not shown won. `Filed/RunsStatement` has a batch and the first message for a key file. The share in the proof of `Starts` has the points 0. The run that moves a key has no corrupt machine, its set-up is too small to meet the premises on counts, and its tags and most of its hashes are 0 on the path
that the proof takes. The KEM of each witness has the right lengths and shows its secret or has one ciphertext, so no witness shows a bound below 1. -/
noncomputable section
namespace Refine.MoulinSealedBound.Moves
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinMajority.Sealed.OnBytes (Feed Word block Setting)
open MoulinMajority.Sealed.OnBytes.Moves MoulinMajority.Sealed.OnBytes.Moves.Making
open MoulinMajority.Sessions (types)
open Refine.Moulin (Tables Laid Formed part keyHashAt ShareIs upper)
variable {G : Setup}

/-- The premises hold with room for 2^54 steps, 2^23 keys and a move, for two committees with as many corrupt members as they bear, seeds with different keys, and a fit resharing. -/
def Met : Prop := System.Platform.numBits = 64 → ∃ (G : Setup) (T : Site) (K : MoulinMajority.Kem),
  Suits T G K ∧ T.Codes G ∧ Fits G (3 * (2 ^ 128 + 2 ^ 32 + 2 ^ 64) + 4 * 2 ^ 54 + G.n) (2 ^ 54 + G.n) ∧ G.maxKeys = 2 ^ 23 ∧ 0 < G.maxReshares ∧
  (∀ ρ ≤ 1, 0 < G.f ρ ∧ #(G.members ρ ∩ G.corrupt) = G.f ρ) ∧ (∃ seeds : Party G → Dig, Injective fun j => (K.gen (seeds j)).1) ∧
  ∀ rho t, (MoulinMajority.Task.reshare (G := G) (G.members 0) ⟨0, 0, 0, rho, t⟩ 1).Ok
/-- At all tables, for different keys and a new committee whose hash no other committee has, the code starts a fit resharing on its bytes, at an old party for some share. -/
def Starts : Prop := ∀ (G : Setup) (T : Site) (X : Tables) (seeds : Party G → Dig) hedge S key ρ (named : Bytes) i period u, Suits T G X.K →
  let pk j := (X.K.gen (seeds j)).1; let cx ρ := List.ofFn (X.hashOf "cohort" [T.bytes pk ρ]); let t := MoulinMajority.Task.reshare S key ρ
  let task := encode (written cx named (keyHashAt X key) t)
  t.Ok → Injective pk → (∀ j, cx (G.committee j) = cx ρ → G.committee j = ρ) → named.length = 64 →
  (i ∈ G.members ρ → ∃ y w s b n, step T X pk i (seeds i) hedge {} (.inr (.open 0 task period u (some key))) = some (y, w) ∧ y.word = .nonce n ∧
    y.trusts = some (named, key) ∧ w.procs 0 = some (.moving s t b none 0)) ∧
  (i ∈ S → ∃ x y w s b n, step T X pk i (seeds i) hedge { shares := [(key, x)] } (.inr (.open 0 task period u none)) = some (y, w) ∧ y.word = .nonce n ∧
    y.cts.length = #(G.members ρ) ∧ w.procs 0 = some (.moving s t b none 0))
/-- Control: where a key stands twice among the old committee and its own, a new party answers its first call with nothing. -/
def Refuses : Prop := ∀ (G : Setup) (T : Site) (X : Tables) (seeds : Party G → Dig) hedge (key : KeyInfo) i task period u, Suits T G X.K →
  let pk j := (X.K.gen (seeds j)).1; Short (G := G) (.inr (.open 0 task period u (some key))) →
  ¬ Set.InjOn pk (G.members key.committee ∪ G.members (G.committee i) : Finset _) →
  ∃ w, step T X pk i (seeds i) hedge {} (.inr (.open 0 task period u (some key))) = some ({}, w) ∧ w.procs 0 = none
/-- The world after the network has sent the bids l in order. -/
def ends (T : Site) (X : Tables) (l : List (Party G × Bid)) (seed hedge : Party G → Dig) : World G :=
  l.foldl (fun w x => (World.move T X (.step x.1 0 (.inr x.2)) w).2) ⟨⟨([], ()), G.corrupt.toList.map .corrupt⟩, seed, hedge, fun _ => {}, false⟩
/-- Each call has returned, the budget and the caps hold, and each member of both committees has taken its first five steps in a resharing of the key to committee ρ (a step that drops would count). Each member of both committees keeps a share, written and read back, beside a record
with the public key, and no key generation has run at ρ. -/
def Handed (w : World G) (key : KeyInfo) (ρ no : ℕ) (rid : Dig) : Prop := let key' : KeyInfo := { key with runNo := no, committee := ρ }
  w.broke = false ∧ Budget w.log ∧ Capped w.log ∧ Stored w.log key ∧ Stored w.log key' ∧ 
    (∀ i ∈ G.members key.committee ∪ G.members ρ, ∀ k < 5, ∃ run x y l, .step i run x y l ∈ w.log.events ∧ y.mark = some (.reshare (G.members key.committee) key ρ, rid, k)) ∧
    (∀ i ∈ G.members key.committee, ∃ x ∈ (w.bench i).shares, x.1 = key) ∧ (∀ i ∈ G.members ρ, ∃ x ∈ (w.bench i).shares, x.1 = key') ∧ ∀ r, ¬ Ran w.log (.keygen ρ) r
/-- The premises on the code hold, and fixed bids end so with a chance above 0 over the tables, the hedges and the seeds. -/
def Stores : Prop := System.Platform.numBits = 64 → ∃ (G : Setup) (T : Site) (K : MoulinMajority.Kem) (l : List (Party G × Bid)) (key : KeyInfo) (ρ no : ℕ) (rid : Dig),
  Suits T G K ∧ T.Codes G ∧ no = code rid ∧ ρ ≠ key.committee ∧ (G.members key.committee).Nonempty ∧ (G.members ρ).Nonempty ∧ ∀ r, 0 < upper fun d =>
    ((unif (Party G → Dig)).bind fun hedge => (unif (Party G → Dig)).map fun seed => Handed (ends T (tablesOf K r d) l seed hedge) key ρ no rid) True
/-- At the end of such a run the goal on secrets is met by naming the share of an honest new party. -/
def Exposed : Prop := ∀ (G : Setup) (w : World G) key ρ no rid, Handed w key ρ no rid → ∀ i ∈ G.members ρ, ¬ w.log.Corrupt i → ∃ a, RealKem.exposed (wire G) a w.read = pure True
/-- The premises hold for two committees with threshold 128 and 63 corrupt members each, 2^23 keys, caps of 2^64 resharings and 2^67 runs, 2^59 steps and 2^160 calls, with a KEM that never fails, whose spread is at most 2^-256 and whose keys differ. -/
def Roomy : Prop := System.Platform.numBits = 64 → ∃ (G : Setup) (T : Site) (K : MoulinMajority.Kem), Suits T G K ∧ T.Codes G ∧ K.fail = 0 ∧ RealKem.spread K ≤ 1 / 2 ^ 256 ∧ Injective (fun x => (K.gen x).1) ∧
  (∀ ρ ≤ 1, #(G.members ρ) = 128 ∧ G.threshold ρ = 128 ∧ #(G.members ρ ∩ G.corrupt) = 63) ∧ G.maxKeys = 2 ^ 23 ∧ G.maxReshares = 2 ^ 64 ∧ G.maxRuns = 2 ^ 67 ∧
  Fits G (3 * (2 ^ 160 + 2 ^ 64 + 2 ^ 160) + 4 * (2 ^ 59 - 256) + G.n) (2 ^ 59 - 256 + G.n)
/-- Control: at all tables, a first call at an honest new party on a public part that the network makes up returns, and each later record misses the caps, so each goal. -/
def Voids : Prop := ∀ (G : Setup) (T : Site) (X : Tables) (seeds hedge : Party G → Dig) S key ρ (named : Bytes) i period u, Suits T G X.K →
  let pk j := (X.K.gen (seeds j)).1; let cx ρ := List.ofFn (X.hashOf "cohort" [T.bytes pk ρ]); let t := MoulinMajority.Task.reshare (G := G) S key ρ
  t.Ok → Injective pk → (∀ j, cx (G.committee j) = cx ρ → G.committee j = ρ) → named.length = 64 → i ∈ G.members ρ → i ∉ G.corrupt →
  let w := ends T X [(i, .open 0 (encode (written cx named (keyHashAt X key) t)) period u (some key))] seeds hedge
  w.broke = false ∧ ∀ (v : Log (layered (wire G))) l, v.events = l ++ w.log.events → ¬ Capped v
end Refine.MoulinSealedBound.Moves
