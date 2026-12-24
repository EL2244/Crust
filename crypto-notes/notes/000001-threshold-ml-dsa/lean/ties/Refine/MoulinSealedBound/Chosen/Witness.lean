import Refine.MoulinSealedBound.Chosen.Statement
/-! # A witness and a control for the sealed game on the code with chosen keys

The premises can be met beside a corrupt member, and the code then starts key generation at each honest member on a committee that lists a key of the attacker's choice. Some attacker gets first messages
with a chance above 0. A partner's key that fails the test of the KEM, or two equal keys, end the first call, by the caller or the code. `WitnessMore` tells the two apart.

A network that sends fixed strings of bytes takes three honest machines through key generation on the code to stored shares of one key, with a chance above 0. So it does with two honest machines beside a
corrupt member, for which the committee lists a key that no seed gives and under which all coins give one ciphertext.

Limits. `Chosen/WitnessRun` has a run to a signature, at chosen tables alone. In the runs that store, the key, the hashes and the tags are 0 on the path that the proof takes.
The setup of these runs meets `Fits` at no count that the bounds ask, so no run within the premises of the bounds is shown to store a share. The goal on forgery is won at chosen tables alone, and the goal on secrets is not shown won.
`Met` stands at four machines in its proof, where the corrupt machine has the seed of an honest one and its listed key is that of another seed. The run beside a chosen key is a path that tests no pair key. All runs past the first
message send fixed bids on one description: none chooses after a read of the directory, and none stores on two descriptions. No run signs beside a corrupt member, and no control breaks the layer. The KEM of each witness has the right lengths and shows its secret or has one ciphertext, so the bounds are void at it. -/
noncomputable section
namespace Refine.MoulinSealedBound.Chosen
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinMajority.Sealed.OnBytes (Feed Word block Setting Point Proc Want Steps Source faceOf printed)
open MoulinMajority.Sealed.OnBytes.Chosen MoulinMajority.Sealed.OnBytes.Chosen.Making
open MoulinMajority.Sessions (types Shares)
open Refine.Moulin (Tables Rest upper slice Laid Formed part ShareIs)
open Moulin.Proof.Box (Ora)
variable {G : Setup} {α : Type}

/-- Each honest member has answered with a nonce. -/
def begun (T : Site) (K : MoulinMajority.Kem) : Goal (layered (T.wire (G := G) K)) Unit := fun _ g =>
  pure (∀ j ∈ G.members T.home \ G.corrupt, ∃ run x y notes u, .step j run x y notes ∈ g.log.events ∧ y.word = .nonce u)
/-- The chance that each call returns and the goal is reached. -/
def reached (T : Site) (K : MoulinMajority.Kem) (r : Rest) (win : Goal (layered (T.wire (G := G) K)) α) (A : Adversary G α) : ℝ := upper fun d => let X := tablesOf K r d
  ((unif (Party G → Dig)).bind fun hedge => (unif (Party G → Dig)).bind fun seed =>
    (lawWith (fun x w => .pure (World.move X x w)) (A fun i => if i ∈ G.corrupt then some (seed i, hedge i) else none)
      (⟨⟨([], ()), G.corrupt.toList.map .corrupt⟩, seed, hedge, fun _ => {}, false⟩ : World T K G)).bind fun e =>
    (fixed (table X) (win e.1 e.2.read)).map fun b => e.2.broke = false ∧ b) True
/-- The premises hold with room for 2^54 steps, 2^31 starts and 2^23 keys, for a committee with as many corrupt members as it bears. At all tables and hedges, for some seeds and some bytes of a committee in
which no corrupt member has the key of its seed, the code of each honest member starts on some task, with a ciphertext for each other member. Some attacker within the counts reaches these answers, with
each call returned, at a chance above 0. -/
def Met : Prop := System.Platform.numBits = 64 → ∃ (G : Setup) (T : Site) (K : MoulinMajority.Kem),
  Suits T G K ∧ Fits G (2 ^ 128 + 4 * 2 ^ 54) (2 ^ 54 + G.n) ∧ G.maxKeys = 2 ^ 23 ∧ 0 < G.f T.home ∧ #(G.members T.home ∩ G.corrupt) = G.f T.home ∧
  (∃ (seeds : Party G → Dig) (about : Bytes), let pk j := (K.gen (seeds j)).1; (∀ j ∈ G.corrupt, keyAt about j ≠ pk j) ∧ ∀ r d hedge, let X := tablesOf K r d
    ∃ task, ∀ j ∈ G.members T.home \ G.corrupt, ∃ y w u s b, step T X pk j (seeds j) hedge {} (.inr (.open 0 task 0 0 about)) = some (y, w) ∧
      y.word = .nonce u ∧ y.cts.length + 1 = #(G.members T.home) ∧ w.procs 0 = some (.making s b none 0)) ∧
  ∃ A : Adversary G Unit, (∀ i, Law.Calls Call.isOra (A i) 1) ∧ Paced A (2 ^ 54) (2 ^ 31) ∧ ∀ r, 0 < reached T K r (begun T K) A
/-- Control: where the key of a partner fails the test of the KEM, or two listed keys are equal, the caller or the code of an honest machine starts no key generation. -/
def Refuses : Prop := ∀ (G : Setup) (T : Site) (X : Tables) (seeds : Party G → Dig) i hedge p (task : Bytes) period u (about : Bytes), Suits T G X.K → i ∉ G.corrupt →
  task.length < 2 ^ 60 → about.length < 2 ^ 60 → part task 1 = [1] →
  (∃ j ∈ (G.members T.home).erase i, ¬ X.K.key (keyAt about j)) ∨ ¬ Set.InjOn (keyAt (G := G) about) (G.members T.home) →
  opens T X (fun j => (X.K.gen (seeds j)).1) i (seeds i) hedge {} p task period u about = some ({}, {})
/-- The world after the network has sent the bids l in order. -/
def ends (T : Site) (X : Tables) (l : List (Party G × Bid)) (seed hedge : Party G → Dig) : World T X.K G :=
  l.foldl (fun w x => (World.move X (.step x.1 0 (.inr x.2)) w).2) ⟨⟨([], ()), G.corrupt.toList.map .corrupt⟩, seed, hedge, fun _ => {}, false⟩
/-- Each call has returned, the budget and the caps hold, and each honest machine keeps a share of the key, which it has written and read back. -/
def Kept {T : Site} {K : MoulinMajority.Kem} (w : World T K G) (key : KeyInfo) : Prop :=
  w.broke = false ∧ Budget w.log ∧ Capped w.log ∧ Stored w.log key ∧ ∀ i ∉ G.corrupt, ∃ x ∈ (w.bench i).shares, x.1 = key
/-- The premises on the code hold, and fixed bids end so with a chance above 0 over the tables, the hedges and the seeds. -/
def Stores : Prop := System.Platform.numBits = 64 → ∃ (G : Setup) (T : Site) (K : MoulinMajority.Kem) (l : List (Party G × Bid)) (key : KeyInfo),
  Suits T G K ∧ G.members T.home = univ ∧ 0 < G.n ∧ G.corrupt = ∅ ∧ ∀ r, 0 < upper fun d =>
    ((unif (Party G → Dig)).bind fun hedge => (unif (Party G → Dig)).map fun seed => Kept (ends T (tablesOf K r d) l seed hedge) key) True
/-- The same beside the corrupt member j, where each start is on the bytes y. -/
def Beside : Prop := System.Platform.numBits = 64 → ∃ (G : Setup) (T : Site) (K : MoulinMajority.Kem) (l : List (Party G × Bid)) (key : KeyInfo) (y : Bytes) (j : Party G),
  Suits T G K ∧ G.members T.home = univ ∧ G.n = 3 ∧ G.corrupt = {j} ∧ (∀ u, keyAt y j ≠ (K.gen u).1) ∧ (∀ m m', (K.enc (keyAt y j) m).1 = (K.enc (keyAt y j) m').1) ∧
  (∀ x ∈ l, ∀ p t n s z, x.2 = .open p t n s z → z = y) ∧ ∀ r, 0 < upper fun d =>
    ((unif (Party G → Dig)).bind fun hedge => (unif (Party G → Dig)).map fun seed => Kept (ends T (tablesOf K r d) l seed hedge) key) True
end Refine.MoulinSealedBound.Chosen
