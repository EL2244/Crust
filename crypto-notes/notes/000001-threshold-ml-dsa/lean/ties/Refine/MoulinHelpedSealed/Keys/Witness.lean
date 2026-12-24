import Refine.MoulinHelpedSealed.Keys.Statement
/-! # A witness and a control for the sealed game of helped Moulin on the code with key generation

The premises can be met beside a corrupt member, and the code then starts key generation at each honest member. An attacker that reads the keys and the hash of the committee gets these first messages
with a chance above 0.

A network that sends fixed strings of bytes takes three honest machines through key generation on the code, with the tag test, to stored shares of one key, with a chance above 0.

Limits. `Keys/WitnessRun` has a run to a signature, at chosen tables alone. The run that stores has no corrupt machine, each of its machines is a dealer, and its key, hashes and tags of echoes are 0 on the path that the proof takes.
The setup of both runs meets `Fits` at 2^128 calls and 2^59 - 3 steps. Both goals are won at chosen tables alone, in `Keys/WitnessRun`. No run has a copy or a repeated seed, so the two counts of forks in `Borne` are shown on no run.
No run passes the first message beside a corrupt member, tags are 0, and no control breaks the layer. `Met` has four members and 2^54 steps, and `FullMet` has the premises alone at the size of the figures. The control on the tag test is on bytes alone, in `OnBytes/Keys/Witness/TestStatement`. The KEM of each witness has the right lengths and shows its secret or has one ciphertext, so the bounds are void at it. -/
noncomputable section
namespace Refine.MoulinHelpedSealed.Keys
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped.Sealed.OnBytes (Bid Feed Word block Setting Point Proc Want Steps Source faceOf printed)
open MoulinHelped.Sealed.OnBytes.Keys MoulinHelped.Sealed.OnBytes.Keys.Making
open MoulinHelped.Sessions (types Shares)
open Refine.Helped (Tables Rest upper slice Laid Formed part ShareIs)
open Moulin.Proof.Box (Ora)
variable {G : Setup} {α : Type}

/-- Each honest member has answered with a nonce. -/
def begun (T : Site) : Goal (layered (T.wire (G := G))) Unit := fun _ g =>
  pure (∀ j ∈ G.members T.home \ G.corrupt, ∃ run x y notes u, .step j run x y notes ∈ g.log.events ∧ y.word = .nonce u)
/-- The chance that each call returns and the goal is reached. -/
def reached (T : Site) (K : MoulinHelped.Kem) (r : Rest) (win : Goal (layered (T.wire (G := G))) α) (A : Adversary G α) : ℝ := upper fun d => let X := tablesOf K r d
  ((unif (Party G → Dig)).bind fun hedge => (unif (Party G → Dig)).bind fun seed =>
    (lawWith (fun x w => .pure (World.move X x w)) (A fun i => if i ∈ G.corrupt then some (seed i, hedge i) else none)
      (⟨⟨([], ()), G.corrupt.toList.map .corrupt⟩, seed, hedge, fun _ => {}, false⟩ : World T G)).bind fun e =>
    (fixed (table X) (win e.1 e.2.read)).map fun b => e.2.broke = false ∧ b) True
/-- The premises hold with room for 2^54 steps, 2^31 starts and 2^23 keys, for a committee with as many corrupt members as it bears. At all tables and hedges and for some seeds, the code of each
honest member starts on the task of key generation, with a ciphertext for each other member. Some attacker within the counts reaches these answers, with each call returned, at a chance above 0. -/
def Met : Prop := System.Platform.numBits = 64 → ∃ (G : Setup) (T : Site) (K : MoulinHelped.Kem),
  Suits T G K ∧ Fits G (2 ^ 128 + 4 * 2 ^ 54) (2 ^ 54 + G.n) ∧ G.maxKeys = 2 ^ 23 ∧ 0 < G.f T.home ∧ #(G.members T.home ∩ G.corrupt) = G.f T.home ∧
  (∃ seeds : Party G → Dig, ∀ r d hedge, let X := tablesOf K r d; let pk j := (K.gen (seeds j)).1
    ∀ j ∈ G.members T.home, ∃ y w u s b, step T X pk j (seeds j) hedge {} (.inr (.open 0 (encode (T.making (G := G) (List.ofFn (X.hashOf "cohort" [T.bytes pk])))) 0 0)) = some (y, w) ∧
      y.word = .nonce u ∧ y.cts.length + 1 = #(G.members T.home) ∧ w.procs 0 = some (.making s b none 0)) ∧
  ∃ A : Adversary G Unit, (∀ i, Law.Calls Call.isOra (A i) 1) ∧ Paced A (2 ^ 54) (2 ^ 31) ∧ ∀ r, 0 < reached T K r (begun T) A
/-- The premises on the code and on counts hold together at the size of the figures: 128 members, T = 64, 63 corrupt, 2^23 keys, 2^59 - 128 steps and 2^128 calls of each kind. -/
def FullMet : Prop := System.Platform.numBits = 64 → ∃ (G : Setup) (T : Site) (K : MoulinHelped.Kem), Suits T G K ∧ G.n = 128 ∧ G.members T.home = univ ∧ G.threshold T.home = 64 ∧ G.f T.home = 63 ∧
  #G.corrupt = 63 ∧ G.maxKeys = 2 ^ 23 ∧ Fits G (2 * (2 ^ 128 + 2 ^ 32 + 2 ^ 128) + 4 * (2 ^ 59 - 128)) ((2 ^ 59 - 128) + G.n)
/-- Control: where two members have one key, the code refuses each first call. -/
def Refuses : Prop := ∀ (G : Setup) (T : Site) (X : Tables) (seeds : Party G → Dig) i hedge d p task period u, Suits T G X.K → let pk j := (X.K.gen (seeds j)).1
  ¬ (T.setting pk).Apart → opens T X pk i (seeds i) hedge d p task period u = some ({}, d)
/-- The world after the network has sent the bids l in order. -/
def ends (T : Site) (X : Tables) (l : List (Party G × Bid)) (seed hedge : Party G → Dig) : World T G :=
  l.foldl (fun w x => (World.move X (.step x.1 0 (.inr x.2)) w).2) ⟨⟨([], ()), G.corrupt.toList.map .corrupt⟩, seed, hedge, fun _ => {}, false⟩
/-- Each call has returned, the budget and the caps hold, and each machine keeps a share of the key, which it has written and read back. -/
def Kept {T : Site} (w : World T G) (key : KeyInfo) : Prop :=
  w.broke = false ∧ Budget w.log ∧ Capped w.log ∧ Stored w.log key ∧ ∀ i, ∃ x ∈ (w.bench i).shares, x.1 = key
/-- The premises on the code and on counts hold, and at most 96 fixed bids end so with a chance above 0 over the tables, the hedges and the seeds. -/
def Stores : Prop := System.Platform.numBits = 64 → ∃ (G : Setup) (T : Site) (K : MoulinHelped.Kem) (l : List (Party G × Bid)) (key : KeyInfo),
  Suits T G K ∧ Fits G (2 ^ 128 + 4 * (2 ^ 59 - 3)) ((2 ^ 59 - 3) + G.n) ∧ l.length ≤ 96 ∧ G.members T.home = univ ∧ 0 < G.n ∧ ∀ r, 0 < upper fun d =>
    ((unif (Party G → Dig)).bind fun hedge => (unif (Party G → Dig)).map fun seed => Kept (ends T (tablesOf K r d) l seed hedge) key) True
end Refine.MoulinHelpedSealed.Keys
