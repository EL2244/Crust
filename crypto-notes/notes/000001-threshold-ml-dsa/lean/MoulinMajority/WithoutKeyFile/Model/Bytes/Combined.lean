import MoulinMajority.Model.Bytes.Coordinator
import MoulinMajority.Model.Bytes.Further
import MoulinMajority.Model.Bytes.ManyKeys
import MoulinMajority.WithoutKeyFile.Model.Bytes.Approvals
import MoulinMajority.WithoutKeyFile.Model.Bytes.Names
/-! # All claims on bytes as one event in one game, where only a new party needs a key file

The adversary plays the layer of approvals over the game on bytes. It may also start one honest coordinator and speak
for the cheaters beside it, but it cannot move that coordinator's links. A party whose host restarts counts as one
that misses the deadline.

The event is that some claim fails at the end. The claims that levels 1 and 2 add count only if the coordinator has ended by then. Level 0 holds the claims on
keys: unforgeability on messages (also against
approvals), secrecy of the key and of shares, certificates, and key consistency with pair keys, names, disks and
approvals. Level 1 adds that no honest party is blamed and that the sets that fail with a finding are bounded while at most N - T members are corrupt, late or
refusing. Level 2 adds that each failure
gives a finding, at n/2^22.88 for the coordinator's cap n on batches, which says nothing from about 7.7 million batches
on, and batch number i has at most n - i online phases. Key consistency reads reported keys alone, and so do both levels
once a run has committed. A share that is stored and never reported can sign. The claims on forgery, secrecy, pair keys,
names, disks, approvals and certificates cover it, and the folder Approvals shows under bounds of its own that all stored shares of a key have one public key, and MoulinMajority/Approvals that the shares of a session lie on polynomials through one value, which binds little at f + 1 shares or fewer. A valid key needs a report. At each level the event
also holds if an honest call meets a stream on which a draw runs out, or an answer of H on which SampleInBall runs out of
its 256 bytes.

The bound has three advantages of named solvers: Y bounds MLWE and SelfTargetMSIS for each key, and Z the multi-user
game of ML-KEM. No theorem bounds Y or Z, and Values prints the bound at estimates of the generic search. Y is stated
for SelfTargetMSIS with SampleInBall on 256 bytes. ExpandA returns whole matrices. All that the headers of the layers
list as ideal, restricted or left out holds here, but for what another layer adds. -/
open MoulinMajority.ByteBlame MoulinMajority.Reduction MoulinMajority.WithoutKeyFile.Approvals MoulinMajority.WithoutKeyFile.ByteMove
noncomputable section
namespace MoulinMajority.WithoutKeyFile.OnBytes
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.ByteMove MoulinMajority.WithoutKeyFile.Approvals
open Common (Layer Game Nothing Sends)
open Shared.Gauss (selfTarget)
open Moulin.Proof.Box (X)
open MoulinMajority.ByteBlame (Asks Account Holds)
variable {G : Setup} {α β : Type} (k : Kit G)

/-- SampleInBall runs out of the bytes of o. -/
def Short (o : Out) : Prop := #{i | sampleInBall o i ≠ 0} ≠ 49
/-- A draw on u runs out of words. -/
def Spent (u : Stream) : Prop := let ends (m start c : ℕ) := ((u.kept m start).filter (·.2 < 2 * c + 1024)).length < c
  (∃ c ≤ 2 ^ 21, ∃ h, ends (modulus h) 0 c) ∨ ∃ m ∈ Icc 1 64, ∃ start < 2 ^ 16, ends m start 1
/-- An answer of H on which SampleInBall runs out, or a stream on which a draw runs out. -/
def Rare : (x : ByteMove G) → x.Reply → Prop | .ora (.h _), o => Short o | .fn (.g ..), u | .fn (.prf ..), u => Spent u | _, _ => False

/-- What the coordinator shows the cheaters when it asks for their messages. -/
abbrev Question (G : Setup) := ByteBlame.CoordRuns G × ByteBlame.View G
/-- The coordinator as a program: it makes moves on bytes and asks the cheaters. -/
abbrev CoordinatorProg (G : Setup) (β : Type) := Prog (ByteMove G ⊕ Option (Question G)) (Two ByteMove.Reply (Asks G)) β
/-- The honest coordinator for at most n batches. -/
def coordinator (n : ℕ) : CoordinatorProg G (Account G × List ℕ) :=
  let p : ByteBlame.Coordinator G _ := do
    let a ← ByteBlame.askCorrupt {}; pure (a.key, ← ByteBlame.lifetime a (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) n {})
  (fun y => (((y.1.1, y.1.2.1, y.1.2.2.1, y.2.2), y.1.2.2.2), y.2.1)) <$> p.run ([], ∅)
/-- The party of each link, the links that a restart ended, and whether a rare answer occurred. -/
structure Log (G : Setup) where (parties : List (Party G) := []) (dead : List ℕ := []) (cut : Finset (Party G) := ∅) (odd : Bool := false)
/-- The log after a call: a start or a session adds a link, and a restart ends the links of its host. -/
def Log.after (s : Log G) : (x : Call G) → Approvals.Reply x → Log G
  | .inr (.start j _), some _ => { s with parties := s.parties ++ [j] }
  | .inr (.sign c _), some _ => { s with parties := s.parties ++ s.parties[c]?.toList }
  | .inl (.restart h), _ => { s with dead := s.dead ++ (List.range s.parties.length).filter fun c => ∃ j ∈ s.parties[c]?, k.host j = h }
  | _, _ => s
/-- The coordinator runs up to its next question or its end. -/
def upTo (f : CoordinatorProg G β → Log G → Prog (Call G) Approvals.Reply α) : CoordinatorProg G β → Log G → Prog (Call G) Approvals.Reply α
  | .draw p g, s => .draw p fun b => upTo f (g b) s
  | .ask (.inl x) g, s => .ask (.inr x) fun y => upTo f (g y)
      { s.after k (.inr x) y with
        cut := s.cut ∪ univ.filter fun j => ∃ c ∈ s.dead, Holds [c] x ∧ s.parties[c]? = some j
        odd := s.odd || decide (Rare x y) }
  | .ask (.inr none) g, s => upTo f (g s.parties.length) s
  | p, s => f p s
/-- A call to the layer of approvals, or the cheaters' answer to the coordinator. -/
abbrev Play (G : Setup) := Call G ⊕ ByteBlame.CorruptReply G
/-- The layer's reply, or the coordinator's next question. -/
abbrev Play.Reply : Play G → Type := Two Approvals.Reply fun _ => Option (Question G)
/-- The oracle calls. -/
def Play.isOra : Play G → Bool := Sum.elim Approvals.isOra fun _ => false
/-- The question at which the coordinator waits, if any. -/
def asked : CoordinatorProg G β → Option (Question G) | .ask (.inr x) _ => x | _ => none
/-- The links that the coordinator holds. -/
def links : CoordinatorProg G (β × List ℕ) → List ℕ | .ret y => y.2 | p => (asked p).elim [] (·.1.1)
/-- The adversary with the coordinator, as a player of the layer of approvals. -/
def meet : Prog (Play G) Play.Reply α → CoordinatorProg G (β × List ℕ) → Log G → Prog (Call G) Approvals.Reply (α × Option β × Bool)
  | .ret a, h, s => .ret (a, (match h with | .ret y => some y.1 | _ => none), s.odd)
  | .draw p g, h, s => .draw p fun b => meet (g b) h s
  | .ask (.inr a) g, .ask (.inr (some _)) f, s =>
      upTo k (fun h s => meet (g (asked h)) h s) (f { a with mute := a.mute ∪ s.cut }) { s with cut := ∅ }
  | .ask (.inr _) g, h, s => meet (g none) h s
  | .ask (.inl x) g, h, s =>
    let go := Prog.ask x fun y => meet (g y) h (s.after k x y)
    match x, g, go with
    | .inr z@(.reply ..), g, go | .inr z@(.abort _), g, go | .inr z@(.sign ..), g, go => if Holds (links h) z then meet (g none) h s else go
    | _, _, go => go

/-- The adversary names a win, a certified report under a key, or a certified report beside an earlier one. -/
abbrev Aim := Win ⊕ (ℕ × File) ⊕ ℕ × Report × File
/-- The adversary's aim, the coordinator's account if it has ended, and whether a rare answer occurred. -/
abbrev End (G : Setup) := Aim × Option (Account G) × Bool
/-- A user's test on the named file, and the win that goes to the solvers. -/
def tested : Aim → D G (Bool × Win)
  | .inl w => pure (true, w)
  | .inr (.inl o) => do pure (← certified o.2, .forged o.1 (← holding o.2.1) o.2.2)
  | .inr (.inr o) => do
    let ok := (← certified o.2.2) ∧ o.2.2.1.origin = o.2.1.name ∧ (← o.2.2.1.keyHash) = (← o.2.1.keyHash)
    pure (decide ok, .forged o.1 (← holding o.2.2.1) o.2.2.2)
/-- The named output wins. -/
def outputWins (u : Bool × Win) (d : Hosts G) (s : State G) : Aim → X Bool
  | .inl w@(.forged no m σ) => (· || ·) <$> adversaryWins false w s <*> unapproved ((no, m, σ), u, d) s
  | .inl w => adversaryWins false w s
  | .inr (.inl (no, r, _)) => pure (decide (u.1 ∧ ∃ y ∈ s.stored[no]?, y.2.1.rho = r.rho ∧ high y.2.1.t = high r.t ∧
      ∀ e ∈ d.vouched, ¬ (e.2 = r ∧ OnDisk d s e.1 y.2.1.keyNo r)))
  | .inr (.inr (no, r, f)) => pure (decide (u.1 ∧ ∃ y ∈ s.stored[no]?, OnDisk d s y.1 y.2.1.keyNo r ∧ ∀ j, ¬ OnDisk d s j y.2.1.keyNo f.1))
/-- The disks do not hold exactly the stored shares, each with a report on its committee and public key. -/
def SharesMisfiled (d : Hosts G) (s : State G) : Prop :=
  ¬ ((s.stored.map (·.1)).Nodup ∧ d.disk.map (·.1) = s.stored.map (·.1) ∧ ∀ e ∈ d.disk, ∃ of, OnDisk d s e.1 of e.2)
/-- Some key generation or resharing passed its commit point while some honest party of it has spent no approval toward that
committee, in a resharing under one common name. Approvals are not counted against runs. -/
def RunUnapproved (d : Hosts G) (s : State G) : Prop := ∃ a ∈ s.runs, match a.transcript.task with
  | .keygen ρ => ∃ j ∈ G.members ρ \ G.corrupt, ∀ g ∈ d.spent, ¬ (g.1 = j ∧ g.2.r.name = [] ∧ (ρ, g.2.new) ∈ d.committees)
  | .reshare S key ρ => ∀ name, ∃ j ∈ (S ∪ G.members ρ) \ G.corrupt, ∀ g ∈ d.spent, ¬ (g.1 = j ∧ g.2.r.name = name ∧ (g.2.joins ↔ j ∉ S) ∧
      (ρ, g.2.new) ∈ d.committees ∧ (key.committee, g.2.r.committee) ∈ d.committees ∧ g.2.r.rho = key.rho ∧ g.2.r.t = key.t)
  | _ => False
/-- A claim on blame fails. -/
def BlameFails (level : ℕ) : RunSummary G → Prop
  | (key, p, l, missed) => let K := (G.corrupt ∪ missed) ∩ G.members key.committee; let e := #(G.members key.committee) - G.threshold key.committee
    1 ≤ level ∧ ((∃ i ∈ p.blamed, i ∉ G.corrupt) ∨ (∃ e ∈ p.disputes, Disjoint e G.corrupt) ∨ (∃ y ∈ l, ¬ y.2.Sound key.committee G.corrupt (G.corrupt ∪ missed) y.1) ∨
      (G.members key.committee).Nonempty ∧ K.card ≤ e ∧ (maxFailures (G.f key.committee) e K.card < l.countP (·.2.Nonempty) ∨ ∃ z, (p.pick key.committee z).2 = none)) ∨
    2 ≤ level ∧ ∃ x ∈ l, ¬ x.2.Nonempty
/-- All events that the state of the steps decides. -/
def lost (level : ℕ) (o : LayerOutput G (End G)) (s : State G) : X Bool := do
  let named ← o.1.2.1.elim (pure false) fun y => ByteBlame.ends (BlameFails level) y s
  pure ((← outputWins o.2.1 o.2.2 s o.1.1) || (← inconsistent () s) || decide (SharesMisfiled o.2.2 s ∨ RunUnapproved o.2.2 s) || named)
/-- The game on bytes. Its verdict also holds if two honest parties keep unequal pair keys, or if the names on the wire do
not match the stored shares. -/
def game (level : ℕ) : Game (Party G → Bytes) (ByteMove.Reply (G := G)) (LayerOutput G (End G)) :=
  { onBytes k (lost level) with last := fun o s => (fun b => b || decide (Unequal s.1.1 s.2.1 ∨
      ¬ Matches s.1.1 (s.1.2.2.2.stored.map fun y => (y.1, y.2.1)))) <$> (onBytes k (lost level)).last o s }
/-- The rare answers, among the oracles of that game. -/
def Odd (level : ℕ) : (z : (game k level).Z) → (game k level).V z → Prop
  | .inl (.inr (.inr z)), y => Rare (G := G) (.ora z) y | .inr (.inl f), y => Rare (G := G) (.fn f) y | _, _ => False
/-- The whole game, with a log of all honest oracle calls. -/
def whole (level : ℕ) : Game (Party G → Bytes) (Approvals.Reply (G := G)) (End G) :=
  let Γ : Game _ _ (End G) := (approvalLayer k fun o => tested o.1).comp (game k level)
  Game.logged { Γ with last := fun o s => (o.2.2 || ·) <$> Γ.last o s } Approvals.isOra (fun _ => true) fun b _ l =>
    b ∨ ∃ a ∈ l, match a with | ⟨.inr z, y⟩ => Odd k level z y | _ => False
/-- The adversary of the combined game. -/
abbrev CombinedAdversary (G : Setup) := (Party G → Bytes) → Prog (Play G) Play.Reply Aim
/-- The adversary together with an honest coordinator for n batches. -/
abbrev met (n : ℕ) (A : CombinedAdversary G) := fun pk => meet k (A pk) (coordinator n) {}
/-- What the coordinator and the approvals make of the adversary, for the solvers. -/
def front (n : ℕ) (A : CombinedAdversary G) : ByteAdversary G (LayerOutput G (End G)) := (approvalLayer k fun o => tested o.1).run (met k n A)

/-- The layers above the safe, where the last step of the wire tests names and pair keys. -/
def probed (level : ℕ) :=
  Layer.comp { wire k (LayerOutput G (End G)) with last := fun o s => .ask (.inl .look) fun y =>
      (fun b => (o, b || decide (¬ Matches s y.2))) <$> probe s }
    ((vault false (Party G → Bytes) (LayerOutput G (End G) × Bool)).comp (core fun o s => (o.2 || ·) <$> lost level o.1 s))
/-- Caps on runs, attempts, keys, messages, ciphertexts and hosts, and two chances of ML-KEM. -/
def Caps (M : ℕ) : Prop := G.maxRuns ≤ 2 ^ 64 ∧ G.maxBatches ≤ 2 ^ 64 ∧ G.maxAttempts ≤ 2 ^ 60 ∧ G.maxKeys ≤ 2 ^ 23 ∧ M ≤ 2 ^ 73 ∧
  k.m ≤ 2 ^ 39 ∧ #{h | k.host h = h} ≤ 2 ^ 20 ∧ k.K.fail ≤ 1 / 2 ^ 174 ∧ k.K.clash ≤ 1 / 2 ^ 255
/-- The bound for q quantum queries in depth d, h classical queries, R keys, and the term e of honest failures. -/
def bound (q d h R e Y Z : ℝ) : ℝ := (2.001 * √(d * q / 2 ^ 254) + 1 / 2 ^ 160 + √(Z + h / 2 ^ 254 + 1 / 2 ^ 82 + e + 1.001 * R *
  (1 / 2 ^ 1000 + 1.02 * (1.04 * (Y + 1 / 2 ^ 4900) ^ (511 / 512 : ℝ) + 1 / 2 ^ 134) ^ (4095 / 4096 : ℝ)))) ^ 2
/-- The bound at one level, where Y bounds MLWE plus SelfTargetMSIS for each key and Z bounds the multi-user game of
ML-KEM. -/
def BoundAt (level n : ℕ) (A : CombinedAdversary G) (q d h : ℕ) : Prop := ∀ Y Z : ℝ, let B := front k n A
  ManyKeys.advantage k ((safe k false).run ((probed k level).run B)) ≤ Z →
  (∀ κ < G.maxKeys, let D := (keyFree G.caps).run ((oneKey G.caps κ).run ((simulator G).run (reduced (k := k) fun i => (·.2.1.2) <$> B i)))
    Chain.mlwe ((toMLWE G.caps).run D) + selfTarget ((toSelfTarget G.caps).run D) ≤ Y) →
  (whole k level).chance (met k n A) ≤ bound q d h G.maxKeys (if level < 2 then 0 else n / 2 ^ (22.88 : ℝ)) Y Z
/-- The claim at one level, for quantum and for classical adversaries. -/
def Combined (level : ℕ) : Prop := ∀ (G : Setup) (k : Kit G) (n M : ℕ), k.Ok → Caps k M →
  (∀ (A : Quantum.Attacker (Party G → Bytes) (Play G) Play.Reply Aim) (q d h : ℕ), A.Caps Play.isOra 1 q d h →
    q ≤ 2 ^ 180 → d ≤ 2 ^ 32 → h ≤ 2 ^ 180 → Sends Play.isOra A.shadow M → BoundAt k level n A.shadow q d h) ∧
  ∀ (A : CombinedAdversary G) h, (∀ i, Law.Calls Play.isOra (A i) h) → h ≤ 2 ^ 180 → Sends Play.isOra A M → BoundAt k level n A 0 0 h
/-- Values of the bound. The lines with Y = Z = 0 leave out the hardness terms. The last three lines set Y and Z at estimates of
the generic search with 2^128 queries, for a challenge of ML-DSA-65 (4dq/2^225, or h/2^225) and for 32 bytes of coins among 2^39
ciphertexts (4dq/2^217, or h/2^217): quantum in depth 2^32 for 2^23 keys and for one key, then classical. Lattice attacks add to
these. They lead for ML-DSA-65, and for ML-KEM-1024 against classical queries. By the linear rule in security/margins.md, a heuristic that counts gates, they
give about 2^-19 for 2^23 keys and 2^-42 for one key at 2^128 quantum queries, void from about 2^147 for 2^23 keys. At 2^128 classical queries they give about
2^-34 for 2^23 keys, void from about 2^162, and 2^-77 for ML-KEM-1024 among 2^39 ciphertexts (by hand). At 2^23 keys and depth 2^32 the generic search alone
voids the bound from about 2^168 quantum queries on. The estimates count one call for each query. The solvers' circuits make 4q calls in depth 4d and, for N
messages, 2h + 2^52 (N + 2) classical calls against MLWE and SelfTargetMSIS and 2h + 2^47 (N + 2) + 2^15 (N + 2)^2 against ML-KEM, at which the lines read about
2^-35.8, 2^-51 and 2^-56 at 2^73 messages (the last 2^-72.7 up to 2^57 messages), void from 2^164 (computed). Neither q nor h caps the search on coins, since
ML-KEM's hashes are no oracle here, so the value of Z is a premise on work. -/
def Values : Prop := bound (2 ^ 180) (2 ^ 32) (2 ^ 180) (2 ^ 23) 0 0 0 ≤ 1 / 2 ^ 39 ∧
  bound (2 ^ 128) (2 ^ 32) (2 ^ 128) (2 ^ 23) 0 0 0 ≤ 1 / 2 ^ 81 ∧
  bound (2 ^ 180) (2 ^ 32) (2 ^ 180) (2 ^ 23) (33 / 2 ^ (22.88 : ℝ)) 0 0 ≤ 1 / 2 ^ 17 ∧
  bound (2 ^ 128) (2 ^ 32) (2 ^ 128) (2 ^ 23) 0 (1 / 2 ^ 63) (1 / 2 ^ 55) ≤ 1 / 2 ^ 39 ∧
  bound (2 ^ 128) (2 ^ 32) (2 ^ 128) 1 0 (1 / 2 ^ 63) (1 / 2 ^ 55) ≤ 1.01 / 2 ^ 55 ∧
  bound 0 0 (2 ^ 128) (2 ^ 23) 0 (1 / 2 ^ 97) (1 / 2 ^ 89) ≤ 1.3 / 2 ^ 74
/-- For M messages and h calls of the adversary, the front sends at most 2^8 (M + 2) messages and adds at most 2^23 (M +
2) calls. -/
def FrontCalls : Prop := ∀ (G : Setup) (k : Kit G) (n M h : ℕ) (A : CombinedAdversary G), k.Ok → Sends Play.isOra A M →
  Sends ByteMove.isOra (front k n A) (2 ^ 8 * (M + 2)) ∧ ((∀ i, Law.Calls Play.isOra (A i) h) →
    ∀ i, Law.Calls ByteMove.isOra (front k n A i) (h + 2 ^ 23 * (M + 2)))
/-- The bound at each level, its values and the counts of the front. -/
def Claims : Prop := (∀ level, Combined level) ∧ Values ∧ FrontCalls
end MoulinMajority.WithoutKeyFile.OnBytes
