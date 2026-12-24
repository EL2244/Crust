import Refine.MoulinMajorityFull.Proof.CoordinatorLocal
import Refine.MoulinMajorityFull.Proof.KeyShareForm
/-! # A model of the coordinator's rounds, of its log, and of disclosure and replay

The model follows coordinator.rs and replay.rs call by call, on the game's values, where a party of the task stands
for its place in the code. The replays run one party after another, as InTurn runs them.

A call is a program on the oracles (Mo), and the value none says that the model claims nothing of the call. It stands
where the code does not return, and at states that the steps of a batch never give. Here and in Proof.CoordinatorModel
these are:
- a board that is not Sound or not the next one, a ready batch on another task, more than 128 blamed parties, a log
that is not Whole, and a finding that is not Fine;
- a replay that has no first message, stops other than at a trade, forms a message of 2^60 bytes or more, or forms a
deal that lacks its form;
- steps that end in spent, the call with no answer.

Modelled in Proof.CoordinatorClaim says that no play meets them before two asked points collide or the play ends off
(Proof.CoordinatorDrive). A draw that spends its stream is not among them: the relation to the code (Ref in
Proof.CoordinatorIs) says nothing once the model has asked such a point. -/
open MoulinMajority MoulinMajority.ByteBlame
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
variable {G : Setup} {α : Type}

/-- A program that calls the oracles. -/
abbrev Orc := Prog Point Point.Ans
/-- Such a program that may give none, where the model claims nothing. -/
abbrev Mo := OptionT Orc
/-- Runs a program on a line with no host, as a program on the oracles. A random draw is read as one fixed value of its
support, and a call on the host stops the line. -/
def onLine : Prog Query Query.Ans α → Line → Orc (Exit α × Line)
  | .ret a, l => .ret (.ok a, l)
  | .draw p k, l => onLine (k p.support_nonempty.some) l
  | .ask q k, l => match q, k with
    | .fn f, k => .ask (.inr f) fun y => onLine (k y) l
    | .ora z, k => .ask (.inl z) fun y => onLine (k y) l
    | .trade m, k => match l.trade m with | (some r, l') => onLine (k r) l' | (none, l') => .ret (.stop, l')
    | .leave m, k => onLine (k ()) (l.leave m)
    | .spent, _ => .ret (.spent, l)
    | _, _ => .ret (.stop, { l with stopped := true })
/-- The program p on a line with no host that replays the answers tape. It gives how p ended, and the line. -/
def onTape (p : Prg α) (tape : List Got) : Mo (Exit (Except Halt α) × Line) :=
  OptionT.lift (onLine p.run { past := tape.map .got, host := none })
/-- The value of a program that calls the oracles alone, and none if it does not end with a value. -/
def compute (p : Prg α) : Mo α := do let (.ok (.ok a), _) ← onTape p [] | failure
                                     pure a
/-- hash_long under the label message. Blocks of 136 bytes go in turn to four lanes, for each whole group of four blocks.
The first 64 bytes of H on each lane are joined word by word and hashed with the bytes left over. -/
def longHash (y : Bytes) : Prg Bytes := do
  let rounds := y.length / 544
  let o ← each 4 fun l => query (.ora (.h ((List.range rounds).flatMap fun r => (y.drop (136 * (4 * r + l))).take 136)))
  hashAt "message" [(List.range 32).flatMap fun j => ((List.ofFn (o (.ofNat 4 j))).drop (8 * (j / 4))).take 8, y.drop (544 * rounds)]

/-- The board has the fields of the link l, and each party's entries have the same forms on both. -/
structure Board.On (b : Board G) (l : Link G) : Prop where
  (fields : b.fields = l.fields) (form : ∀ j, ∀ f ∈ l.fields, sentForm (bareLink l.task b.n j) j f = sentForm l j f)
/-- Party j sends in some field of the board. -/
def Board.Awaits (b : Board G) (t : MoulinMajority.Task G) (j : Party G) : Prop := ∃ f ∈ b.fields, j ∈ f.senders t
/-- The board is that of a link of the task t whose counts of attempts are at most 32. Fewer than 32 rounds come before
it, a party of the task has a field, and the coordinator's entry and sums have their forms. -/
def Board.Sound (b : Board G) (t : MoulinMajority.Task G) : Prop := b.n < 32 ∧ (∃ j ∈ t.parties, b.Awaits t j) ∧ ∃ l : Link G, l.task = t ∧ b.On l ∧ Road.WordFits l b.word ∧
  l.attempts ≤ 32 ∧ l.live ≤ 32 ∧ l.taken ≤ 32 ∧ ∀ m ≠ 2, Field.packed m ∈ b.fields → ∃ v, b.sums = MoulinMajority.pack [(false, t.slots * coverCount t)] v
variable (t : MoulinMajority.Task G)
/-- An open round, as the struct Round holds it. -/
structure Round (G : Setup) where
  /-- The board of the round. -/
  (b : Board G)
  /-- Each message that has come, cut into its fields. -/
  (got : Party G → Option (ByteBlame.Parts G))
  /-- The parties that have answered. -/
  (taken : Party G → Bool)
/-- The round as it opens. It waits for each party of the task, and one with no field owes the empty message. -/
def Round.new (_ : MoulinMajority.Task G) (b : Board G) : Round G := ⟨b, fun _ => none, fun _ => false⟩
/-- The parties of the task that have not answered, in order. -/
def Round.owing (F : Round G) : List (Party G) := t.partyList.filter (¬ F.taken ·)
/-- The message of party j, or the empty one. -/
def Round.m (F : Round G) (j : Party G) : ByteBlame.Parts G := (F.got j).getD []
/-- Round::take. It gives none for a party that has answered, some none for bytes that lack the form, and
else the parsed message with the new round. -/
def Round.take (F : Round G) (j : Party G) (d : Bytes) : Option (Option (ByteBlame.Parts G × Round G)) :=
  if F.taken j then none else some ((F.b.parts t j d).map fun p =>
    (p, { F with got := Function.update F.got j (some p), taken := Function.update F.taken j true }))
/-- The bytes of a message less its tags. -/
def untagged (p : ByteBlame.Parts G) : Bytes := p.flatMap fun x => match x.1 with | .echo .. | .batched .. => x.2.headD [] | _ => x.2.flatten
/-- The number of the first field whose entries the coordinator keeps one by one. The values of round 3 of a batch do not
count, since it keeps them as a sum. -/
def Board.told (b : Board G) : Option ℕ := b.fields.findIdx? fun | .octets _ => true | .toCoordinator .. => ¬ (b.logged ∧ b.n = 2) | _ => false
/-- Notes an answer d of party j that is no message of the round. One byte that is the point of another party of the task
gives a dispute pair, the lower point first, and anything else blames j. -/
def blame (j : Party G) (d : Bytes) (y : Told) : Told := let own := G.point j
  match (t.partyList.erase j).find? fun i => d = le 1 (G.point i) with
  | some i => { y with disputes := y.disputes ++ [(min own (G.point i), max own (G.point i))] }
  | none => { y with blamed := y.blamed ++ [own] }

/-- What the coordinator keeps of a batch up to the commit point. -/
structure Log (G : Setup) where
  /-- The parts of the task. -/
  (parts : List Bytes)
  /-- For each round, the hash of each message less its tags. -/
  (sent : List (Party G → Option Bytes) := [])
  /-- The broadcast part of each reply. -/
  (commons : List Bytes := [])
  /-- The fields of round 2. -/
  (deal : List (MoulinMajority.Field G) := [])
  /-- The commitments to seeds from round 1 and to run keys from round 2, by party. -/
  (told : List (List Bytes) := [])
  /-- For each reply, the private parts less the tags of echoes. The coordinator keeps them in a packed batch from round 3
  on, and else keeps none. -/
  (privates : List (Party G → Option Bytes) := [])
/-- Adds a round with no hash yet, and keeps its fields if it is the second. -/
def Log.open (L : Log G) (fields : List (MoulinMajority.Field G)) : Log G :=
  { L with sent := L.sent ++ [fun _ => none], deal := if L.sent.length = 1 then fields else L.deal }
/-- Sets the hash of party j's message in the last round. -/
def Log.note (L : Log G) (j : Party G) (hash : Bytes) : Log G :=
  { L with sent := L.sent.modify (L.sent.length - 1) (Function.update · j (some hash)) }
/-- Adds the broadcast part and the private parts own of a reply. While fewer than two lists of commitments stand, it also
keeps the held entries of field number told. -/
def Log.landed (L : Log G) (c : Cargo) (told : Option ℕ) (own : Party G → Option Bytes := fun _ => none) : Log G :=
  { L with commons := L.commons ++ [c.common], privates := L.privates ++ [own]
           told := match told with | some n => if L.told.length < 2 then L.told ++ [c.held.getD n []] else L.told | none => L.told }
/-- The 64 bytes at the place of party i in the first reply. -/
def Log.nonce (L : Log G) (i : Party G) : Bytes := ((L.commons.headD []).drop (64 * t.partyList.idxOf i)).take 64
/-- The log holds two rounds or more with their replies, where a last round after these may lack its reply, and an entry
of privates for each reply. The first reply holds 64 bytes for each party, both lists of commitments have an entry for
each party, and deal holds the fields of round 2. -/
def Log.Whole (L : Log G) : Prop := 2 ≤ L.sent.length ∧ (L.commons.length = L.sent.length ∨ 2 ≤ L.commons.length ∧ L.commons.length + 1 = L.sent.length) ∧
  L.privates.length = L.commons.length ∧ (L.commons.headD []).length = 64 * #t.parties ∧
  L.told.map List.length = [#t.parties, #t.parties] ∧ L.deal = t.rounds.getD 1 []
/-- The number of seeds that party i discloses: one for each candidate if it rounds, and else none. -/
def many (i : Party G) : ℕ := if i ∈ t.rounders then t.candidates else 0
/-- The length of party i's disclosure: 64 bytes for each seed and for the run key with each partner. -/
def disclosureLength (i : Party G) : ℕ := 64 * (many t i + (t.partners i).length)
/-- The seeds in the disclosure d of party i. -/
def seedsOf (i : Party G) (d : Bytes) : List Bytes := pieces (.replicate (many t i) 64) d
/-- The run key with party j in the disclosure d of party i. -/
def keyOf (i : Party G) (d : Bytes) (j : Party G) : Bytes := (d.drop (64 * (many t i + (t.partners i).idxOf j))).take 64
/-- Whether the seeds and run keys in the disclosure d of party i meet its commitments of rounds 1 and 2, each the first
192 bytes of G. -/
def Log.meets (L : Log G) (i : Party G) (d : Bytes) : Prg Bool := do
  let sid ← hashAt "rid" (L.parts ++ sixties (L.commons.headD []))
  let seeds ← (seedsOf t i d).zipIdx.mapM fun (x, c) => (·.read 0 192) <$> gAt "seed" [x, L.nonce t i, le 2 (t.number i), le 2 c]
  let keys ← (t.partners i).mapM fun j => (·.read 0 192) <$>
    gAt "key" (keyOf t i d j :: sid :: ((bareLink t 0 i).ends j).map (le 2 ∘ t.number))
  let told (n : ℕ) := (L.told.getD n []).getD (t.partyList.idxOf i) []
  pure (seeds.flatten = told 0 ∧ keys.flatten = told 1)
/-- The disclosures of a batch that failed before its commit point. -/
structure Inquiry (G : Setup) where
  /-- The log of the batch. -/
  (log : Log G)
  /-- The parties that have answered. -/
  (answered : Party G → Bool := fun _ => false)
  /-- Each party's disclosure, which stays empty if its answer was none. -/
  (disclosures : Party G → Bytes := fun _ => [])
  /-- The dispute pairs and blamed parties from answers that were no disclosure. -/
  (found : Told := {})
/-- What the replay of a party gives in one round: the message, which meets the log, a difference, or the end of the
replay. -/
inductive Next | met (m : Bytes) | differs | ended
namespace Inquiry
variable (K : Kem) (I : Inquiry G)
/-- The parties of the task that have not answered, in order. -/
def owing : List (Party G) := t.partyList.filter (¬ I.answered ·)
/-- Takes the answer of party j, and gives none if j has answered. An answer of the right length is its disclosure, and
any other goes to blame. -/
def take (j : Party G) (d : Bytes) : Option (Inquiry G) := if I.answered j then none else
  let I := { I with answered := Function.update I.answered j true }
  some (if d.length = disclosureLength t j then { I with disclosures := Function.update I.disclosures j d } else { I with found := blame t j d I.found })
/-- The pairs of partners, by their points and the lower first, whose disclosed ends of a run key differ. -/
def pairs : List (ℕ × ℕ) := t.partyList.flatMap fun i => ((t.partners i).filter fun j =>
  i < j ∧ keyOf t i (I.disclosures i) j ≠ keyOf t j (I.disclosures j) i).map fun j => (G.point i, G.point j)
/-- The replay of party i on its logged nonce and its disclosure. -/
def steps (i : Party G) : Prg Unit := replayRun K t i I.log.parts (I.log.nonce t i) (seedsOf t i (I.disclosures i))
  fun j => if j ∈ t.partners i then keyOf t i (I.disclosures i) j else []
/-- The replay's step to this round on the reply to the round before, where tape holds the earlier replies. The private
part is the one that the log keeps, and else own. The hash of the new message is compared with the logged one, and a
party with no field meets a log with no hash. -/
def next (i : Party G) (tape : List Got) (own : Bytes) (roundNo : ℕ) : Mo (Next × List Got) := do
  let own := (I.log.privates.getD (roundNo - 2) (fun _ => none) i).getD own
  let tape := tape ++ [some (I.log.commons.getD (roundNo - 2) [], own, roundNo - 1)]
  match ← onTape (I.steps t K i) tape with
  | (.spent, _) => failure
  | (e, l) => match l.out, I.log.sent.getD (roundNo - 1) (fun _ => none) i with
    | none, _ => if e matches .stop then failure else pure (.ended, tape)
    | some (some m), some sent => if 2 ^ 60 ≤ m.length then failure else (fun h => (if h = sent then .met m else .differs, tape)) <$> compute (longHash m)
    | some (some m), none => if 2 ^ 60 ≤ m.length then failure else pure (.differs, tape)
    | some none, none => pure (.met [], tape)
    | _, _ => pure (.differs, tape)
/-- The first of n rounds from this one on in which the message of party i differs. It is none if the replay ends first or
all messages meet the log. -/
def follow (i : Party G) : ℕ → ℕ → List Got → Bytes → Mo (Option ℕ)
  | 0, _, _, _ => pure none
  | n + 1, roundNo, tape, own => do match ← I.next t K i tape own roundNo with
    | (.met _, tape) => follow i n (roundNo + 1) tape []
    | (.differs, _) => pure (some roundNo)
    | (.ended, _) => pure none
/-- First::note: keeps the earliest round with a difference so far, and the parties that differ there. -/
def first (y : ℕ × List (Party G)) (i : Party G) : Option ℕ → ℕ × List (Party G)
  | some n => if n < y.1 then (n, [i]) else if n = y.1 then (n, y.2 ++ [i]) else y
  | none => y
/-- The step to round 2 at each party of the list in turn. It gives none if a replay ends, and else the round of the deal
formed again from the messages that meet the log, the parties that differ, and the tapes. -/
def dealt : List (Party G) → Round G × List (Party G) × (Party G → List Got) → Mo (Option (Round G × List (Party G) × (Party G → List Got)))
  | [], y => pure (some y)
  | i :: l, (F, differ, tapes) => do match ← I.next t K i [] [] 2 with
    | (.met m, tape) => do let some (some (_, F)) := F.take t i m | failure
                           dealt l (F, differ, Function.update tapes i tape)
    | (.differs, tape) => dealt l (F, differ ++ [i], Function.update tapes i tape)
    | (.ended, _) => pure none
/-- The parties whose message differs from the replay's in the earliest round after round 1 in which any differs, and
nobody if a replay ends at round 2. In the step to round 3 each replay reads its private part of the deal as formed
again. Later steps read the private part that the log keeps, which is empty in a plain batch. -/
def replay : Mo (List (Party G)) := do
  for i in t.partyList do if (← onTape (I.steps t K i) []).2.out = none then failure
  let some (F, differ, tapes) ← I.dealt t K t.partyList (.new t { fields := I.log.deal, n := 1, word := [], last := false, logged := true }, [], fun _ => []) | pure []
  if differ ≠ [] then pure differ else
  (·.2) <$> t.partyList.foldlM (fun y i => first y i <$> I.follow t K i (y.1 - 2) 3 (tapes i) (F.b.own t F.m i (· matches .deal _ | .packed _)))
    (I.log.sent.length, [])
/-- If some party has not disclosed, the finding is what the answers gave. Else it blames each party whose disclosure
misses its commitments and pairs the partners whose run keys differ, and if this gives neither, it blames those that
the replay finds. -/
def finding : Mo Told := do
  if ∃ i ∈ t.parties, I.disclosures i = [] then pure I.found else
  let names ← t.partyList.filterM fun i => (!·) <$> compute (I.log.meets t i (I.disclosures i))
  let names ← if names = [] ∧ I.pairs t = [] then I.replay t K else pure names
  pure { blamed := names.map G.point, disputes := I.pairs t }
end Inquiry
end Refine.MoulinMajorityFull.Coordinator
