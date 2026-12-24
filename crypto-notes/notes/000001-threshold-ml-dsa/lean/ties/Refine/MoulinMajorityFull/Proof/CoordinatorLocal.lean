import Refine.MoulinMajorityFull.Proof.CoordinatorStow
import Refine.MoulinMajorityFull.Proof.FipsEncode
import Refine.MoulinMajorityFull.Proof.LocalRuns
import Refine.MoulinMajorityFull.Proof.PackedRunGame
import MoulinMajority.Proof.CallSteps
/-! # The coordinator's steps on bytes

A model of the steps that the coordinator runs in a batch and in a signing session. Key generation and resharing have
no model here. The coordinator follows the steps of one party on public values: RunState is what it holds, and role
lets the steps of Proof.LocalFlow run on it. In each round it opens a Board, takes the Cargo that the whole round
brings, and reads the broadcast part as the game's coordinator on bytes does. It then makes the tests that are its
own: the audit after round 4, and after the commit point the tests on batched openings and on degree. A test that
blames parties or finds a misfit leaves this finding and ends the run.

Nothing is claimed of the steps on a cargo that no whole round of the open form brings, since they end in spent. In a
packed batch a board also holds the sums for the covers and the cover of each opened value, from which the coordinator
forms the shares that it gives back, and the steps go on among the signers after the commit point. The test of the
squares in round 3 of a packed batch is not among the steps: the session makes it as it forms the replies
(Board.Squared). Below, k is the number of slots of a packed batch. -/
open MoulinMajority MoulinMajority.ByteBlame
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinMajority.ByteBlame (sentForm)
variable {G : Setup}

export MoulinMajority.ByteBlame.Road (Fitted)

/-- A link of party j on the task t after n replies, with nothing else in it. The form of an entry reads no more of a
link. -/
def bareLink (t : MoulinMajority.Task G) (n : ℕ) (j : Party G) : Link G := { party := j, task := t, parts := [], runBelow := .inl 0, first := 0, keys := 0, n := n }
/-- Parses party j's message by the fields of the board, as the game's coordinator does, and fails unless the bytes have
the form. -/
def Board.parts (b : Board G) (t : MoulinMajority.Task G) (j : Party G) (d : Bytes) : Option (ByteBlame.Parts G) :=
  let form := sentForm (bareLink t b.n j) j
  (cutBy (b.fields.flatMap form) d).map fun p =>
    (b.fields.foldl (fun (o, p) f => let n := (form f).length; (o ++ [(f, p.take n)], p.drop n)) ([], p)).1
/-- The pieces of field number n in the message of party j. -/
def pieceAt (m : Party G → ByteBlame.Parts G) (j : Party G) (n : ℕ) : List Bytes := (m j)[n]?.elim [] (·.2)
/-- The number of covers of a packed batch: all outputs of the dealings of mixing and tied covers, and one cover with zero
slots for each further opening of the rounds 3 to 11. -/
def coverCount (t : MoulinMajority.Task G) : ℕ := Packed.width t * (Packed.mixing t + Packed.tied t) + Packed.start t 12
/-- What the dealers told of their covers in round 2, combined by the extraction. Slot s of cover g stands at k g + s, and
slot 0 holds 0. -/
def coverSums (t : MoulinMajority.Task G) (m : Party G → ByteBlame.Parts G) : Bytes := MoulinMajority.pack [(false, t.slots * coverCount t)] (ofP fun x =>
  if x % t.slots = 0 then 0 else (Packed.outputs t (fun i g => ((m i).body t i).toCoordinator ((t.slots - 1) * g + x % t.slots - 1)) (x / t.slots)).1)
/-- Slot s of opening j: the polynomial through all parties' shares, read at that slot, plus the board's sum for slot s of
the opening's cover. -/
def Board.read (b : Board G) (t : MoulinMajority.Task G) (m : Party G → ByteBlame.Parts G) (j s : ℕ) : Moulin.Fp :=
  (through G.point t.parties (fun i => ((m i).body t i).covered) (Packed.slotAt s) j).1 + (MoulinMajority.unpack [(false, t.slots * coverCount t)]
    b.sums (t.slots * b.covers.getD j 0 + s)).1
/-- What the reply hands party j in deal d of a packed batch. In round 2 this is the extraction on the dealers'
corrections for j. Later it is j's shares of polynomials that hold opened values: one value each in the kept deal, and
k values each in the plain deal, where round 3 gives roots and their inverses, round 5 mixes the leading openings and
round 6 skips them. -/
def Board.gives (b : Board G) (t : MoulinMajority.Task G) (m : Party G → ByteBlame.Parts G) (d : Bool) (j : Party G) : Vals := let v := b.read t m; let c := Packed.polysPerUnit t
  if b.n = 1 then Packed.outputs t fun i => ((m i).body t i).deal d j else ofP fun g =>
    if d then givenPoint t d 1 (fun _ => v (g / t.slots) (g % t.slots)) g j else givenPoint t d t.slots (fun s => match b.n + 1 with
      | 3 => if g < Packed.roots t then sqrtLow (v g s) else (sqrtLow (v (g - Packed.roots t) s))⁻¹
      | 5 => if g < Packed.polysPerVector t then Packed.mix (fun p => v (g - g % c + p % c) (p / c)) (c * s + g % c) else v g s
      | 6 => v (Packed.polysPerVector t + g) s | _ => v g s) g j
/-- If the round is round 3 of a packed batch, each opened square is a nonzero square in each slot. -/
def Board.Squared (b : Board G) (t : MoulinMajority.Task G) (m : Party G → ByteBlame.Parts G) : Prop :=
  Field.packed 3 ∈ b.fields → ∀ g < Packed.roots t, ∀ s < t.slots, b.read t m g s ≠ 0 ∧ IsSquare (b.read t m g s)
/-- The parties that get the reply: the signers alone in the round of the echo on which parties commit, and else all
parties of the task. -/
def Board.readers (b : Board G) (t : MoulinMajority.Task G) : List (Party G) := if b.fields.any (· matches .echo "locked" ..) then t.afterCommit.partyList else t.partyList
/-- The broadcast part of the reply on the messages m: sums, the listed entries of senders, the coordinator's own entry,
and the values that round 11 of a packed batch reveals. -/
def Board.common (b : Board G) (t : MoulinMajority.Task G) (m : Party G → ByteBlame.Parts G) : Bytes := b.fields.zipIdx.flatMap fun (f, n) => match f with
  | .sum s x => MoulinMajority.pack x (s.map fun j => MoulinMajority.unpack x ((pieceAt m j n).headD [])).sum
  | .nonces | .list _ | .echo .. => (f.senders t).flatMap fun j => (pieceAt m j n).headD []
  | .word _ | .image _ => b.word | .clear e => MoulinMajority.pack [(false, e)] (ofP fun x => b.read t m (x / t.slots) (x % t.slots)) | _ => []
/-- The private part of the reply for party j, on the fields that keep selects: entries of a deal, tags, shares given
back, and the symbols of a batched opening with their tags. -/
def Board.own (b : Board G) (t : MoulinMajority.Task G) (m : Party G → ByteBlame.Parts G) (j : Party G) (keep : MoulinMajority.Field G → Bool := fun _ => true) : Bytes :=
  b.fields.zipIdx.flatMap fun (f, n) => if keep f then (f.sources t j).flatMap fun i =>
    let k := (f.targets t i).idxOf j
    match f with
    | .deal _ => (pieceAt m i n).getD k [] | .echo .. => (pieceAt m i n).getD (k + 1) []
    | .packed e => (vectors t e).flatMap fun x => let g := gotAt t j e x; MoulinMajority.pack [(x.2.1, g.length)] fun y => b.gives t m x.1 j (g.getD y 0)
    | .batched .. => MoulinMajority.pack (f.piece t).1 (codeword t.f (m i).toCoordinator (G.point j)) ++ (pieceAt m i n).getD (k + 1) [] | _ => []
  else []
/-- What the coordinator alone holds of each field other than clear, for which the code has no field. This is each party's
entry in a field for the coordinator, kept as one sum in round 3 of a batch, and each party's vector in a batched
opening. Of a packed field it is the sums for the covers in round 2, and later the slots of all openings as one
vector. -/
def Board.held (b : Board G) (t : MoulinMajority.Task G) (m : Party G → ByteBlame.Parts G) : List (List Bytes) :=
  (b.fields.zipIdx.filter fun x => !(x.1 matches .clear _)).map fun (f, n) => match f with
  | .packed e => if e = 2 then [coverSums t m] else [MoulinMajority.pack [(false, t.slots * Packed.openedIn t e)] (ofP fun x => b.read t m (x / t.slots) (x % t.slots))]
  | .toCoordinator s x => if b.logged ∧ b.n = 2 then [MoulinMajority.pack x (s.map fun j => MoulinMajority.unpack x ((pieceAt m j n).headD [])).sum]
      else t.partyList.map fun j => (pieceAt m j n).flatten
  | .octets _ => t.partyList.map fun j => (pieceAt m j n).flatten
  | .batched .. => t.partyList.map fun j => (pieceAt m j n).headD []
  | .sum .. => [[]] | .word _ | .image _ => [] | _ => t.partyList.map fun _ => []
/-- The broadcast part and the held values on the messages m. -/
def Board.cargo (b : Board G) (t : MoulinMajority.Task G) (m : Party G → ByteBlame.Parts G) : Cargo := ⟨b.common t m, b.held t m⟩
/-- A whole round brings c: it is the cargo of messages that have their forms, one from each party of the task. -/
def Board.Brings (b : Board G) (t : MoulinMajority.Task G) (c : Cargo) : Prop :=
  ∃ m, (∀ j, (∃ d, b.parts t j d = some (m j)) ∨ j ∉ t.parties ∧ m j = []) ∧ c = b.cargo t m
/-- What the coordinator holds of field n from party j. -/
def Cargo.entry (c : Cargo) (t : MoulinMajority.Task G) (n : ℕ) (j : Party G) : Bytes := (c.held.getD n []).getD (t.partyList.idxOf j) []
/-- The broadcast part, cut into pieces as a party's link cuts it, with no private part. It has no pieces if the bytes
lack the form. -/
def cutCommon (l : Link G) (common : Bytes) : Cut G :=
  let cs := l.fields.flatMap fun f => ((f.senders l.task).map some ++ [none]).zip (f.common l.task) |>.map (f, ·)
  ⟨(cs.map fun x => (x.1, x.2.1)).zip ((cutBy (cs.map (·.2.2)) common).getD []), []⟩

/-- What the coordinator's steps hold between rounds. -/
structure RunState (G : Setup) where
  /-- The link of the party whose steps the coordinator follows, without keys. A batch opens on its least party. -/
  (l : Link G)
  /-- The public part of the stored share under which the batch runs. -/
  (key : KeyInfo)
  /-- nu is the first salt, which the reply to round 2 carries. dr is the second salt, which the reply to round 3 carries
  and which fixes the audit. -/
  (nu dr : Bytes := [])
  /-- The cargos of the batch or the session so far, oldest first. -/
  (past : List Cargo := [])
  /-- The reply to round 3 as the steps read it, with the audited candidates and rows. -/
  (drawn : Broadcast G := {})
  /-- The modulus and length of the vector that firstForm gives for the last round that had a reply. -/
  (form : Bool × ℕ := (false, 0))
  /-- Each party's values in that round: its vector in the first round of a batched opening, and else its listed entry. -/
  (shares : Party G → Vals := 0)
  /-- After the commit point, the values at 0 of the polynomials through these shares, or 0 if the round opened nothing. -/
  (opened : Vals := 0)
  /-- After the first round of a batched opening, the values that it opened. The symbols of the next round are tested
  against them. -/
  (due : Option Vals := none)
  /-- The public part of z for each attempt. -/
  (zs : ℕ → Vec 5 Fq := 0)
  /-- For each attempt of the session, w scaled to 14 bits (2^14 w / q, rounded), on which the offset is chosen. -/
  (wt : ℕ → Option Digits := fun _ => none)
  /-- The offset, commitment hash and challenge of each attempt that has one. -/
  (picks : ℕ → Option Pick := fun _ => none)
  /-- A packed batch has passed its commit point, so l follows the plain batch among the signers. -/
  (kept : Bool := false)
/-- A program that reads and changes a run state. -/
abbrev AtRunState (G : Setup) := StateT (RunState G) Prg
/-- A program that leaves the run state as it is. -/
def up {α : Type} (p : Prg α) : AtRunState G α := StateT.lift p
/-- The call that has no answer. Nothing is claimed of a run that makes it. -/
def spent {α : Type} : Prg α := (fun e => e.elim) <$> query .spent
/-- Leaves the finding y for the caller, and ends the run as a failed test does. -/
def found {α : Type} (y : Told) : Prg α := do let _ ← query (.leave (some (stow y))); halt .fail
/-- The misfit of the shares x: the parties of the task, the degree f, and a column for each value of the vector that does
not fit degree f. -/
def columns (t : MoulinMajority.Task G) (form : Bool × ℕ) (x : Party G → Vals) : Told :=
  { misfit := some (t.partyList.map G.point, t.f, ((List.range form.2).filter fun k => fit G.point t.parties t.f (x · k) = none).map fun k =>
      (form.1, t.partyList.map fun j => if form.1 then (x j k).2.val else (x j k).1.val)) }
/-- The first vector of the first field, if that field is a batched opening, an echo with values or values for the
coordinator. Else it is the empty vector. -/
def firstForm : List (MoulinMajority.Field G) → Bool × ℕ
  | .batched _ x :: _ | .echo _ _ _ (x :: _) _ :: _ | .toCoordinator _ (x :: _) :: _ => x | _ => (false, 0)
namespace RunState
variable (D : RunState G)
/-- Value n of the sum of the rounding messages of round 3, mod q. -/
def dy (n : ℕ) : Fq := (MoulinMajority.unpack [(true, 2816 * D.l.task.candidates)] (((D.past.getD 2 {}).held.getD 2 []).getD 0 []) n).2
/-- In a packed batch, coefficient g of the opened part of the nonce of attempt τ, read from the slots that the
coordinator holds of round 6. -/
def nx (τ g : ℕ) : Moulin.Fp := let t := D.l.task; let c := Packed.polysPerUnit t
  (MoulinMajority.unpack [(false, t.slots * Packed.openedIn t 6)] (((D.past.getD 5 {}).held.getD 0 []).getD 0 []) (t.slots * (c * (11 * τ + g / 256) + g % 256 % c) + g % 256 / c)).1
/-- The coordinator's own entry in the round that opens. It is a salt in rounds 2 and 3 of a batch, then the image under A
of the rounding sums of each attempt's candidate in round 4 of a plain batch, or that image plus the image of the
rounded opened part of the nonce in round 7 of a packed batch. In round 11 of a packed batch it is zeros in the form
of the revealed values, which the reply does not use, and else it is empty. -/
def word : Prg Bytes := let t := D.l.task
  if D.l.attempts ≠ 0 then pure [] else if D.l.n = 1 then pure D.nu else if D.l.n = 2 then pure D.dr
  else if t.slots ≠ 0 then (if D.l.n = 6 then (fun A => MoulinMajority.pack [(true, 1536 * t.attempts)] (ofQ fun k => nth (imageOf A (MoulinMajority.after (2816 * candidateOf t D.drawn (k / 1536)) D.dy) +
      Common.image A (rounded t (D.nx (k / 1536)) 0)) (k % 1536))) <$> query (.ora (.a D.key.rho)) else pure (if D.l.n = 10 then MoulinMajority.pack [(false, t.slots * Packed.openedIn t 11)] 0 else []))
  else if D.l.n = 3 then (fun A => MoulinMajority.pack [(true, 1536 * t.attempts)] (ofQ fun k =>
    nth (imageOf A (MoulinMajority.after (2816 * candidateOf t D.drawn (k / 1536)) D.dy)) (k % 1536))) <$> query (.ora (.a D.key.rho))
  else pure []
/-- At the step that opens the test value v, the link counts the attempts that have a challenge. Other steps change
nothing. -/
def lively (step : Step) : RunState G :=
  { D with l := { D.l with live := match step with | .testValue y => (List.range 32).countP (y · ≠ none) | _ => D.l.live } }
/-- The board of the round that opens. The sixth round of a signing session is last, and the rounds of a batch before the
echo on which parties commit are logged for a replay. The rounds 3 to 11 of a packed batch carry the sums and the
covers. -/
def boarding : Prg (Board G) := let l := D.l
  (fun w => ⟨l.fields, l.n - l.start + if D.kept ∧ l.attempts = 0 then 1 else 0, w, l.attempts ≠ 0 ∧ l.n - l.start = 5,
    l.attempts = 0 ∧ l.n < if l.task.slots = 0 then 16 else 17, if l.task.slots = 0 ∨ l.n < 2 ∨ 10 < l.n then [] else ((D.past.getD 1 {}).held.getD 0 []).getD 0 [],
    if l.task.slots = 0 ∨ l.n < 2 ∨ 10 < l.n then [] else (List.range (Packed.openedIn l.task (l.n + 1))).map (Packed.coverOf l.task D.drawn (l.n + 1)), D.kept⟩) <$> D.word
/-- What the steps do with the answer to the board b, which ends in spent unless a whole round brings it. In a last round
they end with the values at 0 of the shares that the coordinator holds, or leave the misfit. Else they update the run
identifier, the transcript hash and the audit's draw as a party does, and give the broadcast part with the list of the
followed party. -/
def landing (b : Board G) (spread : Bool) (got : Got) : AtRunState G (Last (Broadcast G × (Party G → Vals))) := do
  let D ← get; let l := D.l; let t := l.task
  let some (common, y, _) := got | up spent
  let c : Cargo := ⟨common, unstow y⟩
  if ¬ b.Brings t c then up spent else
  let form := firstForm l.fields; let held (j : Party G) := MoulinMajority.unpack [form] (c.entry t 0 j)
  if b.last then match fit G.point t.parties t.f held with
    | some f => pure (.last (MoulinMajority.pack [form] (f 0)))
    | none => up (found (columns t form held))
  else do
    let x := cutCommon l common
    let sid ← up (if l.n = 0 then hashAt "rid" (l.parts ++ t.partyList.map x.bytes) else pure l.sid)
    let dg ← up (hashAt "view" [if l.n = 0 then sid else l.digest, common])
    let l : Link G := { l with sid := sid, n := l.n + 1, digest := dg }
    let a ← up (if l.n = 3 then gAt "audit" [sid, x.word] else pure 0)
    let r := l.common x ⟨fun _ => [], [], [], [], []⟩ a common
    let l : Link G := { l with ditherSalt := if l.n = 2 then x.word else l.ditherSalt, audited := if l.n = 3 then r.audited else l.audited }
    set { D with l := l, past := D.past ++ [c], drawn := if l.n = 3 then r else D.drawn, form := form
                 shares := if spread then held else r.list }
    pure (.done (r, if spread then fun j => codeword t.f (held j) (G.point l.party) else r.list))
/-- One round: the steps open the board, trade it for an answer and go on as landing says. -/
def oneRound (spread : Bool) (step : Step) : AtRunState G (Last (Broadcast G × (Party G → Vals))) := do
  modify (·.lively step)
  let b ← up (← get).boarding
  landing b spread (← up (query (.trade (some (stow (some b))))))
/-- The seeds that party i disclosed in round 4, each with its audited candidate. -/
def seeds (i : Party G) : List (ℕ × Bytes) :=
  (D.l.audited.sort (· ≤ ·)).zip (pieces (.replicate D.l.task.audits 64) ((D.past.getD 3 {}).entry D.l.task 1 i))
/-- Whether one of these seeds fails the commitment of 192 bytes that party i sent in round 1. -/
def fails (i : Party G) : Prg Bool := let t := D.l.task; let first := D.past.getD 0 {}
  (D.seeds i).anyM fun (c, x) => do
    let u ← gAt "seed" [x, (first.common.drop (64 * t.partyList.idxOf i)).take 64, le 2 (t.number i), le 2 c]
    pure (u.read 0 192 ≠ ((first.entry t 1 i).drop (192 * c)).take 192)
/-- Recomputes the dither of party i for candidate c from the seed x, by eight streams of G. -/
def dithers (i : Party G) (c : ℕ) (x : Bytes) : Prg Pair :=
  (fun v => ditherOf D.l.task.roundingRow (nth v)) <$> each 8 fun j => gAt "dither" (x :: { D.l with party := i }.dither c ++ [le 2 j])
/-- The bound of the audit. The shares that the signers told fit degree f, and for each of the 40 subset sums the centred
gap between the rounding sums, the masks and the dithers d is small: 500 times its square is at most 8027 · 2816 ·
audits · rounding parties · P². -/
def Passes (told : Party G → Vals) (d : Party G → ℕ → Option Pair) : Prop := let t := D.l.task; let r := D.drawn
  let on (g : ℕ) (x : ℕ → ℤ) := ∑ n ∈ range (2816 * t.audits) with r.rows g n, x (2816 * (r.audited.sort (· ≤ ·)).getD (n / 2816) 0 + n % 2816)
  let xi (n : ℕ) : ℤ := ∑ i ∈ t.rounders, flat ((d i (n / 2816)).getD 0) (n % 2816)
  ∃ c ∈ fit G.point t.signers t.f told, ∀ g < 40,
    let left := (((Moulin.P : ℤ) * (on g (fun n => (D.dy n).val) + (c 0 g).2.val) - q * (c 0 g).1.val - on g xi : ℤ) : ZMod (Moulin.P * q)).valMinAbs
    500 * left ^ 2 ≤ 8027 * (2816 * t.audits * #t.rounders) * Moulin.P ^ 2
/-- The audit blames each rounding party with a seed that fails. If there is none, it recomputes the dithers, and the run
fails with no finding unless Passes holds. -/
def audit : Prg Unit := do
  let t := D.l.task; let R := t.rounders.sort (· ≤ ·)
  let names ← R.filterM D.fails
  if names ≠ [] then found { blamed := names.map G.point } else
  let d ← R.mapM fun i => (i, ·) <$> (D.seeds i).mapM fun (c, x) => (c, ·) <$> D.dithers i c x
  need (D.Passes (fun i => MoulinMajority.unpack [(false, 40), (true, 40)] ((D.past.getD 3 {}).entry t 2 i)) fun i c => ((d.lookup i).getD []).lookup c)
/-- The coordinator's own tests once a round is complete. Up to the commit point the only one is the audit after round 4.
Later it blames parties whose listed symbols differ from those of the values due, then leaves a misfit if opened
shares do not fit degree f, and else notes the opened values and counts the accepted attempts. -/
def after (lists spread : Bool) : AtRunState G Unit := do
  let D ← get; let l := D.l; let t := l.task
  if l.attempts = 0 ∧ l.n ≤ (if t.slots = 0 then 17 else 18) then (if l.n = 4 then up D.audit else pure ()) else
  let names := t.partyList.filter fun j => ∃ d ∈ D.due, D.shares j ≠ codeword t.f d (G.point j)
  if names ≠ [] then up (found { blamed := names.map G.point }) else
  let some f := if lists then fit G.point t.parties t.f D.shares else some 0 | up (found (columns t D.form D.shares))
  set { D with l := { l with taken := (List.range l.live).countP fun n => (f 0 n).1 = 1 }, opened := f 0
               due := if spread then f 0 else none }
end RunState
/-- One round, with the number of replies before it and the cut of its broadcast part. -/
def RunState.head (spread : Bool) (step : Step) : AtRunState G (Last (Landing G)) := do
  match ← RunState.oneRound spread step with
  | .last m => pure (.last m)
  | .done y => do
    let D ← get; let l : Link G := { D.l with n := D.l.n - 1 }
    pure (.done ⟨l.n, cutCommon l (D.past.getLastD {}).common, y.1, y.2⟩)
/-- The coordinator as a role in the steps. It holds no shares, and its rounds read no message body. -/
def role : Role G (RunState G) := ⟨fun _ => ⟨0, 0, 0⟩, fun _ _ _ => RunState.head, fun y => pure (y.r, y.lst), fun _ => RunState.after⟩
@[simp] theorem runState_send (b echo lists spread step) : (role (G := G)).oneRound b echo lists spread step = RunState.oneRound spread step := by
  simp only [Role.oneRound, role, RunState.head, LawfulMonad.bind_assoc]
  refine (bind_congr fun y => ?_).trans (bind_pure _)
  cases y <;> simp
@[simp] theorem runState_after (echo lists spread) : (role (G := G)).after echo lists spread = RunState.after lists spread := rfl
/-- The services for the steps after the commit point, from the oracles alone. It computes μ with no test on spent
attempts, notes the choice of offsets and challenges, and does nothing for a store or a report. -/
def serve : (x : Ask) → AtRunState G x.Ans
  | .matrix rho => up (query (.ora (.a rho)))
  | .weights sid ω => up (query (.ora (.tie sid ω)))
  | .spend key A m => up (digest (fun y => query (.ora (.h y))) (key.pk A) m)
  | .offsets r A mu wt => do
    let y ← up ((fun v τ => if h : τ < 32 then v ⟨τ, h⟩ else none) <$>
      each 32 fun τ => (wt τ).elim (pure none) (pickOffset r (fun y => query (.ora (.h y))) A mu))
    modify fun D => { D with wt := wt, picks := y }
    pure y
  | .store .. | .report _ => pure ()
/-- The coordinator's side of a batch, as batch::carry_on runs it: the steps up to the commit point, the public part of z
for each attempt, and the opening of the masked key, among the signers if the batch is packed. It ends with the ready
batch, and the run state holds the run identifier and the transcript hash. -/
def batchRun : AtRunState G (Last ReadyBatch) := do
  let D ← get
  let .done κ ← earlyP role (D.l.task.plan.party D.l.task D.l.party) | up (halt .fail)
  let zs (D : RunState G) (τ : ℕ) : Vec 5 Fq := (κ.revealed τ).elim 0 fun x k =>
    D.dy (2816 * candidateOf D.l.task D.drawn τ + k) + (rounded D.l.task (if D.l.task.slots = 0 then x else D.nx τ) 0).1 k
  modify fun D => { D with zs := zs D }
  let D ← get
  let (n, sums) := if D.l.task.slots = 0 then (3, 3136) else (6, 256)
  let word := MoulinMajority.unpack [(true, 1536 * D.l.task.attempts)] ((D.past.getD n {}).common.drop (Form.size [(false, sums * D.l.task.attempts)]))
  modify fun D => if D.l.task.slots = 0 then D else { D with l := { D.l with task := D.l.task.afterCommit, n := 17 }, kept := true }
  lateP role 0 serve (openMaskedKey D.l.task.afterCommit D.l.party D.key word κ.revealed)
/-- The coordinator's side of a signing session on the attempts ts and the message m. It ends early if no attempt has a
challenge or none is accepted, and else with the values that the sixth round opens. -/
def onlineRun (p : ReadyBatch) (ts : List ℕ) (m : Bytes) : AtRunState G (Last Bool) := do
  let D ← get
  lateP role 0 serve (signingHere D.l.task D.l.party p ts m)
/-- What offset number k adds to z: X^(k mod 512) in the first polynomial and X^⌊k / 512⌋ in the second. -/
def shift (k : Fin 8192) : Vec 5 Fq := rot (k.val : ZMod 512) (Pi.single 0 1) + rot (k.val / 512 : ℕ) (Pi.single 256 1)
/-- The signatures of a session, from the values z that its last round opens. Each accepted attempt gives its commitment
hash, its whole z and its hints, and the encoding is kept if it has at most 55 hints and verify accepts it. -/
def RunState.signatures (D : RunState G) (p : ReadyBatch) (ts : List ℕ) (m : Bytes) (z : Vals) : Prg (List Bytes) :=
  let live := ts.filter (D.picks · ≠ none); let taken := live.filter fun τ => (D.opened (live.idxOf τ)).1 = 1
  taken.zipIdx.filterMapM fun (τ, n) => match D.picks τ, D.wt τ with
    | some y, some wt => do
      let pk := p.key.pk p.A; let z : Vec 5 Fq := fun k => (z (1280 * n + k)).2 + D.zs τ k + shift y.k k
      let near := p.A.app z - scale y.c fun i => ((pk.t1 i).val * 2 ^ 13 : Fq)
      let s : Sig := ⟨y.ct, z, fun i => useHint false (near i) ≠ bucket (moved p.A wt y.k) i⟩
      let ok ← verify (fun y => query (.ora (.h y))) pk m s
      pure (if #{i | s.h i} ≤ 55 ∧ ok then some (sigEncode s) else none)
    | _, _ => pure none
/-- What the steps start from: a batch, or a signing session of a ready batch on some attempts and a message. -/
inductive Job (G : Setup) | batch (D : RunState G) | session (D : RunState G) (p : ReadyBatch) (ts : List ℕ) (m : Bytes)
/-- What the steps end with: a ready batch with its run state, or the signatures of a session. -/
inductive Ended (G : Setup) | ready (D : RunState G) (p : ReadyBatch) | signed (s : List Bytes)
/-- The steps of a job. A session that ends early gives no signature. -/
def Job.run : Job G → Prg (Ended G)
  | .batch D => do let (.done p, D) ← batchRun.run D | halt .fail
                   pure (.ready D p)
  | .session D p ts m => do match ← (onlineRun p ts m).run D with
    | (.done _, _) => pure (.signed [])
    | (.last z, D) => .signed <$> D.signatures p ts m (MoulinMajority.unpack [(true, 1280 * D.l.taken)] z)
/-- The rounds of a packed batch from the deal to the end of the check. -/
def toCommitPacked (t : MoulinMajority.Task G) (i : Party G) : PreCommit G Unit := PackedRun.piece t i >>= fun _ => .done ()
/-- A party's rounds in a batch up to the end of the check, as batch::checked runs them: 1 to 16 in a plain batch and 1 to
17 in a packed one. The echo on which parties commit is left out. -/
def toCommit (t : MoulinMajority.Task G) (i : Party G) : PreCommit G Unit := do
  let P := t.plan; let a (n) := cell false n
  let _ ← exchange {}
  if t.slots ≠ 0 then toCommitPacked t i else
  let _ ← exchange { body := fun o => { deal := fun b => P.entry t i o b } }
  let (r, _) ← exchange { echo := t.parties, body := fun o =>
    { sum := o.padded t i 3 P.signs fun n => P.eval t i o (a n) ^ 2, toCoordinator := P.roundingMessage t i o } }
  require ((∀ n < P.signs, (r.sum n).1 ≠ 0 ∧ IsSquare (r.sum n).1) ∧ #r.audited = t.audits ∧ r.audited ⊆ range t.candidates)
  let (_, seen, n) ← P.openings t i (P.program (fun n => (sqrtLow (r.sum n).1)⁻¹ • a n) (candidateOf t r)) (if · then P.firstKeptMask else P.signs)
    ((List.range P.signs).map fun n => (([(a n, a n)], 0), (r.sum n).1)) 4 fun o => if t.attempts = 0 then {} else P.audit t i o r
  P.check t i seen n
/-- The replay of party i, as batch::replayed_on runs it: these rounds on the parts of the task, its nonce, and the seeds
and run keys that it disclosed. The run is marked bare, so it forms and tests no tag and forms no key. -/
def replayRun (K : Kem) (t : MoulinMajority.Task G) (i : Party G) (parts : List Bytes) (nonce : Bytes) (seeds : List Bytes) (runs : Party G → Bytes) :
    Prg Unit := (fun _ => ()) <$> (early K (toCommit t i)).run
  { l := { bareLink t 0 i with parts := parts, nonce := nonce }, runs := runs, seeds := seeds, bare := true }
end Refine.MoulinMajorityFull.Coordinator
