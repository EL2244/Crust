import Refine.MoulinHelpedSealed.Proof.ValuesReading
import Refine.MoulinHelpedSealed.Proof.FormatsCut
import Refine.MoulinHelpedSealed.Inner.Signers
import Refine.MoulinHelpedSealed.Layer.Main
import MoulinHelped.Proof.CallFlowBlind
/-! # How a batch of the code stands for a process

Three parts: the wrapper with its hashes and seating (`Outer`), the inner batch at a state of the session model (`InnerAt`), and that state
beside the process (`Beside`). -/
noncomputable section
namespace Refine.MoulinHelpedSealed
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped.Sealed.OnBytes Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped hiding inner
open Refine.Moulin
open MoulinHelped.Sessions (types holding Shares Room Memory)
open Refine.Helped (Tables Rest upper slice storedBytes Laid Formed part Here)
open Moulin.Proof.Box (Ora)
open Refine.Helped.Shut (Place InnerAt Shown shutAfter shutMessage shutView opened)
open Refine.Helped.Prep (sentL loadSent listedSent afterLoad afterListed keepOf passedAt poolAt lockAt)
open MoulinHelped.ByteBlame.Road.Sight (Alike Reads Outs)
variable {G : Setup} {V α : Type}
namespace Fixed
variable (F : Fixed G V)
/-- The last step of the run b is the one that H has sent. -/
def Last {O Q β : Type} {R : Q → Type} (b : MoulinHelped.Run G O O Q R β) (H : Here G) (commit : Bool) : Prop :=
  b.party = F.i ∧ ∃ s l, b.log = (s, H.l.last) :: l ∧ s.echo = H.echo ∧ s.lists = H.lists ∧ s.spread = H.spread ∧
    (s.step matches .commit) = commit ∧ H.l.picks = [] ∧ Fitted H
/-- After the first reply: the identifier, the hash, the nonce, seeds and run keys. -/
structure Begun (a : Proc G) (H : Here G) : Prop where
  (rid : H.l.sid = List.ofFn a.rid) (th : H.l.digest = List.ofFn a.th) (nonce : H.l.nonce = List.ofFn a.nonce)
  (seeds : H.seeds = (places a.t F.i).map fun c => List.ofFn (F.asks (.seeds a.source a.first) c))
/-- The batch before its commit point. -/
structure Early (a : Proc G) (H : Here G) (b : Sessions.Batch G) (commit : Bool) : Prop where
  (begun : F.Begun a H) (batch : a.memory.batch = some b) (phases : ∀ k, a.memory.phases k = none) (task : H.l.task = a.t)
  (transcript : b.transcript = ⟨a.t, a.past ++ [({} : Broadcast G)]⟩) (count : H.l.n = a.past.length + 1) (last : F.Last b H commit)
  (own : Alike a.t F.i b.own H.own) (replies : ∀ n, 3 ≤ n → H.reply n = b.transcript.reply n)
  (audited : 3 ≤ H.l.n → H.l.audited = (H.reply 3).audited)
  (runs : ∀ j ∈ a.t.partners F.i, H.runs j = List.ofFn (F.asks (.runKey j a.rid)))
/-- The load of the key, after n replies among the holders. -/
structure Loading (a : Proc G) (H : Here G) (c : Sessions.Phase G) (keep : OutputShares) (n : ℕ) : Prop where
  (begun : F.Begun a H) (batch : ∃ b, a.memory.batch = some b ∧ b.transcript.task = a.t) (load : a.memory.phases 0 = some c)
  (phases : ∀ k, a.memory.phases (k + 1) = none) (task : H.l.task = a.t.afterCommit ∧ c.transcript.task = a.t.afterCommit)
  (count : H.l.n = n ∧ c.transcript.past.length = n ∧ a.past.length + 1 = n + if a.t.slots = 0 then 0 else 1) (last : F.Last c H false)
  (own : ∀ x ≠ Output.pad, c.own x = keep x) (quiet : ∀ r ∈ c.transcript.past, r.request.1 = []) (open' : c.result = none)
/-- The end of the load, as the process reads it. -/
def ends (p : PostCommit G (OutputShares × ReadyBatch)) : PostCommit G (Option ReadyBatch) := (fun y => some y.2) <$> p
/-- The state H at the place pl stands beside the process a. -/
def Placed (key : KeyInfo) (a : Proc G) (H : Here G) : Place G → Prop
  | .first secret => a.memory.batch = none ∧ (∀ k, a.memory.phases k = none) ∧ a.past = [] ∧
      H = opened F.i a.t a.parts (List.ofFn a.nonce) H.keys ∧ a.source.1 < 2 ^ 72 ∧ (∀ p ∈ a.parts, p.length < 2 ^ 64) ∧
      a.parts.getLast? = some (text "sealed") ∧ a.parts.length ≤ 10 ∧
      secret = List.ofFn (F.point (.secret (F.point (.draw F.store.2.2 a.source)) F.i (a.source.1 % 2 ^ 64)))
  | .early k => ∃ b, F.Early a H b false ∧ b.wait = some k ∧
      ∃ s, (a.t.plan.party a.t F.i).after (Packed.heardOf b.transcript.past.reverse) = .send s k
  | .locked κ => ∃ b k', F.Early a H b true ∧ b.wait = some k' ∧ (∀ r l, k' r l = .done κ) ∧ Outs a.t F.i κ
  | .spread keep word told => ∃ c, F.Loading a H c keep 17 ∧ c.wait = some fun r l => ends (afterLoad H.l.task F.i key keep word told r l)
  | .listed keep word told => ∃ c, F.Loading a H c keep 18 ∧ c.wait = some fun r l => ends (afterListed H.l.task key keep word told r l)
structure Beside (key : KeyInfo) (v : Vals) (a : Proc G) (H : Here G) (pl : Place G) : Prop where
  (task : ∃ S K, a.t = .batch S key K) (ok : Admits F.i F.store.1 a.t) (home : key.committee = F.N.home)
  (share : Sessions.share F.store.1 a.t F.i = some v) (live : a.live = true) (party : H.l.party = F.i)
  (keys : ∀ j ∈ a.t.parties, j ≠ F.i → H.keys j = List.ofFn (F.store.2.1 j)) (mine : H.keys F.i = []) (requests : ∀ r ∈ a.past, r.request.1 = [])
  (quick : ∀ k, a.quick k = none)
  (placed : F.Placed key a H pl)
/-- The sum of the view tags that the process expects. -/
def dueAt (a : Proc G) : Option Mark := if a.depth ≤ 1 then none else
  some (total ((others (taggers a.t a.depth) F.i).map (F.markFrom .view a.th)))
/-- The wrapper: the seating among the taggers, the round, the hashes and the sum that is due. -/
structure Outer (a : Proc G) (s : sealed.party.Prepare prepare.Either) : Prop where
  seated : ∃ keys, (∀ j ∈ a.t.parties, j ≠ F.i → keys j = F.store.2.1 j) ∧
    Refine.HelpedLayer.Among (F.reading [] (fun _ => []) (fun _ _ => []) []) F.i keys s.inner ((taggers a.t a.depth).sort (· ≤ ·)) (a.t.holders.sort (· ≤ ·))
  round : s.inner.early.ch.round.val = a.depth + 1
  hashes : a.depth ≠ 0 → Refine.HelpedLayer.digest s.inner.early.ch.view = a.th ∧ Refine.HelpedLayer.digest s.inner.early.ch.session = a.rid
  (due : Refine.HelpedLayer.Waits s.layer (F.dueAt a)) (sound : s.failed = false)
  signers : Refine.Helped.Shut.Lists (owned s.inner.early.task.parts.val) a.t
def BatchAt (s : sealed.party.Prepare prepare.Either) (a : Proc G) : Prop :=
  F.Outer a s ∧ ∃ key v H pl, InnerAt F.X key v s.inner H pl ∧ F.Beside key v a H pl

/-! ## One reply, on the side of the process -/
/-- The bytes y hold the inner reply, the sum that is due and a row of hashes, in which the own hash is right. -/
structure Passes (a : Proc G) (y inner : Bytes) (row : List Dig) : Prop where
  whole : y = inner ++ (F.dueAt a).elim [] List.ofFn ++ row.flatMap List.ofFn
  count : row.length = #(taggers a.t a.depth)
  own : row.getD (((taggers a.t a.depth).sort (· ≤ ·)).idxOf F.i) 0 = F.point (.hash (.part ((unframe inner).2 ++ (F.dueAt a).elim [] List.ofFn)))
/-- The process drops the batch with the word w. -/
def Drops (a : Proc G) (w : Word G) (o : Option (Word G × Proc G)) : Prop :=
  ∃ b, o = some (w, b) ∧ b.live = false ∧ b.t = a.t ∧ (b.depth = 0 ↔ a.depth = 0) ∧ (a.depth ≠ 0 → b.rid = a.rid)
/-- The process goes to b and sends the inner message m: in the clear after the first reply, and sealed later. -/
def Sends (a b : Proc G) (last : Bool) (m : Bytes) (o : Option (Word G × Proc G)) : Prop :=
  b.t = a.t ∧ b.depth = a.depth + 1 ∧ (a.depth ≠ 0 → b.rid = a.rid) ∧ (a.depth ≠ 0 → 48 + m.length ≤ 2 ^ 25) ∧ ∃ w, o = some (w, { b with live := !last }) ∧
    printed F.i F.D (faceOf b.memory 0) w = if a.depth = 0 then .octets m else
      printed F.i F.D {} (.sealed (F.asks (.close .view b.th (taggers b.t b.depth) last m)))
/-- What the process does where the state H goes to H' and the steps go on as f. -/
def EarlyGoes (key : KeyInfo) (v : Vals) (a : Proc G) (H' : Here G) (f : PreCommit G (PrepResult G)) (o : Option (Word G × Proc G)) : Prop := match f with
  | .send m k => (if m.step matches .commit then H'.l.n = lockAt H'.l.task else m.step = .other) → ∃ b, F.Begun b H' ∧
      F.Sends a b (m.step matches .commit ∧ F.i ∉ a.t.holders) (shutMessage F.X (H'.sent' m) (m.body H'.own)) o ∧
      if m.step matches .commit then F.i ∈ a.t.holders → ∀ κ, (∀ c l, k c l = .done κ) → F.Beside key v b (H'.sent' m) (.locked κ)
      else F.Beside key v b (H'.sent' m) (.early k)
  | .fail => Drops a .nothing o
  | _ => True
/-- The last reply, after which the state is H with the points keep and the attempts of p. The process seals its part of the deposit and is loaded. -/
def Deposits (a : Proc G) (H : Here G) (keep : OutputShares) (p : ReadyBatch) (o : Option (Word G × Proc G)) : Prop :=
  let keep' := Refine.Helped.Short.afterDeposit F.X H keep p
  let m := if H.l.party ∈ H.l.task.signers then [] else H.messageAt F.X { sum := keep' .part }
  ∀ z, Refine.Helped.Short.Batched F.X z H keep p → ∃ b u, o = some (.sealed (F.asks (.close .view b.th (taggers b.t b.depth) true m)), b) ∧
    48 + m.length ≤ 2 ^ 25 ∧ b.t = a.t ∧ b.depth = a.depth + 1 ∧ b.rid = a.rid ∧ (∀ k, b.memory.phases (k + 1) = none) ∧
    (∀ x ≠ Output.pad, u.own x = keep' x) ∧ ∀ z', Refine.Helped.Short.Ready z' H u.own p → F.Loaded z' b H u p
def Goes (key : KeyInfo) (v : Vals) (a : Proc G) (H : Here G) (x : Cut G) (common tail : Bytes) (o : Option (Word G × Proc G)) : Place G → Prop
  | .first secret => F.EarlyGoes key v a (shutAfter F.X H secret x common tail) (Refine.Helped.afterFirst H.l.task H.l.party) o
  | .early k => if H.SpentAt F.X x then Drops a .nothing o else
      F.EarlyGoes key v a (shutAfter F.X H [] x common tail) (k (H.landingAt F.X x common).r (H.landingAt F.X x common).lst) o
  | .locked κ => let H' := shutAfter F.X H [] x common tail; let keep := keepOf H' κ v; let H₁ := passedAt H'; let H₂ := sentL H₁ keep (loadSent H₁.l.task)
      ∃ b, F.Sends a b false (H₂.messageAt F.X ((loadSent H₁.l.task).body keep)) o ∧ F.Beside key v b H₂ (.spread keep H.images κ.revealed)
  | .spread keep word told => match fit G.point H.l.task.parties H.l.task.f (H.landingAt F.X x common).lst with
    | none => Drops a .nothing o
    | some c => let H₂ := sentL (shutAfter F.X H [] x common tail) keep (listedSent H.l.task H.l.party c)
      ∃ b, F.Sends a b false (H₂.messageAt F.X ((listedSent H.l.task H.l.party c).body keep)) o ∧ F.Beside key v b H₂ (.listed keep word told)
  | .listed keep word told => match fit G.point H.l.task.parties H.l.task.f (H.landingAt F.X x common).lst with
    | none => Drops a .nothing o
    | some c => F.Deposits a (shutAfter F.X H [] x common tail) keep (poolAt H.l.task key word told (F.X.ora (.a key.rho)) c) o
/-- A reply that passes the outer tests has the effect on the process that it has on the state beside it. -/
def Replies : Prop := ∀ key v a H pl s armed y inner row, F.Beside key v a H pl → Shown F.X key s H pl → y.length < 2 ^ 60 → F.Passes a y inner row →
  let c := unframe inner; let o := F.takes armed a (.reply y)
  match H.testAt F.X c.1 c.2 with
  | .error (_, w) => ∃ u, Drops a u o ∧ match w with
    | none => u = .nothing | some w => ∃ j ∈ a.t.parties, u = .complaint j ∧ w = le 1 (G.point j)
  | .ok x => F.Goes key v a H x c.1 (row.flatMap List.ofFn) o pl
end Fixed
end Refine.MoulinHelpedSealed
