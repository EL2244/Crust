import Refine.MoulinHelped.Core.Proof.Gauss.DrawWord
import Refine.MoulinHelped.Core.Proof.Params.Law
import Refine.MoulinHelped.Proof.Reads
import MoulinHelped.Proof.Packed.Base
open Common Moulin MoulinMajority MoulinHelped
/-! # What a batch asks of the program that runs from the deal to the check -/
noncomputable section
namespace Refine.Helped
open Rust hiding le
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP moulin_core moulin_majority
open Moulin.Engine (nth)
variable {G : Setup} (X : Tables)

/-- What the steps up to the commit point do with a reply. -/
abbrev EarlyRest (G : Setup) := Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)
/-- The steps after the first round. -/
def afterFirst (t : MoulinHelped.Task G) (i : Party G) : PreCommit G (PrepResult G) := match t.plan.party t i with | .send _ k => k {} 0 | _ => .fail
theorem member_eq (t : MoulinHelped.Task G) (i : Party G) : t.plan.party t i = .send {} fun _ _ => afterFirst t i := rfl
/-- The kind of abort of a failed test. -/
def faultOf : Fault → Abort
  | .noSquare => .NoSquare | .noBit => .NoBit | .badCoin => .BadCoin | .inconsistent => .Inconsistent
  | .falseRelation => .FalseRelation | .retry => .Retry
/-- H' is a state after a reply with the pieces x has passed its tests. The first reply fixes the streams of the keys, and the
second the dithers, as EarlyIs says. A replay keeps the session keys that were disclosed. -/
structure Took (H : Here G) (x : Cut G) (common : Bytes) (H' : Here G) : Prop where
  link : H'.l = { H.linkAt X x common with taken := H'.l.taken }
  handed : H'.handed = H.l.task.receives H.l.n H.handed ((H.linkAt X x common).received x)
  past : H'.past = (H.landingAt X x common).r :: H.past
  seeds : H'.seeds = H.seeds
  kept : H.l.n ≠ 0 → H'.named = H.named ∧ H'.keys = H.keys ∧ H'.runs = H.runs
  dith : H.l.n ≠ 1 → H'.dith = H.dith
  later : H.l.n ≠ 0 → ∃ o, H' = H.afterAt X o x common
theorem took_afterAt (H : Here G) (h : Host) (x : Cut G) (common : Bytes) : Took X H x common (H.afterAt X h x common) := by
  by_cases c : H.l.n = 0 <;> by_cases c1 : H.l.n = 1 <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun _ => ⟨h, rfl⟩⟩ <;> simp [Here.afterAt, Here.tailAt, Here.landingAt, Here.keyedAt, Here.linkAt, c, c1]
namespace Took
variable {X} {H H' : Here G} {x : Cut G} {common : Bytes} (h : Took X H x common H')
include h
theorem t : H'.l.task = H.l.task := by rw [h.link]; rfl
theorem party : H'.l.party = H.l.party := by rw [h.link]; rfl
theorem n : H'.l.n = H.l.n + 1 := by rw [h.link]; rfl
end Took
/-- The state in which the message s has left. -/
def Here.sent' (H : Here G) (s : Outgoing G (PartyState G)) : Here G := H.sending (s.body H.own) s.echo s.lists s.spread s.step

/-- The draw of the audit, as the third reply r gives it. -/
structure AuditIs (a : rounding.Audit) (t : MoulinHelped.Task G) (r : Broadcast G) : Prop where
  card : #r.audited = t.audits ∧ r.audited ⊆ range t.candidates
  audited : nats a.audited.val = r.audited.sort (· ≤ ·)
  live : nats a.live.val = (List.range t.candidates).filter (· ∉ r.audited)
  size : a.rows.val.length = 40 * 352 * t.audits
  rows : ∀ g < 40, ∀ n < 2816 * t.audits, r.rows g n = ((bytes a.rows.val).getD (352 * t.audits * g + n / 8) 0).val.testBit (n % 8)
/-- The task of a batch. -/
structure BatchTaskIs (c : committee.Task) (t : MoulinHelped.Task G) (parts : List Bytes) : Prop where
  batch : ∃ S key K, t = .batch S key K
  group : GroupIs c.group t
  attempts : c.attempts.val = t.attempts
  extra : nats c.extra.val = [t.macCount.1, t.macCount.2]
  audits : c.audits.val = t.audits
  params : ClassReads c.params (G.params t.committee)
  few : parts.length ≤ 9
  parts : owned c.parts.val = parts
  unsealed : c.sealed = false
/-- What both programs read beside the channel. -/
structure EarlyBut (role : Role) (e : prepare.Early) (H : Here G) : Prop where
  task : BatchTaskIs e.task H.l.task H.l.parts
  params : ClassReads e.params (G.params H.l.task.committee)
  early : H.l.start = 0 ∧ H.l.attempts = 0 ∧ H.l.runBelow.isLeft ∧ H.past.length = H.l.n
  seeds : bytes (show alloc.vec.Vec U8 from e.seeds).val = if role = .follower then [] else H.seeds.flatten
  seedsSized : H.seeds.length = (if H.l.party ∈ H.l.task.rounders then H.l.task.candidates else 0) ∧ ∀ s ∈ H.seeds, s.length = 64
  session : H.l.n ≠ 0 → bytes e.dithers.session.val = H.l.sid
  salt : 2 ≤ H.l.n → bytes e.dithers.salt.val = H.l.ditherSalt ∧ H.l.ditherSalt.length = 64
  widths : e.dithers.widths.val.map Draw.chainOf = [H.l.task.roundingRow.d1, H.l.task.roundingRow.d2]
  named : H.l.n ≠ 0 → H.Named X
  keyed : role = .live → H.Keyed
  dith : 2 ≤ H.l.n → H.dith = fun c => H.seeds[c]?.elim 0 fun s =>
    ditherOf H.l.task.roundingRow (nth fun j : Fin 8 => X.gOf "dither" (s :: H.l.dither c ++ [le 2 j]))
  audit : 3 ≤ H.l.n → AuditIs e.audit H.l.task (H.reply 3) ∧ H.l.audited = (H.reply 3).audited
  long : H.l.fast = false
/-- What both programs read, in the state H after a reply. -/
structure EarlyIs (role : Role) (e : prepare.Early) (H : Here G) : Prop extends EarlyBut X role e H where
  ch : ChannelIs role true 0 e.ch H

/-- The message m holds the fields fs of the round, with the entries of the body b. -/
structure PartIs (role : Role) (H : Here G) (b : Message G) (fs : List (MoulinHelped.Field G))
    (m : alloc.vec.Vec wire.Field × alloc.vec.Vec (alloc.vec.Vec U8)) : Prop where
  fields : List.Forall₂ (FieldIs H.l) m.1.val fs
  entries : List.Forall₂ (fun (e : alloc.vec.Vec U8) f => role ≠ .follower → H.l.party ∈ f.senders H.l.task →
    bytes e.val = H.entryAt X b f) m.2.val fs
theorem PartIs.message {role H b m} (h : PartIs (G := G) X role H b H.l.fields m) : MessageIs X role H b m := ⟨h.fields, h.entries⟩
theorem MessageIs.part {role H b m} (h : MessageIs (G := G) X role H b m) : PartIs X role H b H.l.fields m := ⟨h.fields, h.entries⟩
/-- The fields that the program forms. The batch adds the last two of round 2. -/
def programFields (l : Link G) : List (MoulinHelped.Field G) := if l.n = 1 then l.fields.dropLast.dropLast else l.fields

/-- The word of the coordinator that holds the images of the attempts. -/
def Here.images (H : Here G) : Vals := (H.reply (if H.l.task.slots = 0 then 4 else 7)).word
/-- Points that a party holds, and a follower does not. -/
def PointsP (role : Role) (l : List U64) (n : ℕ) (x : Vals) : Prop := if role = .follower then l = [] else HoldsP l n x
def PointsQ (role : Role) (l : List U32) (n : ℕ) (x : Vals) : Prop := if role = .follower then l = [] else HoldsQ l n x
/-- Attempt τ as the program leaves it, where out gives the party's points, word the images and told the opened part. -/
structure MadeIs (role : Role) (out : OutputShares) (word : Vals) (τ : ℕ) (told : ℕ → Fp) (m : prepare.Made) : Prop where
  image : HoldsQ m.image.val 1536 (after (1536 * τ) word)
  told : HoldsP m.told.val 2816 (ofP told) ∨ m.told.val = [] ∧ told = 0
  nonce : PointsP role (show alloc.vec.Vec U64 from m.nonce).val 2816 (out (.nonce τ))
  correlation : PointsP role (show alloc.vec.Vec U64 from m.correlation).val 256 (out (.cross τ))
  coin : PointsP role (show alloc.vec.Vec U64 from m.coin).val 121 (out (.noise τ))
  mask : PointsQ role (show alloc.vec.Vec U32 from m.mask_q).val 2816 (out (.nonce τ))
structure OutputsAre (role : Role) (o : prepare.Outputs) (attempts : ℕ) (guards : ℕ × ℕ) (out : OutputShares) (word : Vals) (told : ℕ → Option (ℕ → Fp)) : Prop where
  mask : PointsP role (show alloc.vec.Vec U64 from o.mask).val 2816 (out .keyMask)
  extraP : PointsP role (show alloc.vec.Vec U64 from o.extra.1).val guards.1 (out .macKeys)
  extraQ : PointsQ role (show alloc.vec.Vec U32 from o.extra.2).val guards.2 (out .macKeys)
  pad : out .pad = 0
  void : ∀ τ, told τ = none → out (.nonce τ) = 0 ∧ out (.cross τ) = 0 ∧ out (.noise τ) = 0
  count : o.attempts.val.length = attempts
  beyond : ∀ τ, attempts ≤ τ → told τ = none
  attempts : ∀ τ (h : τ < o.attempts.val.length), Option.Rel (fun m x => MadeIs role out word τ x m) o.attempts.val[τ] (told τ)

/-- What a step of the program gives in the state H, which has taken the reply, where the model goes on as f. At is the
relation to keep, and outputs the call that ends the program. -/
def Goes {P : Type} (role : Role) (At : P → Here G → EarlyRest G → Prop) (outputs : P → Result prepare.Outputs) (H : Here G)
    (f : PreCommit G (PrepResult G))
    (r : core.result.Result (Option (alloc.vec.Vec wire.Field × alloc.vec.Vec (alloc.vec.Vec U8))) Abort × P) : Prop := match f with
  | .fail => r.1 = .Err (faultOf H.why)
  | .done _ => False
  | .send s k => if s.step matches .commit then
      r.1 = .Ok none ∧ H.l.fields = [.echo "locked" H.l.task.partyList (H.l.task.holders.sort (· ≤ ·))] ∧ s.lists = false ∧ s.spread = false ∧
      (H.l.task.slots ≠ 0 → H.l.n = 17) ∧ (H.l.task.slots = 0 → H.l.n = 16) ∧ outputs r.2 ⦃ o => H.l.party ∈ H.l.task.holders → s.echo = H.l.task.parties ∧
        ∃ κ : PrepResult G, (∀ c l, k c l = .done κ) ∧ OutputsAre role o H.l.task.attempts H.l.task.macCount (κ.out H.l.party H.own) H.images κ.revealed ⦄
    else ∃ m, r.1 = .Ok (some m) ∧ s.step = .other ∧ PartIs X role (H.sent' s) (s.body H.own) (programFields H.l) m ∧
      s.spread = false ∧ ¬ (H.sent' s).IsLast ∧ (role = .live → (H.sent' s).ReadsBack X) ∧
      (∀ f ∈ H.l.fields, isTagged f → ∀ j ∈ f.sources H.l.task H.l.party, j ∈ s.echo) ∧ At r.2 (H.sent' s) k
/-- The program meets the steps of the task t from round 2 to the check. -/
structure Programs {P : Type} (role : Role) (t : MoulinHelped.Task G) (new : committee.Task → Result P)
    (step : P → prepare.Early → wire.Landed →
      Result (core.result.Result (Option (alloc.vec.Vec wire.Field × alloc.vec.Vec (alloc.vec.Vec U8))) Abort × P))
    (outputs : P → Result prepare.Outputs) (At : P → Here G → EarlyRest G → Prop) : Prop where
  new : ∀ c parts, BatchTaskIs c t parts → new c ⦃ p => ∀ H : Here G, H.l.task = t → H.l.n = 0 → H.handed = 0 →
    At p H fun _ _ => afterFirst t H.l.party ⦄
  bound : ∀ p H k, At p H k → H.l.task = t ∧ H.l.n < 17
  step : ∀ p H k e d x common H', At p H k → LandedIs role H.l d x common → Took X H x common H' → EarlyIs X role e H' →
    step p e d ⦃ Goes X role At outputs H' (k (H.landingAt X x common).r (H.landingAt X x common).lst) ⦄
end Refine.Helped
