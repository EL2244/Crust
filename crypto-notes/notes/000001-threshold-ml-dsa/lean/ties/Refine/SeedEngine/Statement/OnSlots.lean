import Refine.SeedEngine.Statement.CheckOn
import Refine.SeedEngine.Statement.PartsRead
import Refine.SeedEngine.Statement.Safe
import Refine.SeedEngine.Statement.SlotsHanded
import Refine.SeedEngine.Statement.UnseenRelay
/-! # A target on plans with parts and with claims by slot

The machine of Statement/Run gets other steps for the reply to a round, the claims and the term of Verdict, after section 1 of
specs/moulin-on-coverings.md. Keys lie on all sets or on a family. The rules on plans hold what the calls need in order to return. That file asks more (disjoint
sets of d preparers, claims in rising slots from 0 on, each line in a claim, no outsider, counts that fold to one entry,
panels of levels and of Open, one region for the common blinds), and on plans that break it the machine follows the code. Statement/Spreads
shows the first three of the builder's plans. Plans with parts and a link fall under no claim on targets, and neither do
plans with guards whose checks fold on two or more slots, which finish gives and start does not refuse by the test on guards. -/
noncomputable section
namespace Refine.SeedEngine.Batch.OnSlots
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Classical Function
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Party (ends)

/-! ## Plans -/
/-- The ring has claims by slot. -/
def BySlot (f : Folds) : Prop := f.by_slot.val ≠ []
/-- All rules on plans that the calls need. They bar guards. -/
structure Runnable (P : Plan) : Prop where
  plain : Regular P
  draw : DrawOk P
  readers : ReadersOk P
  batch : P.run = false ∧ P.link = none ∧ P.ties.val = []
  parts : PartsOk P ∧ ∀ p < P.steps.val.length, (step P p).unseen.val < 2 ^ P.terms.n.val
  rings : ∀ f ∈ P.folds.val, if BySlot f then Check.Slots.SpreadOk P f ∧ Slots.SlotsOk P f
    else Check.OnOk P f ∧ BlindsOk P f ∧ ∀ n, f.ring = .L n →
      f.whole.val = [] ∧ (f.further.val = [] ∨ f.further.val.length + 1 = P.terms.slots.val)
  unguarded : P.seals = none
/-- The rules on order. A place in a part is not marked as read and has no further mask. -/
structure Flows (P : Plan) : Prop extends FlowOk P where
  parts : ∀ s ∈ P.steps.val, s.unseen.val ≠ 0 → s.read = false ∧ s.also.val = []
  slots : ∀ f ∈ P.folds.val, BySlot f → (∀ l < f.blocks.val.length, let p := (nats f.levels.val)[l]!
    (step P p).kind = .Kept ∧ (step P p).round.val = P.weighed.val + 1 + l) ∧ ∀ a ∈ f.by_slot.val, (step P a.opens.val).kind = .Open ∧
      StandsBy P a.mask.val 0 ∧ DrawnFrom P a.blinds.val .Blind ∧ DrawnFrom P a.common.val .Blind

variable (aes : Cipher) (k : keys.Keys) (x : Party)
/-- A plan runs on keys on a covering only after the call on a covering, and then on no others. No plan runs on a family for signers. Only start tests this. -/
def start (s : name.Salt) (q : name.Request) (held : Bytes) (P : Plan) : Except Abort (Party × Bytes) :=
  if (P.covered = true ↔ k.tag.digest.val ≠ []) ∧ k.tag.signers.val = 0 then Batch.start k s q held P else .error .Order
/-! ## The reply to a round -/
/-- The steps on claims are those of Statement/Run, with Check.Slots on a ring that has claims by slot. One level of a ring. -/
def foldAt (f : Folds) (l : ℕ) (t : Tape) (i : ℕ) (σ : Check.Claimed) : Option (Option Check.Claimed × ℕ) :=
  if BySlot f then (Check.Slots.fold x.plan f x.mem l t i σ.all).map fun a => (a.1.map .slots, a.2) else Check.foldAt x.plan f x.mem l t i σ
def GroupsThere (f : Folds) (l : ℕ) : Prop :=
  if BySlot f then ∀ a ∈ f.by_slot.val, Check.GroupsThere x.plan (Check.Slots.held x.plan f a) x.mem l else Check.GroupsThere x.plan f x.mem l
def fold (t : Tape) : Halts (Bool × List Check.Claimed × ℕ) := do
  let l := x.done - x.plan.weighed.val - 1
  need (x.claims ≠ [] → x.plan.weighed.val < x.done ∧
    ∀ f ∈ x.plan.folds.val, l < f.levels.val.length → GroupsThere x f l ∧ Check.KeptThere x.plan f x.mem l)
  draws ((x.plan.folds.val.zip x.claims).foldlM (init := (true, [], 64)) fun a c =>
    if a.1 ∧ l < c.1.levels.val.length then (foldAt x c.1 l t a.2.2 c.2).map fun b => (b.1.isSome, a.2.1 ++ [b.1.getD c.2], b.2)
    else some (a.1, a.2.1 ++ [c.2], a.2.2))
/-- The chain reads the replies outside parts and then one hash for each part. -/
def taken (reply : Bytes) : Halts (Move Unit) :=
  let r := x.done + 1
  let a := readAll x reply
  if reply.length ≠ seenBy x.plan r x.me then pure (.error .Malformed, x)
  else if a.ok ≠ .ok () then pure (a.ok, { x with mem := a.mem })
  else do
    let t := oracle "seed-engine/chain" (le 2 r ++ x.g ++ chainBytes x reply)
    let x := { x with mem := a.mem, g := read t 0 64, done := r }
    let b ← fold x t
    pure (if b.1 then .ok () else .error .Test, { x with claims := b.2.1, coins := some (t, b.2.2) })
def take (reply : Bytes) : Halts (Move Unit) :=
  (fun a => ends (a.1, { a.2 with stage := .Ready })) <$>
    if x.On k ∧ x.stage = .Joined then x.joined aes k reply else if x.On k ∧ x.stage = .Sent then taken x reply
    else pure (.error .Order, x)

/-! ## Before a message -/
def RowsThere (f : Folds) : Prop :=
  if BySlot f then ∀ a ∈ f.by_slot.val, Check.RowsThere x.plan (Check.Slots.ofSlot f a) x.mem else Check.RowsThere x.plan f x.mem
def batch (f : Folds) (t : Tape) (i : ℕ) : Option (Check.Claimed × ℕ) :=
  if BySlot f then (Check.Slots.batch x.plan f x.mem t f.by_slot.val i).map fun a => (.slots a.1, a.2) else Check.batch x.plan f x.mem t i
def weighRows : Halts Party := match x.coins with
  | none => pure x
  | some c => do
    need (x.claims = [] ∧ ∀ f ∈ x.plan.folds.val, RowsThere x f)
    let a ← draws (x.plan.folds.val.foldlM (init := ([], c.2)) fun a f => (batch x f c.1 a.2).map fun b => (a.1 ++ [b.1], b.2))
    pure { x with claims := a.1, coins := some (c.1, a.2) }
def handIn (h : ℕ → Vec) (c : Folds × Check.Claimed) : ℕ → Vec :=
  if BySlot c.1 then Slots.handIn x.plan c.1 x.me x.done
    (fun i => c.2.all[i]?.elim .none (Check.values x.plan c.1 x.mem (x.done - x.plan.weighed.val)))
    (fun i => c.2.all[i]?.elim .none (Check.left x.plan x.mem)) h
  else x.handIn h c
def prepare : Halts (Move Unit) :=
  if x.stage ≠ .Ready then pure (.error .Order, x) else
  let x := x.form
  if x.waiting[x.done]! ≠ [] ∨ ¬ x.Complete then pure (.error .Order, x) else do
    let x ← if x.Prepares ∧ x.done = x.plan.weighed.val then weighRows x else pure x
    need (x.claims ≠ [] → x.plan.weighed.val ≤ x.done ∧ ∀ f ∈ x.plan.folds.val, GroupsThere x f (x.done - x.plan.weighed.val))
    pure (.ok (), { x with stage := .Prepared, mem.handed := (x.plan.folds.val.zip x.claims).foldl (handIn x) x.mem.handed })

/-! ## Verdict -/
def blinded (rank : ℕ) (c : Folds × Check.Claimed) : Vec :=
  if BySlot c.1 then Slots.blinded x.plan c.1 x.me x.mem.points (Check.Slots.tested x.plan c.1 x.mem c.2.all) rank else x.blinded rank c
def toTarget (rank : ℕ) : Option Bytes :=
  let v := (allTargets x.plan)[rank]!
  (covered k (checkRings x.plan) v x.g ((listed (preparers x.plan ||| 2 ^ v)).erase x.me)
    (if x.Prepares then (x.plan.folds.val.zip x.claims).map (blinded x rank) else (checkRings x.plan).map (.zero · 1))).map fun l =>
      (List.zipWith (encode (deg x.plan)) (checkRings x.plan) l).flatten
/-- The replies of Open and the blinds are there. -/
def TestsThere (f : Folds) : Prop :=
  if BySlot f then ∀ a ∈ f.by_slot.val, Check.OpenThere x.plan (Check.Slots.ofSlot f a) x.mem ∧
    (x.mem.points a.blinds.val).There ∧ (x.mem.points a.common.val).There
  else Check.OpenThere x.plan f x.mem ∧ ∀ w ∈ f.blinds :: f.further.val, (x.mem.points w.val).There
def verdict : Halts (Move Bytes) := do
  let x := if x.Prepares then { x with mem := drawn aes x.plan k .Blind x.rid x.mem } else x
  need (x.Prepares → x.claims.length = x.plan.folds.val.length ∧
    ∀ f ∈ x.plan.folds.val, x.plan.weighed.val + f.blocks.val.length ≤ x.done ∧ TestsThere x f)
  let out ← draws (((ranks x.plan).filter fun v => x.Prepares ∧ holder x.plan v ≠ x.me).mapM (toTarget k x))
  let kept ← draws (toTarget k x ((allTargets x.plan).idxOf x.me))
  pure (.ok out.flatten, { x with kept, claims := [], link := none, mem.stars := [] })
def message : Halts (Move Bytes) :=
  if ¬ x.On k then pure (.error .Order, x) else do
    let a ← if x.stage = .Prepared then pure (.ok (), x) else prepare x
    match a.1 with
    | .error e => pure (.error e, a.2)
    | .ok _ => do
      let b ← if x.done = rounds x.plan then verdict aes k a.2 else a.2.round k
      pure (b.1, { b.2 with stage := if x.done = rounds x.plan then .Verdict else .Sent
                            mem.points := fun w => if w ∈ dropsAt x.plan x.done then .none else b.2.mem.points w })
def send : Halts (Move Bytes) := ends <$> message aes k x

/-! ## Claims -/
/-- Keys on all sets are paired, and so are keys on a family of at most 2^22 sets. -/
def Pairs : Prop := (∀ k, Either k → Paired k) ∧ ∀ F k, FitOn F k → F.sets.val.length ≤ 2 ^ 22 → Paired k
/-- start, take and send follow this machine on all bytes, wherever it does not halt. -/
def Steps : Prop := Words64 → ∀ (X : Ext) aes, Aes X aes → Aligns X → ∀ k, Paired k →
  (∀ s q (held : Slice U8) P, Runnable P → q.body.val.length < 2 ^ 32 →
    run.Run.start k s q held P ⦃ o => Matches (fun a b => Runs a.1 b.1 ∧ Same a.2 b.2) o (start k s q (bytes held.val) P) ⦄) ∧
  ∀ r x e x', Runnable x.plan → Runs r x →
    (∀ reply : Slice U8, take aes k x (bytes reply.val) = .ok (e, x') →
      run.Run.take r k reply ⦃ o r' => Matches (fun _ _ => True) o e ∧ Runs r' x' ⦄) ∧
    ∀ e, send aes k x = .ok (e, x') → run.Run.send r k ⦃ o r' => Matches Same o e ∧ Runs r' x' ⦄

/-- settle, finish and stop follow the machine of Statement/Run on these plans too. -/
def Stops : Prop := Words64 → ∀ r x, Runnable x.plan → Runs r x →
  run.Run.settle r ⦃ o r' => Matches (fun _ _ => True) o x.settle.1 ∧ Runs r' x.settle.2 ⦄ ∧ run.Run.stop r ⦃ r' => Runs r' x.stop ⦄ ∧
  ∀ reply : Slice U8, run.Run.finish r reply ⦃ o r' =>
    Matches (fun a b => bytes a.val = b) o (x.finish (bytes reply.val)).1 ∧ Runs r' (x.finish (bytes reply.val)).2 ⦄

/-- So do the calls that give values or read the state. -/
def Serves : Prop := Words64 → ∀ r x, Runnable x.plan → Runs r x → GiftsOn r x ∧ TellsOn r x
/-- Plans under RunOk and FlowOk with no link and no guards keep these rules. -/
def Widens : Prop := ∀ P, RunOk P → P.link = none → P.seals = none → Runnable P ∧ (FlowOk P → Flows P)

/-- The states that a target reaches. -/
inductive Reached (aes : Cipher) : Party → Prop
  | start k s q (held : Slice U8) P x out : Paired k → Runnable P → Flows P → q.body.val.length < 2 ^ 32 →
      start k s q (bytes held.val) P = .ok (x, out) → Reached aes x
  | take x k (reply : Slice U8) a : Reached aes x → Paired k → take aes k x (bytes reply.val) = .ok a → Reached aes a.2
  | send x k a : Reached aes x → Paired k → send aes k x = .ok a → Reached aes a.2
  | settle x : Reached aes x → Reached aes x.settle.2
  | finish x (reply : Slice U8) : Reached aes x → Reached aes (x.finish (bytes reply.val)).2
  | stop x : Reached aes x → Reached aes x.stop
  | gift x x' : Reached aes x → Gift x x' → Reached aes x'
/-- **No panic.** In a state that is reached, take on any bytes and send find all that they read. So by Steps they return, if the streams
hold enough good strings (for pads of rounds and covers within a cap of 2^56 bytes). -/
def Safe : Prop := Words64 → ∀ (X : Ext) aes, Aes X aes → Aligns X → ∀ x, Reached aes x → Runnable x.plan ∧ (∃ r, Runs r x) ∧
  ∀ k, Paired k → send aes k x ≠ .error .missing ∧ ∀ reply : Slice U8, take aes k x (bytes reply.val) ≠ .error .missing

/-- A target joins a batch on a plan that is marked as covered and has parts, a ring with claims by slot and a ring with levels and one claim.
No later state is shown. -/
def Met : Prop := ∀ aes, ∃ x, Reached aes x ∧ Flows x.plan ∧ x.stage = .Joined ∧ x.plan.covered = true ∧ (∃ s ∈ x.plan.steps.val, s.unseen.val ≠ 0) ∧
  (∃ f ∈ x.plan.folds.val, BySlot f) ∧ ∃ f ∈ x.plan.folds.val, ¬ BySlot f ∧ f.blocks.val ≠ []

end Refine.SeedEngine.Batch.OnSlots
