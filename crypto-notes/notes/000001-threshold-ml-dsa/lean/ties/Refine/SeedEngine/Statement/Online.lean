import Refine.SeedEngine.Statement.After
/-! # The rounds of a run

Algorithms 2 and 7 in a run, where the Verdict of a check ends the message and the reply of its round, but for the tags of guards. -/
noncomputable section
namespace Refine.SeedEngine.Batch
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Classical Function
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (read)

/-- The bytes of the own lists of the next round. -/
def ownSize (x : Party) : ℕ := ((places x.plan (x.done + 1)).map fun p => ownBytes (step x.plan p) x.me).sum
/-- Between two calls. A run has no Join and no end of its own. -/
def Settled (x : Online) : Prop := x.plan.run = true ∧ x.stage ≠ .Joined ∧ x.stage ≠ .Verdict ∧
  (x.stage = .Sent → x.done < rounds x.plan ∧ x.lists.length = ownSize x.toParty)

namespace Online
variable (aes : Cipher) (k : keys.Keys) (x : Online)
/-- Step 6 of Algorithm 2, the test of a Verdict, and the levels of the round. The sums of the Verdict stay out of the chain. -/
def taken (reply : Bytes) : Halts (Move Unit) :=
  let r := x.done + 1
  if reply.length ≠ repliedTo x.plan r x.me + tailBytes x.plan r then pure (.error .Malformed, x)
  else if ∃ i < (places x.plan r).length, x.openedAt reply i = none then pure (.error .Malformed, { x with mem := x.afterReply reply })
  else
    let t := oracle "seed-engine/chain" (le 2 r ++ x.g ++ rebuilt x.plan r x.me reply x.lists)
    let a := judged { x with mem := x.afterReply reply, g := read t 0 64, done := r } r reply
    if a.1 ≠ .ok () then pure a else do
      let b ← a.2.fold r t 64
      pure (if b.1 then .ok () else .error .Test, { a.2 with pending := b.2.1, coins := some (t, b.2.2) })
def takenTagged (reply : Bytes) : Halts (Move Unit) :=
  match x.untagged (repliedTo x.plan (x.done + 1) x.me + tailBytes x.plan (x.done + 1)) reply with
  | .error e => pure (.error e, x)
  | .ok b => x.taken b
def take (reply : Bytes) : Halts (Move Unit) := (fun a => ends (a.1, { a.2 with stage := .Ready })) <$>
  if x.On k ∧ x.stage = .Sent then x.takenTagged reply else pure (.error .Order, x)
def settle : Move Unit := ends (if x.stage = .Ready then (.ok (), { x with toParty := x.form }) else (.error .Order, x))
/-- The steps before a message. -/
def ready : Halts (Move Unit) :=
  if x.stage ≠ .Ready then pure (.error .Order, x) else
  let y : Online := { x with toParty := x.form }
  if y.waiting[y.done]! ≠ [] ∨ ¬ y.Complete then pure (.error .Order, y) else do
    let z ← y.prepare
    pure (.ok (), { z with stage := .Prepared })
/-- The places of the next round, then the Verdict of a check that ends in it, and the seal on both. -/
def round : Halts (Move Bytes) := do
  let b ← x.toParty.round k
  match b.1 with
  | .error e => pure (.error e, x)
  | .ok out => do
    let c ← tail aes k { x with toParty := b.2 }
    let d := c.2.toParty.seal k (out ++ c.1)
    pure (.ok d.1, { c.2 with toParty := { d.2 with stage := .Sent } })
def message : Halts (Move Bytes) :=
  if ¬ x.On k ∨ x.done = rounds x.plan then pure (.error .Order, x) else
    (if x.stage = .Prepared then pure (.ok (), x) else x.ready) >>= fun a => match a.1 with
      | .error e => pure (.error e, a.2)
      | .ok _ => a.2.round aes k
def send : Halts (Move Bytes) := ends <$> x.message aes k
def give (w : ℕ) (v : Vec) : Online := { x with toParty := x.toParty.give w v }
def «show» (p : ℕ) (v : Vec) : Online := { x with toParty := x.toParty.show p v }
end Online

/-- A run starts settled and stays so when it grows. This is a fact on the machine and reads no code. -/
def StaysSettled : Prop := ∀ aes k P, (∀ id names x, Online.start aes k id names P = .ok x → Settled x) ∧
  ∀ x, Settled x → Settled (x.grow aes k P).2

/-- take reads all bytes and send gives the message as the machine does, wherever it does not halt. finish refuses a run. -/
def RunsRounds : Prop := Words64 → ∀ (X : Ext) aes, Aes X aes → Aligns X → ∀ k r x, Either k → Running x.plan → Drives r x → Settled x →
  (∀ (reply : Slice U8) a, x.take k (bytes reply.val) = .ok a →
    run.Run.take r k reply ⦃ o r' => Matches Done o a.1 ∧ Drives r' a.2 ∧ Settled a.2 ⦄) ∧
  (∀ a, x.send aes k = .ok a → run.Run.send r k ⦃ o r' => Matches Same o a.1 ∧ Drives r' a.2 ∧ Settled a.2 ⦄) ∧
  run.Run.settle r ⦃ o r' => Matches Done o x.settle.1 ∧ Drives r' x.settle.2 ∧ Settled x.settle.2 ⦄ ∧
  run.Run.stop r ⦃ r' => Drives r' x.stop ∧ Settled x.stop ⦄ ∧
  ∀ reply, run.Run.finish r reply ⦃ o r' => o = .Err .Order ∧ Drives r' x.stop ⦄

/-- The calls that give values return if the caller keeps its duties, and the calls that read the state give it, as in a batch. Not
claimed in a run: fits, waits_for_verdict, slot_factor, weights, give_factors, the calls known, private, enter and hand, and the calls
on values modulo 2^n and the primes of 49 bits. -/
def ServesCaller : Prop := Words64 → ∀ r x, Drives r x → ∀ i : Usize, let P := x.plan; let m := deg P
  (∀ c, (∀ l : alloc.vec.Vec U64,
      (x.MayGive i.val .Bit c → l.val.length = m * ((c + 63) / 64) →
        run.Run.give_bits r i l ⦃ r' => Drives r' (x.give i.val (.k (lanesOf m m c l.val))) ⦄) ∧
      (l.val.length = (c + 63) / 64 → x.MayShow i.val c →
        run.Run.give_public r i l ⦃ r' => Drives r' (x.show i.val (.k (lanesOf m 1 c l.val))) ⦄)) ∧
    (∀ l : alloc.vec.Vec U32, l.val.length = c → Red l.val → x.MayGive i.val .Residue c →
      run.Run.give_residues r i l ⦃ r' => Drives r' (x.give i.val (.q (l.val.map res))) ⦄) ∧
    (∀ l : alloc.vec.Vec U32, l.val.length = c →
      (x.MayGive i.val .Short c → RedS l.val → run.Run.give_residues r i l ⦃ r' => Drives r' (x.give i.val (.ten (l.val.map resS))) ⦄) ∧
      (x.MayPick i.val c → run.Run.give_picks r i l ⦃ r' => Drives r' (x.show i.val (.lanes (nats l.val))) ⦄)) ∧
    (∀ l : alloc.vec.Vec fp.P, l.val.length = c → RedPs l.val → x.MayGive i.val .P26 c →
      run.Run.give_p r i l ⦃ r' => Drives r' (x.give i.val (.p26 (elsP l.val))) ⦄) ∧
    (∀ l : alloc.vec.Vec k.K, l.val.length = c → x.MayGive i.val .K c →
      run.Run.give_k r i l ⦃ r' => Drives r' (x.give i.val (.k (elsK l.val))) ⦄) ∧
    ∀ l : alloc.vec.Vec fq.F, l.val.length = c → RedF l.val → x.MayGive i.val .F c →
      run.Run.give_f r i l ⦃ r' => Drives r' (x.give i.val (.f (elsF l.val))) ⦄) ∧
  run.Run.impl.rid r ⦃ d => bytes d.val = x.rid ⦄ ∧ run.Run.impl.plan r ⦃ p => p = P ⦄ ∧ run.Run.impl.done r ⦃ d => d.val = x.done ⦄ ∧
  (i.val < P.nodes.val.length → let n := node P i.val
    run.Run.bits r i ⦃ AsBits m m n.ring n.count.val (x.mem.points i.val) ⦄ ∧ run.Run.residues r i ⦃ AsResidues (x.mem.points i.val) ⦄ ∧
    run.Run.k r i ⦃ AsK n.ring (x.mem.points i.val) ⦄ ∧ run.Run.f r i ⦃ AsF (x.mem.points i.val) ⦄ ∧
    run.Run.p r i ⦃ AsP (x.mem.points i.val) ⦄) ∧
  (i.val < P.publics.val.length →
    run.Run.public_bits r i ⦃ AsBits m 1 (shown P i.val).ring (shown P i.val).count.val (x.mem.publics i.val) ⦄ ∧
    run.Run.public_residues r i ⦃ AsResidues (x.mem.publics i.val) ⦄)

end Refine.SeedEngine.Batch
