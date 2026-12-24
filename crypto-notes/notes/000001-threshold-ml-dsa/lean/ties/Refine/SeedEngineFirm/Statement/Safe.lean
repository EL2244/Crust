import Refine.SeedEngineFirm.Statement.Pour
/-! # No reply makes a party of a firm batch or run read what is not there

The states that a party reaches from a start, on any replies and keys, while its caller keeps its duties. -/
noncomputable section
namespace Refine.SeedEngineFirm
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch
open seed_engine.program hiding Ring Unit
open Common (Bytes)

namespace Member
/-- The caller has given the public vectors that lines read and that stand by now, as values and not as lanes. -/
def Supplied (x : Member) : Prop := ∀ L ∈ x.plan.lines.val, ∀ u ∈ L.public,
  (shown x.plan u.val).given → (shown x.plan u.val).ready.val ≤ x.done →
    (x.mem.publics u.val).There ∧ ∀ l, x.mem.publics u.val ≠ .lanes l
/-- The states that a party reaches. An audit is filled from any memory that the code holds. -/
inductive Reached (aes : Cipher) : Member → Prop
  | start k c s q (held : Slice U8) P (coins : Array U8 64#usize) x out : Either k → FirmOk P → Manned P.terms c →
      q.body.val.length < 2 ^ 32 → start aes k c s q (bytes held.val) P (bytes coins.val) = .ok (x, out) → Reached aes x
  | «open» k (id coins : Array U8 64#usize) (names : Slice (Array U8 64#usize)) P x : Either k → FirmOk P →
      Member.open aes k (bytes id.val) (names.val.map (bytes ·.val)) P (bytes coins.val) = .ok x → Reached aes x
  | grow x k P : Reached aes x → Either k → FirmOk P → Reached aes (x.grow aes k P).2
  | take x k (reply : Slice U8) a : Reached aes x → Either k → x.take aes k (bytes reply.val) = .ok a → Reached aes a.2
  | send x k a : Reached aes x → Either k → x.send aes k = .ok a → Reached aes a.2
  | finish x (reply : Slice U8) a : Reached aes x → x.finish (bytes reply.val) = .ok a → Reached aes a.2
  | settle x : Reached aes x → Reached aes x.settle.2
  | stop x : Reached aes x → Reached aes x.stop
  | close x : Reached aes x → Reached aes x.close
  | openBatch x : Reached aes x → Reached aes x.openBatch.2
  | gift x y : Reached aes x → Gift x.toParty y → Reached aes (x.on y)
  | pour x t j Q s u : Reached aes x → Stands Q s u → Alike Q x.plan t → Reached aes (x.pour t j u).2
end Member

/-- **No panic.** In a state that is reached, take and finish on any bytes find all that they read, and so does send if the caller has given, as values, the
public vectors that lines read and that stand by then (Supplied). So by TakesFirm, SendsFirm and
EndsFirm they return, if the streams of coins hold enough good strings. -/
def SafeFirm : Prop := Words64 → ∀ (X : Ext) aes, Aes X aes → Aligns X → ∀ x, Member.Reached aes x → FirmOk x.plan ∧ (∃ r, Acts r x) ∧
  (∀ reply : Slice U8, ∃ a, x.finish (bytes reply.val) = .ok a) ∧ ∀ k, Either k → (x.Supplied → x.send aes k ≠ .error .missing) ∧
    ∀ reply : Slice U8, x.take aes k (bytes reply.val) ≠ .error .missing

/-- **The rules of the phases,** as facts on the machine. An entry is revealed only after a root was taken and only once. Outside Joining and
Working take refuses with no change, and outside these two and Locked so does send. From Working take leads to Locked only in a batch that passes its tally. An opening leads to Dead, erases the key of salts and is refused in Locked and Ready. -/
def Phases : Prop := ∀ aes k (x : Member),
  (∀ b y, x.reveal = (.ok b, y) → (∃ p ∈ x.tally, p.root.isSome ∧ p.entry = b) ∧ y.reveal.1 = .error .Order) ∧
  (x.now ≠ .Joining → x.now ≠ .Working → (∀ b, x.take aes k b = .ok (.error .Order, x)) ∧
    (x.now ≠ .Locked → x.send aes k = .ok (.error .Order, x))) ∧
  (∀ b a, x.now = .Working → x.take aes k b = .ok a → a.2.now = .Locked →
    x.plan.run = false ∧ ∃ c, revealIn x.plan (x.done + 1) = some c ∧ a.2.passed[c]? = some true) ∧
  (x.openBatch.1 = .ok () → x.openBatch.2.now = .Dead ∧ x.openBatch.2.key = Member.noKey ∧ x.now ≠ .Locked ∧ x.now ≠ .Ready)

end Refine.SeedEngineFirm
