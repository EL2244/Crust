import Refine.StatelessKeygen.Statement.Coordinator
import Refine.StatelessKeygen.Statement.Honest
import Refine.StatelessKeygen.Statement.RoundTrip
/-! # A reply is kept under its own party and request alone

Filed joins the answer of a party in the specification to the calls of the coordinator. Anyone can form the digest that a reply
names, so it guards against a slip in filing and, with Unrepeated, against a repeat within one start, and not against a forger.
Unrepeated says that the messages of two calls since one start differ, short of a collision of stamps, so that an answer to an
earlier one is an answer to other bytes. Two starts on one purpose and the same fresh bytes give the same stamps, and no claim joins the outcome
of a delivery at a party to the coordinator. -/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless keygen.coordinator
open Refine.Stateless (str8 Words64)

/-- The states after m calls of take. -/
inductive Takes [Outside] (c : Coordinator) : ℕ → Coordinator → Prop
  | zero : Takes c 0 c
  | more {m d j y d'} : Takes c m d → Coordinator.take d j y = ok d' → Takes c (m + 1) d'
/-- After requests and any calls of take, the coordinator takes the bytes b as the reply to its request x. If another party gave them,
on any request, or any party on other bytes than x, no reply changes, or G' has one value on two named inputs. If the asked party gave them on x, with the sizes that readers
give, they are kept. -/
def Filed : Prop := Words64 → ∀ [Outside] (E : Setting), Laws E.toCalls → ∀ n c l c' m d d' (b : alloc.vec.Vec U8) (p : Party),
  n + 1 + m < 2 ^ 20 → Steered n c → Coordinator.requests c = ok (l, c') → bytes c'.pi.val = E.π → Takes c' m d → ∀ x ∈ l.val,
  Coordinator.take d x.1 (.Ok b) = ok d' → let before := d.replies.val.map (·.map toReply); let after := d'.replies.val.map (·.map toReply)
  (∀ rq, (E.answer p rq).1 = .ok (bytes b.val) → p.disk.me < 4 → p.disk.me ≠ x.1.val ∨ rq ≠ bytes x.2.val → after = before ∨
    E.Collide "keygen-answers" (E.π ++ n4 p.disk.me ++ str8 rq) (E.π ++ n4 x.1.val ++ str8 (bytes x.2.val))) ∧
  ∀ r z, Request.read (bytes x.2.val) = some r → (E.request p r).1 = .ok z → z.Whole →
    (E.answer p (bytes x.2.val)).1 = .ok (bytes b.val) → p.disk.me = x.1.val → after = before.set x.1.val (some z)

/-- One call of requests or of deliveries, with its messages. -/
def Posts [Outside] (c : Coordinator) (l : alloc.vec.Vec (Usize × alloc.vec.Vec U8)) (c' : Coordinator) : Prop :=
  Coordinator.requests c = ok (l, c') ∨ ending.Coordinator.deliveries c = ok (l, c')
/-- The states after m more calls of any kind, with no restart. -/
inductive Later [Outside] (c : Coordinator) : ℕ → Coordinator → Prop
  | zero : Later c 0 c
  | sends {m d l d'} : Later c m d → Posts d l d' → Later c (m + 1) d'
  | take {m d j y d'} : Later c m d → Coordinator.take d j y = ok d' → Later c (m + 1) d'
  | delivered {m d j v y d'} : Later c m d → ending.Coordinator.delivered d j v y = ok d' → Later c (m + 1) d'
  | resume {m d b d'} : Later c m d → Coordinator.resume d = ok (b, d') → Later c (m + 1) d'
  | repair {m d j b d'} : Later c m d → ending.Coordinator.repair d j = ok (b, d') → Later c (m + 1) d'
/-- A message of one call and a message of a later call differ, or F under the fresh bytes gives one stamp at two numbers. -/
def Unrepeated : Prop := Words64 → ∀ [Outside] (C : Calls), Laws C → ∀ n c l c' m d k d', n + 1 + m < 2 ^ 20 → Steered n c →
  Posts c l c' → Later c' m d → Posts d k d' → ∀ x ∈ l.val, ∀ y ∈ k.val, bytes x.2.val ≠ bytes y.2.val ∨ ∃ i j, i < j ∧ j < 2 ^ 23 ∧
    C.stamp (bytes c.stamps.fresh.val) (bytes c.pi.val) i = C.stamp (bytes c.stamps.fresh.val) (bytes c.pi.val) j

end Refine.StatelessKeygen
