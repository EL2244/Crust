import Refine.SeedEngine.Statement.Run
/-! # No reply makes a target read what is not there

The states that a target reaches from start, on any replies and keys, while its caller keeps its duties. -/
noncomputable section
namespace Refine.SeedEngine.Batch
open Aeneas Aeneas.Std Rust seed_engine Classical
open seed_engine.program hiding Ring Unit

/-- Wire w is drawn from the stream u, as pieces or as their second forms. -/
def DrawnFrom (P : Plan) (w : ℕ) (u : Use) : Prop :=
  ∃ G a, ((node P w).op = .Drawn G a ∨ (node P w).op = .Second G a) ∧ (region P G.val).stream = u
/-- Wire w stands after round r and stays. It is no blind, and no mask that a reply uses up. -/
def StandsBy (P : Plan) (w r : ℕ) : Prop := w < P.nodes.val.length ∧ (node P w).ready.val ≤ r ∧
  (∀ s ∈ P.steps.val, (s.out.isSome → s.mask.map (·.val) ≠ some w) ∧ ∀ a ∈ s.also.val, a.1.val ≠ w) ∧
  ∀ G a, (node P w).op = .Drawn G a ∨ (node P w).op = .Second G a → DrawnFrom P w .Source ∨ DrawnFrom P w .Mask
/-- The rules on the order of wires and places that Program keeps. -/
structure FlowOk (P : Plan) : Prop where
  weighed : 1 ≤ P.weighed.val ∧ P.weighed.val ≤ rounds P
  drawn : ∀ w < P.nodes.val.length, ∀ G a, (node P w).op = .Drawn G a → ∀ j < P.terms.n.val, (Knows P w j ↔ Owns (region P G.val).family j)
  shown : ∀ w < P.nodes.val.length, (node P w).op = .Shown → ∃ s ∈ P.steps.val,
    (s.out.map (·.val) = some w ∨ ∃ a ∈ s.also.val, a.2.val = w) ∧
    ∀ j < P.terms.n.val, Knows P w j → ∃ i, s.kind = .Input i ∧ i.val = j
  masks : ∀ p < P.steps.val.length, ∀ a ∈ (step P p).mask,
    (DrawnFrom P a.val .Mask ∨ (∃ b, (node P a.val).op = .Low b) ∧ (node P a.val).ready.val < (step P p).round.val) ∧ ∀ p' < P.steps.val.length, (step P p').mask = some a → p' = p
  also : (P.steps.val.flatMap fun s => s.mask.toList ++ s.also.val.map (·.1)).Nodup ∧
    ∀ s ∈ P.steps.val, ∀ a ∈ s.also.val, DrawnFrom P a.1.val .Mask
  forms : ∀ s ∈ P.steps.val, ∀ f ∈ s.form, s.round.val ≤ P.weighed.val ∧
    ∃ L ∈ P.lines.val, L.form = f ∧ L.dot = s.dot ∧ L.parts = s.parts ∧ s.inner = none
  lines : ∀ L ∈ P.lines.val, (∀ w ∈ reads L.form ++ nats (L.wire.toList ++ L.parts.val ++ L.dot.toList.flatMap fun d => [d.left.wire, d.right.wire]),
    StandsBy P w P.weighed.val) ∧
    ∀ u ∈ L.public, ∃ s ∈ P.steps.val, s.kind = .Open ∧ s.public = some u ∧ s.round.val ≤ P.weighed.val
  folds : ∀ f ∈ P.folds.val, (∀ a ∈ f.last, StandsBy P a.1.val 0) ∧ ∀ w ∈ f.blinds :: f.further.val, DrawnFrom P w.val .Blind
  link : ∀ l ∈ P.link, let r := l.after.val
    r + 4 ≤ P.weighed.val ∧ (step P (coinPlace P 0)).round.val = r + 1 ∧ (step P (coinPlace P 1)).round.val = r + 3 ∧
    (∀ i < P.ties.val.length, ∀ w ∈ sides P i, StandsBy P w r) ∧ ∀ d ∈ dealers P,
      (∀ w ∈ nuWires d, StandsBy P w 0 ∧ DrawnFrom P w .Source) ∧ (∀ w ∈ numberWires P d, StandsBy P w r) ∧
      (∀ w ∈ leafWires P d, StandsBy P w (r + 2)) ∧ (∀ w ∈ nuWires d ++ listMask P d :: listWire P d :: leafWires P d, Knows P w d.owner.val) ∧
      (∀ u ∈ d.sums.val, (step P u.gaps.val).round.val = r + 2) ∧ (step P d.list.val).round.val = r + 4

/-- One call of the caller that gives values, within its duties. -/
inductive Gift (x : Party) : Party → Prop
  | give w ring c d v : x.MayGive w ring c → IsVec (deg x.plan) (deg x.plan) ring c d v → v.There →
      (∀ h l, v = .two h l → h = heldBits x.plan w) → Gift x (x.give w v)
  | «show» p c d v : x.MayShow p c → IsVec (deg x.plan) 1 .Bit c d v → v.There → Gift x (x.show p v)
  | picks p (l : List U32) : x.MayPick p l.length → Gift x (x.show p (.lanes (nats l)))
  | enter w ring c d v : x.MayEnter w ring c → IsVec (deg x.plan) 1 ring c d v → v.There → Gift x (x.enter w v)
  | hand p ring c d v : x.MayHand p ring c → IsVec (deg x.plan) 1 ring c d v → v.There → Gift x (x.hand p v)
  | factors i (l : alloc.vec.Vec (alloc.vec.Vec U32)) : x.MayWeigh i (l.val.map (nats ·.val)) → Gift x (x.giveFactors i (l.val.map (nats ·.val)))
/-- The states that a target reaches. -/
inductive Reached (aes : Cipher) : Party → Prop
  | start k s q (held : Slice U8) P x out : Either k → RunOk P → FlowOk P → q.body.val.length < 2 ^ 32 →
      start k s q (bytes held.val) P = .ok (x, out) → Reached aes x
  | take x k (reply : Slice U8) a : Reached aes x → Either k → x.take aes k (bytes reply.val) = .ok a → Reached aes a.2
  | send x k a : Reached aes x → Either k → x.send aes k = .ok a → Reached aes a.2
  | settle x : Reached aes x → Reached aes x.settle.2
  | finish x (reply : Slice U8) : Reached aes x → Reached aes (x.finish (bytes reply.val)).2
  | stop x : Reached aes x → Reached aes x.stop
  | gift x x' : Reached aes x → Gift x x' → Reached aes x'

/-- **No panic.** In a state that is reached, take on any bytes and send find all that they read. So by TakesReplies and SendsMessages
they return, if the streams hold enough good strings (for pads of rounds, covers and weights of ties within a cap of 2^56 bytes). -/
def Safe : Prop := Words64 → ∀ (X : Ext) aes, Aes X aes → Aligns X → ∀ x, Reached aes x → RunOk x.plan ∧ (∃ r, Runs r x) ∧
  ∀ k, Either k → x.send aes k ≠ .error .missing ∧ ∀ reply : Slice U8, x.take aes k (bytes reply.val) ≠ .error .missing

end Refine.SeedEngine.Batch
