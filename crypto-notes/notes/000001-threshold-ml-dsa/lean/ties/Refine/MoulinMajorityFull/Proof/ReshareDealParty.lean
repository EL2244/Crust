import Refine.MoulinMajorityFull.Proof.CheckTests
import Refine.MoulinMajorityFull.Proof.DealAdd
import Refine.MoulinMajorityFull.Proof.DealTotals
import Refine.MoulinMajorityFull.Proof.Landed
import Refine.MoulinMajorityFull.Proof.LinkSendWait
import Refine.MoulinMajorityFull.Proof.MovedEntry
import Refine.MoulinMajorityFull.Proof.QuorumWeight
import MoulinMajority.Proof.Packed.SizeForms
open Common Moulin MoulinMajority.Check
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full MoulinMajority
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

structure DealFrame (H0 H : Here G) (k : ℕ) : Prop where
  (t : H.l.task = H0.l.task) (party : H.l.party = H0.l.party) (n : H.l.n = H0.l.n + k) (attempts : H.l.attempts = H0.l.attempts)
  (start : H.l.start = H0.l.start) (bare : H.bare = H0.bare) (keys : H.keys = H0.keys) (named : H.streams = H0.streams)
  (runs : H.runs = H0.runs) (seeds : H.seeds = H0.seeds) (sid : H.l.sid = H0.l.sid)

def dealAt (x0 : link.Link) (H0 : Here G) : ℕ → link.Link → Here G → Prop
  | 0, x, H => x = x0 ∧ H = H0
  | 1, x, H => LinkIs x H .early ∧ ShortLine x.line ∧ DealFrame H0 H 1 ∧ x.passed = x0.passed ∧ x.keys = x0.keys
  | 2, x, H => LinkIs x H .committed ∧ ShortLine x.line ∧ DealFrame H0 H 1 ∧ x.passed = x0.passed ∧ x.keys = x0.keys
  | _, x, H => LinkIs x H .committed ∧ ShortLine x.line ∧ DealFrame H0 H 2 ∧ x.passed = x0.passed ∧ x.keys = x0.keys

def dealPts (pts : dealt.Points) (H : Here G) : Prop := let t := H.l.task; let i := H.l.party; let o := H.own
  (i ∈ t.holders false →
    pts.plain.val.map fpLaws.val = (List.range (t.plan.count t false).1).map (fun k => (t.plan.points t i o false k).1) ∧
    pts.plain_q.val.map fqLaws.val = (List.range (t.plan.count t false).2).map (fun k => (t.plan.points t i o false k).2)) ∧
  (i ∈ t.holders true →
    pts.kept.val.map fpLaws.val = (List.range (t.plan.count t true).1).map (fun k => (t.plan.points t i o true k).1) ∧
    pts.kept_q.val.map fqLaws.val = (List.range (t.plan.count t true).2).map (fun k => (t.plan.points t i o true k).2)) ∧
  (i ∉ t.holders false → pts.plain.val = [] ∧ pts.plain_q.val = []) ∧ (i ∉ t.holders true → pts.kept.val = [] ∧ pts.kept_q.val = []) ∧
  (∀ y ∈ pts.plain.val, fpLaws.good y) ∧ (∀ y ∈ pts.plain_q.val, fqLaws.good y) ∧
  (∀ y ∈ pts.kept.val, fpLaws.good y) ∧ (∀ y ∈ pts.kept_q.val, fqLaws.good y)

def DealParts (H0 : Here G) (parts : secret.Secret (alloc.vec.Vec field.Fp) × secret.Secret (alloc.vec.Vec field.Fq)) : Prop :=
  let t := H0.l.task; let i := H0.l.party; let at0 : ℕ := if i ∈ t.holders true then G.point i else 0
  i ∈ t.dealers →
    Goods fpLaws parts.1.val ∧ parts.1.val.map fpLaws.val = totalsL ((G.point i : ℕ) : ZMod Moulin.P) t.width (dealCount t true Moulin.P)
      ((List.range (ceilDiv (t.plan.count t true).1 t.width)).map fun g => (H0.own.curve t i true at0 g).1) ∧
    Goods fqLaws parts.2.val ∧ parts.2.val.map fqLaws.val = totalsL ((G.point i : ℕ) : ZMod q) t.width (dealCount t true q)
      ((List.range (ceilDiv (t.plan.count t true).2 t.width)).map fun g => (H0.own.curve t i true at0 g).2)

omit X in
theorem linkIs_dropped {x : link.Link} {H : Here G} (h : LinkIs x H .early) :
    LinkIs { x with run_keys := alloc.vec.Vec.new U8 } H .committed := by
  refine ⟨h.group, h.place, h.keys, h.sid, h.digest, .inl (h.round_eq nofun), (fun e => absurd rfl e), (fun _ => ⟨rfl, h.early rfl⟩),
    (fun e => by cases e), (fun e => by cases e), ?_, (fun e => by cases e)⟩
  rw [h.mode]
  simp [modeOf]

omit X in
theorem party_tail_one (K : Kem) (y : Landing G) (H : Here G) (h1 : y.n = 1) (hs : H.seeds = []) (hk : H.l.task.slots = 0) :
    ((Here.takeTail K y).run H).run = pure (.ok ((y.r, y.lst), ({ H with
      l := { H.l with taken := (fit G.point H.l.task.parties H.l.task.f y.r.list).elim 0 fun z =>
        (List.range H.l.live).countP fun n => (z 0 n).1 = 1 }, streams := H.streams, received := H.l.received y.x,
      dither := fun c => ([] : List Pair).getD c 0, wide := H.wide, past := y.r :: H.past } : Here G))) := by
  have e22 : ∀ b : Bool, (1 = 22 ∧ b = true) ↔ False := by simp
  simp only [Here.takeTail, StateT.run_bind, StateT.run_get, lift, StateT.run_lift, h1, e22, if_false, if_true,
    ExceptT.run_pure, pure_bind, StateT.run_set, StateT.run_pure, hs, List.zipIdx_nil, List.mapM_nil, one_ne_zero,
    false_and, Task.receives, hk]

end Refine.MoulinMajorityFull
