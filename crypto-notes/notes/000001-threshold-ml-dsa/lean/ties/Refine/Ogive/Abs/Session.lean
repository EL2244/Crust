import Refine.Ogive.Abs.Desk
import Refine.Ogive.Proof.Lists.Pick
import Refine.Ogive.Statement.Session
/-! # A list at the coordinator, as the proofs read it -/
noncomputable section
namespace Refine.Ogive
open Classical Aeneas Aeneas.Std Result Rust ogive
open Common hiding fixed
variable [ogive.Ext] (τ : Terms)

def awaits : session.Awaits → Awaits | .List => .list | .Test => .test | .Call => .call
structure IsPlace (x : session.Place) (p : Place) : Prop where
  (k : x.k.val = p.k) (pick : IsPick τ x.pick p.pick) (shift : IsShift x.shift.val p.shift)
structure IsSession (x : session.Session) (s : Session) : Prop where
  names : bytes x.gid.val = s.gid ∧ bytes x.pool.val = s.pool ∧ bytes x.mu.val = s.mu ∧ bytes x.d1.val = s.d1
  text : Same x.ctx s.ctx ∧ Same x.msg s.msg ∧ Same x.coin s.coin
  plan : plan x.plan = s.plan ∧ s.plan.slots ≤ 8
  awaits : awaits x.awaits = s.awaits
  attempts : List.Forall₂ IsOpened x.attempts.val s.attempts ∧ s.attempts.length ≤ 64
  done : x.done.val = s.done ∧ s.done ≤ s.attempts.length
  stage : List.Forall₂ (IsPlace τ) x.stage.val s.stage ∧ s.stage.length ≤ 64 ∧ ∀ p ∈ s.stage, p.k < s.attempts.length
  called : x.called.val = s.called ∧ (s.awaits = .call → s.called < s.stage.length)
  digests : x.digests.val.map (bytes ·.val) = s.digests ∧ s.digests.length = 3
  taken : Same x.taken s.taken ∧ (τ.form ≠ .three → s.taken.length = 128)
end Refine.Ogive
