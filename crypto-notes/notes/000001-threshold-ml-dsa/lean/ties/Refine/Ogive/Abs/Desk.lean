import Refine.Ogive.Statement.Desk
/-! # The coordinator, as the proofs read it -/
noncomputable section
namespace Refine.Ogive
open Classical Aeneas Aeneas.Std Result Rust ogive
open Common hiding fixed
variable [ogive.Ext]

structure IsKnown (τ : Terms) (x : coordinator.Known) (k : Known) : Prop where
  seen : IsSeen τ x.seen k.seen
  next : x.next.val = k.next ∧ k.next ≤ k.seen.J
  counter : x.counter.val = k.counter ∧ k.counter ≤ k.seen.kits
  taken : Same x.taken k.taken ∧ (k.taken = [] ∨ k.taken.length = 128)
structure IsOpened (x : coordinator.Opened) (a : Opened) : Prop where
  names : bytes x.pool.val = a.pool ∧ x.j.val = a.j ∧ bytes x.ct.val = a.ct
  w : IsImage x.w.val a.w
structure IsDesk (x : coordinator.Coordinator) (c : Coordinator) : Prop where
  g : IsGroup x.g c.g
  set : x.set.val = c.set ∧ c.g.τ.Serves c.set
  places : nats x.places.val = c.places
  pools : List.Forall₂ (IsKnown c.g.τ) x.pools.val c.pools
  free : List.Forall₂ IsOpened x.free.val c.free
  named : x.named.val.map (bytes ·.val) = c.named ∧ c.pools.length ≤ c.named.length
structure IsStocking (x : coordinator.Stocking) (s : Stocking) : Prop where
  names : bytes x.pid.val = s.pid ∧ x.first.val = s.first ∧ x.count.val = s.count ∧ x.links = s.links ∧ Same x.cms s.cms ∧
    Same x.sums s.sums ∧ Same x.taken s.taken
  count : 1 ≤ s.count ∧ s.count ≤ 64 ∧ s.first + s.count ≤ 4096
  links : s.links = true → s.form ≠ .three
  fresh : s.cms = [] → s.sums = [] ∧ s.taken = []
  filled : s.cms ≠ [] → s.cms.length = 64 * (if s.form = .three then 3 else 4) ∧ s.sums.length < 2 ^ 20 ∧
    (s.links = true → s.taken.length = 128)
end Refine.Ogive
