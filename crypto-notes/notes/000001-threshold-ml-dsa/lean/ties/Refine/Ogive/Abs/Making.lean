import Refine.Ogive.Statement.Making
import Refine.Ogive.Proof.Circuit.Base
/-! # The runs of a pool, as the proofs read them -/
noncomputable section
namespace Refine.Ogive
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed part
open Fips204 (part)
open Refine.Mldsa (Gives read)
variable [ogive.Ext]

structure IsOrder (x : making.Order) (o : Order) : Prop where
  (form : form x.form = o.form) (gid : bytes x.gid.val = o.gid) (set : x.set.val = o.set) (J : x.attempts.val = o.J)
  (kits : x.kits.val = o.kits)
/-- x holds r, for J kits of the row ρ, with the layers below s settled. The own bytes of a round are short. -/
structure IsRun (ρ : Row) (J s : ℕ) (x : making.Run) (r : Run) : Prop where
  pid : bytes x.pid.val = r.pid
  links : List.Forall₂ IsLink x.links.val r.links ∧ r.links.length = 2 ∧ ∀ G ∈ r.links, G.form = .three
  wires : IsWires ρ x.wires r.wires s ∧ r.wires.J = J
  seen : x.seen.val.map (bytes ·.val) = r.seen
  last : owned x.last.val = r.last
  chains : owned x.chains.val = r.chains ∧ ∀ c ∈ r.chains, c.length ≤ 384
  pairs : owned x.pairs.val = r.pairs ∧ ∀ c ∈ r.pairs, c.length ≤ 96
/-- The fields of a party's run but for the part from Derive on. -/
structure IsHead (x : making.Making) (m : Making) : Prop where
  fit : m.τ.Fit
  order : IsOrder x.order m.order ∧ m.order.form = m.τ.form ∧ m.order.Fits m.τ ∧ m.order.kits ≤ 4096
  i : x.i.val = m.i
  places : nats x.places.val = m.places ∧ m.places = m.τ.places m.order.set ∧ x.at.val = m.p ∧ m.places[m.p]? = some m.i
  round : x.round.val = m.round ∧ m.round ≤ 4096
  fresh : bytes x.fresh.val = m.fresh
  digests : Same x.digests m.digests ∧ (2 ≤ m.round → m.digests.length = 384)
def IsMaking (x : making.Making) (m : Making) : Prop := IsHead x m ∧ match x.run, m.run with
  | none, none => m.round = 1 ∨ m.round = 2 ∧ m.τ.form = .three
  | some u, some r => let n := m.τ.row.program.layers
      m.τ.form = .three ∧ 3 ≤ m.round ∧ m.round ≤ n + 5 ∧ IsRun m.τ.row m.order.kits (min (m.round - 2) (n + 1)) u r ∧
      (m.round = n + 4 → ∀ c ∈ r.pairs, c.length = 96)
  | _, _ => False
structure IsRelay (x : relay.PoolRelay) (y : PoolRelay) : Prop where
  fit : y.τ.Fit
  order : IsOrder x.order y.order ∧ y.order.form = y.τ.form ∧ y.order.Fits y.τ ∧ y.order.kits ≤ 4096
  places : nats x.places.val = y.places ∧ y.places = y.τ.places y.order.set
  lens : x.lens.val.map (nats ·.val) = y.lens.map (fun l => [l.1, l.2.1, l.2.2]) ∧
    y.lens = if y.τ.form = .three then PoolRelay.lengths y.τ.row y.order.kits else [(0, 0, 48)]
  round : x.round.val = y.round ∧ y.round ≤ y.lens.length
  digests : Same x.digests y.digests ∧ (y.τ.form = .three → 1 ≤ y.round → y.digests.length = 384)
  pid : bytes x.pid.val = y.pid
end Refine.Ogive
