import Refine.Seed.Proof.SessionTop.Machine.Sim

/-! # The parameters of a process in the code's game -/

noncomputable section
namespace Refine.Seed.SessionTop.Proof.Machine

open Aeneas Aeneas.Std varve Classical Finset Refine.Seed Refine.Seed.Session Refine.Seed.SessionTop
open _root_.Seed (through)
open _root_.Seed.Session (Plan Env Member Body Ctx Step Inbox Post Part Point Joins Dealing File dom members dealers missing
  nodes runOf pairs capsule streamTo sharing parts dealing checked receive said reopens share Whole column countedCtx
  echoCtx fileOf entries slices shownOf tableOf plain settle)
open Refine.Seed.Session.Proof
attribute [local irreducible] rising ofBlock toBlock List.ofFn lastingRing vec

variable {Pr : Type} [Fintype Pr] {st : setup.Setup} {G : Given Pr}

abbrev vkOf (y : CDraws st G) : Pr ⊕ Party → Vk := keysOf G y.2.1
/-- The calls of process π, read in the state μ. -/
abbrev HA (y : CDraws st G) (μ : Member (model st) (τ st G)) (π : Pr) : Calls :=
  callsOf (vkOf y) y.1.2 y.2.2 μ y.1.1 y.2.1 π
abbrev πA (y : CDraws st G) (π : Pr) : Process := proc G π (y.1.1.2.1 ((model st).party () (G.point π)))
def qA (y : CDraws st G) (μ : Member (model st) (τ st G)) (π : Pr) (nd : ℕ) : Plan (model st) (types st) :=
  plan (HA y μ π) (setupOf y) nd
abbrev eA (y : CDraws st G) (μ : Member (model st) (τ st G)) (π : Pr) : Env (model st) (types st) :=
  env (HA y μ π) st (πA y π)
abbrev qB (y : CDraws st G) : Plan (model st) (τ st G) := _root_.Seed.Session.Real.plan (w := secured y.1.1) (y.1.2.to _)
abbrev eB (y : CDraws st G) (π : Pr) (J : Joins (F := F) (τ st G)) : Env (model st) (τ st G) :=
  _root_.Seed.Session.Real.env (w := secured y.1.1) (y.1.2.to _) π J
/-- The context under which π reads in the state m. -/
abbrev ctxB (y : CDraws st G) (π : Pr) (m : Member (model st) (τ st G)) : Dig :=
  digestOf G (_root_.Seed.Session.context (qB y) (eB y π m.joins) m)

/-- Each join is a party's, and its keys bear their one name. -/
def Named (vk : Pr ⊕ Party → Vk) (J : Joins (F := F) (τ st G)) : Prop :=
  ∀ j, ∀ x ∈ J j, j ∈ (model st).committee () ∧ x.2 = nameOf st G vk (unname st G vk x.2)

/-- The calls read in the state μ serve for what the state m holds and reads. -/
structure Near (μ m : Member (model st) (τ st G)) : Prop where
  joins : 2 ≤ number m.last → μ.joins = m.joins
  counted : number m.last ≠ 3 → number m.last ≠ 4 → μ.counted = m.counted
  early : number m.last ≤ 4 → number μ.last < 7
  late : 7 ≤ number m.last → 7 ≤ number μ.last
  kept : number m.last = 10 → μ.table = m.table

end Refine.Seed.SessionTop.Proof.Machine
