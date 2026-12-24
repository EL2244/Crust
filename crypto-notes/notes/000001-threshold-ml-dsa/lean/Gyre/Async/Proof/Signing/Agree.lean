import Gyre.Async.Proof.Model.BasicAct
import Gyre.Async.Proof.Model.DealingInv
import Gyre.Async.Statement.Game.Values
open Common
noncomputable section
namespace Gyre.Async.Base
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Classical
variable {L : Type} [Field L] [Algebra Fq L]
variable {σ σf : State ℕ (V L)}

section Acts
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P] {c : Ctx K A P}
variable {au : P → Signed P A → Bool} {x : Proc P A} {r : Res P A} {s : Sid P A} {st : Step} {pub : Pub P A} {y : ℕ × Share A}
omit [CommRing A] [DecidableEq A] [DecidableEq P] in
theorem had_add {σ : State P A} {pid : ℕ} (hx : σ.running pid = some x) {z : Fact P A} (hz : z ∈ r.facts) :
    (σ.add pid x r).Had z := by
  obtain ⟨h1, -⟩ := Option.filter_eq_some_iff.1 hx
  obtain ⟨h2, -⟩ := List.getElem?_eq_some_iff.1 h1
  exact ⟨_, List.mem_set h2 _, List.mem_append_left _ hz⟩
theorem used_of_act {b : Local P A}
    (hb : b = .arith (.toKings s st) ∨ b = .arith (.showPts s st) ∨ b = .arith (.part s st))
    (hr : c.act .none au x b = some r) (hl : c.live x s = some y) (hg : c.gate .none x s st 1 = some pub) :
    .used s st 1 pub ∈ r.facts := by
  rcases hb with rfl | rfl | rfl <;>
    simp only [Ctx.act, Ctx.actCalc, Ctx.actToKings, Ctx.actShowPts, Ctx.actPart, hl, hg, Option.bind_some,
      Option.ite_none_right_eq_some, Option.some.injEq] at hr <;>
    obtain ⟨-, rfl⟩ := hr <;> exact List.mem_cons_self ..
theorem proved_of_act (hr : c.act .none au x (.arith (.check s st)) = some r) (hl : c.live x s = some y)
    (hm : c.mulOn .none x s st 1 = some pub) : ∃ pf, .proved s st 1 y.1 pf ∈ r.facts := by
  simp only [Ctx.act, Ctx.actCalc, Ctx.actCheck, hl, hm, Option.bind_some, Option.bind_eq_some_iff,
    Option.ite_none_right_eq_some, Option.some.injEq] at hr
  obtain ⟨dg, -, -, rfl⟩ := hr
  exact ⟨_, List.mem_cons_self ..⟩
theorem pre_of_mul (hm : c.modeOn .none s pub st = .mul) : ∃ k, st = .pre k := by
  cases st <;> first | exact ⟨_, rfl⟩ | cases hm
omit [CommRing A] in
theorem heldDigest_some {dg : Digest P A} (h : x.heldDigest s st = some dg) :
    .digestHeld dg ∈ x.mem ∧ dg.sid = s ∧ dg.st = st := by
  obtain ⟨z, hz, e⟩ := List.exists_of_findSome?_eq_some h
  split at e
  · simp only [Option.ite_none_right_eq_some, Option.some.injEq] at e
    obtain ⟨k, rfl⟩ := e
    exact ⟨hz, k⟩
  · cases e
theorem position_facts {σ : State P A} (hI : Dealing.Inv c σ) (hx : x ∈ σ.procs) (hl : c.live x s = some y) :
    y.1 ∈ s.members ∧ c.honest s y.1 = true := by
  obtain ⟨h1, -, -, h2, -⟩ := hI.facts x hx _ (Basic.live_some hl).2
  refine ⟨List.mem_filter.2 ⟨Dealing.party_position h1, by rw [h2]; rfl⟩, ?_⟩
  simp only [Ctx.honest, h1, Option.any_some, hI.honest x hx, Bool.not_false]
end Acts

end Gyre.Async.Base
