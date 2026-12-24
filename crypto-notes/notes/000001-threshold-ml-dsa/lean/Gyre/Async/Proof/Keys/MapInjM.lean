import Gyre.Async.Proof.Keys.MapInjStage
import Gyre.Async.Proof.Keys.MapMStep
open Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Coupling
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Gyre.Async.Whole Gyre.Async.Hiding Classical Gyre.Async.Game
open Gyre.Async.Fallback (dealtOf pubM dealsM)
variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L} {E : Env L} {ω ω₂ : Ω I} {a : Foe L} {n : ℕ}
variable {s : Sd L} {pub : Pub ℕ (V L)} {k j : ℕ} {pf : Proof ℕ (V L)}

attribute [local irreducible] Setup.game
variable (h : Twins E a n ω ω₂)
include h
theorem Twins.shapes : (E.c ω).shapes = (E.c ω₂).shapes := h.same Ctx.shapes
theorem Twins.mulAt (hp : pubM (realAt E ω a n).st s k = some pub) : MulAt E ω (realAt E ω a n).st s k pub :=
  Coupling.mulAt h.fit (inside h.fit n) h.fine.luck (pubM_had hp)
theorem Twins.len : E.len ω s pub k = E.len ω₂ s pub k := by
  rw [Env.len, Env.len, h.shapeOn, h.same Ctx.circ]
theorem Twins.zerosOf (hl : ListAt E ω (realAt E ω a n).st s k pub) : E.zerosOf ω (E.oneAt a n ω) s pub k = E.zerosOf ω₂ (E.oneAt a n ω₂) s pub k := by
  simp only [Env.zerosOf, h.len, h.list₁ hl, h.list' hl, h.shapes, h.same Ctx.mulCols, h.same ZerosMoved]
theorem Twins.musOf (hl : ListAt E ω (realAt E ω a n).st s k pub) : E.musOf ω (E.oneAt a n ω) s pub k j pf = E.musOf ω₂ (E.oneAt a n ω₂) s pub k j pf := by
  simp only [Env.musOf, h.len, h.list₁ hl, h.list' hl, h.zerosOf hl, h.shapes, h.same Ctx.mulCols, h.same ZerosMoved,
    h.same Ctx.mulMasks, h.same Ctx.weight, h.same Ctx.circ]
theorem Twins.mmask (hp : pubM (realAt E ω a n).st s k = some pub) (hf : proofM E (realAt E ω a n).st s k j = some pf) :
    E.mmask ω (E.oneAt a n ω) s pub k j pf = E.mmask ω₂ (E.oneAt a n ω₂) s pub k j pf := by
  have hm := h.mulAt hp
  have hl := hm.toListAt
  have hD := hl.held.held
  funext u
  rw [Env.mmask, Env.mmask]
  by_cases hj : (E.c ω).honest s j
  · have hj₂ : (E.c ω₂).honest s j := h.same Ctx.honest ▸ hj
    rw [if_pos hj, if_pos hj₂]
    have ends {e : ℕ} (he : e < 2) :
        ((E.c ω).mulForms s ((E.c ω).shapes .none s pub.deals) pub (.pre k) j pf e).ev ((E.c ω).wires .none s pub ((E.c ω).truePt s j)) =
        ((E.c ω₂).mulForms s ((E.c ω₂).shapes .none s pub.deals) pub (.pre k) j pf e).ev
          ((E.c ω₂).wires .none s pub ((E.c ω₂).truePt s j)) := by
      rw [← honest_ends_two h.fit h.fine hp hf hj e he, ← honest_ends_two h.fit h.fine₂ (h.alike.pubM ▸ hp)
        (h.alike.proofM ▸ hf) hj₂ e he, h.wires hm.all, h.shapes, h.same Ctx.mulForms]
    have hl₂ := (h.symm.mulAt (h.alike.pubM ▸ hp)).toListAt
    have r1 : OnAttempts E s (.first ((E.c ω).shapes .none s pub.deals)) ((E.c ω).wires .none s pub ((E.c ω).truePt s j))
        ((E.c ω₂).wires .none s pub ((E.c ω₂).truePt s j)) := by
      have t1 := hl.attempts_real j
      have t2 := hl₂.attempts_real j
      have t3 : OnAttempts E s ((E.c ω).shapeOn .none s pub) (E.real ω s pub.deal j) (E.real ω₂ s pub.deal j) :=
        onAttempts fun w hw => h.real hD j (hl.shape ▸ hw)
      rw [← h.shapeOn] at t2
      exact ⟨fun v hv => (t1.1 v hv).trans ((t3.1 v hv).trans (t2.1 v hv).symm),
        fun i => (t1.2 i).trans ((t3.2 i).trans (t2.2 i).symm)⟩
    have r2 : OnAttempts E s (.first ((E.c ω).shapes .none s pub.deals)) (E.sim ω (E.oneAt a n ω) s pub.deal j) (E.sim ω₂ (E.oneAt a n ω₂) s pub.deal j) :=
      onAttempts fun w hw => h.sim hD j (hl.shape ▸ hw)
    simp only [map_smul, ends (show 0 < 2 by omega), ends (show 1 < 2 by omega),
      fun t => (triple_reads (ω := ω) (k := k) (vals := pub.vals) r1 t).1,
      fun t => (triple_reads (ω := ω) (k := k) (vals := pub.vals) r1 t).2,
      fun t => (triple_reads (ω := ω) (k := k) (vals := pub.vals) r2 t).1,
      fun t => (triple_reads (ω := ω) (k := k) (vals := pub.vals) r2 t).2]
    simp only [h.box, h.shapes, h.same listOf, h.same mulW]
  · have hj₂ : ¬ (E.c ω₂).honest s j := h.same Ctx.honest ▸ hj
    have own : (E.c ω).preVals s (.first ((E.c ω).shapes .none s pub.deals)) pub.vals k (E.sim ω (E.oneAt a n ω) s pub.deal 0) =
        (E.c ω₂).preVals s (.first ((E.c ω₂).shapes .none s pub.deals)) pub.vals k (E.sim ω₂ (E.oneAt a n ω₂) s pub.deal 0) := h.own hl 0
    rw [if_neg hj, if_neg hj₂]
    simp only [own, h.list₁ hl, h.first hD, h.zerosOf hl]
    simp only [h.box, h.shapes, h.same listOf, h.same mulW, h.same half, h.same Ctx.weight, h.same Ctx.circ]
theorem Twins.later : E.later ω (E.oneAt a n ω) (realAt E ω a n).st s = E.later ω₂ (E.oneAt a n ω₂) (realAt E ω₂ a n).st s := by
  funext u
  cases u with
  | zero k q g i =>
    simp only [Env.later, ← h.alike.pubM]
    rcases e : pubM (realAt E ω a n).st s k with _ | pub <;> dsimp only
    rw [h.zerosOf (h.mulAt e).toListAt]
  | mu k j g =>
    simp only [Env.later, ← h.alike.pubM, ← h.alike.proofM]
    rcases e : pubM (realAt E ω a n).st s k with _ | pub <;> rcases proofM E (realAt E ω a n).st s k j with _ | pf <;>
      dsimp only
    rw [h.musOf (h.mulAt e).toListAt, h.same Ctx.honest]
  | mask k j m =>
    simp only [Env.later, ← h.alike.pubM, ← h.alike.proofM]
    rcases e : pubM (realAt E ω a n).st s k with _ | pub <;> rcases e' : proofM E (realAt E ω a n).st s k j with _ | pf <;>
      dsimp only
    rw [h.mmask e e']
theorem Twins.rowsM (Ds : List (Stmts ℕ (V L))) :
    E.rowsM ω (E.oneAt a n ω) (realAt E ω a n).st s Ds = E.rowsM ω₂ (E.oneAt a n ω₂) (realAt E ω₂ a n).st s Ds := by
  have e : E.onLater ω (E.oneAt a n ω) (realAt E ω a n).st s = E.onLater ω₂ (E.oneAt a n ω₂) (realAt E ω₂ a n).st s := by
    funext ys q
    rw [Env.onLater, Env.onLater, h.later]
  have hw := h.same Ctx.wire fun c S Q => by
    funext F s ys Ds pt w
    cases w <;> simp only [Ctx.wire, Ctx.rowVal]
  rw [Env.rowsM, Env.rowsM, e, hw, h.shapes]
end Gyre.Async.Coupling
