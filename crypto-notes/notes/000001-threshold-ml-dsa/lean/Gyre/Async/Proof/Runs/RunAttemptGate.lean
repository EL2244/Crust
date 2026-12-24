import Gyre.Async.Proof.Model.BasicStep
import Gyre.Async.Proof.Runs.RunCalm

set_option linter.unusedSectionVars false

noncomputable section
namespace Gyre.Async
namespace JoinRun

variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A]
variable {c : Ctx K A ℕ} {s : Sid ℕ A} {D : Stmts ℕ A} {x : Proc ℕ A}

theorem gate_msg {j : ℕ} (hc : CalmAt c s D j x) {st : Step} (hnf : st.needs = some .msg) {L : List Step}
    {vals : List (Step × List A)} {m : ℕ}
    (hneeds : c.needs Faults.none s (.first (c.shapes Faults.none s [D])) (Ctx.gateMsg Faults.none x s)
      (x.openedAt s) st = some (1, L))
    (hv : x.openedAll s L = some vals) (hmsg : x.heldDec s (.msg 1) = some (.msg s 1 m))
    (hstep : c.hasStep Faults.none s ⟨[D], [m], none, vals⟩ st = true)
    (hruns : c.circ.runs s (.first (c.shapes Faults.none s [D])) vals st = true) :
    c.gate Faults.none x s st 1 = some ⟨[D], [m], none, vals⟩ := by
  have hheld : Ctx.heldDeals Faults.none x s 1 = some [D] := by
    simp [Ctx.heldDeals, Ctx.gateDeal, Ctx.gateDec, hc.held, Faults.none]
  have hm : Ctx.gateMsg Faults.none x s 1 = some m := by simp [Ctx.gateMsg, Ctx.gateDec, hmsg, Faults.none]
  have hpts : ((Ctx.countedAll Faults.none s [D]).all fun D' => D'.all fun d => (x.ptsOn s d.1 d.2).isSome) = true := by
    simp only [Ctx.countedAll, List.zipIdx_singleton, List.map_singleton, List.all_cons, List.all_nil, Bool.and_true,
      List.all_eq_true]
    intro d hdm
    simp [hc.pts d hdm]
  simp only [Ctx.gate, Ctx.pubFor, Ctx.dealsFor, if_true, hheld, Option.bind_some,
    show Faults.none Flag.gateWithoutValues = false from rfl,
    show Faults.none Flag.readShown = false from rfl, Bool.false_eq_true, if_false]
  rw [hneeds]
  simp only [Option.bind_some, hv, hnf]
  simp [Option.filter, Ctx.runsOn, Ctx.shapeOn, hstep, hruns, Faults.none, hpts, hm]

theorem openedAll_append {L M : List Step} {u v : List (Step × List A)} (hL : x.openedAll s L = some u)
    (hM : x.openedAll s M = some v) : x.openedAll s (L ++ M) = some (u ++ v) := by
  unfold Proc.openedAll at *
  rw [List.mapM_append, hL, hM]
  rfl

end JoinRun
end Gyre.Async
