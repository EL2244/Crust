import Gyre.Async.Proof.Runs.RunCalm

noncomputable section
namespace Gyre.Async

namespace JoinRun

variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A]

theorem isSome_of_mapM {α β : Type} {f : α → Option β} : ∀ {l : List α} {r : List β}, l.mapM f = some r →
    ∀ a ∈ l, (f a).isSome = true
  | [], _, _, a, ha => by simp at ha
  | b :: l, r, h, a, ha => by
    rw [List.mapM_cons] at h
    cases hb : f b with
    | none => simp [hb] at h
    | some y =>
      cases hl : l.mapM f with
      | none => simp [hb, hl] at h
      | some ys =>
        rcases List.mem_cons.1 ha with rfl | ha
        · rw [hb]; rfl
        · exact isSome_of_mapM hl a ha

theorem gate_plain {c : Ctx K A ℕ} {s : Sid ℕ A} {D : Stmts ℕ A} {j : ℕ} {x : Proc ℕ A} (hc : CalmAt c s D j x)
    {st : Step} (hnt : st.attemptNo = none) (hnf : st.needs = none) {vals : List (Step × List A)}
    (hv : x.openedAll s (c.circ.reads s (.first (c.shapes Faults.none s [D])) st) = some vals)
    (hstep : c.hasStep Faults.none s ⟨[D], [], none, vals⟩ st = true)
    (hruns : c.circ.runs s (.first (c.shapes Faults.none s [D])) vals st = true) :
    c.gate Faults.none x s st 1 = some ⟨[D], [], none, vals⟩ := by
  have hheld : Ctx.heldDeals Faults.none x s 1 = some [D] := by
    simp [Ctx.heldDeals, Ctx.gateDeal, Ctx.gateDec, hc.held, Faults.none]
  have hall : ((c.circ.reads s (.first (c.shapes Faults.none s [D])) st).all fun u => (x.openedAt s u).isSome) = true := by
    rw [List.all_eq_true]
    intro u hu
    unfold Proc.openedAll at hv
    simpa using isSome_of_mapM hv u hu
  have hneeds : c.needs Faults.none s (.first (c.shapes Faults.none s [D])) (Ctx.gateMsg Faults.none x s)
      (x.openedAt s) st = some (0, c.circ.reads s (.first (c.shapes Faults.none s [D])) st) := by
    simp [Ctx.needs, Ctx.needList, hnt, Ctx.servedBy, hall]
  have hpts : ((Ctx.countedAll Faults.none s [D]).all fun D' => D'.all fun d => (x.ptsOn s d.1 d.2).isSome) = true := by
    simp only [Ctx.countedAll, List.zipIdx_singleton, List.map_singleton, List.all_cons, List.all_nil, Bool.and_true,
      List.all_eq_true]
    intro d hdm
    simp [hc.pts d hdm]
  simp only [Ctx.gate, Ctx.pubFor, Ctx.dealsFor, if_true, hheld, Option.bind_some,
    show Faults.none Flag.gateWithoutValues = false from rfl, show Faults.none Flag.readShown = false from rfl,
    Bool.false_eq_true, if_false]
  rw [hneeds]
  simp only [Option.bind_some, hv, hnf]
  simp [Option.filter, Ctx.runsOn, Ctx.shapeOn, hstep, hruns, Faults.none, hpts]

theorem eta_four {c : Ctx K A ℕ} {s : Sid ℕ A} {D : Stmts ℕ A}
    (hcnt : (Ctx.counted Faults.none s 1 D).map (·.1) = [1, 2, 3, 4]) (hf : s.f = 1) :
    (c.shape Faults.none s 1 D).eta = 3 := by
  have hlen : (Ctx.counted Faults.none s 1 D).length = 4 := by
    rw [← List.length_map (f := fun d : ℕ × Header ℕ A => d.1), hcnt]; rfl
  simp only [Ctx.shape, yieldOf_none, eta, hlen, hf]

end JoinRun
end Gyre.Async
