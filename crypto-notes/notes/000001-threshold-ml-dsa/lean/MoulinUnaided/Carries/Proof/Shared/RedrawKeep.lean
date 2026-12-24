import MoulinUnaided.Carries.Proof.Engine.RedrawKeep
import MoulinUnaided.Carries.Proof.Shared.RedrawKeepState
import MoulinUnaided.Proof.Shared.RedrawKeep
open _root_.Common Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Shared.Redraw
open Classical Finset Moulin.Engine.Redraw
open scoped ENNReal
variable {G : Setup} {F : Face G} {ρ : Rules G} {S : Moulin.Engine.Task G → Crs G} {π : Moulin.Engine.Task G → Trapdoor G} {i : ℕ} {u u' : Secrets}
  {H : Bytes → Out} {U : Upper F} {base : U.σ → Tossed G} {coins : U.σ → Tossed G → U.σ}
  {takes : Moulin.Engine.Task G → U.σ → Prop}
variable {x : Move F} {y : World G × U.σ} {b : Bool} (C : Ctx ρ H U base coins takes) (h : InvC ρ S π i u U base y)
include C h
theorem inv_stepC : ∀ r ∈ (stepC ρ S π i u H U b x y).support, InvC ρ S π i u U base r.2 := by
  obtain ⟨w, σ⟩ := y
  intro r hr
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  have hm := moves_modeC (b' := false) (moves_of_lawC hz)
  refine ⟨h.1.step hm, ?_⟩
  have keep {d g} (hd : w.fours.lookup d = some g) (e : z.1.2.fours.lookup d = some g) : ∃ v, (d.1.to.getD 0, v, g) ∈ (base σ) ∧
      v none = z.1.2.points ρ (S d.1) d none ∧ ∀ j ∈ d.1.new \ G.C, v (some j) = z.1.2.holds d j := by
    obtain ⟨v, hv, h1, h2⟩ := h.2.2 d g hd
    obtain ⟨-, e1, e2⟩ := points_stayC h.1 hm (ready_of_fourC h.1 C.ok hd)
    exact ⟨v, hv, by rw [e1, h1], fun j hj => by rw [e2 j hj, h2 j hj]⟩
  rcases Keep.coins_stepC C h hz with ⟨e1, e2⟩ | ⟨d, g, hd, hn, e1, e2⟩
  · refine ⟨by rw [e1, e2, h.2.1], fun d' g' hd' => ?_⟩
    rw [e1]; rw [e2] at hd'; exact keep hd' (by rw [e2]; exact hd')
  · refine ⟨by rw [e1, e2, List.length_cons, List.length_cons, h.2.1], fun d' g' hd' => ?_⟩
    rw [e2]
    rw [e1, Redraw.Keep.lookup_cons'] at hd'
    split_ifs at hd' with hdd
    · cases hd'; subst hdd
      obtain ⟨-, e3, e4⟩ := points_stayC h.1 hm hd
      exact ⟨_, List.mem_cons_self, e3.symm, fun j hj => (e4 j hj).symm⟩
    · obtain ⟨v, hv, h1, h2⟩ := keep hd' (by rw [e1, Redraw.Keep.lookup_cons', if_neg hdd]; exact hd')
      exact ⟨v, List.mem_cons_of_mem _ hv, h1, h2⟩
theorem stay_stepC (hd : i ∉ y.1.passed) (hs : ¬ Stop i U takes x y) :
    ∀ r ∈ (stepC ρ S π i u H U b x y).support, i ∉ r.2.1.passed := by
  obtain ⟨w, σ⟩ := y
  intro r hr
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  rcases Redraw.Keep.passed_of_movesC (moves_of_lawC hz).base with e | ⟨c, v, rfl, e⟩
  · exact e ▸ hd
  by_cases hc : c = i
  swap
  · rw [e, List.mem_cons]; exact fun k => k.elim (fun k => hc k.symm) hd
  subst hc
  exfalso
  have same : z.1.2 = w := by
    unfold lawMoveC at hz
    cases ha : w.runs[c]? with
    | none => simp only [answer_gateC, Moulin.Engine.answerC, Moulin.Engine.answer, ha, lawU_pure, PMF.mem_support_pure_iff] at hz; subst hz; rfl
    | some a =>
      simp only [answer_gateC, Moulin.Engine.answerC, Moulin.Engine.answer, ha] at hz
      split_ifs at hz with h1
      · rw [lawU_map] at hz
        obtain ⟨z', hz', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
        have hg : AtGate w c a := ⟨ha, h1.1, h1.2.1, h1.2.2.2⟩
        have hp : ¬ Redraw.Passes takes a.dg.1 (a.kept.bind (·.out)) σ := fun hp => hs ⟨v, a, rfl, hg, h1.2.2.1, hp⟩
        have e0 : z'.1 = none := by
          change z' ∈ (lawU H U ((if c < c ∨ c = c ∧ b = true then w.finalCall ρ (S a.dg.1) a else (realC ρ).pass w c a) v) σ).support at hz'
          split_ifs at hz'
          · rw [boxed_lawC C h hg] at hz'
            obtain ⟨_, -, hz'⟩ := (PMF.mem_support_bind_iff _ _ _).1 hz'
            rw [enters_refused C v (past ρ (S a.dg.1) w a) _ _ hp, PMF.mem_support_pure_iff] at hz'
            rw [hz']
          · rw [real_lawC C h.1 hg, enters_refused C v (past ρ (S a.dg.1) w a) _ _ hp, PMF.mem_support_pure_iff] at hz'
            rw [hz']
        dsimp only; rw [e0]; rfl
      · rw [lawU_pure, PMF.mem_support_pure_iff] at hz; subst hz; rfl
  rw [same] at e
  exact List.cons_ne_self _ _ e.symm
theorem real_stepC (hs : Stop i U takes x y) : stepC ρ S π i u H U false x y = landC ρ S π i H U x y u := by
  obtain ⟨w, σ⟩ := y
  obtain ⟨v, a, rfl, hg, hd, -⟩ := hs
  have ha := hg.1
  unfold stepC lawMoveC landC
  have hc : a.Leads ∧ a.kept.isSome = true ∧ i ∉ w.passed ∧ w.Tagged .final a.dg := ⟨hg.2.1, hg.2.2.1, hd, hg.2.2.2⟩
  have eg : (modeC ρ S π i u false).pass w i a v = (realC ρ).pass w i a v := by simp [modeC, hybridC]
  simp only [answer_gateC, Moulin.Engine.answerC, Moulin.Engine.answer, ha, Option.bind_some]
  rw [if_pos hc, lawU_map, PMF.map_comp, eg, real_lawC C h.1 hg, hid_eqC h.1 hg]
  rfl
theorem box_stepC (hs : Stop i U takes x y) :
    stepC ρ S π i u H U true x y = (anew ρ S i U y u).bind (landC ρ S π i H U x y) := by
  obtain ⟨w, σ⟩ := y
  obtain ⟨v, a, rfl, hg, hd, -⟩ := hs
  have ha := hg.1
  unfold stepC lawMoveC landC anew
  have hc : a.Leads ∧ a.kept.isSome = true ∧ i ∉ w.passed ∧ w.Tagged .final a.dg := ⟨hg.2.1, hg.2.2.1, hd, hg.2.2.2⟩
  have eg : (modeC ρ S π i u true).pass w i a v = w.finalCall ρ (S a.dg.1) a v := by simp [modeC, hybridC]
  simp only [answer_gateC, Moulin.Engine.answerC, Moulin.Engine.answer, ha, Option.bind_some, Option.elim_some]
  rw [if_pos hc, lawU_map, PMF.map_comp, eg, boxed_lawC C h hg, hid_eqC h.1 hg, PMF.map_bind]
  rfl
end MoulinUnaided.Engine.Shared.Redraw
