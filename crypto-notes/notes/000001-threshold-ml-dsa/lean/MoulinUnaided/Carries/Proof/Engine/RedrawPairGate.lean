import Moulin.Proof.Engine.RedrawPairGate
import MoulinUnaided.Carries.Proof.Engine.RedrawKeep
import MoulinUnaided.Carries.Proof.Engine.RedrawPast
open Common
noncomputable section
namespace Moulin.Engine.Redraw
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G} {ρ : Rules G} {s : Crs G} {π : Trapdoor G} {i : ℕ} {u u' : Secrets}
  {H : Bytes → Out} {U : Upper F} {base : U.σ → Tossed G} {coins : U.σ → Tossed G → U.σ}
  {takes : Task G → U.σ → Prop}
theorem gate_lawC (C : Ctx ρ H U base coins takes) (b : Bool) {w : World G} {z : U.σ} {c : ℕ} {a : Run G}
    (hw : InvC ρ s π i u U base (w, z)) (hg : AtGate w c a) (hc : c ≠ i) (v : F.W) :
    lawU H U ((modeC ρ s π i u b).pass w c a v) z = (if c < i then given prior ((past ρ s w a).Agrees
      (hid ρ s i u c a)) else .pure (hid ρ s i u c a)).bind fun z' => enters H U v (entry (past ρ s w a) (a.kept.bind (·.out)) z') z := by
  show lawU H U ((if c < i ∨ c = i ∧ b = true then w.finalCall ρ s a else (realC ρ s).pass w c a) v) z = _
  by_cases hl : c < i
  · rw [if_pos (.inl hl), if_pos hl, boxed_lawC C hw hg]
  · rw [if_neg (by omega), if_neg hl, real_lawC C hw.1 hg, PMF.pure_bind]
theorem gate_refusedC (C : Ctx ρ H U base coins takes) (b : Bool) {w : World G} {z : U.σ} {a : Run G}
    (hw : InvC ρ s π i u U base (w, z)) (hg : AtGate w i a) (hP : ¬ Passes takes a.dg.1 (a.kept.bind (·.out)) z) (v : F.W) :
    lawU H U ((modeC ρ s π i u b).pass w i a v) z = .pure (none, z) := by
  show lawU H U ((if i < i ∨ i = i ∧ b = true then w.finalCall ρ s a else (realC ρ s).pass w i a) v) z = _
  split_ifs
  · rw [boxed_lawC C hw hg]
    simp only [enters_refused C v (past ρ s w a) _ _ hP, PMF.bind_const]
  · rw [real_lawC C hw.1 hg]; exact enters_refused C v (past ρ s w a) _ _ hP
variable {x : Move F} {y y' : World G × U.σ} {b b' : Bool} (C : Ctx ρ H U base coins takes) (h : InvC ρ s π i u U base y)
  (h' : InvC ρ s π i u' U base y') (hs : Sim ρ i u u' U base coins y y')
include C h h' hs
theorem pair_gateC {c : ℕ} {v : F.W} (hx : ¬ Stop i U takes (.pass c v) y) :
    Joint (stepC ρ s π i u H U b (.pass c v) y) (stepC ρ s π i u' H U b' (.pass c v) y')
      (Onward ρ i u u' U base coins) := by
  obtain ⟨hl, hz⟩ := id hs
  have hb := blurred_passes C hz
  simp only [stepC, lawMoveC, answerC, answer]
  cases ha : y.1.runs[c]? with
  | none => rw [hl.none ha]; simp only [lawU_pure, PMF.pure_map]; exact .pure (onward_of rfl ⟨hl, hz⟩)
  | some a =>
    obtain ⟨a', ha', -⟩ := hl.runs c a ha
    have t := hl.rel ha ha'
    simp only [ha']
    have cond : (a'.Leads ∧ a'.kept.isSome ∧ c ∉ y'.1.passed ∧ y'.1.Tagged .final a'.dg) ↔
        (a.Leads ∧ a.kept.isSome ∧ c ∉ y.1.passed ∧ y.1.Tagged .final a.dg) := by
      rw [t.leads, t.kept, hl.passed, t.dg, hl.tagged]
    by_cases hc : a.Leads ∧ a.kept.isSome ∧ c ∉ y.1.passed ∧ y.1.Tagged .final a.dg
    swap
    · rw [if_neg hc, if_neg (mt cond.1 hc)]; simp only [lawU_pure, PMF.pure_map]; exact .pure (onward_of rfl ⟨hl, hz⟩)
    rw [if_pos hc, if_pos (cond.2 hc), lawU_map, lawU_map, PMF.map_comp, PMF.map_comp]
    have hg : AtGate y.1 c a := ⟨ha, hc.1, hc.2.1, hc.2.2.2⟩
    obtain ⟨hg', hdg, hout, hpast, hhid⟩ := past_eqC C.ok h.1 h'.1 hl hg ha'
    by_cases hci : c = i
    · subst hci
      have hP : ¬ Passes takes a.dg.1 (a.kept.bind (·.out)) y.2 := fun hP => hx ⟨v, a, rfl, hg, hc.2.2.1, hP⟩
      have hP' : ¬ Passes takes a'.dg.1 (a'.kept.bind (·.out)) y'.2 := by rwa [hdg, hout, hb]
      rw [gate_refusedC C b h hg hP, gate_refusedC C b' h' hg' hP', PMF.pure_map, PMF.pure_map]
      exact .pure (onward_of rfl ⟨hl, hz⟩)
    · rw [gate_lawC C b h hg hci, gate_lawC C b' h' hg' hci, hpast, hhid hci, hout]
      refine Joint.map (Joint.draw _ fun z _ => (enters_joint C v _ hz).mono fun r _ r' _ e => ?_)
      simp only [Function.comp, e.1]
      refine onward_of rfl ⟨?_, e.2⟩
      split_ifs
      · exact hl.pass c
      · exact hl
theorem gate_stepC (hx : Stop i U takes x y) : prior u * anew ρ s i U y u u' = prior u' * anew ρ s i U y' u' u ∧ (anew ρ s i U y u u' ≠ 0 →
    Joint (landC ρ s π i H U x y u) (landC ρ s π i H U x y' u) fun r r' =>
      r.1 = r'.1 ∧ Sim ρ i u u' U base coins r.2 r'.2 ∧ Won ρ i u u' U r.2) := by
  have hst := hx
  obtain ⟨v, a, rfl, hg, hp, hP⟩ := hx
  obtain ⟨hl, hz⟩ := id hs
  obtain ⟨a', ha', -⟩ := hl.runs i a hg.1
  obtain ⟨hg', hdg, hout, hpast, -⟩ := past_eqC C.ok h.1 h'.1 hl hg ha'
  have k : (past ρ s y.1 a).Agrees u u := by have := keeps_selfC C.ok h.1 hg; rwa [hid_eqC h.1 hg] at this
  have k' : (past ρ s y'.1 a').Agrees u' u' := by have := keeps_selfC C.ok h'.1 hg'; rwa [hid_eqC h'.1 hg'] at this
  rw [hpast] at k'
  refine ⟨?_, fun hn => ?_⟩
  · simp only [anew, hg.1, ha', Option.elim_some, hpast]; exact given_symm _ k k'
  · have ag := agreed_of_anewC C h hst hn
    simp only [landC, hg.1, ha', Option.bind_some, hpast, hout]
    refine Joint.map ((enters_joint C v _ hz).mono fun r hr r' _ e => ?_)
    have hs1 : r.1.isSome := enters_taken C v _ _ _ hP r hr
    have hs1' : r'.1.isSome := e.1 ▸ hs1
    simp only [hs1, hs1', if_true]
    exact ⟨e.1, ⟨hl.pass i, e.2⟩, List.mem_cons_self, ag⟩
end Moulin.Engine.Redraw
