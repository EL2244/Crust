import MoulinUnaided.Proof.Box.NetLead
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Shared.Games Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {O : Table} {D : Duo G} {r : ℕ} {j : Party G} {u : Run G} {L : Seen G}

theorem Duo.Facts.settled (f : D.Facts O) (hu : D.1.s.runs[r]? = some u) {y c k l} (yq)
    (hb : D.1.s.place r j = ⟨L, .opens y c k⟩) (h : D.1.s.Tagged u.parties r L (l ·) ∧ (∀ i ∈ u.parties ∩ G.C, l i = c i) ∧
      ∑ i ∈ u.parties, l i = 0) (n) : (D.known O n r u).Settled u y (.opens l yq :: L) k := by
  have sh := f.shaped r u hu j
  rw [hb] at sh
  obtain ⟨L', rfl, hc⟩ := sh
  exact (D.known O n r u).settled hc (f.passed hu h.1 h.2.1 h.2.2 n) ..
theorem Duo.plus_report (n : Noises G) (key) :
    (D.set { D.1.s.put r j ⟨L, .done⟩ with reports := (j, key) :: D.1.s.reports }).plus O n =
      { (D.plus O n).put r j ⟨L, .done⟩ with reports := (j, key) :: (D.plus O n).reports } := by
  have := D.plus_put O n r j ⟨L, .done⟩
  rw [Duo.onMember_plain fun _ _ _ => rfl] at this
  rw [← this]; rfl
theorem step_other (f : D.Facts O) (hu : D.1.s.runs[r]? = some u) (hl : ¬ D.1.s.Leads r j) (x n) :
    D.Same O n (D.1.s.step r j u x) ((D.plus O n).step r j u x) := by
  have put (b) := (D.plus_put O n r j b).trans (congrArg _ (Duo.onMember_other O n hl b))
  have echo (b x) := (D.plus_echo O n r j b x).trans (congrArg ((D.plus O n).echo r j · x) (Duo.onMember_other O n hl b))
  have e : (D.plus O n).place r j = D.1.s.place r j := Duo.onMember_other O n hl _
  by_cases h : x.Meets (D.1.s.place r j).stage u
  swap
  · rw [step_none h, step_none (e ▸ h)]; exact same_none
  rcases hb : D.1.s.place r j with ⟨L, st⟩
  rw [hb] at h e
  unfold Item.Meets at h
  split at h <;> try (rename_i hs; cases hs)
  · rw [step_made _ hb, step_made _ e]; exact same_some (put _)
  · rw [step_entered _ hb, step_entered _ e]; exact same_some (echo ..)
  · rw [step_handing _ hb, step_handing _ e]; exact same_some (put _)
  · rw [step_sums _ hb, step_sums _ e]; exact same_some (echo ..)
  · rw [step_coms _ hb, step_coms _ e]; exact same_test Iff.rfl (echo ..)
  · rw [step_opens _ hb, step_opens _ e]; exact same_ite Iff.rfl fun t => after_other hu hl (f.settled hu _ hb t n)
  · rw [step_stored _ hb, step_stored _ e]; exact same_test Iff.rfl (Duo.plus_report ..)
  · rw [step_serving hb, step_serving e]; exact begin_other hl
  · rw [step_shift _ hb, step_shift _ e]; exact same_some (put _)
  · exact h.elim
theorem net_lead (inv : Inverts) (meets : Meets) (shifts : Shifts) (f : D.Facts O) (hu : D.1.s.runs[r]? = some u)
    (hl : lead u.parties = some j) (x) : Couples O D (.net r j x) := by
  have play {x} (h : D.1.before D.Valid r j x = pure D.1)
      (e : ∀ n, D.Same O n (D.1.s.step r j u x) ((D.plus O n).step r j u x)) : Couples O D (.net r j x) :=
    net_play h fun n u' hu' => by cases hu.symm.trans hu'; exact e n
  by_cases h : x.Meets (D.1.s.place r j).stage u
  swap
  · refine play (before_none hu h) fun n => ?_
    rw [step_none h, step_none (by rwa [Duo.plus_lead hu hl rfl, Known.member_meets])]
    exact same_none
  rcases hb : D.1.s.place r j with ⟨L, st⟩
  rw [hb] at h
  have e := Duo.plus_lead (O := O) hu hl hb
  unfold Item.Meets at h
  split at h <;> try (rename_i hs; cases hs)
  · next d dw a move tee =>
    refine play (by simp only [Sim.before, hu, hl, hb, Option.elim, if_true]) fun n => ?_
    rw [step_made _ hb, step_made _ (e n), Known.omega_lines _ _ (Seen.db (.sums d dw a :: L)), Known.lines_sent]
    refine same_some ((D.plus_put O n r j _).trans (congrArg _ ?_))
    rw [Duo.onMember_lead O n hu hl]
    exact congrArg (fun σ => PartyRun.mk _ (.sums _ σ _)) (by simp [Known.Shifted])
  · exact net_entered shifts f hu hl hb
  · exact net_handing shifts f hu hl hb
  · exact net_opened inv f hu hl hb
  · exact net_coms f hu hl hb
  · refine play (by simp only [Sim.before, hu, hl, Option.elim, if_true]) fun n => ?_
    rw [step_opens _ hb, step_opens _ (e n)]
    exact same_ite Iff.rfl fun t => after_lead meets f hu hl (f.settled hu _ hb t n)
  · refine play (by simp only [Sim.before, hu, hl, Option.elim, if_true]) fun n => ?_
    rw [step_stored _ hb, step_stored _ (e n)]
    exact same_test Iff.rfl (Duo.plus_report ..)
  · refine play (by simp only [Sim.before, hu, hl, Option.elim, if_true]) fun n => ?_
    rw [step_serving hb, step_serving (e n)]
    exact begin_lead hu hl
  · refine play (by simp only [Sim.before, hu, hl, Option.elim, if_true]) fun n => ?_
    rw [step_shift _ hb, step_shift _ (e n)]
    refine same_some ((D.plus_put O n r j _).trans (congrArg _ ?_))
    rw [Duo.onMember_lead O n hu hl]
    exact congrArg (fun k => PartyRun.mk _ (.entered _ ⟨_, k, _⟩)) (add_right_comm ..)
  · exact h.elim
theorem couplesNet : Inverts → Meets → Shifts → CouplesNet := fun inv meets shifts G O D _ f => by
  refine ⟨fun r j x => ?_, fun r j L => couples_play rfl fun n => same_inRun fun u hu => follow_same f hu⟩
  by_cases hl : D.1.s.Leads r j
  · obtain ⟨u, hu, hl⟩ := hl
    exact net_lead inv meets shifts f hu hl x
  · exact net_play (before_other hl) fun n u hu => step_other f hu hl x n
end MoulinUnaided.Box
