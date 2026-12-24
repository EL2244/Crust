import RimeCapped.Proof.Any.End.ArmLog
import RimeCapped.Proof.Any.End.ArmBox
/-! # Any T of N: the toss and the arm of one team -/
noncomputable section
namespace RimeCapped.Any.End
open Classical Finset Function Common Row
open RimeCapped.End (Table hro)
open scoped ENNReal
variable {G : Sharing} {x φ : Centre} {g : Bytes → Out} {m : Name G} {t : Team G} {τ : Sim.Toss G} {arm : Option (Box.Arm G)}

section
variable {S : Source G} {u : Joint S} {T : Table} (hs : Sound g (u, T)) (hm : u.s.log.teams m = some t)
include hs hm
theorem Sound.member_iff {n v} (h : u.s.log.attempts n = some v) : Member t n ↔ v.team = some m := by
  refine ⟨fun c => ?_, fun c => ?_⟩
  · obtain ⟨v', e, e'⟩ := (hs.member m t hm).2 n c
    cases h.symm.trans e; exact e'
  · obtain ⟨t', e, e'⟩ := hs.team n v m h c
    cases hm.symm.trans e; exact e'
theorem Sound.not_member_new (i : Party G) : ¬ Member t (i, (u.b.books i).att) := fun c => by
  obtain ⟨v, e, -⟩ := (hs.member m t hm).2 _ c
  exact (hs.drawn _ v e).false
theorem Sound.not_member_mates {i ℓ join} (h : ¬ Refuses u i ℓ join) (shown t' τ') :
    ∀ y ∈ armOf shown t' i join τ', ∀ l, ¬ Member t (y.mates l) := fun y hy l c => by
  obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 hy
  have hj' := (not_not.1 (not_or.1 h).2).2 j (Option.filter_eq_some_iff.1 hj).1
  obtain ⟨v, e, -, e'⟩ := hj'.2.2 _ (Finset.mem_toList.1 (List.getElem_mem l.2))
  have := (hs.member_iff hm e).1 c
  rw [e'] at this; cases this
/-- A response of a member shows nothing while some member has not sent a set flag. -/
theorem Sound.shows_none {n v e I c z} (hn : u.s.log.attempts n = some v) (hv : v.stage = .flagged) (ht : v.team = some m)
    (he : u.b.entries n = some e) (hz : ∀ y ∈ z, u.b.armed n = some y.1)
    (h : ∃ n', Member t n' ∧ ∀ v, u.s.log.attempts n' = some v → ¬ Sent v.stage) : shows (answeredBox u.b n e I c z) e = none := by
  obtain ⟨n', c', h⟩ := h
  have ne : n' ≠ n := by rintro rfl; exact h v hn (by simp [Sent, hv])
  refine Option.bind_eq_none_iff.2 fun k hk => Option.bind_eq_none_iff.2 fun y hy => Option.filter_eq_none_iff.2 fun _ _ w => ?_
  obtain ⟨v', e1, e2⟩ := hs.lead n e k he hk
  cases hn.symm.trans e1
  cases ht.symm.trans e2
  obtain ⟨y', e3, e4⟩ : ∃ y', u.b.armed m = some y' ∧ y'.arm = y.arm := by
    rcases z with _ | ⟨z, z'⟩
    · exact ⟨y, hy, rfl⟩
    · by_cases d : m = n
      · subst d
        simp only [answeredBox, Option.elim_some, update_self, Option.some.injEq] at hy
        exact ⟨z, hz _ rfl, hy ▸ rfl⟩
      · exact ⟨y, (update_of_ne d _ _).symm.trans hy, rfl⟩
  obtain ⟨t', e5, -, -, e6⟩ := hs.armed m y' e3
  cases hm.symm.trans e5
  rw [e4] at e6
  obtain ⟨l, e7⟩ := e6 n' c'
  obtain ⟨w', e8, e9⟩ := of_decide_eq_true w l
  rw [e7] at e8
  obtain ⟨v', e10, e11⟩ := hs.responded n' w' ((update_of_ne ne _ _).symm.trans e8) e9
  exact h v' e10 (by simp [Sent, e11])
end

variable (a : Rho × Mat) (shown : Key G) (img : Vec 6 Fq → Vec 6 Fq) {T : Table} {u : Joint (own G x φ)} (hs : Sound g (u, T))
include hs
theorem respond_arms {n} (h : Blind m t τ arm a.2 (.respond n) u) : step a shown img (.respond n) (arms m t τ arm u, T) =
    (step a shown img (.respond n) (u, T)).map fun r => (r.1, arms m t τ arm r.2.1, r.2.2) := by
  rw [step_respond, step_respond, show (arms m t τ arm u).s.log = retoss m t τ u.s.log from rfl, member_retoss τ h.team,
    show (arms m t τ arm u).b = rearm m t arm u.b from rfl]
  rcases ey : u.s.log.member n .flagged with _ | y
  · exact Eq.symm (by exact PMF.pure_map _ _)
  obtain ⟨h1, h2, ⟨k, h3, h4⟩, -⟩ := member_some ey
  simp only [Option.map_some, Option.elim_some]
  by_cases c : y.1.team = some m
  · obtain ⟨rfl, hc, w⟩ := h.respond n y rfl ey c
    cases c.symm.trans h3
    have et : y.2.1 = t := Option.some.inj (h4.symm.trans h.team)
    have mem := (hs.member_iff h.team h1).2 c
    have ec : (tossed τ (y.1.team = some m) y.2.1).val.c = y.2.1.val.c := by simp only [tossed, if_pos c, hc, et]
    have rl (e) : (relead m t none n e).lead = none := by simp only [relead, if_pos mem, Option.map_none]
    rw [ec, ready_rearm m t none u.b fun e he => iff_of_true (by rw [rl]; nofun) fun w hw => ?_]
    swap
    · obtain ⟨k, hk, hw⟩ := Option.bind_eq_some_iff.1 hw
      obtain ⟨v', e1, e2⟩ := hs.lead n e k he hk
      cases h1.symm.trans e1
      cases c.symm.trans e2
      obtain ⟨t', e3, -, e4, -⟩ := hs.armed m w hw
      cases h4.symm.trans e3; exact e4
    rcases ee : ready u.b n y.2.1.val.c with _ | e
    · exact Eq.symm (by exact PMF.pure_map _ _)
    have sn (b : Box.State (own G x φ)) : shows b (relead m t none n e.1) = none := by simp only [shows, rl, Option.bind_none]
    simp only [Option.map_some, Option.elim_some, sn, PMF.map_comp, comp_def]
    refine ext_mean fun ψ => ?_
    rw [mean_map, mean_map, mean_congr (summed a.2 u.b n e.1 e.2) fun z hz => by
      rw [hs.shows_none h.team h1 h2 c (ready_some _ ee) (mem_summed _ _ hz) w]]
    by_cases d : n = m
    · subst d
      simp only [summed_self, mean_pure, arms, Joint.put, rearm_answered_self]
      exact (mean_const _ _).symm
    · simp only [summed_rearm m t none u.b a.2 d, arms, Joint.put, rearm_answered m t none u.b d]; rfl
  · have mem : ¬ Member t n := mt (hs.member_iff h.team h1).1 c
    have d : n ≠ m := fun d => mem (d ▸ (hs.member m t h.team).1)
    have ld (e) (he : u.b.entries n = some e) : e.lead ≠ some m := fun hl => by
      obtain ⟨v', e1, e2⟩ := hs.lead n e m he hl
      cases h1.symm.trans e1; exact c e2
    rw [tossed_neg τ c, ready_rearm m t arm u.b fun e he => by
      rw [relead_neg m t arm mem]
      cases el : e.lead with
      | none => rfl
      | some k => simp only [Option.bind_some, armed_rearm m t arm u.b fun e' : k = m => ld e he (el.trans (congrArg some e'))]]
    rcases ee : ready u.b n y.2.1.val.c with _ | e
    · exact Eq.symm (by exact PMF.pure_map _ _)
    simp only [Option.map_some, Option.elim_some, summed_rearm m t arm u.b a.2 d, PMF.map_comp, comp_def, ← rearm_answered m t arm u.b d]
    simp only [relead_neg m t arm mem, shows_rearm m t arm _ (ld _ (ready_some _ ee))]; rfl

theorem step_arms {c : Core.Call G} (h : Blind m t τ arm a.2 c u) :
    step a shown img c (arms m t τ arm u, T) = (step a shown img c (u, T)).map fun r => (r.1, arms m t τ arm r.2.1, r.2.2) := by
  have at_ : (arms m t τ arm u).s.log.attempts = u.s.log.attempts := rfl
  have log : (arms m t τ arm u).s.log = retoss m t τ u.s.log := rfl
  have box : (arms m t τ arm u).b = rearm m t arm u.b := rfl
  cases c with
  | hash y => rw [step_hash, step_hash, PMF.map_comp]; rfl
  | deal rest =>
    rw [step_deal, step_deal, PMF.pure_map, show (arms m t τ arm u).s.key = u.s.key from rfl]
    split_ifs <;> rfl
  | books i => rw [step_books, step_books, PMF.pure_map]; rfl
  | slot i =>
    rw [step_slot, step_slot, PMF.pure_map, show (arms m t τ arm u).b.books = u.b.books from rfl]
    split_ifs <;> rfl
  | close i ℓ =>
    rw [step_close, step_close, PMF.pure_map, show (arms m t τ arm u).b.books = u.b.books from rfl]
    split_ifs <;> rfl
  | draw i ℓ join =>
    rw [step_draw a shown img _ T hs.loaded, step_draw a shown img _ T hs.loaded, show (arms m t τ arm u).s.key = u.s.key from rfl]
    cases u.s.key with
    | none => exact Eq.symm (by exact PMF.pure_map _ _)
    | some key =>
      simp only [Option.elim_some]
      by_cases r : Refuses u i ℓ join
      · rw [if_pos r, if_pos (c := Refuses (arms m t τ arm u) i ℓ join) r, PMF.pure_map]
      · rw [if_neg r, if_neg (c := Refuses (arms m t τ arm u) i ℓ join) r]
        simp only [PMF.map_bind]
        congr 1; funext keys; congr 1; funext coins; congr 1; funext τ'
        have mates := hs.not_member_mates h.team r shown key.1 τ'
        have new := hs.not_member_new h.team i
        have mm := (hs.member m t h.team).1
        rw [place, place, box, fits_rearm m t arm u.b mates]
        split_ifs
        · rw [PMF.map_comp]; congr 1; funext k
          simp only [comp_def, arms, Joint.drawn, rearm_drawn m t arm u.b mm new mates,
            retoss_drawn τ (fun e : (i, (u.b.books i).att) = m => new (e ▸ mm))]
          rfl
        · rw [PMF.pure_map]; rfl
  | refine n how =>
    rw [step_refine, step_refine, at_]
    cases (u.s.log.attempts n).filter (·.stage = .drawn) with
    | none => exact Eq.symm (by exact PMF.pure_map _ _)
    | some v =>
      simp only [Option.elim_some, log, choose_retoss τ h.team]
      rcases u.s.log.choose a.2 v how with _ | _ | y
      · exact Eq.symm (by exact PMF.pure_map _ _)
      · exact Eq.symm (by exact PMF.pure_map _ _)
      · simp only [Option.elim_some, box, refine_rearm m t arm u.b a.2 hs.plan, PMF.map_comp, comp_def]; rfl
  | reveal n aim =>
    rw [step_reveal a shown img _ T hs.loaded, step_reveal a shown img _ T hs.loaded, log, aiming_retoss_of_ne τ h.team (h.aim n aim · rfl)]
    rcases e : aiming a.2 u.s.log n aim with _ | z
    · simp only [Option.elim_none, PMF.pure_map, plain, at_]
      cases (u.s.log.attempts n).filter (·.stage ∈ [.drawn, .dropped, .kept]) <;> rfl
    · simp only [Option.elim_some, PMF.map_comp, comp_def, arms, Joint.aimed, retoss, update_comm (h.aim n aim z rfl e)]; rfl
  | flag n =>
    rw [step_flag, step_flag, PMF.pure_map, log, member_retoss τ h.team]
    rcases e : u.s.log.member n .shown with _ | y
    · rfl
    · have f : flagOf y.2.2.1.1 (tossed τ (y.1.team = some m) y.2.1).val n.1 = flagOf y.2.2.1.1 y.2.1.val n.1 := by
        by_cases c : y.1.team = some m
        · obtain ⟨-, -, ⟨k, h3, h4⟩, -⟩ := member_some e
          cases c.symm.trans h3
          simp only [tossed, if_pos c, h.flag n y rfl e c, Option.some.inj (h4.symm.trans h.team)]
        · rw [tossed_neg τ c]
      simp only [Option.map_some, Option.elim_some, f]; rfl
  | respond n => exact respond_arms a shown img hs h
end RimeCapped.Any.End
