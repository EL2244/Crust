import RimeCapped.Proof.Any.End.Moves
/-! # Any T of N: what the moves keep of one team -/
noncomputable section
namespace RimeCapped.Any.End
open Classical Finset Function Common Row
open RimeCapped.End (Table hro hro_none)
open scoped ENNReal
variable {G : Sharing} {S : Source G} {g : Bytes → Out} {A : Mat} {shown : Key G} {c : Core.Call G} {u : Joint S} {T : Table}
  {x : Joint S × Table} {m : Name G} {t : Team G} {i : Party G}

theorem Sound.name_lt (h : Sound g (u, T)) (e : u.s.log.teams m = some t) : m.2 < (u.b.books m.1).att :=
  let ⟨_, hv, _⟩ := (h.member m t e).2 m (h.member m t e).1; h.drawn m _ hv
theorem teams_drawn (l : Log G) {n : Name G} (h : m ≠ n) (ℓ join k keys v w) : (l.drawn n ℓ join k keys v w).teams m = l.teams m := by
  cases join
  · rfl
  · exact update_of_ne h _ _
theorem stage_drawn (l : Log G) {n n' : Name G} (h : n' ≠ n) (ℓ join k keys v w) :
    ((l.drawn n ℓ join k keys v w).attempts n').map (·.stage) = (l.attempts n').map (·.stage) := by
  cases join
  · exact congrArg _ (update_of_ne h _ _)
  · simp only [Core.Record.drawn, Core.Record.put, Option.elim_some, update_of_ne h, Option.map_map]
    congr 1; funext v; simp only [comp_apply]; split_ifs <;> rfl
/-- The count of attempts of i stays, or rises by one at a draw. -/
theorem Move.att (mv : Move g A shown c u T x) (i : Party G) : (x.1.b.books i).att = (u.b.books i).att ∨
    (x.1.b.books i).att = (u.b.books i).att + 1 ∧ ∃ ℓ join, c = .draw i ℓ join := by
  cases mv with
  | idle _ _ e => exact .inl (e i)
  | draw j ℓ join _ _ _ _ _ e =>
    by_cases h : i = j
    · subst h; exact .inr ⟨by simp only [Joint.drawn, drawnBox, update_self]; rfl, _, _, e⟩
    · exact .inl (by simp only [Joint.drawn, drawnBox, update_of_ne h])
  | put n v v' b _ _ _ _ e => obtain rfl | ⟨_, _, -, rfl⟩ := e <;> exact .inl rfl
  | respond => exact .inl (att_update (b := u.b.books) (by rfl) i)
  | _ => exact .inl rfl
theorem Move.att_le (mv : Move g A shown c u T x) (i : Party G) : (u.b.books i).att ≤ (x.1.b.books i).att := by
  obtain e | ⟨e, -⟩ := mv.att i <;> omega
theorem Move.lost (mv : Move g A shown c u T x) (h : u.s.lost) : x.1.s.lost := by
  cases mv with
  | aim => simp [Joint.aimed, h]
  | lose => rfl
  | _ => exact h
/-- The record of a team that was drawn stays, unless the step aims it. -/
theorem Move.team (mv : Move g A shown c u T x) (h : m.2 < (u.b.books m.1).att) : x.1.s.log.teams m = u.s.log.teams m ∨
    ∃ n aim z c', c = .reveal n aim ∧ aiming A u.s.log n aim = some z ∧ z.m = m ∧ x.1 = u.aimed n z c' := by
  cases mv with
  | draw => exact .inl (teams_drawn _ (by rintro rfl; exact lt_irrefl _ h) ..)
  | aim n aim z c' T' e ea =>
    by_cases hz : z.m = m
    · exact .inr ⟨n, aim, z, c', e, ea, hz, rfl⟩
    · exact .inl (update_of_ne (Ne.symm hz) _ _)
  | _ => exact .inl rfl
theorem Move.sent (mv : Move g A shown c u T x) (hs : Sound g (u, T)) {n} (h : ∃ v, u.s.log.attempts n = some v ∧ Sent v.stage) :
    ∃ v, x.1.s.log.attempts n = some v ∧ Sent v.stage := by
  obtain ⟨v, ev, h⟩ := h
  have other {n' v' w} (e : u.s.log.attempts n' = some v') (f : ¬ Sent v'.stage) :
      ∃ v, update u.s.log.attempts n' w n = some v ∧ Sent v.stage :=
    ⟨v, (update_of_ne (by rintro rfl; cases e.symm.trans ev; exact f h) _ _).trans ev, h⟩
  cases mv with
  | draw j ℓ join keys k _ τ =>
    have e := stage_drawn u.s.log (n := (j, (u.b.books j).att)) (n' := n) (by rintro rfl; exact lt_irrefl _ (hs.drawn _ v ev))
      ℓ join (Row.low k) keys k τ
    rw [ev] at e
    obtain ⟨v', e', e⟩ := Option.map_eq_some_iff.1 e
    exact ⟨v', e', by rw [e]; exact h⟩
  | put n' v₀ v' b e _ f => exact other e f
  | aim n' aim z _ _ _ e =>
    refine other (aiming_some e).1 fun f => ?_
    have := (aiming_some e).2.1
    revert this f; unfold Sent; cases z.v.stage <;> simp
  | flag n' y _ e => exact other (member_some e).1 (by rw [(member_some e).2.1]; simp [Sent])
  | respond n' y =>
    by_cases e : n = n'
    · subst e; exact ⟨_, update_self _ _ _, by simp [Sent]⟩
    · exact ⟨v, (update_of_ne e _ _).trans ev, h⟩
  | _ => exact ⟨v, ev, h⟩
theorem Move.written (mv : Move g A shown c u T x) {y} (h : ∀ n aim z, c = .reveal n aim → aiming A u.s.log n aim = some z → z.y ≠ y) :
    x.1.s.written y = u.s.written y := by
  cases mv with
  | aim n aim z c' _ e ea =>
    simp only [Joint.aimed]
    cases z.t.val.o
    · rfl
    · exact update_of_ne (h n aim z e ea).symm _ _
  | _ => rfl

/-- No win can follow at an input that the team m wrote and for which the member i sent no set flag. -/
def Void (m : Name G) (i : Party G) (u : Joint S) : Prop := u.s.lost ∨ m.2 < (u.b.books m.1).att ∧ ∀ t, u.s.log.teams m = some t →
  t.val.o = none ∨ i ∉ t.S.honest ∨ ∃ v, u.s.log.attempts (i, t.num i) = some v ∧ Sent v.stage
theorem Void.move (h : Void m i u) (hs : Sound g (u, T)) (mv : Move g A shown c u T x) : Void m i x.1 := by
  obtain h | ⟨h1, h2⟩ := h
  · exact .inl (mv.lost h)
  refine .inr ⟨h1.trans_le (mv.att_le _), fun t e => ?_⟩
  obtain e' | ⟨n, aim, z, c', -, ea, rfl, e'⟩ := mv.team h1
  · exact (h2 t (e'.symm.trans e)).imp id (Or.imp id (mv.sent hs))
  · have := (h2 z.t (aiming_some ea).2.2.2.1).imp id (Or.imp id (mv.sent hs))
    rw [e'] at e
    cases (update_self _ _ _).symm.trans e
    exact this

/-- A reveal aims the same team at the same input when a toss is changed. -/
theorem aiming_toss {l : Log G} (h : l.teams m = some t) (τ : Sim.Toss G) (n aim) : aiming A (retoss m t τ l) n aim =
    (aiming A l n aim).map fun z => { z with t := if z.m = m then { t with val := τ } else z.t } := by
  have e (v : Attempt G) : (retoss m t τ l).aims n v aim =
      (l.aims n v aim).map fun z => (z.1, if z.1 = m then { t with val := τ } else z.2.1, z.2.2) := by
    simp only [Core.Record.aims, Option.bind_eq_bind, Option.map_bind]
    refine Option.bind_congr fun m' _ => ?_
    by_cases hm : m' = m
    · subst hm
      simp only [retoss, update_self, h, Option.bind_some, comp_def, Option.map_bind, apply_ite (Option.map _), Option.map_some, if_true,
        Option.map_none]
      rfl
    · simp only [retoss, update_of_ne hm, comp_def, Option.map_bind, apply_ite (Option.map _), Option.map_some, if_neg hm, Option.map_none]
      rfl
  simp only [aiming, e, Option.map_bind, comp_def, Option.map_map]
  rfl
theorem rearm_rearm {t' : Team G} (e : t'.S = t.S) (e' : t'.num = t.num) (arm arm') (b : Box.State S) :
    rearm m t' arm (rearm m t arm' b) = rearm m t arm b := by
  have h (n) : Member t' n ↔ Member t n := by rw [Member, e, e', Member]
  simp only [rearm, update_idem, Option.map_map]
  congr 1; funext n; congr 1; funext v
  by_cases hn : Member t n <;> simp only [comp_apply, relead, h, hn, if_true, if_false]
/-- The members of the arm of a team are its members. -/
theorem exists_members {l : Log G} {n n' : Name G} {j : Join G} (h : l.MayJoin n j) (v c) :
    (∃ k, (Sim.arm shown v n.1 j c).members n k = n') ↔ n'.1 ∈ j.S.honest ∧ n'.2 = j.num n'.1 := by
  constructor
  · rintro ⟨k, rfl⟩
    refine Fin.cases ⟨h.1, h.2.1.symm⟩ (fun k => ⟨?_, rfl⟩) k
    exact mem_of_mem_erase (mem_toList.1 (List.getElem_mem k.2))
  · rintro ⟨h1, h2⟩
    by_cases e : n'.1 = n.1
    · exact ⟨0, Prod.ext e.symm (by rw [h2, e, h.2.1]; rfl)⟩
    · obtain ⟨k, hk, ek⟩ := List.getElem_of_mem (mem_toList.2 (mem_erase.2 ⟨e, h1⟩))
      exact ⟨Fin.succ ⟨k, hk⟩, Prod.ext ek (by rw [h2, ← ek]; rfl)⟩
/-- The toss and the arm of the team that was just drawn. -/
theorem arms_drawn_self (hs : Sound g (u, T)) {ℓ} {j : Join G} (h : u.s.log.MayJoin (i, (u.b.books i).att) j) (keys k τ τ' v) :
    arms (i, (u.b.books i).att) ⟨j.S, j.num, Row.low k + j.base, keys, none, τ'⟩ τ (armOf shown v i (some j) τ)
      (u.drawn i ℓ (some j) keys k τ' none) = u.drawn i ℓ (some j) keys k τ (armOf shown v i (some j) τ) := by
  simp only [arms, retoss, rearm, Joint.drawn, drawnBox, Core.Record.drawn, Option.elim_some, update_idem, Option.map_map]
  congr 2; funext n
  refine Option.map_congr fun e he => ?_
  simp only [comp_apply, Option.not_mem_none, false_and, exists_false, if_false, relead]
  by_cases hn : Member ⟨j.S, j.num, Row.low k + j.base, keys, none, τ'⟩ n
  all_goals rcases ea : armOf shown v i (some j) τ with _ | y
  · simp only [if_pos hn, Option.not_mem_none, false_and, exists_false, if_false, Option.map_none]
    by_cases en : n = (i, (u.b.books i).att)
    · subst en; cases (update_self _ _ _).symm.trans he; rfl
    rw [update_of_ne en] at he
    obtain ⟨w, hw, -, ew⟩ := h.2.2 n.1 (mem_erase.2 ⟨fun e => en (Prod.ext e (hn.2.trans (by rw [e]; exact h.2.1))), hn.1⟩)
    obtain ⟨e1, e2, _ | m', e4, e5⟩ := e
    · rfl
    · obtain ⟨w', hw', ew'⟩ := hs.lead n _ m' he rfl
      rw [show j.num n.1 = n.2 from hn.2.symm] at hw
      cases hw'.symm.trans hw
      cases ew.symm.trans ew'
  rotate_left
  · simp only [if_neg hn, Option.not_mem_none, false_and, exists_false, if_false]
  all_goals
    obtain ⟨j', hj, rfl⟩ := Option.map_eq_some_iff.1 ea
    cases (Option.filter_eq_some_iff.1 hj).1
    have e := exists_members (shown := shown) (n := (i, (u.b.books i).att)) (n' := n) h v τ.c
  · rw [if_neg hn, if_neg fun ⟨_, e1, e2⟩ => hn (e.1 (Option.some.inj e1 ▸ e2))]
  · rw [if_pos hn, if_pos ⟨_, rfl, e.2 hn⟩]; rfl
end RimeCapped.Any.End
