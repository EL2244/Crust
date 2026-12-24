import ExactSeeds.Proof.RunsReply
/-! # One round: all honest online parties take one reply -/
noncomputable section
namespace ExactSeeds.Proof.Runs
open Classical Finset Function Common Protocol Completes
open LowerBounds.Exact (law fixedHash)

variable {E : Scene} {r : RunReq E.Γ.N} {n : ℕ} {v : List Reply} {st s s' : E.St} {o : Answer E.ρ}
theorem act_runs {Γ : Profile} {N : ℕ} (p : Local N) (n : ℕ) (r : RunReq N) (v : List Reply) (s : Step) :
    (p.act Γ n ⟨r, true, v, true⟩ s).runs = p.runs.set n ⟨r, true, v, liveOf s⟩ := by
  unfold Local.act
  split
  · rfl
  · split_ifs <;> rfl
  · split_ifs <;> rfl
  · split_ifs <;> rfl
  · simp [Local.closeRun, Local.close, liveOf]
  · simp [Local.closeRun, Local.close, liveOf]
  · rename_i s _ _ _ _ _ _ _ _
    cases s <;> simp_all [liveOf]
theorem took_runs {p : Local E.Γ.N} {x} (h : p.runs[n]? = some x) :
    (took r n v p).runs[n]? = some ⟨r, true, v, liveOf (E.stepAt r v)⟩ := by
  rw [took, act_runs, List.getElem?_set_self (List.getElem?_eq_some_iff.1 h).1]

/-- All honest online parties hold the view `v` of their run `n`, which began in the state `st`. -/
structure At (r : RunReq E.Γ.N) (n : ℕ) (st : E.St) (v : List Reply) (o : Answer E.ρ) (s : E.St) : Prop where
  runs : ∀ j ∈ r.O \ E.C, (s.party j).runs[n]? = some ⟨r, true, v, liveOf (E.stepAt r v)⟩
  last : o = E.answerOf r st.values v (E.stepAt r v)
  seen : E.seenOf r st.values v (E.stepAt r v) ⊆ s.seen
  given : ∀ y, y ∈ s.given ↔ y ∈ st.given ∨ y ∈ E.givenOf r st.values v (E.stepAt r v)
  frame : s = { st with party := s.party, errors := s.errors, seen := s.seen, given := s.given }
  others : ∀ j ∉ r.O \ E.C, s.party j = st.party j
  clean : Clean s
theorem At.values (h : At r n st v o s) : s.values = st.values := by rw [h.frame]
theorem At.owner (h : At r n st v o s) : s.owner = st.owner := by rw [h.frame]
theorem At.settled (h : At r n st v o s) : s.settled = st.settled := by rw [h.frame]
theorem At.sent (h : At r n st v o s) : Sent E.Γ E.C s r v := fun j hj hc =>
  ⟨_, List.mem_of_getElem? (h.runs j (mem_sdiff.2 ⟨hj, hc⟩)), rfl, rfl, List.prefix_rfl⟩
theorem At.grows (h : At r n st v o s) (g : Grows s s') : At r n st v o s' :=
  ⟨by rw [g.party]; exact h.runs, h.last, List.Subset.trans h.seen g.seen, by rw [g.same]; exact h.given,
    by rw [g.same, h.frame], by rw [g.party]; exact h.others, g.clean⟩

theorem Sent.take {Γ : Profile} {C : Finset (Fin Γ.N)} {τ : Type} {s : State Γ.N τ} {r v} (h : Sent Γ C s r v) (k : ℕ) :
    Sent Γ C s r (v.take k) := fun j hj hc =>
  let ⟨x, a, b, c, d⟩ := h j hj hc
  ⟨x, a, b, c, (List.take_prefix _ _).trans d⟩
theorem mayPass_mono {k a w} (h : MayPass E.Γ E.C s r v k a w) (h1 : Sent E.Γ E.C s' r v) (h2 : s'.errors = s.errors)
    (h3 : s.seen ⊆ s'.seen) : MayPass E.Γ E.C s' r v k a w := by
  unfold MayPass at h ⊢
  split at h
  · rw [h2]
    cases k
    · exact ⟨h1, ⟨h.2.1.1, h.2.1.2.1, h3 h.2.1.2.2.1, h3 h.2.1.2.2.2⟩, h.2.2.1, h3 h.2.2.2.1, h3 h.2.2.2.2⟩
    · exact ⟨Sent.take h1 4, ⟨h.2.1.1, h.2.1.2.1, h3 h.2.1.2.2.1, h3 h.2.1.2.2.2⟩, h.2.2.imp fun _ e => h3 e⟩
    · exact ⟨h1, h.2.1.imp fun _ e => ⟨e.1, h3 e.2⟩, fun c => ⟨(h.2.2 c).1, h3 (h.2.2 c).2.1, h3 (h.2.2 c).2.2⟩⟩
    · exact ⟨h1, h.2.imp fun _ e => ⟨e.1, h3 e.2⟩⟩
  · exact h.elim

/-- What a run needs of its online set: an honest member, and that all members together open each place of Low. -/
structure Online (r : RunReq E.Γ.N) : Prop where
  honest : (r.O \ E.C).Nonempty
  card : #r.O = E.Γ.T
  opens : ∀ k, E.Γ.Opens r.O k r.O

theorem givenOf_live {t : Step} (h : liveOf t = true) : E.givenOf r st.values v t = [] := by
  cases t <;> first | rfl | simp [liveOf] at h

/-- All honest online parties take the reply `x`. -/
theorem ends_replies (hon : Online r) (h : At r n st v o s) (live : liveOf (E.stepAt r v) = true) {x : Reply}
    (ok : Allowed r v x s) : E.Ends (toAll E.Γ E.ρ E.C r.O (.reply · n x)) s fun o' s' =>
      At r n st (v ++ [x]) o' s' ∧ s'.errors = s.errors ∧ s.seen ⊆ s'.seen ∧
        ∀ j ∈ r.O \ E.C, s'.party j = took r n (v ++ [x]) (s.party j) := by
  have runs : ∀ j ∈ r.O \ E.C, (s.party j).runs[n]? = some ⟨r, true, v, true⟩ := fun j hj => live ▸ h.runs j hj
  set f : Fin E.Γ.N → Local E.Γ.N → Local E.Γ.N := fun _ => took r n (v ++ [x])
  refine ends_mono (ends_toAll r.O _ (fun D o' s' =>
    s' = { E.putAll s D f with seen := s'.seen, given := s'.given } ∧ s.seen ⊆ s'.seen ∧
    (∀ y, y ∈ s'.given ↔ y ∈ s.given ∨ (D.Nonempty ∧ y ∈ E.givenOf r s.values (v ++ [x]) (E.stepAt r (v ++ [x])))) ∧
    (D = r.O \ E.C → o' = E.answerOf r s.values (v ++ [x]) (E.stepAt r (v ++ [x])) ∧
      E.seenOf r s.values (v ++ [x]) (E.stepAt r (v ++ [x])) ⊆ s'.seen))
    ⟨by simp, List.Subset.refl _, by simp, fun e => absurd e.symm hon.honest.ne_empty⟩ fun D hD j hj nj o' s' h' => ?_)
    fun o' s' h' => ?_
  · obtain ⟨e, h1, h2, -⟩ := h'
    have ep : s'.party = (E.putAll s D f).party := by rw [e]
    have ev : s'.values = s.values := by rw [e]; rfl
    have ej : s'.party j = s.party j := by rw [ep, putAll_out nj]
    have sent : Sent E.Γ E.C s' r v := fun i hi hc => by
      have hi' := runs i (mem_sdiff.2 ⟨hi, hc⟩)
      by_cases c : i ∈ D
      · rw [ep, putAll_in c]
        exact ⟨_, List.mem_of_getElem? (took_runs hi'), rfl, rfl, List.prefix_append _ _⟩
      · rw [ep, putAll_out c]
        exact ⟨_, List.mem_of_getElem? hi', rfl, rfl, List.prefix_rfl⟩
    obtain ⟨o'', more, e1, e2⟩ := reply_eq (st := s') (x := x) (ej ▸ runs j hj) (mem_sdiff.1 hj).2
      fun k a g c c' => ev ▸ mayPass_mono (ok k a g c c') sent (by rw [e]; rfl) h1
    have up : update s'.party j (took r n (v ++ [x]) (s'.party j)) = (E.putAll s (insert j D) f).party := by
      rw [ej, ep]; exact update_putAll
    rw [up, ev] at e1 e2
    refine ends_ask e1 ⟨by rw [e]; rfl, List.subset_append_of_subset_right _ h1, fun y => ?_, fun c => ?_⟩
    · simp only [List.mem_append, h2, insert_nonempty, true_and]; tauto
    · obtain ⟨e3, e4⟩ := e2 fun k _ => by
        convert hon.opens k
        refine filter_true_of_mem fun i hi => ?_
        by_cases hc : i ∈ E.C
        · exact .inl hc
        · have hi' := mem_sdiff.2 ⟨hi, hc⟩
          refine .inr ⟨⟨r, true, v ++ [x], liveOf (E.stepAt r (v ++ [x]))⟩, ?_, rfl, rfl, List.prefix_rfl⟩
          show _ ∈ ((E.putAll s (insert j D) f).party i).runs
          rw [putAll_in (c ▸ hi')]
          exact List.mem_of_getElem? (took_runs (runs i hi'))
      exact ⟨e3, e4 ▸ List.subset_append_left _ _⟩
  · obtain ⟨e, h1, h2, h3⟩ := h'
    have ep : s'.party = (E.putAll s (r.O \ E.C) f).party := by rw [e]
    have ee : s'.errors = s.errors := by rw [e]; rfl
    rw [h.values] at h2 h3
    refine ⟨⟨fun j hj => ?_, (h3 rfl).1, (h3 rfl).2, fun y => ?_, ?_, fun j hj => ?_, fun a d => ee ▸ h.clean a d⟩, ee, h1,
      fun j hj => by rw [ep, putAll_in hj]⟩
    · rw [ep, putAll_in hj]; exact took_runs (runs j hj)
    · rw [h2, h.given, givenOf_live live]; simp [hon.honest]
    · rw [e, h.frame]; rfl
    · rw [ep, putAll_out hj, h.others j hj]

/-- The steps at which the coordinator sends a reply that it holds already. -/
inductive Holds (h : Held E.ρ) (r : RunReq E.Γ.N) (v : List Reply) : Step → Reply → Prop
  | levels a g : Holds h r v (.levels a g) .tick
  | verdict k a g : Holds h r v (.verdict k a g) .pass
  | low a g : Holds h r v (.low a g) (.low (E.lowAt r h v a g))
  | band a g D : Holds h r v (.band a g D) (.band (E.bandAt r h g D))
theorem step_fold {t : Step} (e : E.stepAt r v = t) : step E.Γ r (fun a => scale (E.chal r v a).2 (low E.pk.2)) v = t := e
/-- A round in which the coordinator holds the reply. -/
theorem ends_held (hon : Online r) (h : At r n st v o s) {t : Step} {x : Reply} (e : E.stepAt r v = t)
    (hx : Holds st.values r v t x) (ok : Allowed r v x s) {left : ℕ} {Post}
    (k : ∀ o' s', At r n st (v ++ [x]) o' s' → s'.errors = s.errors → s.seen ⊆ s'.seen →
      E.Ends (rounds E.H E.Γ E.ρ E.C E.pk r n left (v ++ [x]) o') s' Post) :
    E.Ends (rounds E.H E.Γ E.ρ E.C E.pk r n (left + 1) v o) s Post := by
  have := ends_bind (ends_replies hon h (by rw [e]; cases hx <;> rfl) ok) fun o' s' h' => k o' s' h'.1 h'.2.1 h'.2.2.1
  rw [rounds, challenges_fixed, pure_bind, step_fold e, h.last, e]
  cases hx <;> exact this
/-- The run ends at a stop, and at the release. -/
theorem ends_stop (h : At r n st v o s) (e : E.stepAt r v = .stop) {left : ℕ} {Post} (k : Post (none, v) s) :
    E.Ends (rounds E.H E.Γ E.ρ E.C E.pk r n (left + 1) v o) s Post := by
  rw [rounds, challenges_fixed, pure_bind, step_fold e, h.last, e]; exact ends_pure k
theorem ends_release (h : At r n st v o s) {a} (e : E.stepAt r v = .release a) {left : ℕ} {Post}
    (k : Post (some (E.sigAt r st.values v a), v) s) :
    E.Ends (rounds E.H E.Γ E.ρ E.C E.pk r n (left + 1) v o) s Post := by
  rw [rounds, challenges_fixed, pure_bind, step_fold e, h.last, e]; exact ends_pure k
end ExactSeeds.Proof.Runs
