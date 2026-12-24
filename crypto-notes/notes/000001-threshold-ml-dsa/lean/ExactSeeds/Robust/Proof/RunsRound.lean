import ExactSeeds.Robust.Proof.RunsReply
/-! # One round: all honest online parties take one reply -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Runs
open Classical Finset Function Common Robust.Completes
open Protocol (Hold Item Batch Val partsOf newOf topsIn)
open LowerBounds.Exact (law fixedHash)

variable {E : Scene} {r : Request E.Γ} {n : ℕ} {v : List Reply} {st s s' : E.St} {o : Answer E.ρ}
theorem act_runs {Γ : Profile} (p : Local Γ) (n : ℕ) (r : Request Γ) (v : List Reply) (s : Step) :
    (p.act n ⟨r, v, true⟩ s).runs = p.runs.set n ⟨r, v, liveOf s⟩ := by
  unfold Local.act
  split
  · rfl
  · rfl
  · rfl
  · simp [Local.closeRun, Local.close, liveOf]
  · simp [Local.closeRun, Local.close, liveOf]
  · rename_i s _ _ _ _ _ _ _
    cases s <;> simp_all [liveOf]
theorem act_keeps {Γ : Profile} (p : Local Γ) (n : ℕ) (x : Run Γ) (s : Step) :
    (p.act n x s).refused = p.refused ∧ (p.act n x s).audits = p.audits := by
  unfold Local.act
  split <;> exact ⟨rfl, rfl⟩
theorem took_runs {p : Local E.Γ} {x y} (h : p.runs[n]? = some y) :
    (took r n v x p).runs[n]? = some ⟨r, v ++ [x], liveOf (E.stepAt r (v ++ [x]))⟩ := by
  simp only [took]
  rw [act_runs, List.getElem?_set_self (List.getElem?_eq_some_iff.1 h).1]
/-- A reply in the view `v` has closed the attempt of `y` for an audit. -/
def Closes (r : Request E.Γ) (v : List Reply) (y : Refusal E.Γ) : Prop := ∃ u x, u ++ [x] <+: v ∧ y = ⟨r, u ++ [x], y.a⟩ ∧
  y.a < r.attempts.length ∧ r.Refuses (E.eps r (u ++ [x])) u x y.a
theorem mem_took {p : Local E.Γ} {x y} : y ∈ (took r n v x p).refused ↔ y ∈ p.refused ∨ (y = ⟨r, v ++ [x], y.a⟩ ∧
    y.a < r.attempts.length ∧ r.Refuses (E.eps r (v ++ [x])) v x y.a) := by
  simp only [took, (act_keeps ..).1, List.mem_append, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
  rw [or_comm]
  refine or_congr_right ⟨?_, fun h => ⟨y.a, h.2, h.1.symm⟩⟩
  rintro ⟨a, h, rfl⟩
  exact ⟨rfl, h⟩
theorem closes_snoc {x y} : Closes r (v ++ [x]) y ↔ Closes r v y ∨ (y = ⟨r, v ++ [x], y.a⟩ ∧
    y.a < r.attempts.length ∧ r.Refuses (E.eps r (v ++ [x])) v x y.a) := by
  constructor
  · rintro ⟨u, x', h, h'⟩
    rcases List.prefix_concat_iff.1 h with e | e
    · obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.1 e
      exact .inr h'
    · exact .inl ⟨u, x', e, h'⟩
  · rintro (⟨u, x', h, h'⟩ | h)
    exacts [⟨u, x', h.trans (List.prefix_append _ _), h'⟩, ⟨v, x, List.prefix_rfl, h⟩]
theorem closes_last {x a} : Closes r (v ++ [x]) ⟨r, v ++ [x], a⟩ ↔
    a < r.attempts.length ∧ r.Refuses (E.eps r (v ++ [x])) v x a := by
  refine ⟨fun ⟨u, x', _, e, h⟩ => ?_, fun h => ⟨v, x, List.prefix_rfl, rfl, h⟩⟩
  obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.1 (congrArg Refusal.view e)
  exact h

/-- All honest online parties hold the view `v` of their run `n`, which began in the state `st`. -/
structure At (r : Request E.Γ) (n : ℕ) (st : E.St) (v : List Reply) (o : Answer E.ρ) (s : E.St) : Prop where
  runs : ∀ j ∈ r.O \ E.C, (s.party j).runs[n]? = some ⟨r, v, liveOf (E.stepAt r v)⟩
  last : o = E.answerOf r st.values v (E.stepAt r v)
  seen : E.seenOf r st.values v (E.stepAt r v) ⊆ s.seen
  given : ∀ y, y ∈ s.given ↔ y ∈ st.given ∨ y ∈ E.givenOf r st.values v (E.stepAt r v)
  frame : s = { st with party := s.party, errors := s.errors, seen := s.seen, given := s.given }
  others : ∀ j ∉ r.O \ E.C, s.party j = st.party j
  clean : Clean s
  audits : ∀ j ∈ r.O \ E.C, (s.party j).audits = (st.party j).audits ∧
    ∀ y, y ∈ (s.party j).refused ↔ y ∈ (st.party j).refused ∨ Closes r v y
theorem At.values (h : At r n st v o s) : s.values = st.values := by rw [h.frame]
theorem At.owner (h : At r n st v o s) : s.owner = st.owner := by rw [h.frame]
theorem At.settled (h : At r n st v o s) : s.settled = st.settled := by rw [h.frame]
theorem At.sent (h : At r n st v o s) : Sent E.C s r v := fun j hj hc =>
  ⟨_, List.mem_of_getElem? (h.runs j (mem_sdiff.2 ⟨hj, hc⟩)), rfl, List.prefix_rfl⟩
theorem At.grows (h : At r n st v o s) (g : Grows s s') : At r n st v o s' :=
  ⟨by rw [g.party]; exact h.runs, h.last, List.Subset.trans h.seen g.seen, by rw [g.same]; exact h.given,
    by rw [g.same, h.frame], by rw [g.party]; exact h.others, g.clean, by rw [g.party]; exact h.audits⟩

theorem row_mono {a w i} (h : Row s r v a w i) (h2 : s'.errors = s.errors) (h3 : s.seen ⊆ s'.seen) : Row s' r v a w i := by
  unfold Row at h ⊢
  rw [h2]
  split at h
  exacts [h, ⟨h.1, h3 h.2⟩, h3 h, h3 h, h3 h, h.elim]
theorem mayPass_mono {k a w} (h : MayPass E.C s r v k a w) (h1 : Sent E.C s' r v) (h2 : s'.errors = s.errors)
    (h3 : s.seen ⊆ s'.seen) : MayPass E.C s' r v k a w := by
  refine ⟨h1, ?_⟩
  cases k
  · exact fun i hi => row_mono (h.2 i hi) h2 h3
  · exact ⟨fun i hi => row_mono (h.2.1 i hi) h2 h3, h.2.2.imp fun _ e => h3 e⟩
  · exact ⟨row_mono h.2.1 h2 h3, fun c => row_mono (h.2.2 c) h2 h3⟩
  · exact row_mono h.2 h2 h3

/-- What a run needs of its online set: an honest member, and `2f + 1` or more members. -/
structure Online (r : Request E.Γ) : Prop where
  honest : (r.O \ E.C).Nonempty
  card : 2 * E.Γ.f + 1 ≤ #r.O

theorem givenOf_live {t : Step} (h : liveOf t = true) : E.givenOf r st.values v t = [] := by
  cases t <;> first | rfl | simp [liveOf] at h

/-- All honest online parties take the reply `x`. -/
theorem ends_replies (hon : Online r) (h : At r n st v o s) (live : liveOf (E.stepAt r v) = true) {x : Reply}
    (ok : Allowed r v x s) : E.Ends (toAll E.Γ E.ρ E.C r.O (.reply · n x)) s fun o' s' =>
      At r n st (v ++ [x]) o' s' ∧ s'.errors = s.errors ∧ s.seen ⊆ s'.seen ∧
        ∀ j ∈ r.O \ E.C, s'.party j = took r n v x (s.party j) := by
  have runs : ∀ j ∈ r.O \ E.C, (s.party j).runs[n]? = some ⟨r, v, true⟩ := fun j hj => live ▸ h.runs j hj
  set f : Fin E.Γ.N → Local E.Γ → Local E.Γ := fun _ => took r n v x
  refine ends_mono (ends_toAll r.O _ (fun D o' s' =>
    s' = { E.putAll s D f with seen := s'.seen, given := s'.given } ∧ s.seen ⊆ s'.seen ∧
    (∀ y, y ∈ s'.given ↔ y ∈ s.given ∨ (D.Nonempty ∧ y ∈ E.givenOf r s.values (v ++ [x]) (E.stepAt r (v ++ [x])))) ∧
    (D.Nonempty → o' = E.answerOf r s.values (v ++ [x]) (E.stepAt r (v ++ [x])) ∧
      E.seenOf r s.values (v ++ [x]) (E.stepAt r (v ++ [x])) ⊆ s'.seen))
    ⟨by simp, List.Subset.refl _, by simp, fun e => absurd e not_nonempty_empty⟩ fun D hD j hj nj o' s' h' => ?_)
    fun o' s' h' => ?_
  · obtain ⟨e, h1, h2, -⟩ := h'
    have ep : s'.party = (E.putAll s D f).party := by rw [e]
    have ev : s'.values = s.values := by rw [e]; rfl
    have ej : s'.party j = s.party j := by rw [ep, putAll_out nj]
    have sent : Sent E.C s' r v := fun i hi hc => by
      have hi' := runs i (mem_sdiff.2 ⟨hi, hc⟩)
      by_cases c : i ∈ D
      · rw [ep, putAll_in c]
        exact ⟨_, List.mem_of_getElem? (took_runs hi'), rfl, List.prefix_append _ _⟩
      · rw [ep, putAll_out c]
        exact ⟨_, List.mem_of_getElem? hi', rfl, List.prefix_rfl⟩
    have e1 := reply_eq (st := s') (x := x) (ej ▸ runs j hj) (mem_sdiff.1 hj).2
      fun k a g c c' => ev ▸ mayPass_mono (ok k a g c c') sent (by rw [e]; rfl) h1
    have up : update s'.party j (took r n v x (s'.party j)) = (E.putAll s (insert j D) f).party := by
      rw [ej, ep]; exact update_putAll
    rw [up, ev] at e1
    refine ends_ask e1 ⟨by rw [e]; rfl, List.subset_append_of_subset_right _ h1, fun y => ?_,
      fun _ => ⟨rfl, List.subset_append_left _ _⟩⟩
    simp only [List.mem_append, h2, insert_nonempty, true_and]; tauto
  · obtain ⟨e, h1, h2, h3⟩ := h'
    have ep : s'.party = (E.putAll s (r.O \ E.C) f).party := by rw [e]
    have ee : s'.errors = s.errors := by rw [e]; rfl
    rw [h.values] at h2 h3
    refine ⟨⟨fun j hj => ?_, (h3 hon.honest).1, (h3 hon.honest).2, fun y => ?_, ?_, fun j hj => ?_, fun a d => ee ▸ h.clean a d,
      fun j hj => ?_⟩, ee, h1, fun j hj => by rw [ep, putAll_in hj]⟩
    · rw [ep, putAll_in hj]; exact took_runs (runs j hj)
    · rw [h2, h.given, givenOf_live live]; simp [hon.honest]
    · rw [e, h.frame]; rfl
    · rw [ep, putAll_out hj, h.others j hj]
    · rw [ep, putAll_in hj]
      exact ⟨(act_keeps ..).2.trans (h.audits j hj).1, fun y => by rw [mem_took, (h.audits j hj).2, closes_snoc, or_assoc]⟩

/-- The steps at which the coordinator sends a reply that it holds already. -/
inductive Holds (h : Held E.ρ) (r : Request E.Γ) (v : List Reply) : Step → Reply → Prop
  | levels a g : Holds h r v (.levels a g) .tick
  | commit k a g : Holds h r v (.commit k a g) .tick
  | reveal k a g : Holds h r v (.reveal k a g) .pass
  | low a g : Holds h r v (.low a g) (.low (E.lowAt r h v a g))
  | band a g D : Holds h r v (.band a g D) (.band (E.bandAt r h g D))
theorem step_fold {t : Step} (e : E.stepAt r v = t) : r.step (fun a => scale (E.chal r v a).2 (low E.pk.2)) v = t := e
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
end ExactSeeds.Robust.Proof.Runs
