import ExactSeeds.Robust.Proof.StepPlainMild
/-! Approvals, names, joins, spoils, verdicts, closes, drops and restarts. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Outer
open Classical Finset Function Common Engine Setup
variable {X : Setup} {μ : X.G.Streams} {m m' : X.Mem} {y : X.Party} {st st' : X.St} {L : X.BoxLog} {T : X.Tb} {x : X.G.Log}
  {W : VaultLog X.G}

theorem put_runs {i p} (h : p.runs = (st.party i).runs) (j) : (update st.party i p j).runs = (st.party j).runs := by
  by_cases e : j = i
  · subst e; rwa [update_self]
  · rw [update_of_ne e]
theorem put_shrinks {i p l} (h : Shrinks (m.tasks false i) l (st.party i).runs p.runs) (j) :
    Shrinks (m.tasks false j) (update (m.tasks false) i l j) (st.party j).runs (update st.party i p j).runs := by
  by_cases e : j = i
  · subst e; rwa [update_self, update_self]
  · rw [update_of_ne e, update_of_ne e]; exact .refl _ _
/-- What a step of the rules does, with the memory `m'` after it. -/
structure Soft (m m' : X.Mem) (st st' : X.St) : Prop where
  values : st'.values = st.values
  errors : st'.errors = st.errors
  books : Books m' st'
  quiet : Quiet m m' st st'

/-- An ask that passes to the rules. -/
theorem at_pass {z} (hz : Outside z) (h : Inv μ none ((m, y), L, T) ((m, x), (st, W), T)) (later : Later m T m' T)
    (digest : m'.digest = m.digest) (known : m'.known = m.known) (named : m'.named = m.named)
    (k : Leaves (fun r => Soft m m' st r.2) (rule X z st)) :
    Coupled (Good μ (.inr (.plain z)) ((m, y), L, T)) 1 0
      (lawWith X.leftHost ((fun r => (.plain r.1, m', r.2)) <$> (X.boxed μ).rules z y) (L, T))
      (lawWith (X.rightHost μ) ((fun r => (.plain r.1, m', r.2)) <$> X.revealer.rules z x) ((st, W), T)) := by
  refine rules_coupled hz h.tied.same fun r hr => good_pure (z := .inr (.plain z)) fun n => ?_
  have S := engine_leaves k r hr
  exact inv_mild h (engine_next r hr) S.values S.errors S.quiet later S.books digest known (fun _ _ _ _ _ _ => named ▸ rfl) (safe_of n) _ _

theorem at_plain (z) : StepAt X μ (.inr (.plain z)) := stepAt_of fun m y L T x st W h => by
  have bk : Books m st := h.order.books
  have td : X.Tidy m T := h.order.tidy
  have no : Soft m m st st := ⟨rfl, rfl, bk, .same rfl rfl fun _ => rfl⟩
  have yes (i) (p : Local X.Γ) (b : p.runs = (st.party i).runs) : Soft m m st (put st i p) :=
    ⟨rfl, rfl, bk.state rfl, .same rfl rfl (put_runs b)⟩
  cases z with
  | go | verdict | start | top | look | reply | audit | audited => exact at_refused h
  | approve i msg => exact at_pass trivial h (.refl td) rfl rfl rfl (yes i _ rfl)
  | spoil b =>
    refine at_pass trivial h (.refl td) rfl rfl rfl ?_
    simp only [host]; split
    · rename_i r e
      exact ⟨rfl, rfl, bk.spoil e rfl, .same rfl rfl fun _ => rfl⟩
    · exact no
  | closeAttempt i a =>
    refine at_pass trivial h (.refl td) rfl rfl rfl ?_
    simp only [host]; split_ifs
    exacts [yes i _ rfl, no]
  | drop i k a =>
    refine at_pass trivial h (.refl td) rfl rfl rfl ?_
    simp only [host]; split_ifs
    exacts [yes i _ rfl, no]
  | join i b =>
    refine at_pass trivial h (.same td rfl rfl fun g y e => (Option.filter_eq_some_iff.1 e).1) rfl rfl rfl ?_
    have no : Soft m { m with offers := fun g => (m.offers g).filter (·.b ≠ b) } st st := ⟨rfl, rfl, bk.join rfl b, .same rfl rfl fun _ => rfl⟩
    simp only [host]; split
    · split_ifs
      exacts [⟨rfl, rfl, bk.join (by rfl) b, .same rfl rfl (put_runs rfl)⟩, no]
    · exact no
  | name r => exact at_pass trivial h (.request td bk.lt r) rfl rfl rfl ⟨rfl, rfl, bk.request r rfl, .same rfl rfl fun _ => rfl⟩
  | restart i =>
    refine at_pass trivial h (.same td rfl rfl fun _ _ => id) rfl rfl rfl
      ⟨rfl, rfl, bk.aside (by rfl) _ _ _ _ _, put_shrinks ⟨by simp, by simp, fun n => ?_⟩, fun j n u k => ?_, fun j z k => ?_⟩
    · have l : (m.tasks false i).length = (st.party i).runs.length := h.order.length i
      by_cases k : n < (m.tasks false i).length
      · exact .inr ⟨by simp [k], (st.party i).runs[n], by simp, by simp [← l, k]⟩
      · exact .inl ⟨by simp [not_lt.1 k], by simp [l ▸ not_lt.1 k]⟩
    · by_cases e : j = i
      · simp only [e, update_self, List.getElem?_map, Option.map_eq_some_iff, reduceCtorEq, and_false, exists_false] at k
      · simpa only [update_of_ne e] using k
    · by_cases e : j = i
      · simp [e] at k
      · simpa only [update_of_ne e] using k
  | closeRun i n =>
    refine at_pass trivial h (.same td rfl rfl fun _ _ => id) rfl rfl rfl ?_
    have l : (m.tasks false i).length = (st.party i).runs.length := h.order.length i
    have shut {z} (e : (st.party i).runs[n]? = some z) : Shrinks (m.tasks false i) ((m.tasks false i).set n none) (st.party i).runs
        ((st.party i).runs.set n { z with live := false }) := by
      refine ⟨by simp, by simp, fun n' => ?_⟩
      have k := (List.getElem?_eq_some_iff.1 e).1
      by_cases d : n = n'
      · subst d; exact .inr ⟨List.getElem?_set_self (l ▸ k), z, e, List.getElem?_set_self k⟩
      · exact .inl ⟨List.getElem?_set_ne d, List.getElem?_set_ne d⟩
    have soft {p} (k : Shrinks (m.tasks false i) ((m.tasks false i).set n none) (st.party i).runs p.runs) :
        Soft m (m.put false i n none) st (put st i p) :=
      ⟨rfl, rfl, bk.aside (by rfl) _ _ _ _ _, put_shrinks k, fun _ _ _ => id, fun _ _ => id⟩
    have stay (k : Shrinks (m.tasks false i) ((m.tasks false i).set n none) (st.party i).runs (st.party i).runs) :
        Soft m (m.put false i n none) st st := by
      have := soft k
      rwa [put, update_eq_self] at this
    simp only [host]; split
    · rename_i z e
      split_ifs with d
      · exact soft (shut e)
      · refine stay ?_
        have := shut e
        rw [show ({ z with live := false } : Run X.Γ) = z by cases z; simp_all] at this
        obtain ⟨k, rfl⟩ := List.getElem?_eq_some_iff.1 e
        rwa [List.set_getElem_self] at this
    · rename_i e
      refine stay ?_
      rw [List.set_eq_of_length_le (l ▸ List.getElem?_eq_none_iff.1 e)]; exact .refl _ _

theorem at_verdict (i b pass points) : StepAt X μ (.inr (.verdict i b pass points)) := stepAt_of fun m q L T x st W h => by
  have o := h.order
  have same : q.1.1 = { st with errors := q.1.1.errors, seen := q.1.1.seen } := h.tied.same
  have k : ∀ r ∈ (X.engine (.verdict i b pass) st).support, r = (.refused, st) ∨ ∃ B, st.batches[b]? = some B ∧
      r = (.done, { put st i ((st.party i).verdict b B.req pass) with
        batches := st.batches.set b { B with passed := B.passed || pass } }) := by
    refine engine_leaves ?_
    simp only [host]; split
    · split_ifs
      exacts [.inr ⟨_, ‹_›, rfl⟩, .inl rfl]
    · exact .inl rfl
  refine rules_coupled (z := .verdict i b pass) trivial same fun r hr => ?_
  have next := engine_next r hr
  rcases k r hr with rfl | ⟨B, e, rfl⟩
  · rw [← same]; exact at_refused h
  refine good_pure (z := .inr (.verdict i b pass points)) fun n => ?_
  refine inv_mild h next rfl rfl (.same ?_ ?_ (put_runs rfl)) (.same o.tidy ?_ ?_ ?_) (o.books.verdict pass points e rfl) ?_ ?_
    (fun c d k w a l => ?_) (safe_of n) _ _
  all_goals split_ifs with t
  any_goals first | rfl | exact fun _ _ => id
  exact (if_neg (by rcases a with a | a <;> rw [a] <;> rintro ⟨⟩; exact t.2 d)).symm
end ExactSeeds.Robust.Proof.Outer
