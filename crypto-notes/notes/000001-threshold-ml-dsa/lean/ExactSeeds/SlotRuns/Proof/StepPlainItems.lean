import ExactSeeds.SlotRuns.Proof.StepPlainCalls
/-! Approvals, names, joins, spoils, verdicts, closes, drops and restarts. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof.Outer
open Classical Finset Function Common Engine Setup
open ExactSeeds.Proof (Going Passed put)
variable {X : Setup} {μ : X.G.Streams} {m m' : X.Mem} {st₀ st st' : X.St} {L : BoxLog X.G} {T : X.Tb} {x : X.G.Log}
  {W : VaultLog X.G}

theorem put_tokens {i p} (h : ∀ t ∈ p.tokens, t ∈ (st.party i).tokens) (j) :
    ∀ t ∈ (update st.party i p j).tokens, t ∈ (st.party j).tokens := by
  by_cases e : j = i
  · subst e; rwa [update_self]
  · rw [update_of_ne e]; exact fun _ => id
theorem put_runs {i p} (h : p.runs = (st.party i).runs) (j) : (update st.party i p j).runs = (st.party j).runs := by
  by_cases e : j = i
  · subst e; rwa [update_self]
  · rw [update_of_ne e]
theorem put_shuts {i p l} (h : Shuts (m.runs i) l (st.party i).runs p.runs) (j) :
    Shuts (m.runs j) (update m.runs i l j) (st.party j).runs (update st.party i p j).runs := by
  by_cases e : j = i
  · subst e; rwa [update_self, update_self]
  · rw [update_of_ne e, update_of_ne e]; exact .refl _ _
variable (X) in
/-- A step that changes neither requests, passes nor runs. -/
structure Soft (st st' : X.St) : Prop where
  values : st'.values = st.values
  errors : st'.errors = st.errors
  tokens : ∀ i, ∀ t ∈ (st'.party i).tokens, t ∈ (st.party i).tokens
  going : ∀ b, Going st' b ↔ Going st b
  passed : ∀ b, Passed st' b ↔ Passed st b
theorem Soft.refl (st : X.St) : Soft X st st := ⟨rfl, rfl, fun _ _ => id, fun _ => .rfl, fun _ => .rfl⟩
theorem Soft.put {i p} (h : ∀ t ∈ p.tokens, t ∈ (st.party i).tokens) : Soft X st (put st i p) :=
  ⟨rfl, rfl, put_tokens h, fun _ => .rfl, fun _ => .rfl⟩

/-- An ask that passes to the rules, with the memory `m'` after it. -/
theorem at_pass {y} (hy : Outside y) (h : Inv μ none ((m, st₀), L, T) ((m, x), (st, W), T)) (digest : m'.digest = m.digest)
    (known : m'.known = m.known) (offers : ∀ g y, m'.offers g = some y → m.offers g = some y) (named : m'.named = m.named)
    (passed : m'.passed = m.passed) (k : Leaves (fun r => Soft X st r.2 ∧ m'.reqs = r.2.batches.map (·.req) ∧
      ∀ i, Shuts (m.runs i) (m'.runs i) (st.party i).runs (r.2.party i).runs) (rule X y st)) :
    Coupled (Good μ (.inr (.plain y)) ((m, st₀), L, T)) 1 0
      (lawWith (leftHost X) ((fun r => (.plain r.1, m', r.2)) <$> (X.boxed μ).rules y st₀) (L, T))
      (lawWith (rightHost X μ) ((fun r => (.plain r.1, m', r.2)) <$> X.revealer.rules y x) ((st, W), T)) := by
  refine rules_coupled hy h.tied.same fun r hr => good_pure (z := .inr (.plain y)) fun n => ?_
  obtain ⟨S, reqs, runs⟩ := engine_leaves k r hr
  exact inv_mild h ⟨engine_next r hr, S.values, S.errors, S.tokens, S.going⟩ runs digest known offers (fun _ _ _ _ _ _ => named ▸ rfl)
    reqs (fun b => by rw [passed, S.passed]; exact h.order.passed b) (safe_of n) _ _

theorem at_plain (y) : StepAt X μ (.inr (.plain y)) := stepAt_of fun m st₀ L T x st W h => by
  have reqs : m.reqs = st.batches.map (·.req) := h.order.reqs
  have no : Soft X st st ∧ m.reqs = st.batches.map (·.req) ∧ ∀ i, Shuts (m.runs i) (m.runs i) (st.party i).runs (st.party i).runs :=
    ⟨.refl _, reqs, fun _ => .refl _ _⟩
  have yes (i) (p : Protocol.Local X.Γ.N) (a : p.tokens = (st.party i).tokens) (b : p.runs = (st.party i).runs) :
      Soft X st (put st i p) ∧ m.reqs = (put st i p).batches.map (·.req) ∧
        ∀ j, Shuts (m.runs j) (m.runs j) (st.party j).runs ((put st i p).party j).runs :=
    ⟨.put (a ▸ fun _ => id), reqs, fun j => by rw [put, put_runs b]; exact .refl _ _⟩
  cases y with
  | go | verdict | start | approved | top | look | reply => exact at_refused h
  | approve i msg => exact at_pass trivial h rfl rfl (fun _ _ => id) rfl rfl (yes i _ rfl rfl)
  | spoil b =>
    refine at_pass trivial h rfl rfl (fun _ _ => id) rfl rfl ?_
    simp only [Protocol.host]; split
    · rename_i r e
      exact ⟨⟨rfl, rfl, fun _ _ => id, set_same e _ .rfl, set_same e _ .rfl⟩, reqs.trans (map_set_same e _ (by rfl)).symm, no.2.2⟩
    · exact no
  | closeAttempt i a =>
    refine at_pass trivial h rfl rfl (fun _ _ => id) rfl rfl ?_
    simp only [Protocol.host]; split_ifs
    exacts [yes i _ rfl rfl, no]
  | drop i k a =>
    refine at_pass trivial h rfl rfl (fun _ _ => id) rfl rfl ?_
    simp only [Protocol.host]; split_ifs
    exacts [yes i _ rfl rfl, no]
  | join i b =>
    refine at_pass trivial h rfl rfl (fun g y e => (Option.filter_eq_some_iff.1 e).1) rfl rfl ?_
    simp only [Protocol.host]; split
    · split_ifs
      exacts [yes i _ rfl rfl, no]
    · exact no
  | name r =>
    refine at_pass trivial h rfl rfl (fun _ _ => id) rfl rfl
      ⟨⟨rfl, rfl, fun _ _ => id, append_iff _ (by simp), append_iff _ (by simp)⟩, ?_, no.2.2⟩
    show m.reqs ++ [r] = _
    rw [reqs, List.map_append]; rfl
  | restart i =>
    refine at_pass trivial h rfl rfl (fun _ _ => id) rfl rfl ⟨.put (by simp), reqs, put_shuts ⟨by simp, by simp, fun n => ?_⟩⟩
    have l : (m.runs i).length = (st.party i).runs.length := h.order.length i
    by_cases k : n < (m.runs i).length
    · exact .inr ⟨by simp [k], (st.party i).runs[n], by simp, by simp [← l, k]⟩
    · exact .inl ⟨by simp [not_lt.1 k], by simp [l ▸ not_lt.1 k]⟩
  | closeRun i n =>
    refine at_pass trivial h rfl rfl (fun _ _ => id) rfl rfl ?_
    have l : (m.runs i).length = (st.party i).runs.length := h.order.length i
    have shut {z} (e : (st.party i).runs[n]? = some z) :
        Shuts (m.runs i) ((m.runs i).set n none) (st.party i).runs ((st.party i).runs.set n { z with live := false }) := by
      refine ⟨by simp, by simp, fun n' => ?_⟩
      have k := (List.getElem?_eq_some_iff.1 e).1
      by_cases d : n = n'
      · subst d; exact .inr ⟨List.getElem?_set_self (l ▸ k), z, e, List.getElem?_set_self k⟩
      · exact .inl ⟨List.getElem?_set_ne d, List.getElem?_set_ne d⟩
    have stay (k : Shuts (m.runs i) ((m.runs i).set n none) (st.party i).runs (st.party i).runs) (j) :
        Shuts (m.runs j) ((m.put i n none).runs j) (st.party j).runs (st.party j).runs := by
      have := put_shuts k j
      rwa [update_eq_self] at this
    simp only [Protocol.host]; split
    · rename_i z e
      split_ifs with d
      · exact ⟨.put fun _ => id, reqs, put_shuts (shut e)⟩
      · refine ⟨.refl _, reqs, stay ?_⟩
        have := shut e
        obtain ⟨k, rfl⟩ := List.getElem?_eq_some_iff.1 e
        rwa [← Bool.eq_false_iff.2 d, List.set_getElem_self] at this
    · rename_i e
      refine ⟨.refl _, reqs, stay ?_⟩
      rw [List.set_eq_of_length_le (l ▸ List.getElem?_eq_none_iff.1 e)]; exact .refl _ _

theorem at_verdict (i b pass points) : StepAt X μ (.inr (.verdict i b pass points)) := stepAt_of fun m st₀ L T x st W h => by
  have o := h.order
  have same : st₀ = { st with errors := st₀.errors, seen := st₀.seen } := h.tied.same
  have k : ∀ r ∈ (X.engine (.verdict i b pass) st).support, r = (.refused, st) ∨ ∃ B, st.batches[b]? = some B ∧
      r = (.done, { put st i ((st.party i).verdict b B.req pass) with
        batches := st.batches.set b { B with passed := B.passed || pass } }) := by
    refine engine_leaves ?_
    simp only [Protocol.host]; split
    · split_ifs
      exacts [.inr ⟨_, ‹_›, rfl⟩, .inl rfl]
    · exact .inl rfl
  refine rules_coupled (y := .verdict i b pass) trivial same fun r hr => ?_
  have next := engine_next r hr
  rcases k r hr with rfl | ⟨B, e, rfl⟩
  · rw [← same]; exact at_refused h
  refine good_pure (z := .inr (.verdict i b pass points)) fun n => ?_
  have old : m.passed b ↔ B.passed = true := (o.passed b).trans ⟨fun ⟨D, a, d⟩ => by cases e.symm.trans a; exact d, fun d => ⟨B, e, d⟩⟩
  refine inv_mild h ⟨next, rfl, rfl, put_tokens fun _ => id, set_same e _ .rfl⟩ (fun j => ?_) ?_ ?_ ?_ (fun c d k w a l => ?_) ?_
    (fun c => ?_) (safe_of n) _ _
  · rw [put, put_runs (p := (st.party i).verdict b B.req pass) rfl]
    split_ifs <;> exact .refl _ _
  · split_ifs <;> rfl
  · split_ifs <;> rfl
  · split_ifs <;> exact fun _ _ => id
  · split_ifs with t
    · exact (if_neg (by rcases a with a | a <;> rw [a] <;> rintro ⟨⟩; exact t.2 d)).symm
    · rfl
  · refine Eq.trans ?_ (o.reqs.trans (map_set_same e _ (by rfl)).symm)
    split_ifs <;> rfl
  · refine Iff.trans ?_ (set_iff e (·.passed = true) c).symm
    by_cases d : c = b
    · subst d
      rw [if_pos rfl]
      split_ifs with t
      · simp [t.1]
      · rw [old] at t ⊢; simp only [Bool.or_eq_true]; tauto
    · rw [if_neg d]
      refine Iff.trans ?_ (o.passed c)
      split_ifs
      · exact iff_of_eq (update_of_ne d _ _)
      · rfl
end ExactSeeds.SlotRuns.Proof.Outer
