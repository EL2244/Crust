import ExactSeeds.Robust.Proof.StepReplyTruth
import ExactSeeds.Robust.Proof.StepReplyFoldMoved
/-! The replies to the rules, in the memory of the parties and in the ideal engine. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Setup.Taking
open Classical Finset Function Common Engine Relation
variable {X : Setup} {μ : X.G.Streams} {m : X.Mem} {st st' st₁ st₁' : X.St} {s : X.Party} {L : X.BoxLog} {T T' : X.Tb} {x : X.G.Log}
  {W : VaultLog X.G} {p : X.Pub} {pend : X.Pend} {u v : X.G.Sight} {e : X.G.Msg} {y : X.G.Dg × X.G.Coins} {i j : X.G.H} {n a g : ℕ}
  {k : Check} {r : Request X.Γ} {au : Bool}

/-- The memory of the parties takes replies with no draw, and keeps its values. -/
theorem left_fold (l : List Reply) (z : Robust.Answer X.ρ × X.Party) : ∃ z' : Robust.Answer X.ρ × X.Party,
    l.foldlM (fun s z => (X.boxed μ).rules (.reply i n z) s.2) z = pure z' ∧ z'.2.1.1.values = z.2.1.1.values := by
  induction l generalizing z with
  | nil => exact ⟨z, rfl, rfl⟩
  | cons b l ih =>
    obtain ⟨z₁, e, q⟩ : ∃ z₁ : Robust.Answer X.ρ × X.St, memo (.reply i n b) z.2.1.1 = pure z₁ ∧ z₁.2.values = z.2.1.1.values := by
      by_cases h : ∃ r w, (z.2.1.1.party i).runs[n]? = some ⟨r, w, true⟩
      · obtain ⟨r, w, h⟩ := h
        exact ⟨_, memo_reply' h, rfl⟩
      · refine ⟨(.refused, z.2.1.1), ?_, rfl⟩
        simp only [memo, memory]
        split
        · exact (h ⟨_, _, ‹_›⟩).elim
        · rfl
    obtain ⟨z', e', q'⟩ := ih (z₁.1, withSt z.2 z₁.2)
    exact ⟨z', by rw [List.foldlM_cons, left_rule e, pure_bind, e'], q'.trans q⟩
theorem left_close (s : X.Party) : ∃ z : Robust.Answer X.ρ × X.Party,
    (X.boxed μ).rules (.closeRun i n) s = pure z ∧ z.2.1.1.values = s.1.1.values := by
  obtain ⟨z, e, q⟩ : ∃ z : Robust.Answer X.ρ × X.St, memo (.closeRun i n) s.1.1 = pure z ∧ z.2.values = s.1.1.values := by
    simp only [memo, memory, host]
    split
    · split_ifs <;> exact ⟨_, rfl, rfl⟩
    · exact ⟨_, rfl, rfl⟩
  exact ⟨_, left_rule e, q⟩
theorem right_rule {q z} (h : X.engine q st' = .pure (z, st₁')) :
    lawWith (X.rightHost μ) (X.revealer.rules q x) ((st', W), T) = .pure ((z, x), (st₁', W), T) := by
  change lawWith _ ((·, x) <$> X.asks q) _ = _
  rw [lawWith_map, asks, lawWith_call]
  simp only [SlotRuns.Proof.beside, inner, h, PMF.pure_map]
/-- Both close a live run. -/
theorem both_close (same : Same s.1.1 st') {w} (run : (st'.party i).runs[n]? = some ⟨r, w, true⟩) : ∃ z z' st₁ st₁',
    (X.boxed μ).rules (.closeRun i n) s = pure (z, withSt s st₁) ∧ X.engine (.closeRun i n) st' = .pure (z', st₁') ∧
      Same st₁ st₁' ∧ Moved st' st₁' i n r w w false := by
  have run' : (s.1.1.party i).runs[n]? = some ⟨r, w, true⟩ := by rw [same]; exact run
  refine ⟨.done, .done, put s.1.1 i ((s.1.1.party i).closeRun n ⟨r, w, true⟩), put st' i ((st'.party i).closeRun n ⟨r, w, true⟩),
    left_rule ?_, ?_, ?_, .of_next (.closeRun i n _ run rfl) rfl rfl rfl rfl run List.prefix_rfl rfl fun _ a b => (b a).elim⟩
  · simp only [memo, memory, host, run', if_true]; rfl
  · rw [← Env.law_pure Env.closed]
    refine congrArg LowerBounds.Exact.law ?_
    simp only [host, run, if_true]; rfl
  · unfold Same; rw [same]; rfl

/-- The replies of a round: none, one, or the reply to the step and the reply of levels that take no round. -/
theorem replies_cases (key : u.key = .inl r) : (u.replies X.t e (X.ch u e) = [] ∧ ¬ u.Ends X.t) ∨
    (∃ z, u.replies X.t e (X.ch u e) = [z]) ∨
    (u.replies X.t e (X.ch u e) = [u.said X.t e, .tick] ∧ ∃ a g, stepOf r (u.view ++ [u.said X.t e]) = .levels a g) := by
  have au := au_false key
  have sp (n : u.Ends X.t) : (u.took X.t e (X.ch u e)).step X.t = stepOf r (u.view ++ [u.said X.t e]) := by
    obtain ⟨l, tk⟩ : ∃ l, u.task = .run r l := by
      unfold Sight.key at key
      split at key <;> cases key
      exact ⟨_, ‹_›⟩
    have h : (u.took X.t e (X.ch u e)).hints X.t = hintOf X.H X.pk r (u.view ++ [u.said X.t e]).head? := by
      funext a
      simp only [Sight.hints, Sight.took, au, ch, key, Sum.elim_inl, hintOf, Bool.false_eq_true, if_false]
    rw [stepOf, stepAt, ← h]
    simp only [Sight.step, Sight.took, tk, if_pos n]
  unfold Sight.replies Sight.skips
  by_cases n : u.Ends X.t
  · rw [if_pos n]
    split_ifs with k
    · exact .inr (.inr ⟨rfl, sp n ▸ k.1⟩)
    · exact .inr (.inl ⟨_, rfl⟩)
  · rw [if_neg n]
    split_ifs with k
    · exact .inr (.inl ⟨_, rfl⟩)
    · exact .inl ⟨rfl, n⟩
theorem allowed_said (h : X.Grown u) (key : u.key = .inl r) (ok : Allows st u) (z : Reply) :
    Allowed X.C (hintOf X.H X.pk) X.topOf st r u.view z := fun k a g s _ => ok r k a g key ((h.step key).trans s)
theorem last_answer (G : X.Grown v) (key : v.key = .inl r) (c : Parts st v) (vs : st₁.values = st.values) :
    Last (X.vals μ m st₁) v (answerAt st.values r v.view) := by
  have e : X.vals μ m st₁ = X.vals μ m st := by simp only [vals, vs]
  have q : stepOf r v.view = v.step X.t := (G.step key).symm
  rw [e]
  refine ⟨fun a g k => ?_, fun a g D k => ?_, fun a k => ?_⟩
  · simp only [answerAt, q, k, truth_lowOf G key c k]
  · simp only [answerAt, q, k, truth_bandOf G key k]; rfl
  · simp only [answerAt, q, k, truth_releaseOf G key c k]; rfl
/-- Both take the replies of a round. -/
theorem both_fold (o : Order p none) (f : Filled p.st) (same : Same s.1.1 p.st) (run : (p.m.tasks false i)[n]? = some (some u))
    (key : u.key = .inl r) (t : X.Takes u e y) (h : p.Leads (X.next u e y)) (ok : Allows p.st u) : ∃ z z' st₁ st₁', ∃ live : Bool,
    (u.replies X.t e (X.ch u e)).foldlM (fun s z => (X.boxed μ).rules (.reply i n z) s.2) (.done, s) = pure (z, withSt s st₁) ∧
    (∀ x W T, lawWith (X.rightHost μ) ((u.replies X.t e (X.ch u e)).foldlM (fun s z => X.revealer.rules (.reply i n z) s.2) (.done, x))
      ((p.st, W), T) = .pure ((z', x), (st₁', W), T)) ∧
    Same st₁ st₁' ∧ Moved p.st st₁' i n r u.view (X.next u e y).view live ∧ (live ↔ (X.next u e y).Goes X.t) ∧
    Last (X.vals μ p.m st₁') (X.next u e y) z' := by
  obtain ⟨hi, -, l, goes, sd, -, old⟩ := o.tasks false i n u run nofun
  have old := old r key
  have G := Leads.grown l
  have G' := Leads.grown h
  have af : X.After u (X.next u e y) := .single ⟨e, y, t, rfl⟩
  have key' : (X.next u e y).key = .inl r := (after_key af).1.trans key
  have next : (X.next u e y).Goes X.t ↔ OnAfter (stepOf r (X.next u e y).view) := by
    unfold Sight.Goes; rw [G'.step key']; rfl
  have la {st₁ : X.St} (vs : st₁.values = p.st.values) :=
    last_answer (μ := μ) (m := p.m) G' key' (parts_after o f l (o.of_said l sd).2.2.1 af) vs
  rcases replies_cases (e := e) key with ⟨q, ne⟩ | ⟨b, q⟩ | ⟨q, a, g, k⟩
  · have vw : (X.next u e y).view = u.view := by rw [next_view, q, List.append_nil]
    have sp : (X.next u e y).step X.t = u.step X.t := by rw [G'.step key', G.step key, vw]
    refine ⟨.done, .done, s.1.1, p.st, true, by rw [q]; rfl, fun x W T => by rw [q]; rfl, same, by rw [vw]; exact .refl old,
      by simpa only [Sight.Goes, sp, true_iff] using goes, ?_⟩
    refine ⟨fun a g k => ?_, fun a g D k => ?_, fun a k => ?_⟩ <;> exact (ne (by simp only [Sight.Ends, sp ▸ k])).elim
  · have vw : (X.next u e y).view = u.view ++ [b] := by rw [next_view, q]
    obtain ⟨s₁, s₁', b₁, e₁, e₁', z₁, m₁, l₁, -⟩ := both_reply same old hi (allowed_said G key ok b)
    refine ⟨.done, _, s₁, s₁', b₁, ?_, fun x W T => ?_, z₁, vw ▸ m₁, by rw [next, vw, l₁], la m₁.values⟩
    · simp only [q, List.foldlM_cons, List.foldlM_nil, left_rule e₁, pure_bind]
    · simp only [q, List.foldlM_cons, List.foldlM_nil, lawWith_seq, right_rule e₁', PMF.pure_bind, lawWith_pure, vw]
  · have vw : (X.next u e y).view = u.view ++ [u.said X.t e] ++ [.tick] := by rw [next_view, q]; simp
    obtain ⟨s₁, s₁', b₁, e₁, e₁', z₁, m₁, l₁, new⟩ := both_reply same old hi (allowed_said G key ok (u.said X.t e))
    obtain rfl := l₁.2 (by simp [OnAfter, k])
    obtain ⟨s₂, s₂', b₂, e₂, e₂', z₂, m₂, l₂, -⟩ := both_reply (z := .tick) z₁ new hi fun _ _ _ _ z => nomatch z
    refine ⟨.done, _, s₂, s₂', b₂, ?_, fun x W T => ?_, z₂, vw ▸ m₁.trans m₂, by rw [next, vw, l₂], la (m₁.trans m₂).values⟩
    · simp only [q, List.foldlM_cons, List.foldlM_nil, left_rule e₁, left_rule (s := withSt s s₁) e₂, pure_bind]
    · simp only [q, List.foldlM_cons, List.foldlM_nil, lawWith_seq, right_rule e₁', right_rule e₂', PMF.pure_bind, lawWith_pure, vw,
        m₁.values]
end ExactSeeds.Robust.Proof.Setup.Taking
