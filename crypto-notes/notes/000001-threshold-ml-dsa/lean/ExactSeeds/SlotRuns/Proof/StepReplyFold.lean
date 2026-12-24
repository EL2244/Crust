import ExactSeeds.SlotRuns.Proof.StepReplyTruth
import ExactSeeds.SlotRuns.Proof.StepReplyFoldMoved
/-! The replies to the rules, in the memory of the parties and in the ideal engine. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof.Setup
open Classical Finset Function Common Engine Relation
open ExactSeeds.Proof (chalOf hintOf stepAt HasSent Has Reach Keeps)
open Protocol (MayPass Sent Shows)
variable {X : Setup} {μ : X.G.Streams} {m : X.Mem} {st st' st₁ st₁' : X.St} {L : BoxLog X.G} {T : X.Tb} {x : X.G.Log}
  {W : VaultLog X.G} {p : X.Pub} {pend : X.Pend} {u v : X.G.Sight} {e : X.G.Msg} {y : X.G.Dg × X.G.Coins} {i j : X.G.H} {n a g : ℕ}
  {k : Check} {c : Rg}
open ExactSeeds.Proof (put Allowed Next step_early_short step_tail)

/-- The memory of the parties takes replies with no draw, and keeps its values. -/
theorem left_fold (l : List Reply) (z : Protocol.Answer X.ρ × X.St) : ∃ z' : Protocol.Answer X.ρ × X.St,
    l.foldlM (fun s z => (X.boxed μ).rules (.reply i n z) s.2) z = pure z' ∧ z'.2.values = z.2.values := by
  induction l generalizing z with
  | nil => exact ⟨z, rfl, rfl⟩
  | cons b l ih =>
    obtain ⟨z₁, e, q⟩ : ∃ z₁ : Protocol.Answer X.ρ × X.St, (X.boxed μ).rules (.reply i n b) z.2 = pure z₁ ∧ z₁.2.values = z.2.values := by
      by_cases h : ∃ r w, (z.2.party i).runs[n]? = some ⟨r, true, w, true⟩
      · obtain ⟨r, w, h⟩ := h
        exact ⟨_, left_reply' h, rfl⟩
      · refine ⟨(.refused, z.2), ?_, rfl⟩
        simp only [boxed, memory]
        split
        · exact (h ⟨_, _, ‹_›⟩).elim
        · rfl
    obtain ⟨z', e', q'⟩ := ih z₁
    exact ⟨z', by rw [List.foldlM_cons, e, pure_bind, e'], q'.trans q⟩
theorem left_close (st : X.St) : ∃ z : Protocol.Answer X.ρ × X.St,
    (X.boxed μ).rules (.closeRun i n) st = pure z ∧ z.2.values = st.values := by
  simp only [boxed, memory, Protocol.host]
  split
  · split_ifs <;> exact ⟨_, rfl, rfl⟩
  · exact ⟨_, rfl, rfl⟩
/-- Both close a live run. -/
theorem both_close (s : Same st st') {r w} (run : (st'.party i).runs[n]? = some ⟨r, true, w, true⟩) : ∃ z z' st₁ st₁',
    (X.boxed μ).rules (.closeRun i n) st = pure (z, st₁) ∧ X.engine (.closeRun i n) st' = .pure (z', st₁') ∧
      Same st₁ st₁' ∧ Moved st' st₁' i n r w w false := by
  have run' : (st.party i).runs[n]? = some ⟨r, true, w, true⟩ := by rw [s]; exact run
  refine ⟨.done, .done, put st i ((st.party i).closeRun X.Γ n ⟨r, true, w, true⟩),
    put st' i ((st'.party i).closeRun X.Γ n ⟨r, true, w, true⟩), ?_, ?_, ?_,
    .of_next (.closeRun i n _ run rfl) rfl rfl rfl rfl run List.prefix_rfl rfl (fun _ => id) fun _ a b => (b a).elim⟩
  · simp only [boxed, memory, Protocol.host, run', if_true]; rfl
  · rw [← Env.law_pure Env.closed]
    refine congrArg LowerBounds.Exact.law ?_
    simp only [Protocol.host, run, if_true]; rfl
  · unfold Same; rw [s]; rfl

theorem right_rule {q z} (h : X.engine q st' = .pure (z, st₁')) :
    lawWith (X.rightHost μ) (X.revealer.rules q x) ((st', W), T) = .pure ((z, x), (st₁', W), T) := by
  change lawWith _ ((·, x) <$> X.asks q) _ = _
  rw [lawWith_map, asks, lawWith_call]
  simp only [beside, inner, h, PMF.pure_map]
/-- The replies of a round: none, the reply to the step, or this and the reply of a step that takes no round. -/
theorem replies_cases (h : X.Grown u) (t : X.Takes u e y) : (u.replies X.t e (X.ch u e) = [] ∧ ¬ u.Ends X.t) ∨
    u.replies X.t e (X.ch u e) = [u.said X.t e] ∨
    (u.replies X.t e (X.ch u e) = [u.said X.t e, .tick] ∧ ∃ a g, X.stepOf u.req (u.view ++ [u.said X.t e]) = .levels a g) ∨
    (u.replies X.t e (X.ch u e) = [u.said X.t e, .pass] ∧ ∃ a g, X.stepOf u.req (u.view ++ [u.said X.t e]) = .verdict .early a g) := by
  by_cases n : u.Ends X.t
  · have q : u.replies X.t e (X.ch u e) = u.said X.t e :: Sched.skipOf X.Γ (X.stepOf u.req (u.view ++ [u.said X.t e])) :=
      List.append_cancel_left (as := u.view) (((next_view (y := y)).symm.trans (Sched.moves n)).trans (List.append_assoc ..))
    rcases Sched.skip_cases (Γ := X.Γ) (X.stepOf u.req (u.view ++ [u.said X.t e])) with k | ⟨-, k, s⟩ | ⟨k, s⟩ <;> rw [k] at q
    exacts [.inr (.inl q), .inr (.inr (.inl ⟨q, s⟩)), .inr (.inr (.inr ⟨q, s⟩))]
  · exact .inl ⟨List.append_right_eq_self.1 (next_view.symm.trans (Sched.stays h t n).1), n⟩
theorem allowed_said (h : X.Grown u) (ok : Allows st u) (z : Reply) :
    Allowed X.Γ X.C (hintOf X.Γ X.H X.pk) X.topOf st u.req u.view z := fun k a g s _ => by
  rw [← h.step] at s
  have := ok k a 0 (by simp only [Sight.check, s])
  rwa [if_neg fun e => Sched.not_early h (e ▸ s)] at this
theorem allowed_early (ok : Allows st u) (g' : Keeps st st₁) (vs : st₁.values = st.values)
    (s : X.stepOf u.req (u.view ++ [u.said X.t e]) = .verdict .early a g) :
    Allowed X.Γ X.C (hintOf X.Γ X.H X.pk) X.topOf st₁ u.req (u.view ++ [u.said X.t e]) .pass := fun k a' g₁ s' _ => by
  obtain ⟨rfl, rfl, rfl⟩ : k = .early ∧ a' = a ∧ g₁ = g := by simpa using s'.symm.trans s
  obtain ⟨sh, len⟩ := step_early_short s
  have S := ExactSeeds.Proof.shape_of s rfl
  have mk : u.step X.t = .mark true := by
    have := S.mark (e := fun a => scale (u.seen a).c (low X.t))
    rwa [List.take_left' (by simpa using len)] at this
  obtain ⟨_, _, _, _, _, _, -, -, -, -, -, -, z⟩ := S
  obtain ⟨rfl, -⟩ := z sh
  obtain ⟨φ, q⟩ : ∃ φ, u.said X.t e = .marks φ := ⟨_, by simp only [Sight.said, mk]; rfl⟩
  have := ok .early 0 φ (by simp only [Sight.check, mk, sh, if_true])
  rw [if_pos rfl] at this
  rw [q, vs]
  exact ExactSeeds.Proof.MayPass.mono this g'
theorem last_answer (o : Order p pend) (f : Filled p.st) (h : p.Leads v) (s : Has p.st j v.req) (vs : st₁.values = p.st.values) :
    Last st₁ (X.vals μ p.m st₁) v (answerAt st₁ v.req v.view) := by
  have e : X.vals μ p.m st₁ = X.vals μ p.m p.st := by simp only [vals, vs]
  have G := Leads.grown h
  have q : X.stepOf v.req v.view = v.step X.t := G.step.symm
  rw [e]
  refine ⟨fun a g k => ⟨_, by simp only [answerAt, q, k]; rfl, fun b l => ?_⟩, fun a g D k => ?_, fun a k => ?_⟩
  · rw [truth_lowOf o f h s k, ← vs]; exact if_pos l
  · simp only [answerAt, q, k, truth_bandOf G k, vs]; rfl
  · simp only [answerAt, q, k, truth_releaseOf o f h s k, vs]; rfl
/-- Both take the replies of a round. -/
theorem both_fold (o : Order p none) (f : Filled p.st) (s : Same st p.st) (run : (p.m.runs i)[n]? = some (some (true, u)))
    (t : X.Takes u e y) (h : p.Leads (X.next u e y)) (ok : Allows p.st u) : ∃ z z' st₁ st₁', ∃ live : Bool,
    (u.replies X.t e (X.ch u e)).foldlM (fun s z => (X.boxed μ).rules (.reply i n z) s.2) (.done, st) = pure (z, st₁) ∧
    (∀ x W T, lawWith (X.rightHost μ) ((u.replies X.t e (X.ch u e)).foldlM (fun s z => X.revealer.rules (.reply i n z) s.2) (.done, x))
      ((p.st, W), T) = .pure ((z', x), (st₁', W), T)) ∧
    Same st₁ st₁' ∧ Moved p.st st₁' i n u.req u.view (X.next u e y).view live ∧ (live ↔ (X.next u e y).Goes X.t) ∧
    Last st₁' (X.vals μ p.m st₁') (X.next u e y) z' := by
  obtain ⟨old, l, goes, -⟩ := o.runs i n u run (by simp)
  have hi : i ∉ X.C := fun k => by simp [o.corrupt i k] at run
  have G := Leads.grown l
  have has : Has p.st i (X.next u e y).req := ⟨_, List.mem_of_getElem? old, rfl⟩
  have next : (X.next u e y).Goes X.t ↔ OnAfter (X.stepOf u.req (X.next u e y).view) := by
    unfold Sight.Goes; rw [(Leads.grown h).step]; rfl
  have la {st₁ : X.St} (vs : st₁.values = p.st.values) := last_answer (μ := μ) o f h has vs
  have two {b : Reply} (q : u.replies X.t e (X.ch u e) = [u.said X.t e, b]) (k : OnAfter (X.stepOf u.req (u.view ++ [u.said X.t e])))
      (ok' : ∀ st₁, Keeps p.st st₁ → st₁.values = p.st.values →
        Allowed X.Γ X.C (hintOf X.Γ X.H X.pk) X.topOf st₁ u.req (u.view ++ [u.said X.t e]) b) : ∃ z z' st₁ st₁', ∃ live : Bool,
      (u.replies X.t e (X.ch u e)).foldlM (fun s z => (X.boxed μ).rules (.reply i n z) s.2) (.done, st) = pure (z, st₁) ∧
      (∀ x W T, lawWith (X.rightHost μ) ((u.replies X.t e (X.ch u e)).foldlM (fun s z => X.revealer.rules (.reply i n z) s.2) (.done, x))
        ((p.st, W), T) = .pure ((z', x), (st₁', W), T)) ∧
      Same st₁ st₁' ∧ Moved p.st st₁' i n u.req u.view (X.next u e y).view live ∧ (live ↔ (X.next u e y).Goes X.t) ∧
      Last st₁' (X.vals μ p.m st₁') (X.next u e y) z' := by
    have vw : (X.next u e y).view = u.view ++ [u.said X.t e] ++ [b] := by rw [next_view, q]; simp
    obtain ⟨s₁, s₁', b₁, e₁, e₁', z₁, m₁, l₁⟩ := both_reply (μ := μ) s old hi (allowed_said G ok (u.said X.t e))
    obtain rfl := l₁.2 k
    obtain ⟨s₂, s₂', b₂, e₂, e₂', z₂, m₂, l₂⟩ := both_reply (μ := μ) z₁ m₁.new hi (ok' _ m₁.keeps m₁.values)
    refine ⟨.done, _, s₂, s₂', b₂, ?_, fun x W T => ?_, z₂, vw ▸ m₁.trans m₂, by rw [next, vw, l₂], la (m₁.trans m₂).values⟩
    · simp only [q, List.foldlM_cons, List.foldlM_nil, e₁, e₂, pure_bind]
    · simp only [q, List.foldlM_cons, List.foldlM_nil, lawWith_seq, right_rule e₁', right_rule e₂', PMF.pure_bind, lawWith_pure, vw]
      rfl
  rcases replies_cases G t with ⟨q, ne⟩ | q | ⟨q, a, g, k⟩ | ⟨q, a, g, k⟩
  · obtain ⟨vw, sp⟩ := Sched.stays G t ne
    refine ⟨.done, .done, st, p.st, true, by rw [q]; rfl, fun x W T => by rw [q]; rfl, s, by rw [vw]; exact .refl old,
      by simpa only [Sight.Goes, sp, true_iff] using goes, ?_⟩
    refine ⟨fun a g k => ?_, fun a g D k => ?_, fun a k => ?_⟩ <;> exact (ne (by simp only [Sight.Ends, sp ▸ k])).elim
  · have vw : (X.next u e y).view = u.view ++ [u.said X.t e] := by rw [next_view, q]
    obtain ⟨s₁, s₁', b₁, e₁, e₁', z₁, m₁, l₁⟩ := both_reply (μ := μ) s old hi (allowed_said G ok (u.said X.t e))
    refine ⟨.done, _, s₁, s₁', b₁, ?_, fun x W T => ?_, z₁, vw ▸ m₁, by rw [next, vw, l₁], la m₁.values⟩
    · simp only [q, List.foldlM_cons, List.foldlM_nil, e₁, pure_bind]
    · simp only [q, List.foldlM_cons, List.foldlM_nil, lawWith_seq, right_rule e₁', PMF.pure_bind, lawWith_pure, vw]
      rfl
  · exact two q (by simp [OnAfter, k]) fun _ _ _ _ _ _ _ z => nomatch z
  · exact two q (by simp [OnAfter, k]) fun _ g' vs => allowed_early ok g' vs k
end ExactSeeds.SlotRuns.Proof.Setup
