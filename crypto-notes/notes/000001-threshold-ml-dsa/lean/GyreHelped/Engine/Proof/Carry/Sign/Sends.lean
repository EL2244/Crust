import GyreHelped.Engine.Proof.Carry.Sign.Reads
/-! # What a helper sends in a batch reads its tapes and covers within their counts

At any view, what a helper sends in a batch reads the program's tape and the first take's covers only after the first take and
below the program's counts, and the check's tape and the second take's covers only after the second take and below the counts that
the check dealt (`batch_sends`). The result with which a batch passes is that of its circuit along the view's rounds
(`batch_follow`). -/
noncomputable section
namespace GyreHelped.Engine.SignLift
open Classical Finset Function Common Polynomial
open scoped BigOperators

variable {κ : ℕ} {S α β : Type}

theorem coversUsed_le (A B : List (Input κ)) : coversUsed (A ++ .taken :: B) ≤ showCount B := by
  induction B using List.reverseRecOn with
  | nil => simp [coversUsed]
  | append_singleton B i ih =>
    unfold coversUsed showCount at *
    rw [← List.cons_append, ← List.append_assoc, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.takeWhile_cons, List.map_append, List.sum_append]
    cases i <;> simp at ih ⊢ <;> omega

theorem takesIn_append (A B : List (Input κ)) : takesIn (A ++ B) = takesIn A + takesIn B := by
  simp [takesIn, List.filter_append]
theorem takesIn_shown (os : List (List (Fin κ → Fq))) : takesIn (os.map Input.shown) = 0 := by
  induction os with
  | nil => rfl
  | cons o os ih => simpa [takesIn] using ih
theorem dealsIn_shown (os : List (List (Fin κ → Fq))) : dealsIn (os.map Input.shown) = 0 := by
  induction os with
  | nil => rfl
  | cons o os ih => simpa [dealsIn] using ih

/-- While a circuit has not ended, its plan stands at one round whatever follows it, within the circuit's count of shows. -/
theorem plan_none (k k' : α → List (Show S × (Fin κ → Fq)) → Plan κ S β) :
    ∀ (c : Circ κ S α) (log : List (Show S × (Fin κ → Fq))) (V : List (Input κ)) (m : ℕ), c.follow log V = none → c.Asks m →
      (∃ v k₁ k₂, (c.plan k log).run V = .show v k₁ ∧ (c.plan k' log).run V = .show v k₂ ∧ takesIn V = 0 ∧
        showCount V + v.length ≤ m) ∨ ((c.plan k log).run V = .stop ∧ (c.plan k' log).run V = .stop)
  | .ret a', log, V, m, h, _ => by simp [Circ.follow] at h
  | .ask v c, log, [], m, _, ha => .inl ⟨v, _, _, rfl, rfl, rfl, by simpa [showCount] using ha.1⟩
  | .ask v c, log, e :: V, m, h, ha => by
    rw [Plan.run_cons, Plan.run_cons, Circ.plan, Circ.plan]
    cases e with
    | shown o =>
      rw [follow_ask_shown] at h
      rw [Plan.after_show_shown, Plan.after_show_shown]
      by_cases ho : o.length = v.length
      · rw [if_pos ho] at h
        rw [if_pos ho, if_pos ho]
        rcases plan_none k k' (c o) _ V _ h (ha.2 o ho) with ⟨v', k₁, k₂, h1, h2, h3, h4⟩ | h
        · have := ha.1
          refine .inl ⟨v', k₁, k₂, h1, h2, by simpa [takesIn] using h3, ?_⟩
          simp only [showCount, List.map_cons, List.sum_cons] at h4 ⊢
          omega
        · exact .inr h
      · rw [if_neg ho, if_neg ho, Plan.run_stop]; exact .inr ⟨rfl, rfl⟩
    | _ => exact .inr ⟨Plan.run_stop _, Plan.run_stop _⟩

theorem sends_show {c c' : Plan κ Fq α} {cv cv' : ℕ → ℕ → Fq} {W : List (Input κ)} {v k k'} (h : c.run W = .show v k)
    (h' : c'.run W = .show v k') (hc : ∀ i < v.length, cv (takesIn W - 1) (coversUsed W + i) = cv' (takesIn W - 1) (coversUsed W + i)) :
    Hide.sends c cv W = Hide.sends c' cv' W := by
  simp only [Hide.sends, h, h']
  exact List.ext_getElem (by simp) fun i h1 _ => by simp only [List.getElem_mapIdx]; rw [hc i (by simpa using h1)]
theorem sends_same {c c' : Plan κ Fq α} {cv cv' : ℕ → ℕ → Fq} {W : List (Input κ)} (h : c.run W = c'.run W)
    (hc : ∀ v k, c.run W = .show v k →
      ∀ i < v.length, cv (takesIn W - 1) (coversUsed W + i) = cv' (takesIn W - 1) (coversUsed W + i)) :
    Hide.sends c cv W = Hide.sends c' cv' W := by
  cases e : c.run W with
  | «show» v k => exact sends_show e (h ▸ e) (hc v k e)
  | _ => simp only [Hide.sends, ← h, e]

section Batch
variable (g : Geometry) (pub : (Fin g.κ → Fq) →ₗ[Fq] Fq) (n nC : ℕ)
/-- **What a helper sends reads its tapes and covers within their counts.** `c1` is the second dealing along a view `V` that
extends `W`. -/
theorem batch_sends {τ₁ τ₂ τ'₁ τ'₂ : ℕ → Fq} {c₁ c₂ : Circ g.κ Fq α} {cv₁ cv₂ : ℕ → ℕ → Fq} {W V : List (Input g.κ)}
    (hW : W <+: V) (c1 : Deal.Count) (hd : ∀ cnt, (Hide.dealings (batch g pub n nC τ₁ τ'₁ c₁) V)[1]? = some cnt → cnt = c1)
    (h1 : 1 ≤ takesIn W → c₁ = c₂ ∧ c₁.Asks nC ∧ (∀ u < n, τ₁ u = τ₂ u) ∧ ∀ u < nC, cv₁ 0 u = cv₂ 0 u)
    (h2 : 2 ≤ takesIn W → (∀ u < c1.random, τ'₁ u = τ'₂ u) ∧ ∀ u < c1.cover, cv₁ 1 u = cv₂ 1 u) :
    Hide.sends (batch g pub n nC τ₁ τ'₁ c₁) cv₁ W = Hide.sends (batch g pub n nC τ₂ τ'₂ c₂) cv₂ W := by
  unfold batch at hd ⊢
  split_ifs at hd ⊢ with hcap
  · simp only [Hide.sends, Plan.run_stop]
  rcases W with _ | ⟨i, W⟩
  · rfl
  cases i <;> try (simp only [Hide.sends, Plan.run_cons, Plan.after, Plan.run_stop]; done)
  rcases W with _ | ⟨i, W⟩
  · rfl
  cases i <;> try (simp only [Hide.sends, Plan.run_cons, Plan.after, Plan.run_stop]; done)
  have ht : takesIn (.dealt :: .taken :: W) = 1 + takesIn W := by simp [takesIn]; omega
  obtain ⟨rfl, ha, hτ, hcv⟩ := h1 (by omega)
  cases hf : c₁.follow [] W with
  | none =>
    rcases plan_none (fun a log => check g pub n τ₁ τ'₁ log (.pass a)) (fun a log => check g pub n τ₂ τ'₂ log (.pass a))
      c₁ [] W nC hf ha with ⟨v, k₁, k₂, e1, e2, e3, e4⟩ | ⟨e1, e2⟩
    · refine sends_show (k := k₁) (k' := k₂) e1 e2 fun i hi => ?_
      have := coversUsed_le [.dealt] W
      rw [ht, e3]
      exact hcv _ (by simp only [List.singleton_append] at this; omega)
    · have e1' : (Plan.deal n nC (.take (c₁.plan (fun a log => check g pub n τ₁ τ'₁ log (.pass a)) []))).run
          (.dealt :: .taken :: W) = .stop := e1
      have e2' : (Plan.deal n nC (.take (c₁.plan (fun a log => check g pub n τ₂ τ'₂ log (.pass a)) []))).run
          (.dealt :: .taken :: W) = .stop := e2
      simp only [Hide.sends, e1', e2']
  | some y =>
    obtain ⟨a, Lg, W₃⟩ := y
    obtain ⟨os, rfl, hos⟩ := follow_split c₁ [] W a Lg W₃ hf
    have run : ∀ τ τ' W₀, (Plan.deal n nC (.take (c₁.plan (fun a log => check g pub n τ τ' log (.pass a)) []))).run
        (.dealt :: .taken :: (os.map .shown ++ W₀)) = (check g pub n τ τ' Lg (.pass a)).run W₀ :=
      fun τ τ' W₀ => run_plan_follow _ c₁ [] _ a Lg W₀ (hos W₀)
    by_cases hc : 2 ^ 24 < n + Lg.length ∨ 16 ^ 8 < pairsOf g Lg
    · have runS := fun τ τ' => (run τ τ' W₃).trans (by rw [check_eq, if_pos hc, Plan.run_stop])
      simp only [Hide.sends, runS]
    have run2 := fun τ τ' W₀ => (run τ τ' W₀).trans (by rw [check_eq, if_neg hc])
    have e1 : c1 = ⟨(checkCounts g.κ (pairsOf g Lg)).1, (checkCounts g.κ (pairsOf g Lg)).2⟩ := by
      have hp : (.dealt :: .taken :: (os.map .shown ++ [])) <+: V := by
        refine List.IsPrefix.trans ?_ hW
        simp
      have := dealings_at _ hp ((run τ₁ τ'₁ []).trans (by rw [check_eq, if_neg hc]; rfl))
      have hd1 : dealsIn (.dealt :: .taken :: (os.map .shown ++ [])) = 1 := by
        have := dealsIn_shown os; simpa [dealsIn] using this
      rw [hd1] at this
      exact (hd _ this).symm
    rcases W₃ with _ | ⟨i, W₃⟩
    · simp only [Hide.sends, run2]; rfl
    cases i <;> try (simp only [Hide.sends, run2]; simp only [Plan.run_cons, Plan.after, Plan.run_stop]; done)
    rcases W₃ with _ | ⟨i, W₃⟩
    · simp only [Hide.sends, run2]; rfl
    cases i <;> try (simp only [Hide.sends, run2]; simp only [Plan.run_cons, Plan.after, Plan.run_stop]; done)
    rcases W₃ with _ | ⟨i, W₃⟩
    · simp only [Hide.sends, run2]; rfl
    cases i <;> try (simp only [Hide.sends, run2]; simp only [Plan.run_cons, Plan.after, Plan.run_stop]; done)
    have ht2 : takesIn (.dealt :: .taken :: (os.map .shown ++ .dealt :: .echoed :: .taken :: W₃)) = 2 + takesIn W₃ := by
      rw [ht, takesIn_append, takesIn_shown]; simp [takesIn]; omega
    obtain ⟨hτ', hcv'⟩ := h2 (by omega)
    subst e1
    have run' : ∀ τ τ', (Plan.deal n nC (.take (c₁.plan (fun a log => check g pub n τ τ' log (.pass a)) []))).run
        (.dealt :: .taken :: (os.map .shown ++ .dealt :: .echoed :: .taken :: W₃)) = (body g pub n τ τ' Lg (.pass a)).run W₃ :=
      fun τ τ' => by rw [run, check_eq, if_neg hc]; rfl
    refine sends_same (by rw [run', run', body_congr g pub Lg _ hτ hτ']) fun v k hv i hi => ?_
    rw [run'] at hv
    obtain ⟨e3, e4⟩ := (showsLe_body g pub n τ₁ τ'₁ Lg a).run hv
    have := coversUsed_le (.dealt :: .taken :: (os.map .shown ++ [.dealt, .echoed])) W₃
    simp only [List.cons_append, List.append_assoc, List.nil_append] at this
    rw [ht2, e3]
    exact hcv' _ (by dsimp only; omega)
end Batch

section Follow
variable [AddCommGroup S] [Module Fq S] (g : Geometry) (pub : (Fin g.κ → Fq) →ₗ[Fq] S) (n nC : ℕ) (τ τ' : ℕ → S)
/-- **A batch passes with the result of its circuit along the view's rounds**, which come right after its dealing and take, and
before the check's dealing and an echo; and the batch is within the cap. -/
theorem batch_follow (c : Circ g.κ S α) {V : List (Input g.κ)} {a : α} (h : (batch g pub n nC τ τ' c).run V = .pass a) :
    n + nC ≤ 2 ^ 24 ∧ ∃ (os : List (List (Fin g.κ → Fq))) (Lg : List (Show S × (Fin g.κ → Fq))) (W : List (Input g.κ)),
      V = .dealt :: .taken :: (os.map .shown ++ .dealt :: .echoed :: W) ∧
      ∀ W₀, c.follow [] (os.map .shown ++ W₀) = some (a, Lg, W₀) := by
  have stop : ∀ W : List (Input g.κ), (Plan.stop : Plan g.κ S α).run W ≠ .pass a := fun W => by rw [Plan.run_stop]; simp
  unfold batch at h
  split_ifs at h with hcap
  · exact absurd h (stop _)
  refine ⟨by omega, ?_⟩
  rcases V with _ | ⟨i, V⟩
  · cases h
  cases i <;> try exact absurd h (stop V)
  rcases V with _ | ⟨i, V⟩
  · cases h
  cases i <;> try exact absurd h (stop V)
  replace h : (c.plan (fun a log => check g pub n τ τ' log (.pass a)) []).run V = .pass a := h
  cases hf : c.follow [] V with
  | none => exact absurd h ((run_plan_none _ c [] V hf).ne_pass a)
  | some y =>
    obtain ⟨a', Lg, W⟩ := y
    obtain ⟨os, rfl, hos⟩ := follow_split c [] V a' Lg W hf
    rw [run_plan_follow _ c [] _ a' Lg W hf] at h
    have ht := Shape.thru_check g pub (T := fun x => ∃ i F G H, x = lastOpen g n τ τ' i F G H (.pass a')) n τ τ' Lg (.pass a')
      fun i F G H => ⟨i, F, G, H, rfl⟩
    obtain ⟨V₀, V₂, e, i, F, G, H, hx⟩ := ht.split h
    have h' := h
    rw [e, Shape.run_append, hx] at h'
    obtain ⟨rfl, -⟩ := Shape.lastOpen_pass g h'
    rw [check_eq] at h
    split_ifs at h
    · exact absurd h (stop _)
    clear e
    rcases W with _ | ⟨i, W⟩
    · cases h
    cases i <;> try exact absurd h (stop W)
    rcases W with _ | ⟨i, W⟩
    · cases h
    cases i <;> try exact absurd h (stop W)
    exact ⟨os, Lg, W, rfl, hos⟩
omit [AddCommGroup S] [Module Fq S] in
theorem dealings_plan (k : α → List (Show S × (Fin κ → Fq)) → Plan κ S β) (a : α) (Lg : List (Show S × (Fin κ → Fq)))
    (W : List (Input κ)) : ∀ (os : List (List (Fin κ → Fq))) (c : Circ κ S α) (log : List (Show S × (Fin κ → Fq))),
      c.follow log (os.map .shown ++ W) = some (a, Lg, W) → Hide.dealings (c.plan k log) (os.map .shown ++ W) = Hide.dealings (k a Lg) W
  | os, .ret a', log, h => by
    simp only [Circ.follow, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, e⟩ := h
    rw [e]; rfl
  | [], .ask v c, log, h => by
    obtain ⟨os, e, -⟩ := follow_split _ _ _ _ _ _ h
    obtain rfl : os = [] := by simpa using e
    cases W with
    | nil => simp [follow_ask_nil] at h
    | cons i W =>
      cases i <;> try (simp [Circ.follow] at h; done)
      rw [List.map_nil, List.nil_append, follow_ask_shown] at h
      split_ifs at h
      obtain ⟨os, e, -⟩ := follow_split _ _ _ _ _ _ h
      have := congrArg List.length e
      simp at this; omega
  | o :: os, .ask v c, log, h => by
    rw [List.map_cons, List.cons_append, follow_ask_shown] at h
    split_ifs at h with ho
    rw [List.map_cons, List.cons_append, dealings_cons, Circ.plan, Plan.after_show_shown, if_pos ho]
    exact dealings_plan k a Lg W os (c o) _ h

/-- **A batch that passes makes two dealings**: the program's, and the check's for the pairs of its log. -/
theorem batch_dealings (c : Circ g.κ S α) {V : List (Input g.κ)} {a : α} (h : (batch g pub n nC τ τ' c).run V = .pass a) :
    ∃ pairs, Hide.dealings (batch g pub n nC τ τ' c) V = [⟨n, nC⟩, ⟨(checkCounts g.κ pairs).1, (checkCounts g.κ pairs).2⟩] := by
  obtain ⟨hcap, os, Lg, W, rfl, hos⟩ := batch_follow g pub n nC τ τ' c h
  refine ⟨pairsOf g Lg, ?_⟩
  have hs : ∀ W, Hide.dealings (Plan.stop : Plan g.κ S α) W = [] := ShowsLe.dealings (m := 0) trivial
  unfold batch at h ⊢
  rw [if_neg (by omega)] at h ⊢
  replace h := (run_plan_follow _ c [] _ a Lg _ (hos _)).symm.trans h
  rw [dealings_cons, dealings_cons]
  simp only [Plan.after]
  rw [dealings_plan _ a Lg _ os c [] (hos _)]
  rw [check_eq] at h ⊢
  split_ifs at h ⊢
  · rw [Plan.run_stop] at h; cases h
  rw [dealings_cons, dealings_cons]
  simp only [Plan.after]
  cases W with
  | nil => rfl
  | cons i W =>
    rw [dealings_cons]
    cases i <;> simp only [Plan.after, hs, (showsLe_body g pub n τ τ' Lg a).dealings] <;> rfl
end Follow
end GyreHelped.Engine.SignLift
