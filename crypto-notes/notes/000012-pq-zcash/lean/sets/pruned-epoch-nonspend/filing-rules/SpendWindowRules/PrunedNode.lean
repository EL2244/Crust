import SpendWindowRules.WindowFilingMachine
/-! The pruned node: erasure below a final height, reorganisations above it, counts. -/
set_option linter.unusedSectionVars false
namespace SpendWindowRules
variable {W Rec : Type} [DecidableEq W]

def prune (S : Rule) (fl : Nat) (s : St W Rec) : St W Rec :=
  { s with store := s.store.filter fun e => decide (fl ≤ S.hold e.x e.t e.fwd) }

def rewind (S : Rule) (k : Nat) (s : St W Rec) : St W Rec :=
  ⟨k, s.store.filter (fun e => decide (e.t < k)),
    s.recs.take ((List.range s.recs.length).countP fun w => decide (S.cl w < k))⟩

theorem step_prune {S : Rule} (ok : S.OK) {mk : Nat → List W → Rec} {fl : Nat} {s : St W Rec} (I : Inv S mk s)
    (h : fl ≤ s.ht) (o : Op W) : (step S mk (prune S fl s) o).map (prune S fl) = (step S mk s o).map (prune S fl) := by
  cases o with
  | act a =>
    have e : (prune S fl s).store.any (hit S s.ht a) = s.store.any (hit S s.ht a) := by
      rw [Bool.eq_iff_iff]
      simp only [prune, List.any_eq_true, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨e, he, k⟩; exact ⟨e, he.1, k⟩
      · rintro ⟨e, he, k⟩
        refine ⟨e, ⟨he, ?_⟩, k⟩
        simp only [hit, Bool.and_eq_true, decide_eq_true_eq] at k
        omega
    have e1 : (prune S fl s).ht = s.ht := rfl
    simp only [step, e1, e]
    split
    · simp [prune, List.filter_filter]
    · rfl
  | tick =>
    have e : s.ht = S.cl s.recs.length →
        file S (prune S fl s).store s.recs.length = file S s.store s.recs.length := by
      intro c
      simp only [file, prune, List.filter_filter]
      congr 1
      apply List.filter_congr
      intro e he
      cases k : inFile S s.recs.length e with
      | false => simp
      | true =>
        simp only [inFile, Bool.and_eq_true, decide_eq_true_eq, Ent.w] at k
        have := ok.file (I.ent e he).2 k.1.2 k.2
        cases f : e.fwd <;> simp [f] at k ⊢ <;> omega
    have e1 : (prune S fl s).ht = s.ht := rfl
    have e2 : (prune S fl s).recs = s.recs := rfl
    simp only [step, e1, e2, Option.map_some, Option.some.injEq]
    by_cases c : s.ht = S.cl s.recs.length
    · rw [e c]; simp [prune, List.filter_filter]
    · simp [c, prune, List.filter_filter]

theorem prune_prune (S : Rule) {a b : Nat} (h : a ≤ b) (s : St W Rec) : prune S b (prune S a s) = prune S b s := by
  simp only [prune, List.filter_filter]
  congr 1
  apply List.filter_congr
  intro e _
  by_cases k : b ≤ S.hold e.x e.t e.fwd
  · simp [k, Nat.le_trans h k]
  · simp [k]

theorem rewind_prune (S : Rule) (fl k : Nat) (s : St W Rec) : rewind S k (prune S fl s) = prune S fl (rewind S k s) := by
  simp [rewind, prune, List.filter_filter, Bool.and_comm]

theorem countP_lt_range {n : Nat} : ∀ m, n ≤ m → (List.range m).countP (fun w => decide (w < n)) = n := by
  intro m h
  induction h with
  | refl => rw [List.countP_eq_length.2 (by simp)]; simp
  | step h ih => rw [List.range_succ, List.countP_append, ih]; simp at h; simp [h]

theorem rewind_run {S : Rule} {mk : Nat → List W → Rec} {q : List (Op W)} {s s' : St W Rec} (I : Inv S mk s)
    (bd : ∀ e ∈ s.store, e.t < s.ht) (h : run S mk s q = some s') : rewind S s.ht s' = s := by
  have := run_ind (S := S) (mk := mk) (fun u => s.ht ≤ u.ht ∧ u.store.filter (fun e => decide (e.t < s.ht)) = s.store ∧
    s.recs <+: u.recs) ?_ q s s' ⟨Nat.le_refl _, by simpa using bd, List.prefix_refl _⟩ h
  · obtain ⟨_, h2, t, h3⟩ := this
    have e : (fun w => decide (S.cl w < s.ht)) = fun w => decide (w < s.recs.length) := by
      funext w; simp [I.len w]
    simp only [rewind, h2, e]
    rw [countP_lt_range _ (by rw [← h3]; simp), ← h3]
    simp
  · intro u o u' ⟨h1, h2, h3⟩ e
    cases o with
    | act a =>
      obtain ⟨_, _, _, rfl⟩ := step_act e
      exact ⟨h1, by simp [ents, Nat.not_lt.2 h1, h2], h3⟩
    | tick =>
      simp only [step, Option.some.injEq] at e; subst e
      refine ⟨Nat.le_succ_of_le h1, h2, ?_⟩
      simp only; split
      · exact h3.trans (List.prefix_append _ _)
      · exact h3

def ticks : List (Op W) → Nat
  | [] => 0
  | .act _ :: r => ticks r
  | .tick :: r => ticks r + 1

theorem run_ht {S : Rule} {mk : Nat → List W → Rec} :
    ∀ (q : List (Op W)) (s s' : St W Rec), run S mk s q = some s' → s'.ht = s.ht + ticks q
  | [], s, s', h => by simp [run] at h; simp [h, ticks]
  | .act a :: q, s, s', h => by
    simp only [run] at h
    cases e : step S mk s (.act a) with
    | none => simp [e] at h
    | some u => rw [e] at h; obtain ⟨_, _, _, rfl⟩ := step_act e; simpa [ticks] using run_ht q _ _ h
  | .tick :: q, s, s', h => by
    have := run_ht q _ _ (by simpa [run, step] using h)
    simp only [ticks] at *; omega

/-- A node that walks a block tree: extend, raise the final height and erase, go back to a block end above it. -/
inductive Tracks (S : Rule) (mk : Nat → List W → Rec) : List (Op W) → Nat → St W Rec → Prop
  | init : Tracks S mk [] 0 init
  | ext {p fl n o n'} : Tracks S mk p fl n → step S mk n o = some n' → Tracks S mk (p ++ [o]) fl (prune S fl n')
  | fin {p fl n fl'} : Tracks S mk p fl n → fl ≤ fl' → fl' ≤ n.ht → Tracks S mk p fl' (prune S fl' n)
  | back {p q fl n} : Tracks S mk ((p ++ [.tick]) ++ q) fl n → fl ≤ ticks p + 1 →
      Tracks S mk (p ++ [.tick]) fl (rewind S (ticks p + 1) n)

/-- PRUNING: the node's state is the pruned state of the archival run of its branch. -/
theorem tracks_sound {S : Rule} (ok : S.OK) {mk : Nat → List W → Rec} {p : List (Op W)} {fl : Nat} {n : St W Rec}
    (h : Tracks S mk p fl n) : ∃ s, run S mk init p = some s ∧ n = prune S fl s ∧ fl ≤ s.ht := by
  induction h with
  | init => exact ⟨init, rfl, rfl, Nat.le_refl _⟩
  | @ext p fl n o n' _ e ih =>
    obtain ⟨s, r, rfl, l⟩ := ih
    have e0 := step_prune ok (inv_run ok r) l o
    rw [e] at e0
    cases e1 : step S mk s o with
    | none => simp [e1] at e0
    | some u =>
      have : run S mk s [o] = some u := by simp [run, e1]
      exact ⟨u, by simp [run_append, r, this], by simpa [e1] using e0, Nat.le_trans l (store_mono this).1⟩
  | fin _ h1 h2 ih =>
    obtain ⟨s, r, rfl, _⟩ := ih
    exact ⟨s, r, prune_prune S h1 s, h2⟩
  | @back p q fl n _ h ih =>
    obtain ⟨s, r, rfl, _⟩ := ih
    rw [run_append] at r
    cases e : run S mk init (p ++ [.tick]) with
    | none => simp [e] at r
    | some u =>
      rw [e] at r
      have I := inv_run ok e
      have e' := e
      rw [run_append] at e'
      cases e0 : run S mk init p with
      | none => simp [e0] at e'
      | some v =>
        have hv := run_ht p _ _ e0
        have Iv := inv_run ok e0
        simp only [e0, Option.bind_some, run, step, Option.some.injEq] at e'
        have hu : u.ht = ticks p + 1 := by rw [← e']; simp [hv, init]
        have bd : ∀ x ∈ u.store, x.t < u.ht := by
          rw [← e']; intro x hx; exact Nat.lt_succ_of_le (Iv.ent x hx).1
        exact ⟨u, rfl, by rw [rewind_prune, ← hu, rewind_run I bd r], by omega⟩

/-- The node decides every next operation as the archival run does. -/
theorem tracks_decides {S : Rule} (ok : S.OK) {mk : Nat → List W → Rec} {p : List (Op W)} {fl : Nat} {n : St W Rec}
    (h : Tracks S mk p fl n) (o : Op W) : (step S mk n o).isSome = (run S mk init (p ++ [o])).isSome := by
  obtain ⟨s, r, rfl, l⟩ := tracks_sound ok h
  have e := congrArg Option.isSome (step_prune ok (inv_run ok r) l o)
  simp only [Option.isSome_map] at e
  rw [e, run_append, r]
  simp only [Option.bind_some, run]
  cases step S mk s o <;> rfl

end SpendWindowRules
