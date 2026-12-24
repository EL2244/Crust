import Common.Threshold.Refused.Witness.Base
/-! # The three controls -/
noncomputable section
namespace Common.Threshold.Refused.Witness
open Classical Finset Function
open scoped ENNReal
variable {step : Command toy ⊕ Unit → Bool × Bool → Option Bool × Bool × Bool}
  {al : Log (scheme step) → Bool → ℕ → Command toy ⊕ Unit → Prop} {g : Config (scheme step)}

theorem mem_heeded {w : Log (scheme step)} {e} : e ∈ (w.heeded none).events ↔ e ∈ w.events ∧ ¬ e.Refused none := by
  simp [Log.heeded]
theorem next_state (i run x) : (next g i run x).state i = (step x (g.state i)).2 := update_self ..
theorem next_other {i j} (h : j ≠ i) (run x) : (next g i run x).state j = g.state j := update_of_ne h ..
theorem next_corrupt {i j run x} : (next g i run x).log.Corrupt j ↔ g.log.Corrupt j := by simp [next, Log.add, Log.Corrupt]
theorem next_started (i run t) : (next g i run (.inl t)).log.Started i run t := ⟨_, _, .head _⟩

/-! ## A bit that stays hidden until the key is lost -/
/-- Until machine i is told to leave, its replies do not depend on its bit, and it keeps its state. -/
def Hides (al : Log (scheme step) → Bool → ℕ → Command toy ⊕ Unit → Prop) (i : Bool) : Prop :=
  ∀ w run x, al w i run x → x ≠ .inl leave → (∃ run, w.Started i run leave) ∨
    ∀ b, step x (b, false) = ((step x (false, false)).1, b, false)
/-- Two states that differ in the bit of machine i alone, where the other machine counts toward a move. -/
structure Twins (i : Bool) (g : Bool → Config (scheme step)) : Prop where
  log : ∀ j, (g j).log = (g false).log
  mine : ∀ j, (g j).state i = (j, false)
  other : ∀ j, (g j).state (!i) = (g false).state (!i)
  counts : (g false).log.Corrupt (!i) ∨ ∃ run, (g false).log.Started (!i) run leave
theorem lost_of {w : Log (scheme step)} {i} (a : ∃ run, w.Started i run leave)
    (b : w.Corrupt (!i) ∨ ∃ run, w.Started (!i) run leave) : Lost w := fun j => by
  by_cases e : j = i
  · exact e ▸ .inr a
  · obtain rfl : j = !i := by cases i <;> cases j <;> simp_all
    exact b
theorem counts_next {i j run x} (b : g.log.Corrupt j ∨ ∃ run, g.log.Started j run leave) :
    (next g i run x).log.Corrupt j ∨ ∃ run', (next g i run x).log.Started j run' leave :=
  b.imp (List.mem_cons_of_mem _) fun ⟨run, o, n, m⟩ => ⟨run, o, n, List.mem_cons_of_mem _ m⟩
theorem twins_le {i} (hide : Hides al i) (p) (g) (h : Twins i g) :
    ∑ j, rest (ruled al) (named (ruled al)) p (g j) ≤ 1 := by
  refine sum_le (Twins i) 1 (fun g h => ⟨_, h.log⟩) (fun g a h => ?_) (fun g i' run x h r => ?_) p g h
  · refine le_trans (sum_le_sum (g := fun j => if a i = j then 1 else 0) fun j _ => ?_) (by simp)
    rw [val_named]
    split_ifs with u v
    · rfl
    · exact (v ((u.2 i).trans (congrArg Prod.fst (h.mine j)))).elim
    · exact zero_le
    · rfl
  have c (j) : (g j).log.Corrupt (!i) ∨ ∃ run, (g j).log.Started (!i) run leave := (h.log j).symm ▸ h.counts
  have ne : (!i) ≠ i := by cases i <;> simp
  by_cases e : i' = i
  · subst e
    have gone (l : ∀ j, Lost (next (g j) i' run x).log) (k : Option Bool → Prog (Move (scheme step)) Move.Reply _) :
        ∑ j, rest (ruled al) (named (ruled al)) (k (step x ((g j).state i')).1) (next (g j) i' run x) ≤ 1 := by
      simp [rest_lost (l _)]
    by_cases e : x = .inl leave
    · subst e
      exact .inr (gone fun j => lost_of ⟨_, next_started ..⟩ (counts_next (c j)))
    rcases hide _ run x (r false).2.1 e with u | u
    · exact .inr (gone fun j => (lost_of ((h.log j).symm ▸ u) (c j)).add _)
    have o (j) : (step x ((g j).state i')).1 = (step x (false, false)).1 := by rw [h.mine, u]
    refine .inl ⟨⟨_, o⟩, fun j => ?_, fun j => ?_, fun j => ?_, counts_next h.counts⟩
    · simp only [next, o, h.log j]
    · rw [next_state, h.mine, u]
    · rw [next_other ne, next_other ne, h.other]
  · obtain rfl : i' = !i := by cases i <;> cases i' <;> simp_all
    refine .inl ⟨⟨_, fun j => by rw [h.other]⟩, fun j => ?_, fun j => ?_, fun j => ?_, counts_next h.counts⟩
    · simp only [next, h.other j, h.log j]
    · rw [next_other ne.symm, h.mine]
    · rw [next_state, next_state, h.other]
theorem half {s : ℝ≥0∞} (h : s ≤ 2) : (4⁻¹ * s).toReal ≤ 1 / 2 := by
  refine le_trans (ENNReal.toReal_mono (by simp [ENNReal.mul_ne_top]) (mul_le_mul_right h _)) ?_
  simp [ENNReal.toReal_mul]; norm_num
/-- Beside the corrupt machine false, the bit of machine true is guessed with chance 1/2 at most. -/
theorem one_hidden (hide : Hides al true) (A) : (ruled al).adv .closed {false} (named (ruled al)) A ≤ 1 / 2 := by
  rw [adv_eq, sum_bits]
  refine half (le_trans (sum_le_sum (g := fun _ => 1) fun x _ => ?_) (by simp))
  have e (y) : seen {false} (bits x y) = seen {false} (bits x false) :=
    congrArg (Prod.mk ()) (funext fun i => by cases i <;> simp [bits])
  simp only [e]
  exact twins_le hide _ (fun y => start step {false} (bits x y))
    ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, .inl ((start_corrupt _ _ _).2 (by simp))⟩

/-! ## A refused command that opens the way to the bit -/
/-- The command to leave, then a message. -/
def peek : Adversary (scheme step) (Bool → Bool) := fun v => do
  let _ ← send true (.inl leave); let y ← send true (.inr ())
  pure (bits (((v.2 false).map (·.1)).getD false) (y.getD false))
theorem val_heeded (a) : val ((named (ruled al)).heeded none a g) =
    if (ruled al).Protects (g.log.heeded none) true home ∧ ∀ i, a i = (g.state i).1 then 1 else 0 := val_named _
theorem peek_wins (told : ∀ b, (step (.inl leave) (b, false)).1 = none)
    (gives : ∀ b, let y := step (.inr ()) (step (.inl leave) (b, false)).2; y.1 = some b ∧ y.2.1 = b)
    (first : ∀ w, al w true 0 (.inl leave)) (second : ∀ w, w.Started true 0 leave → al w true 0 (.inr ())) :
    (ruled al).adv .closed {false} ((named (ruled al)).heeded none) peek = 1 := by
  have one (b) : rest (ruled al) ((named (ruled al)).heeded none) (peek (seen {false} b)) (start step {false} b) = 1 := by
    have c : ¬ (start step {false} b).log.Corrupt true := by simp [start_corrupt]
    refine (rest_runs (i := true) (run := 0) (x := .inl leave) ⟨c, first _, fun _ _ => start_started _ _ _ _ _⟩ _).trans ?_
    refine (rest_runs (i := true) (run := 0) (x := .inr ()) ⟨mt next_corrupt.1 c, second _ (next_started ..), nofun⟩ _).trans ?_
    refine (val_heeded _).trans (if_pos ⟨protects (i := true) (fun u => ?_) (fun j _ _ run h new aux ⟨o, n, m⟩ => ?_) nofun, ?_⟩)
    · exact c (next_corrupt.1 (next_corrupt.1 (mem_heeded.1 u).1))
    · obtain ⟨m, no⟩ := mem_heeded.1 m
      rcases List.mem_cons.1 m with m | m
      · cases m
      rcases List.mem_cons.1 m with m | m
      · obtain ⟨-, -, -, rfl, rfl⟩ := Event.step.inj m
        exact no ⟨told _, rfl⟩
      · exact start_started _ _ _ _ _ ⟨o, n, m⟩
    · intro i
      cases i
      · rw [next_other (i := true) (j := false) nofun, next_other (i := true) (j := false) nofun]; simp [bits, seen, start]
      · have := gives (b true)
        simp only [next_state]
        simp only [bits, start, this.1, this.2]; rfl
  rw [adv_eq]
  simp [one, ENNReal.inv_mul_cancel]
theorem needsKept : NeedsKept := fails (by norm_num)
  ⟨_, peek_wins (al := fun _ _ _ _ => True) (fun _ => rfl) (fun _ => by simp [sly]) (fun _ => trivial) fun _ _ => trivial⟩
  (one_hidden (al := fun _ _ _ _ => True) fun _ _ x _ e => .inr fun b => by
    rcases x with t | _
    · simp [sly, show t ≠ leave from fun u => e (u ▸ rfl)]
    · rfl)
theorem needsRules : NeedsRules := fails (by norm_num)
  ⟨_, peek_wins (al := gated.allows) (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩) (fun _ => nofun) fun _ u _ => ⟨_, u⟩⟩
  (one_hidden (al := gated.allows) fun _ _ x a _ => by
    rcases x with t | _
    · exact .inr fun _ => rfl
    · exact .inl (a rfl))

/-! ## A refusal that depends on the bit -/
abbrev free : Log (scheme telling) → Bool → ℕ → Command toy ⊕ Unit → Prop := fun _ _ _ _ => True
theorem telling_hides (i) : Hides free i := fun _ _ x _ e => .inr fun b => by simp [telling, e]
theorem telling_bound (A) : (ruled free).adv .closed ∅ (named (ruled free)) A ≤ 1 / 2 := by
  rw [adv_eq, sum_bits, ← Fintype.sum_prod_type']
  have e (x y) : seen ∅ (bits x y) = seen ∅ (bits false false) := congrArg (Prod.mk ()) (funext fun i => by simp)
  simp only [e]
  refine half (sum_le (ι := Bool × Bool) (fun g => (∀ b, (g b).log = (g (false, false)).log) ∧
    ∀ b i, (g b).state i = (bits b.1 b.2 i, false)) 2 (fun g h => ⟨_, h.1⟩) (fun g a h => ?_) (fun g i run x h r => ?_) _
    (fun b => start telling ∅ (bits b.1 b.2)) ⟨fun _ => rfl, fun _ _ => rfl⟩)
  · refine le_trans (sum_le_sum (g := fun b => if (a false, a true) = b then 1 else 0) fun b _ => ?_) (by simp)
    rw [val_named]
    split_ifs with u v
    · rfl
    · have w (i) : a i = bits b.1 b.2 i := (u.2 i).trans (congrArg Prod.fst (h.2 b i))
      exact (v (Prod.ext (w false) (w true))).elim
    · exact zero_le
    · rfl
  have kept (b j) : (next (g b) i run x).state j = (bits b.1 b.2 j, false) := by
    rw [← h.2]
    by_cases e : j = i
    · rw [e, next_state]; rfl
    · exact next_other e ..
  by_cases e : x = .inl leave
  · subst e
    refine .inr fun k => ?_
    cases i
    · rw [Fintype.sum_prod_type]
      refine le_trans (sum_le_sum (g := fun _ => 1) fun x _ => ?_) (by simp)
      simp only [h.2]
      exact twins_le (telling_hides true) (k (telling (.inl leave) (x, false)).1) (fun y => next (g (x, y)) false run (.inl leave))
        ⟨fun y => by simp only [next, h.2, h.1 (x, y), h.1 (x, false)]; rfl, fun y => kept _ _,
          fun y => (kept (x, y) false).trans (kept (x, false) false).symm, .inr ⟨_, next_started ..⟩⟩
    · rw [Fintype.sum_prod_type_right]
      refine le_trans (sum_le_sum (g := fun _ => 1) fun y _ => ?_) (by simp)
      simp only [h.2]
      exact twins_le (telling_hides false) (k (telling (.inl leave) (y, false)).1) (fun x => next (g (x, y)) true run (.inl leave))
        ⟨fun x => by simp only [next, h.2, h.1 (x, y), h.1 (false, y)]; rfl, fun x => kept _ _,
          fun x => (kept (x, y) true).trans (kept (false, y) true).symm, .inr ⟨_, next_started ..⟩⟩
  · have o (s) : (telling x s).1 = none := by simp [telling, e]
    exact .inl ⟨⟨_, fun _ => o _⟩, fun b => by simp only [next, o, h.1 b], kept⟩
/-- The command to leave to both machines. -/
def both : Adversary (scheme telling) (Bool → Bool) := fun _ => do
  let x ← send false (.inl leave); let y ← send true (.inl leave); pure (bits x.isSome y.isSome)
theorem both_wins : (ruled free).adv .closed ∅ ((named (ruled free)).heeded none) both = 3 / 4 := by
  have one (b) : rest (ruled free) ((named (ruled free)).heeded none) (both (seen ∅ b)) (start telling ∅ b) =
      if b false ∧ b true then 0 else 1 := by
    have c (i) : ¬ (start telling ∅ b).log.Corrupt i := by simp [start_corrupt]
    refine (rest_runs (i := false) (run := 0) (x := .inl leave) ⟨c _, trivial, fun _ _ => start_started _ _ _ _ _⟩ _).trans ?_
    have fresh (t) : ¬ (next (start telling ∅ b) false 0 (.inl leave)).log.Started true 0 t := fun ⟨o, n, m⟩ => by
      rcases List.mem_cons.1 m with m | m
      · cases m
      · exact start_started _ _ _ _ _ ⟨o, n, m⟩
    refine (rest_runs (i := true) (run := 0) (x := .inl leave) ⟨mt next_corrupt.1 (c _), trivial, fun _ => fresh⟩ _).trans ?_
    have s : (next (start telling ∅ b) false 0 (.inl leave)).state true = (b true, false) :=
      next_other (i := false) (j := true) nofun ..
    have ev : (next (next (start telling ∅ b) false 0 (.inl leave)) true 0 (.inl leave)).log.events =
        [.step true 0 (.inl leave) (if b true then some true else none) [],
          .step false 0 (.inl leave) (if b false then some true else none) []] := by
      rw [next, s]; simp [next, start, telling, Log.add]
    refine (val_heeded _).trans ?_
    by_cases u : b false ∧ b true
    · rw [if_pos u]
      refine if_neg fun w => Lost.not_strict (fun i => .inr ⟨0, some true, [], mem_heeded.2 ⟨?_, nofun⟩⟩) w.1
      rw [ev]; cases i <;> simp [u.1, u.2]
    · rw [if_neg u]
      obtain ⟨i, hi⟩ : ∃ i, b i = false := by simpa [Bool.exists_bool, imp_iff_not_or] using u
      refine if_pos ⟨protects (i := i) (fun w => ?_) (fun j _ e run h new aux ⟨o, n, m⟩ => ?_) nofun, fun j => ?_⟩
      · exact c _ (next_corrupt.1 (next_corrupt.1 (mem_heeded.1 w).1))
      · obtain ⟨m, no⟩ := mem_heeded.1 m
        rw [ev] at m
        refine no ?_
        subst e
        cases j <;> simp [hi] at m <;> exact ⟨m.2.2.1, m.2.2.2⟩
      · cases j
        · rw [next_other (i := true) (j := false) nofun, next_state]; cases e : b false <;> simp [bits, start, telling, e]
        · rw [next_state, s]; cases e : b true <;> simp [bits, telling, e]
  rw [adv_eq, sum_bits]
  simp [one, bits, ENNReal.toReal_mul, ENNReal.toReal_add]
  norm_num
theorem needsPublic : NeedsPublic := fails (by norm_num) ⟨_, both_wins⟩ telling_bound
end Common.Threshold.Refused.Witness
