import RobustTools.Proof.CommitsTools
/-! The steps as one host with the table of the oracle, its wrong answers, and the draws of all commits made at the start. -/
noncomputable section
namespace RobustTools.Proof.Commit
open Finset Function Classical Common Committing
open scoped ENNReal
variable {H : Type} [Fintype H] {S : Committing H}

abbrev Tb (S : Committing H) := Tab fun _ : S.Hash => S.Dg
abbrev St (S : Committing H) := S.State × Tb S
abbrev Sums (S : Committing H) := S.Key → Option S.Entry
abbrev Caller (S : Committing H) := Prog (S.Act S.Goal) (Act.Ans (Sums S))
/-- The uniform values and the salt of each commit. -/
abbrev Draws (S : Committing H) := S.Key × H → S.Entry × S.Salt
abbrev rom (S : Committing H) : (z : S.Hash) → Tb S → PMF (S.Dg × Tb S) := ro fun _ => unif S.Dg
abbrev host (strict : Prop) : (x : S.Act S.Goal) → St S → PMF (x.Ans (Sums S) × St S) := under (rom S) (steps strict)

/-- A party passes that may not pass. -/
def Wrong : (x : S.Act S.Goal) → St S → x.Ans (Sums S) → Prop
  | .list κ j _, s, a => a = some True ∧ ∀ x, s.1.seat κ j = some x → ¬ s.1.May κ x
  | _, _, _ => False

theorem host_split (x : S.Act S.Goal) (s : St S) : ∃ (β : Type) (p : PMF β) (a a' : β → x.Ans (Sums S) × St S),
    host False x s = p.map a ∧ host True x s = p.map a' ∧ ∀ b, ¬ Wrong x s (a b).1 → a b = a' b := by
  have same (e : host False x s = host True x s) : ∃ (β : Type) (p : PMF β) (a a' : β → x.Ans (Sums S) × St S),
      host False x s = p.map a ∧ host True x s = p.map a' ∧ ∀ b, ¬ Wrong x s (a b).1 → a b = a' b :=
    ⟨_, host True x s, id, id, by rw [e, PMF.map_id], (PMF.map_id _).symm, fun _ _ => rfl⟩
  cases x with
  | list κ j E =>
    rcases e : s.1.seat κ j with _ | x
    · exact same (by simp only [host, under, steps, State.test, e])
    rcases e' : x.root with _ | ρ
    · exact same (by simp only [host, under, steps, State.test, e, e'])
    by_cases c : ¬ x.listed ∧ ¬ x.gone
    · refine ⟨_, lawWith (rom S) (fits κ x.frame ρ (update E j (x.m, x.salt))) s.2,
        fun r => (some (r.1 ∧ (False → s.1.May κ x)), s.1.put κ j { x with listed := True }, r.2),
        fun r => (some (r.1 ∧ (True → s.1.May κ x)), s.1.put κ j { x with listed := True }, r.2), ?_, ?_, fun r w => ?_⟩
      · simp only [host, under, steps, State.test, e, e', if_pos c, lawWith_map, PMF.map_comp]; rfl
      · simp only [host, under, steps, State.test, e, e', if_pos c, lawWith_map, PMF.map_comp]; rfl
      · refine Prod.ext (congrArg some (propext ⟨fun a => ⟨a.1, fun _ => by_contra fun n => w ⟨congrArg some (eq_true a), ?_⟩⟩,
          fun a => ⟨a.1, False.elim⟩⟩)) rfl
        intro y hy; rw [e] at hy; cases hy; exact n
    · exact same (by simp only [host, under, steps, State.test, e, e', if_neg c])
  | _ => exact same rfl

/-- The state after a commit with the values `d` and the commitment `h`. -/
def sealed (s : S.State) (κ : S.Key) (j : H) (a : S.Frame) (y : S.Goal) (d : S.Entry × S.Salt) : S.State :=
  State.put { s with tight := update s.tight κ (s.Others κ a.P j ∧ y.Tight a.rings) } κ j
    ⟨a, y.entry a.rings (s.Others κ a.P j) (s.total κ a.P j) d.1, d.2, none, False, False, False⟩
/-- The call of a commit. -/
def point (s : S.State) (κ : S.Key) (j : H) (a : S.Frame) (y : S.Goal) (d : S.Entry × S.Salt) : S.Hash :=
  .commit κ j (y.entry a.rings (s.Others κ a.P j) (s.total κ a.P j) d.1) d.2
/-- The host that reads the values of a commit from `w`. -/
def eager (w : Draws S) : (x : S.Act S.Goal) → St S → PMF (x.Ans (Sums S) × St S)
  | .commit κ j a y, s => if s.1.Open κ j a ∧ ¬ s.1.Split κ a ∧ y.Ok then
      (rom S (point s.1 κ j a y (w (κ, j))) s.2).map fun r => (some r.1, sealed s.1 κ j a y (w (κ, j)), r.2) else .pure (none, s)
  | x, s => host False x s

theorem host_commit (κ : S.Key) (j : H) (a : S.Frame) (y : S.Goal) (s : St S) (w : Draws S) (g : Option S.Dg × St S → ℝ≥0∞) :
    mean (host False (.commit κ j a y) s) g = mean (unif (S.Entry × S.Salt)) fun d => mean (eager (update w (κ, j) d) (.commit κ j a y) s) g := by
  simp only [host, under, steps, eager, update_self]
  split_ifs
  · simp only [State.draw, State.commitTo, mean_map, mean_lawWith_sample_seq, mean_lawWith_call_seq, mean_lawWith_pure, mean_unif_prod]
    rfl
  · simp only [mean_map, mean_lawWith_pure, mean_pure, mean_const]

omit [Fintype H] in
theorem put_seat (s : S.State) (κ κ' : S.Key) (j j' : H) (x : S.Seat) :
    (s.put κ j x).seat κ' j' = if (κ', j') = (κ, j) then some x else s.seat κ' j' := by
  by_cases a : κ' = κ
  · subst a
    by_cases b : j' = j
    · subst b; simp [State.put]
    · simp [State.put, b]
  · simp [State.put, a]

omit [Fintype H] in
theorem put_used {s : S.State} {κ κ' : S.Key} {j j' : H} (x : S.Seat) (h : s.seat κ' j' ≠ none) : (s.put κ j x).seat κ' j' ≠ none := by
  rw [put_seat]; split_ifs <;> simp [h]

/-- A seat stays taken. -/
theorem eager_used (w : Draws S) (x : S.Act S.Goal) (s : St S) {i : S.Key × H} (h : s.1.seat i.1 i.2 ≠ none) :
    ∀ r ∈ (eager w x s).support, r.2.1.seat i.1 i.2 ≠ none := fun r hr => by
  cases x with
  | commit κ j a y =>
    simp only [eager] at hr
    split_ifs at hr
    · obtain ⟨o, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact put_used _ h
    · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; exact h
  | hash z =>
    obtain ⟨o, ho, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    obtain ⟨o', -, rfl⟩ := mem_lawWith_map.1 ho
    exact h
  | root κ j ρ =>
    obtain ⟨o, ho, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    obtain rfl := mem_lawWith_pure.1 ho
    simp only [State.reveal]
    split
    · split_ifs; exacts [put_used _ h, h]
    · exact h
  | list κ j E =>
    obtain ⟨o, ho, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    simp only [steps, State.test] at ho
    split at ho
    · split at ho
      · split_ifs at ho
        · obtain ⟨o', -, rfl⟩ := mem_lawWith_map.1 ho; exact put_used _ h
        · obtain rfl := mem_lawWith_pure.1 ho; exact h
      · obtain rfl := mem_lawWith_pure.1 ho; exact h
    · obtain rfl := mem_lawWith_pure.1 ho; exact h
  | free b =>
    obtain ⟨o, ho, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    obtain rfl := mem_lawWith_pure.1 ho
    exact h
  | give κ j =>
    obtain ⟨o, ho, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    obtain rfl := mem_lawWith_pure.1 ho
    simp only [State.give]
    split
    · split_ifs; exacts [put_used _ h, h]
    · exact h

/-- The values of a seat that is taken are not read again. -/
theorem lose_update {α : Type} (w : Draws S) (i : S.Key × H) (d : S.Entry × S.Salt) (A : Caller S α) (s : St S)
    (h : s.1.seat i.1 i.2 ≠ none) : lose (eager (update w i d)) Wrong A s = lose (eager w) Wrong A s := by
  induction A generalizing s with
  | ret a => rfl
  | draw p k ih => exact mean_congr _ fun b _ => ih b s h
  | ask x k ih =>
    have e : eager (update w i d) x s = eager w x s := by
      cases x with
      | commit κ j a y =>
        simp only [eager]
        split_ifs with c
        · rw [update_of_ne fun e => h (by rw [← e]; exact c.1.2.1)]
        · rfl
      | _ => rfl
    simp only [lose, e]
    exact mean_congr _ fun r hr => by rw [ih _ _ (eager_used w x s h r hr)]

theorem lose_eager {α : Type} (A : Caller S α) (s : St S) :
    lose (host False) Wrong A s = mean (unif (Draws S)) fun w => lose (eager w) Wrong A s := by
  induction A generalizing s with
  | ret a => exact (mean_const _ _).symm
  | draw p k ih => simp only [lose, ih]; exact mean_comm ..
  | ask x k ih =>
    have plain (e : ∀ w, eager w x s = host False x s) : lose (host False) Wrong (.ask x k) s =
        mean (unif (Draws S)) fun w => lose (eager w) Wrong (.ask x k) s := by
      simp only [lose, e, ih]
      rw [mean_comm]
      exact mean_congr _ fun r _ => by split_ifs; exacts [(mean_const _ _).symm, rfl]
    cases x with
    | commit κ j a y =>
      by_cases c : s.1.Open κ j a ∧ ¬ s.1.Split κ a ∧ y.Ok
      swap
      · exact plain fun w => by simp only [eager, host, under, steps, if_neg c]; exact ext_mean fun g => by simp only [mean_map, mean_lawWith_pure, mean_pure]
      rw [mean_redraw (κ, j), mean_comm]
      simp only [lose, Wrong, if_false, ih]
      rw [mean_comm]
      refine mean_congr _ fun w _ => ?_
      rw [host_commit κ j a y s w]
      refine mean_congr _ fun d _ => mean_congr _ fun r hr => (lose_update w (κ, j) d _ _ ?_).symm.trans (if_neg id).symm
      simp only [eager, if_pos c] at hr
      obtain ⟨o, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      simp [sealed, put_seat]
    | _ => exact plain fun _ => rfl
end RobustTools.Proof.Commit
