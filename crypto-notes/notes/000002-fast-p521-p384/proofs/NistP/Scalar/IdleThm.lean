import NistP.Scalar.Idle
import NistP.Scalar.CombSpec
import NistP.Spec.ExecThm

/-!
# Idle lanes: theorems

From a safe schedule to a nonzero common denominator, and what an idle lane can spoil.
-/
namespace NistP.Sched

section
variable {G : Type*} [AddCommGroup G] {S : Schedule} {T : ℕ → ℕ → G} {x n : ℕ} {H : G}

theorem Lin.eval_take (env : List G) {i : ℕ} {l : Lin} (h : ∀ t ∈ l, t.2 < i) :
    Lin.eval (env.take i) l = Lin.eval env l := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    obtain ⟨c, r⟩ := t
    have : r < i := h _ List.mem_cons_self
    rw [Lin.eval, Lin.eval, ih fun t ht => h t (List.mem_cons_of_mem _ ht)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_take, this]

theorem Schedule.wf_out (hw : S.wf = true) {i : ℕ} {s : Step} (h : S.steps[i]? = some s) : ∀ t ∈ s.out, t.2 < i := by
  simp only [Schedule.wf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hw
  exact (hw.2 (s, i) (List.mem_zipIdx_iff_getElem?.2 (by simpa using h))).1.2

/-- A step of a well-formed schedule, on the registers after the whole run. -/
theorem Schedule.step_whole (hw : S.wf = true) {i : ℕ} {s : Step} (h : S.steps[i]? = some s) {a : ℕ}
    (ha : ∃ c, (c, a) ∈ s.out) :
    ((run T x [] S.steps).take i).getD a 0 = (run T x [] S.steps).getD a 0 := by
  obtain ⟨c, hc⟩ := ha
  have : a < i := Schedule.wf_out hw h _ hc
  simp [List.getD_eq_getElem?_getD, List.getElem?_take, this]

theorem point_one (a : ℕ) : S.point T x [(1, a)] = (run T x [] S.steps).getD a 0 := by
  simp [Schedule.point, Lin.eval]

theorem point_two (a b : ℕ) :
    S.point T x [(1, a), (1, b)] = (run T x [] S.steps).getD a 0 + (run T x [] S.steps).getD b 0 := by
  simp [Schedule.point, Lin.eval]

theorem chords_ok (hw : S.wf = true) (hS : S.Safe T x) {s : Step} (hs : s ∈ S.steps) {c : Lin × Lin}
    (hc : c ∈ s.chords) : AddOk (S.point T x c.1) (S.point T x c.2) := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hs
  have ok := (Schedule.step_spec (T := T) (x := x) hi).2 hS
  have e := fun a => Schedule.step_whole (T := T) (x := x) hw hi (a := a)
  generalize hr : run T x [] S.steps = regs at ok e
  cases s with
  | add a b z =>
    cases z <;> simp only [Step.chords, List.mem_singleton, List.not_mem_nil] at hc
    subst hc
    rw [ok_add, e a ⟨1, by simp [Step.out]⟩, e b ⟨1, by simp [Step.out]⟩] at ok
    simpa only [point_one, hr] using ok
  | sub a b z =>
    cases z <;> simp only [Step.chords, List.mem_singleton, List.not_mem_nil] at hc
    subst hc
    rw [ok_sub, e a ⟨1, by simp [Step.out]⟩, e b ⟨-1, by simp [Step.out]⟩] at ok
    simpa only [point_one, hr] using ok
  | dblAdd r t o z =>
    have er := e r ⟨2, by simp [Step.out]⟩
    have et := e t ⟨1, by simp [Step.out]⟩
    cases o
    · cases z
      · rw [ok_dblAdd, er, et] at ok
        simp only [Step.chords, Bool.false_eq_true, ite_false, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · simpa only [point_one, hr] using ok.toAddOk
        · simpa only [point_one, point_two, hr] using ok.second
      · rw [ok_dblAdd_last, er, et] at ok
        simp only [Step.chords, ite_true, List.mem_singleton] at hc
        subst hc
        simpa only [point_one, hr] using ok
    · simp [Step.chords] at hc
  | add3 a b d z =>
    have ea := e a ⟨1, by simp [Step.out]⟩
    have eb := e b ⟨1, by simp [Step.out]⟩
    have ed := e d ⟨1, by simp [Step.out]⟩
    cases z
    · rw [ok_add3, ea, eb, ed] at ok
      simp only [Step.chords, Bool.false_eq_true, ite_false, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · simpa only [point_one, hr] using ok.1
      · simpa only [point_one, point_two, hr] using ok.2
    · simp only [Step.chords, ite_true, List.mem_singleton] at hc
      subst hc
      have := ok.1
      simp only [Step.forbid, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Lin.eval,
        one_smul, add_zero, neg_smul, ← sub_eq_add_neg, ea, eb] at this
      simp only [point_one, hr, addOk_iff]
      tauto
  | col r a b z =>
    have er := e r ⟨2, by simp [Step.out]⟩
    have ea := e a ⟨1, by simp [Step.out]⟩
    have eb := e b ⟨1, by simp [Step.out]⟩
    cases z
    · rw [ok_col, er, ea, eb] at ok
      simp only [Step.chords, Bool.false_eq_true, ite_false, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl
      · simpa only [point_one, hr] using ok.1
      · simpa only [point_one, hr] using ok.2.1
      · simpa only [point_two, hr] using ok.2.2
    · rw [ok_col_last, er, ea, eb] at ok
      simp only [Step.chords, ite_true, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · simpa only [point_one, hr] using ok.1
      · simpa only [point_one, hr] using ok.2.1
  | _ => simp [Step.chords] at hc

theorem Listed.ne (hw : S.wf = true) (hS : S.Safe T x) {P Q : G} (h : Listed S T x P Q) : P - Q ≠ 0 ∧ P + Q ≠ 0 := by
  induction h with
  | chord hs hc => exact (addOk_iff.1 (chords_ok hw hS hs hc)).2.2
  | swap _ ih => exact ⟨fun e => ih.1 (by rw [← neg_sub, e, neg_zero]), by rw [add_comm]; exact ih.2⟩
  | neg _ ih => exact ⟨by rw [sub_neg_eq_add]; exact ih.2, by rw [← sub_eq_add_neg]; exact ih.1⟩

theorem mem_parabolas {s : Step} {c : Lin × Lin} (hc : c ∈ s.parabolas) :
    (∃ r t o, s = .dblAdd r t o false ∧ c = ([(1, r)], [(1, t)])) ∨
      ∃ r t, s = .quadAdd r t ∧ c = ([(2, r)], [(1, t)]) := by
  unfold Step.parabolas at hc
  split at hc
  · exact .inl ⟨_, _, _, rfl, List.mem_singleton.1 hc⟩
  · split at hc
    · exact .inr ⟨_, _, ‹_›, List.mem_singleton.1 hc⟩
    · cases hc
  · cases hc

theorem parabolas_ok (hw : S.wf = true) (hS : S.Safe T x) {s : Step} (hs : s ∈ S.steps) {c : Lin × Lin}
    (hc : c ∈ s.parabolas) : S.point T x c.2 - S.point T x c.1 ≠ 0 ∧
      S.point T x c.1 + S.point T x c.1 + S.point T x c.2 ≠ 0 := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hs
  have ok := (Schedule.step_spec (T := T) (x := x) hi).2 hS
  have e := fun a => Schedule.step_whole (T := T) (x := x) hw hi (a := a)
  rcases mem_parabolas hc with ⟨r, t, o, rfl, rfl⟩ | ⟨r, t, rfl, rfl⟩
  · have er := e r ⟨2, by simp [Step.out]⟩
    have et := e t ⟨1, by simp [Step.out]⟩
    simp only [point_one]
    cases o
    · rw [ok_dblAdd, er, et] at ok
      exact ⟨sub_ne_zero.2 ok.ne.symm, ok.res_ne⟩
    · rw [ok_dblAdd_opp, er, et] at ok
      exact ⟨sub_ne_zero.2 (Ne.symm ok.2.2.1), ok.2.2.2⟩
  · rw [ok_quadAdd, e r ⟨4, by simp [Step.quadAdd, Step.out]⟩, e t ⟨1, by simp [Step.quadAdd, Step.out]⟩] at ok
    simp only [Schedule.point, Lin.eval, one_smul, add_zero]
    refine ⟨sub_ne_zero.2 (Ne.symm ok.2.2.1), fun h => ok.2.2.2 ?_⟩
    rw [← add_eq_zero_iff_eq_neg]
    linear_combination (norm := module) h

variable {R : Type*} [Zero R]

theorem getD_ne_zero {ps : List G} (h : ∀ P ∈ ps, P ≠ 0) {i : ℕ} (hi : i < ps.length) : ps.getD i 0 ≠ 0 := by
  rw [List.getD_eq_getElem _ _ hi]; exact h _ (List.getElem_mem hi)

theorem multiples_ne (hH : addOrderOf H = n) {u v : ℤ} (h₁ : ¬ (n : ℤ) ∣ u - v) (h₂ : ¬ (n : ℤ) ∣ u + v) :
    u • H - v • H ≠ 0 ∧ u • H + v • H ≠ 0 := by
  rw [← sub_smul, ← add_smul]
  exact ⟨(nzMod_iff hH _).1 h₁, (nzMod_iff hH _).1 h₂⟩

/-- STATUS: A lane that adds two multiples of a point, of different size and with sizes that add up to less than its order,
is harmless. -/
theorem Harmless.small (hH : addOrderOf H = n) {ps : List G} {i j : ℕ} {u v : ℤ} (hi : ps.getD i 0 = u • H)
    (hj : ps.getD j 0 = v • H) (h₁ : u ≠ v) (h₂ : u ≠ -v) (h : |u| + |v| < n) :
    Harmless S T x ps (.add i j : Lane R) := by
  refine .inl ?_
  rw [Lane.Ok, hi, hj]
  exact multiples_ne hH (nzMod_of_abs_lt (sub_ne_zero.2 h₁) (lt_of_le_of_lt (abs_sub _ _) h))
    (nzMod_of_abs_lt (fun e => h₂ (by omega)) (lt_of_le_of_lt (abs_add_le _ _) h))

theorem Harmless.ok (hw : S.wf = true) (hS : S.Safe T x) (two : ∀ P : G, P + P = 0 → P = 0)
    {ps : List G} (fin : ∀ P ∈ ps, P ≠ 0) {l : Lane R} (hr : l.Reads ps) (h : Harmless S T x ps l) : l.Ok ps := by
  rcases h with h | h
  · exact h
  cases l with
  | add i j => exact Listed.ne hw hS h
  | conj i j => exact Listed.ne hw hS h
  | dbl i => exact fun e => getD_ne_zero fin (by simpa [Lane.Reads, Lane.reads] using hr) (two _ e)
  | twice i j =>
    obtain ⟨s, hs, c, hc, σ, e₁, e₂⟩ := h
    have := parabolas_ok hw hS hs hc
    simp only [Lane.Ok, e₁, e₂]
    cases σ
    · simpa [sgn] using this
    · simp only [sgn, ite_true, neg_smul, one_smul]
      exact ⟨fun e => this.1 (by rw [← neg_eq_zero, ← e]; abel), fun e => this.2 (by rw [← neg_eq_zero, ← e]; abel)⟩
  | neg i => trivial
  | factor c => exact h.elim

theorem results_ne_zero {ps : List G} (fin : ∀ P ∈ ps, P ≠ 0) {l : Lane R} (hr : l.Reads ps)
    (h : l.Ok ps) : ∀ P ∈ l.results ps, P ≠ 0 := by
  cases l <;> simp only [Lane.results, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  · exact h.2
  · exact ⟨h.2, h.1⟩
  · exact h
  · exact h.2
  · exact neg_ne_zero.2 (getD_ne_zero fin (by simpa [Lane.Reads, Lane.reads] using hr))

theorem everyLane_ok (hw : S.wf = true) (hS : S.Safe T x) (two : ∀ P : G, P + P = 0 → P = 0) :
    ∀ {net : List (Level R)} {p : List G × List G}, (∀ P ∈ p.1, P ≠ 0) → (∀ P ∈ p.2, P ≠ 0) →
      EveryLane Lane.Reads p net → EveryLane (Harmless S T x) p net → EveryLane Lane.Ok p net
  | [], _, _, _, _, _ => ⟨trivial, trivial⟩
  | L :: net, p, f₁, f₂, hr, h => by
    rw [everyLane_cons] at hr h ⊢
    have f₃ := List.forall_mem_append.2 ⟨f₁, f₂⟩
    have o₁ := fun l hl => Harmless.ok hw hS two f₁ (hr.1.1 l hl) (h.1.1 l hl)
    have o₂ := fun l hl => Harmless.ok hw hS two f₃ (hr.1.2 l hl) (h.1.2 l hl)
    refine ⟨⟨o₁, o₂⟩, everyLane_ok hw hS two (List.forall_mem_append.2 ⟨f₁, fun P hP => ?_⟩)
      (List.forall_mem_append.2 ⟨f₂, fun P hP => ?_⟩) hr.2 h.2⟩ <;> obtain ⟨l, hl, hP⟩ := List.mem_flatMap.1 hP
    · exact results_ne_zero f₁ (hr.1.1 l hl) (o₁ l hl) P hP
    · exact results_ne_zero f₃ (hr.1.2 l hl) (o₂ l hl) P hP

theorem safe_append_iff (ss ds : List Step) (env : List G) :
    Safe T x env (ss ++ ds) ↔ Safe T x env ss ∧ Safe T x (run T x env ss) ds := by
  induction ss generalizing env with
  | nil => simp [Safe, run]
  | cons t ss ih => simp only [List.cons_append, Safe, run, ih, and_assoc]

theorem run_append (ss ds : List Step) (env : List G) : run T x env (ss ++ ds) = run T x (run T x env ss) ds := by
  induction ss generalizing env with
  | nil => rfl
  | cons t ss ih => simp only [List.cons_append, run, ih]

/-- STATUS: Listing further steps after those of a schedule leaves its result as it is, and the longer schedule is
safe exactly if the schedule is and none of the further steps is exceptional. -/
theorem Schedule.pad_spec (hw : S.wf = true) (ds : List Step) :
    (S.pad ds).result T x = S.result T x ∧
      ((S.pad ds).Safe T x ↔ S.Safe T x ∧ Sched.Safe T x (run T x [] S.steps) ds) := by
  refine ⟨?_, safe_append_iff _ _ _⟩
  have ho : S.out < S.steps.length := by
    simp only [Schedule.wf, Bool.and_eq_true, decide_eq_true_eq] at hw; exact hw.1
  obtain ⟨l, h1, h2⟩ := run_eq_append (T := T) (x := x) S.steps []
  obtain ⟨l', h3, -⟩ := run_eq_append (T := T) (x := x) ds (run T x [] S.steps)
  simp only [Schedule.result, Schedule.pad, run_append, h3]
  rw [List.getD_append _ _ _ _ (by rw [h1]; simpa [h2] using ho)]

end

variable {C : Curve} {S : Schedule} {T : ℕ → ℕ → C.Point} {x : ℕ}

theorem two_torsion (P : C.Point) (e : P + P = 0) : P = 0 := by_contra fun hP => by
  have := Int.le_of_dvd two_pos ((C.zsmul_eq_zero_iff hP 2).1 (by rw [two_zsmul]; exact e))
  have := C.three_lt_n
  omega

/-- STATUS: From a safe schedule to a common denominator.  On a curve of prime order, let points be given over a
nonzero denominator, and let a well-formed schedule be safe for the scalar at hand.  Let every lane of a program of
levels, used or idle, add a pair that the schedule adds, make a step `2 R + T` of the schedule, double a point, or be known not
to be exceptional for another reason.  Then the last denominator is nonzero, and the numbers stand for the points that
the group law gives. -/
theorem levels_of_safe (hw : S.wf = true) (hS : S.Safe T x) {s : Frame C.F} (hf : s.den ≠ 0)
    {p : List C.Point × List C.Point} (h : s.Holds p) {net : List (Level C.F)} (hr : EveryLane Lane.Reads p net)
    (hh : EveryLane (Harmless S T x) p net) :
    (runLevels (-3) s net).den ≠ 0 ∧ (runLevels (-3) s net).Holds (levelPoints p net) := by
  have fin : ∀ {ps : List C.Point} {cs}, List.Forall₂ (CoOver s.den) ps cs → ∀ P ∈ ps, P ≠ 0 := by
    intro ps cs h
    induction h with
    | nil => simp
    | cons h₀ _ ih => exact List.forall_mem_cons.2 ⟨h₀.ne_zero, ih⟩
  have := (runLevels_ne_zero_iff C.two_ne_zero' h hr).2
    ⟨hf, everyLane_ok hw hS two_torsion (fin h.1) (fin h.2) hr hh⟩
  exact ⟨this, runLevels_correct C.two_ne_zero' h hr this⟩

end NistP.Sched
