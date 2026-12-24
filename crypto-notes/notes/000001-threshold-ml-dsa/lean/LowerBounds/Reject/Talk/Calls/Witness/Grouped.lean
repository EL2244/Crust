import LowerBounds.Reject.Talk.Calls.Statement
import LowerBounds.Reject.Gauss.Witness.Mldsa
/-! # Tests that groups of parties run in calls

Take a Gaussian model whose test is a product of `m` factors, where factor `a` reads only the states of a group of parties.
A protocol runs one call for each group in turn. The call tosses a coin with the chance of its factor and gives the
bit in public, and the protocol stops at the first bit that fails. It passes as often as the test, and a simulation of
the test in honest play simulates the protocol with the same error. -/
noncomputable section
namespace LowerBounds.Reject.Talk
open MeasureTheory ProbabilityTheory Real Function Finset Common
open LowerBounds.Reject.Gauss (Vec State hell honest)
open scoped ENNReal

variable {T R n m : ℕ} {D : Type} [MeasurableSpace D]

/-- The log of `s` public bits that all pass. -/
def yes (T s : ℕ) : Log T Bool := List.replicate s (none, some true)

/-- The states of the parties in `S`, with 0 in the other places. -/
def fill (S : Finset (Fin T)) (y : S → Hold R n Unit) : Fin T → State R n := fun i => if h : i ∈ S then (y ⟨i, h⟩).1 else 0

/-- One call for each group in turn. Call `a` reads the group `grp a` and gives a public bit, which passes if its uniform
coin lies under `keep a`. -/
def grouped (M : Gauss.Model T R n D) (grp : Fin m → Finset (Fin T)) (keep : Fin m → D → (Fin T → State R n) → ℝ) :
    Calls T R n 1 D Unit Bool (Fin m) ℝ where
  data := M.data.toMeasure
  chal d _ := M.chal d
  width := M.width
  share := M.share
  spread := M.spread
  coins _ := Measure.dirac ()
  tape _ := volume.restrict (Set.Ico 0 1)
  next _ l := if h : l.length < m ∧ l = yes T l.length then some (.out ⟨_, h.1⟩ (grp ⟨_, h.1⟩) none) else none
  send _ _ _ _ := true
  answer a S d _ y γ := decide (γ < keep a d (fill S y))
  verdict _ l := if l = yes T m then some 0 else none

variable {M : Gauss.Model T R n D} {grp : Fin m → Finset (Fin T)} {keep : Fin m → D → (Fin T → State R n) → ℝ}

/-- Each factor is a measurable chance that reads only its group, and the test is their product. -/
def Factors (M : Gauss.Model T R n D) (grp : Fin m → Finset (Fin T)) (keep : Fin m → D → (Fin T → State R n) → ℝ) :
    Prop :=
  (∀ a d, Measurable (keep a d) ∧ (∀ x, 0 ≤ keep a d x ∧ keep a d x ≤ 1) ∧
    ∀ x y, (∀ i ∈ grp a, x i = y i) → keep a d x = keep a d y) ∧ ∀ d x, M.acc d x = ∏ a, keep a d x

theorem see_yes (S : Finset (Fin T)) (s : ℕ) : see S (yes T s) = yes T s := by simp [see, yes]

theorem see_public {Msg : Type} (S : Finset (Fin T)) {l : Log T Msg} (h : ∀ e ∈ l, e.1 = none) : see S l = l := by
  refine (List.map_congr_left fun e he => ?_).trans (List.map_id l)
  rw [if_pos (by simp [h e he])]; rfl

theorem grouped_next {d : D} {l : Log T Bool} {a : Turn T (Fin m)} (h : (grouped M grp keep).next d l = some a) :
    ∃ hl : l.length < m, l = yes T l.length ∧ a = .out ⟨_, hl⟩ (grp ⟨_, hl⟩) none := by
  simp only [grouped] at h
  split_ifs at h with h1
  exact ⟨h1.1, h1.2, (Option.some.inj h).symm⟩

theorem grouped_public (d : D) (x : Fin T → Hold R n Unit) (γ : Fin m → ℝ) (t : ℕ) :
    ∀ e ∈ (grouped M grp keep).run d x γ t, e.1 = none := by
  induction t with
  | zero => simp [Calls.run]
  | succ t ih =>
    rw [Calls.run]
    split
    · exact ih
    · exact List.forall_mem_cons.2 ⟨rfl, ih⟩
    · next c S o h =>
      obtain ⟨_, _, h⟩ := grouped_next h
      cases h
      exact List.forall_mem_cons.2 ⟨rfl, ih⟩

omit [MeasurableSpace D] in
theorem keep_fill (hF : Factors M grp keep) (a : Fin m) (d : D) (x : Fin T → Hold R n Unit) :
    keep a d (fill (grp a) ((grp a).restrict x)) = keep a d fun i => (x i).1 :=
  (hF.1 a d).2.2 _ _ fun i hi => by simp [fill, hi]

theorem grouped_run (hF : Factors M grp keep) {d : D} {x : Fin T → Hold R n Unit} {γ : Fin m → ℝ}
    (h : ∀ a, γ a < keep a d fun i => (x i).1) {t : ℕ} (ht : t ≤ m) : (grouped M grp keep).run d x γ t = yes T t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have e : (grouped M grp keep).next d (yes T t) = some (.out ⟨t, ht⟩ (grp ⟨t, ht⟩) none) := by
      have hl : (yes T t).length = t := by simp [yes]
      simp only [grouped, hl]
      rw [dif_pos ⟨ht, trivial⟩]
    rw [Calls.run, ih (Nat.le_of_succ_le ht), see_yes, e]
    simp only [grouped, keep_fill hF, h, decide_true]
    rfl

theorem grouped_good (hF : Factors M grp keep) {d : D} {x : Fin T → Hold R n Unit} {γ : Fin m → ℝ} (t : ℕ) :
    ∀ s, (grouped M grp keep).run d x γ t = yes T s → ∀ a : Fin m, a.val < s → γ a < keep a d fun i => (x i).1 := by
  induction t with
  | zero =>
    intro s h a ha
    have := congrArg List.length h
    simp [Calls.run, yes] at this
    omega
  | succ t ih =>
    intro s h
    rw [Calls.run] at h
    split at h
    · exact ih s h
    · next j h1 => obtain ⟨_, _, h1⟩ := grouped_next h1; cases h1
    · next c S o h1 =>
      rw [see_public _ (grouped_public d x γ t)] at h1
      obtain ⟨hl, h2, h1⟩ := grouped_next h1
      cases h1
      have hs := congrArg List.length h
      simp only [List.length_cons, yes, List.length_replicate] at hs
      subst hs
      rw [yes, List.replicate_succ, List.cons.injEq] at h
      intro a ha
      rcases (Nat.lt_succ_iff.1 ha).eq_or_lt with e | e
      · have h3 := h.1
        simp only [grouped, keep_fill hF, Prod.mk.injEq, true_and, Option.some.injEq, decide_eq_true_eq] at h3
        obtain rfl : a = ⟨_, hl⟩ := Fin.ext e
        exact h3
      · exact ih _ h2 a e

theorem grouped_passes (hF : Factors M grp keep) {d : D} {x : Fin T → Hold R n Unit} {γ : Fin m → ℝ} {l : Log T Bool}
    {k : Fin 1} : (grouped M grp keep).Passes d x γ l k ↔ l = yes T m ∧ ∀ a, γ a < keep a d fun i => (x i).1 := by
  constructor
  · rintro ⟨⟨t, rfl⟩, -, h⟩
    rw [see_public _ (grouped_public d x γ t)] at h
    have e : (grouped M grp keep).run d x γ t = yes T m := by
      by_contra e
      simp only [grouped] at h e
      rw [if_neg e] at h
      cases h
    exact ⟨e, fun a => grouped_good hF t m e a a.2⟩
  · rintro ⟨rfl, h⟩
    refine ⟨⟨m, grouped_run hF h le_rfl⟩, ?_, ?_⟩
    · rw [see_yes]; simp [grouped, yes]
    · rw [see_yes]; simp [grouped, Subsingleton.elim k 0]

theorem grouped_takes {d : D} {l : Log T Bool} {a : Fin m} {i : Fin T} (h : (grouped M grp keep).Takes d l a i) :
    i ∈ grp a := by
  obtain ⟨l', S, o, -, h1, h2⟩ := h
  obtain ⟨_, _, h1⟩ := grouped_next h1
  cases h1
  simpa using h2

end LowerBounds.Reject.Talk
