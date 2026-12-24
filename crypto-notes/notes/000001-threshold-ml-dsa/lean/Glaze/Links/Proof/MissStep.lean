import Glaze.Links.Statement.Samples

/-! # One message in the game on samples

The cases of a step, and what a pass or a stop leaves. -/

noncomputable section

namespace Glaze.Links

open Finset
open Glaze.Samples (Digit)
open scoped Classical

section
variable {D : Type} {n : ℕ} {A : Fin n → Finset D} {x : Fin n → D}

theorem Stage.first_top : firstMiss A x = ⊤ ↔ ∀ c, x c ∈ A c := by
  simp [firstMiss, Finset.min_eq_top, filter_eq_empty_iff]

theorem Stage.first_coe {c : Fin n} : firstMiss A x = c ↔ x c ∉ A c ∧ ∀ c', x c' ∉ A c' → c ≤ c' := by
  unfold firstMiss
  constructor
  · intro h
    refine ⟨by simpa using mem_of_min h, fun c' hc' => min_le_of_eq (by simpa using hc') h⟩
  · rintro ⟨h, h'⟩
    refine le_antisymm (min_le (by simpa using h)) (Finset.le_min fun c' hc' => ?_)
    exact WithTop.coe_le_coe.2 (h' c' (by simpa using hc'))

theorem Stage.first_cases (A : Fin n → Finset D) (x : Fin n → D) : firstMiss A x = ⊤ ∨ ∃ c : Fin n, firstMiss A x = c := by
  cases h : firstMiss A x with
  | top => exact .inl rfl
  | coe c => exact .inr ⟨c, rfl⟩

end

variable {n : ℕ} (F B : ℕ) (plan : List (Reply n) → Note n) (Δ : Fin n → Digit)

/-- Nothing is tested any more. -/
def Stage.Over (F : ℕ) (s : Stage n) : Prop := s.abort ∨ s.stop ∨ F < s.fails

/-- The sets as a message narrows them. -/
def Stage.cut (s : Stage n) (m : Note n) (c : Fin n) : Finset Digit := s.G c ∩ m.column c

/-- The state after a failure. -/
def Stage.failed (F : ℕ) (s : Stage n) (m : Note n) (r : Reply n) : Stage n :=
  { s with view := r :: s.view, stored := m.late, fails := if m.late then s.fails + 1 else F + 1 }

/-- The state after a pass. -/
def Stage.passed (B : ℕ) (s : Stage n) (m : Note n) : Stage n :=
  { s with
    view := .pass :: s.view, stored := m.late, G := s.cut m
    abort := if m.late then ∃ C ∈ m.claims, (Fintype.piFinset (s.cut m) ∩ C).card ≤ B
      else ∏ c, (s.cut m c).card ≤ 2 ^ (6 * n) ∨ ∃ C ∈ m.claims, (Fintype.piFinset (s.cut m) ∩ C).card ≤ 2 ^ (6 * n) }

/-- A late message leaves 64 digits at most in each set. -/
def Stage.Thin (s : Stage n) (m : Note n) : Prop := m.late ∧ ∀ c, (s.cut m c).card ≤ 64

/-- A claim of a late message passes at neither few vectors nor all. -/
def Stage.Bent (B : ℕ) (s : Stage n) (m : Note n) : Prop :=
  m.late ∧ ∃ C ∈ m.claims, B < (Fintype.piFinset (s.cut m) ∩ C).card ∧ ¬ Fintype.piFinset (s.cut m) ⊆ C

variable {F B plan Δ} {s : Stage n}

theorem Stage.step_over (h : s.Over F) : Stage.step F B plan Δ s = s := if_pos h

theorem Stage.step_refused (h : ¬ s.Over F) (h' : s.stored ∧ ¬ (plan s.view).late) :
    Stage.step F B plan Δ s = { s with view := .refused :: s.view } := (if_neg h).trans (if_pos h')

theorem Stage.step_miss (h : ¬ s.Over F) (h' : ¬ (s.stored ∧ ¬ (plan s.view).late)) {c : Fin n}
    (e : firstMiss (plan s.view).column Δ = c) : Stage.step F B plan Δ s = s.failed F (plan s.view) (.miss c (Δ c)) := by
  refine (if_neg h).trans ((if_neg h').trans ?_)
  rw [e]
  rfl

theorem Stage.step_fit (h : ¬ s.Over F) (h' : ¬ (s.stored ∧ ¬ (plan s.view).late)) (e : ∀ c, Δ c ∈ (plan s.view).column c) :
    Stage.step F B plan Δ s = if s.Thin (plan s.view) then { s with abort := True }
      else if s.Bent B (plan s.view) then { s with stop := True }
      else if ∀ C ∈ (plan s.view).claims, Δ ∈ C then s.passed B (plan s.view) else s.failed F (plan s.view) .claim := by
  refine (if_neg h).trans ((if_neg h').trans ?_)
  rw [Stage.first_top.2 e]
  exact if_congr Iff.rfl rfl (if_congr Iff.rfl rfl (if_congr Iff.rfl rfl rfl))

/-- The cases of a step. -/
theorem Stage.cases (F B : ℕ) (plan : List (Reply n) → Note n) (Δ : Fin n → Digit) (s : Stage n) :
    let m := plan s.view
    let s' := Stage.step F B plan Δ s
    (s.Over F ∧ s' = s) ∨ (¬ s.Over F ∧ ((s.stored ∧ ¬ m.late) ∧ s' = { s with view := .refused :: s.view } ∨
      ¬ (s.stored ∧ ¬ m.late) ∧ ((∃ c : Fin n, firstMiss m.column Δ = c ∧ s' = s.failed F m (.miss c (Δ c))) ∨
        (∀ c, Δ c ∈ m.column c) ∧ ((s.Thin m ∧ s' = { s with abort := True }) ∨ ¬ s.Thin m ∧
          ((s.Bent B m ∧ s' = { s with stop := True }) ∨ ¬ s.Bent B m ∧
            (((∀ C ∈ m.claims, Δ ∈ C) ∧ s' = s.passed B m) ∨ (¬ (∀ C ∈ m.claims, Δ ∈ C) ∧ s' = s.failed F m .claim))))))) := by
  intro m s'
  by_cases h : s.Over F
  · exact .inl ⟨h, Stage.step_over h⟩
  refine .inr ⟨h, ?_⟩
  by_cases h' : s.stored ∧ ¬ m.late
  · exact .inl ⟨h', Stage.step_refused h h'⟩
  refine .inr ⟨h', ?_⟩
  rcases Stage.first_cases m.column Δ with e | ⟨c, e⟩
  · have fit := Stage.first_top.1 e
    have e' : s' = _ := Stage.step_fit h h' fit
    refine .inr ⟨fit, ?_⟩
    by_cases h1 : s.Thin m
    · exact .inl ⟨h1, e'.trans (if_pos h1)⟩
    refine .inr ⟨h1, ?_⟩
    by_cases h2 : s.Bent B m
    · exact .inl ⟨h2, e'.trans ((if_neg h1).trans (if_pos h2))⟩
    refine .inr ⟨h2, ?_⟩
    by_cases h3 : ∀ C ∈ m.claims, Δ ∈ C
    · exact .inl ⟨h3, e'.trans ((if_neg h1).trans ((if_neg h2).trans (if_pos h3)))⟩
    · exact .inr ⟨h3, e'.trans ((if_neg h1).trans ((if_neg h2).trans (if_neg h3)))⟩
  · exact .inl ⟨c, e, Stage.step_miss h h' e⟩

theorem Stage.iterate_over (h : s.Over F) (t : ℕ) : (Stage.step F B plan Δ)^[t] s = s :=
  Function.iterate_fixed (Stage.step_over h) t

theorem Stage.step_G (h : ∀ c, Δ c ∈ s.G c) (c : Fin n) :
    Δ c ∈ (Stage.step F B plan Δ s).G c ∧ (Stage.step F B plan Δ s).G c ⊆ s.G c := by
  rcases Stage.cases F B plan Δ s with ⟨-, e⟩ | ⟨-, ⟨-, e⟩ | ⟨-, ⟨_, -, e⟩ | ⟨fit, ⟨-, e⟩ | ⟨-, ⟨-, e⟩ | ⟨-, ⟨-, e⟩ | ⟨-, e⟩⟩⟩⟩⟩⟩ <;>
    rw [e]
  exacts [⟨h c, Subset.refl _⟩, ⟨h c, Subset.refl _⟩, ⟨h c, Subset.refl _⟩, ⟨h c, Subset.refl _⟩, ⟨h c, Subset.refl _⟩,
    ⟨mem_inter.2 ⟨h c, fit c⟩, inter_subset_left⟩, ⟨h c, Subset.refl _⟩]

theorem Stage.mem_G (t : ℕ) (c : Fin n) : Δ c ∈ ((Stage.step F B plan Δ)^[t] Stage.start).G c := by
  induction t generalizing c with
  | zero => exact mem_univ _
  | succ t ih => rw [Function.iterate_succ_apply']; exact (Stage.step_G ih c).1

theorem Stage.exists_gt {g : Fin n → ℕ} (h : 2 ^ (6 * n) < ∏ c, g c) : ∃ c, 64 < g c := by
  by_contra hn
  have := prod_le_pow_card univ g 64 fun c _ => not_lt.1 fun e => hn ⟨c, e⟩
  rw [card_univ, Fintype.card_fin, show 64 = 2 ^ 6 from rfl, ← pow_mul] at this
  exact absurd h (not_lt.2 this)

theorem missPassedClaim : MissPassedClaim := by
  intro n F B plan Δ t s m s'
  have mem : ∀ c, Δ c ∈ s.G c := Stage.mem_G t
  refine ⟨fun c => ⟨mem c, (Stage.step_G mem c).2⟩, ?_⟩
  have ne : ∀ l : List (Reply n), l ≠ .pass :: l := fun l => (List.cons_ne_self _ _).symm
  rcases Stage.cases F B plan Δ s with ⟨-, e⟩ | ⟨-, ⟨-, e⟩ | ⟨-, ⟨_, -, e⟩ | ⟨fit, ⟨-, e⟩ | ⟨thin, ⟨bent, e⟩ |
    ⟨bent, ⟨-, e⟩ | ⟨-, e⟩⟩⟩⟩⟩⟩ <;> rw [show s' = _ from e]
  · exact ⟨fun h h' => absurd h' h, fun h => absurd h (ne _)⟩
  · exact ⟨fun h h' => absurd h' h, fun h => by simp at h⟩
  · exact ⟨fun h h' => absurd h' h, fun h => by simp [Stage.failed] at h⟩
  · exact ⟨fun h h' => absurd h' h, fun h => absurd h (ne _)⟩
  · refine ⟨fun _ _ => ⟨fit, ?_⟩, fun h => absurd h (ne _)⟩
    by_contra hn
    exact thin ⟨bent.1, fun c => not_lt.1 fun e => hn ⟨c, e⟩⟩
  · refine ⟨fun h h' => absurd h' h, fun _ => ⟨fun c => inter_subset_right, fun na => ?_⟩⟩
    by_cases l : m.late
    · have na' : ¬ ∃ C ∈ m.claims, (Fintype.piFinset (s.cut m) ∩ C).card ≤ B := fun h => na ((if_pos l).mpr h)
      refine ⟨?_, fun h => absurd l h, fun _ C hC => ?_⟩
      · by_contra hn
        exact thin ⟨l, fun c => not_lt.1 fun e => hn ⟨c, e⟩⟩
      · have big : B < (Fintype.piFinset (s.cut m) ∩ C).card := not_le.1 fun h => na' ⟨C, hC, h⟩
        exact ⟨by_contra fun h => bent ⟨l, C, hC, big, h⟩, big⟩
    · have na' : ¬ (∏ c, (s.cut m c).card ≤ 2 ^ (6 * n) ∨
          ∃ C ∈ m.claims, (Fintype.piFinset (s.cut m) ∩ C).card ≤ 2 ^ (6 * n)) := fun h => na ((if_neg l).mpr h)
      have big := not_le.1 (not_or.1 na').1
      exact ⟨Stage.exists_gt big, fun _ => ⟨big, fun C hC => not_le.1 fun h => (not_or.1 na').2 ⟨C, hC, h⟩⟩,
        fun h => absurd h l⟩
  · exact ⟨fun h h' => absurd h' h, fun h => by simp [Stage.failed] at h⟩

end Glaze.Links

end
