import OneRound.Play

/-! General tools: runs that agree step by step, and exchanges of values between two functions. -/

open scoped BigOperators Classical
open Finset

namespace OneRound

theorem Alg.drive_sim {X σ σ' : Type} {Y : X → Type} {step : σ → ∀ x, Y x × σ} {step' : σ' → ∀ x, Y x × σ'}
    {ok : σ → Prop} {ok' : σ' → Prop} {R : σ → σ' → Prop}
    (go : ∀ s s' x, R s s' → (step' s' x).1 = (step s x).1 ∧ (ok' (step' s' x).2 ↔ ok (step s x).2) ∧
      R (step s x).2 (step' s' x).2)
    (A : Alg Y Bool) (s : σ) (s' : σ') (h : R s s') : (A.drive step' ok' s').1 = (A.drive step ok s).1 := by
  induction A generalizing s s' with
  | ret a => rfl
  | ask x next ih =>
    obtain ⟨e, o, r⟩ := go s s' x h
    simp only [Alg.drive, o, e]
    split_ifs
    exacts [ih _ _ _ r, rfl]

section Share
variable {Ω : Type} {U : Finset Ω} {p q : Ω → Prop} {x y : ℝ}

/-- The number of points of `U` with `p`. -/
noncomputable def count (U : Finset Ω) (p : Ω → Prop) : ℝ := #{ω ∈ U | p ω}

theorem count_mono (h : ∀ ω, p ω → q ω) : count U p ≤ count U q := by
  unfold count
  exact_mod_cast card_le_card (monotone_filter_right U fun ω _ => h ω)

theorem count_or (hp : count U p ≤ x * #U) (hq : count U q ≤ y * #U) : count U (fun ω => p ω ∨ q ω) ≤ (x + y) * #U := by
  have : count U (fun ω => p ω ∨ q ω) ≤ count U p + count U q := by
    unfold count
    exact_mod_cast (card_le_card fun ω => by simp [and_or_left]).trans (card_union_le _ _)
  linarith

theorem count_none (h : ∀ ω, ¬ p ω) : count U p ≤ 0 * #U := by simp [count, h]

theorem count_le {V : Type} [Fintype V] (get : Ω → V) (set : Ω → V → Ω) (n : ℕ)
    (closed : ∀ ω ∈ U, q ω → ∀ v, set ω v ∈ U ∧ q (set ω v)) (get_set : ∀ ω v, get (set ω v) = v)
    (set_set : ∀ ω v, set (set ω v) (get ω) = ω) (few : ∀ ω, q ω → ∃ S : Finset V, #S ≤ n ∧ ∀ v, p (set ω v) → v ∈ S) :
    count U (fun ω => q ω ∧ p ω) ≤ n / Fintype.card V * #U := by
  have := card_bad_le get set (U.filter q) p n (fun ω hω v => mem_filter.2 (closed ω (mem_filter.1 hω).1 (mem_filter.1 hω).2 v))
    (fun ω _ => get_set ω) (fun ω _ => set_set ω) fun ω hω => by
    obtain ⟨S, hS, h⟩ := few ω (mem_filter.1 hω).2
    exact (card_le_card fun v hv => h v (mem_filter.1 hv).2).trans hS
  calc count U (fun ω => q ω ∧ p ω) = #{ω ∈ U.filter q | p ω} := by rw [count, filter_filter]; congr!
    _ ≤ _ := this
    _ ≤ _ := by gcongr; exact filter_subset _ _

end Share

section Exchange
variable {P J V : Type} (ι : J → Option P)

/-- The function `H` with the value `e j` at the point `ι j`. -/
noncomputable def program (H : P → V) (e : J → V) (p : P) : V := if h : ∃ j, ι j = some p then e h.choose else H p

/-- The values of `H` that `program` overwrites. -/
def displaced (H : P → V) (e : J → V) (j : J) : V := match ι j with
  | some p => H p
  | none => e j

variable {ι} (inj : ∀ j j' p, ι j = some p → ι j' = some p → j = j') (H : P → V) (e : J → V)

include inj in
theorem program_of_eq {j p} (h : ι j = some p) : program ι H e p = e j := by
  have : ∃ j, ι j = some p := ⟨j, h⟩
  rw [program, dite_eq_left this, inj _ _ _ this.choose_spec h]

theorem program_of_ne {p} (h : ∀ j, ι j ≠ some p) : program ι H e p = H p := dite_eq_right (not_exists.2 h)

theorem program_program : program ι (program ι H e) (displaced ι H e) = H := by
  funext p
  by_cases h : ∃ j, ι j = some p
  · rw [program, dite_eq_left h, displaced, h.choose_spec]
  · rw [program, dite_eq_right h, program, dite_eq_right h]

include inj in
theorem displaced_program : displaced ι (program ι H e) (displaced ι H e) = e := by
  funext j
  unfold displaced
  split
  · next p h => exact program_of_eq inj H e h
  · simp

end Exchange

end OneRound
