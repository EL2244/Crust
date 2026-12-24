import Glaze.Samples.Witness.Lines
import Glaze.Samples.Proof.Abort

/-! # The abort on digits is reached, and it needs the marks -/

noncomputable section

namespace Glaze.Samples.Witness

open Finset
open Glaze.Lasting (chance chance_mono chance_forall)
open scoped Classical

theorem chance_all {α : Type} [Fintype α] (n : ℕ) (S : Finset α) :
    chance (fun Δ : Fin 1 × Fin 1 → Fin n → α => ∀ c, Δ (0, 0) c ∈ S) = (S.card / Fintype.card α) ^ n := by
  let _ : Unique (Fin 1 × Fin 1) := ⟨⟨(0, 0)⟩, fun _ => Subsingleton.elim _ _⟩
  have one : chance (fun δ : α => δ ∈ S) = S.card / Fintype.card α := by
    unfold chance
    congr 3
    ext
    simp
  refine (chance_equiv (Equiv.funUnique (Fin 1 × Fin 1) (Fin n → α)) fun x => ∀ c, x c ∈ S).trans
    ((chance_forall fun (_ : Fin n) δ => δ ∈ S).trans ?_)
  rw [prod_const, one, card_univ, Fintype.card_fin]

/-- All digits of one pair lie in a set of 64 digits with chance `2^-100`. -/
theorem chance_in (S : Finset Digit) (hS : S.card = 64) :
    chance (fun Δ : Fin 1 × Fin 1 → Column → Digit => ∀ c, Δ (0, 0) c ∈ S) = 1 / 2 ^ 100 := by
  rw [chance_all, hS, Fintype.card_fin]
  norm_num

theorem abort_of_pass {Pair : Type} (σ : List Bool → Message Pair) (Δ : Pair → Column → Digit) (s : State Pair)
    (h1 : (σ s.verdicts).pair ∉ s.marked) (h2 : ∀ c, Δ (σ s.verdicts).pair c ∈ (σ s.verdicts).column c)
    (h3 : ∀ C ∈ (σ s.verdicts).claims, Δ (σ s.verdicts).pair ∈ C)
    (h4 : ∏ c, (s.G (σ s.verdicts).pair c ∩ (σ s.verdicts).column c).card ≤ 2 ^ 120 ∨ ∃ C ∈ (σ s.verdicts).claims,
      C.card ≤ 2 ^ 120) : (step σ Δ s).abort := by
  rw [step, if_neg h1, if_pos ⟨h2, h3⟩]
  exact .inr (h4.imp_right fun ⟨C, hC, h⟩ => ⟨C, hC, (card_le_card inter_subset_right).trans h⟩)

theorem step_of_fail {Pair : Type} (σ : List Bool → Message Pair) (Δ : Pair → Column → Digit) (s : State Pair)
    (h1 : (σ s.verdicts).pair ∉ s.marked) (h2 : ¬ ∀ c, Δ (σ s.verdicts).pair c ∈ (σ s.verdicts).column c) :
    step σ Δ s = ⟨false :: s.verdicts, insert (σ s.verdicts).pair s.marked, s.G, s.abort⟩ := by
  rw [step, if_neg h1, if_neg fun h => h2 h.1]

theorem card_first : (ladder 0 1 64).card = 64 := card_ladder (by norm_num) fun i hi => by omega
theorem card_second : (ladder 64 1 64).card = 64 := card_ladder (by norm_num) fun i hi => by omega

theorem prod_card {S : Finset Digit} (hS : S.card = 64) : ∏ _c : Column, (univ ∩ S).card ≤ 2 ^ 120 := by
  rw [univ_inter, prod_const, hS, card_univ, Fintype.card_fin]
  norm_num

/-- A message that names 64 digits for each column aborts with chance just `2^-100`. -/
theorem abort_by_columns : chance (fun Δ : Fin 1 × Fin 1 → Column → Digit =>
    ∃ t, ((step (fun _ => ⟨(0, 0), fun _ => ladder 0 1 64, []⟩) Δ)^[t] start).abort) = 1 / 2 ^ 100 := by
  refine le_antisymm ((abortClaim 1 1 _).trans_eq (by norm_num)) ((chance_in _ card_first).symm.trans_le
    (chance_mono fun Δ h => ⟨1, ?_⟩))
  rw [Function.iterate_one]
  exact abort_of_pass _ Δ start (Set.notMem_empty _) h (fun _ hC => absurd hC List.not_mem_nil) (.inl (prod_card card_first))

/-- A message that names all digits for each column and one claim on `2^120` vectors aborts with chance just `2^-100`. -/
theorem abort_by_claim : chance (fun Δ : Fin 1 × Fin 1 → Column → Digit =>
    ∃ t, ((step (fun _ => ⟨(0, 0), fun _ => univ, [Fintype.piFinset fun _ => ladder 0 1 64]⟩) Δ)^[t] start).abort) =
      1 / 2 ^ 100 := by
  refine le_antisymm ((abortClaim 1 1 _).trans_eq (by norm_num)) ((chance_in _ card_first).symm.trans_le
    (chance_mono fun Δ h => ⟨1, ?_⟩))
  rw [Function.iterate_one]
  refine abort_of_pass _ Δ start (Set.notMem_empty _) (fun _ => by simp only [mem_univ]) (fun C hC => ?_)
    (.inr ⟨_, List.mem_singleton_self _, ?_⟩)
  · rw [List.mem_singleton.1 hC, Fintype.mem_piFinset]
    exact h
  · rw [Fintype.card_piFinset, prod_const, card_first, card_univ, Fintype.card_fin]
    norm_num

/-- Control: messages that name all digits and no claim never abort. -/
theorem idle_never {Pair : Type} (q : List Bool → Pair) (Δ : Pair → Column → Digit) (t : ℕ) :
    ¬ ((step (fun v => ⟨q v, fun _ => univ, []⟩) Δ)^[t] start).abort := by
  have : ∀ t, ((step (fun v => ⟨q v, fun _ => univ, []⟩) Δ)^[t] start).G = (fun _ _ => univ) ∧
      ¬ ((step (fun v => ⟨q v, fun _ => univ, []⟩) Δ)^[t] start).abort := fun t => by
    induction t with
    | zero => exact ⟨rfl, id⟩
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      rcases step_cases (fun v => ⟨q v, fun _ => univ, []⟩) Δ ((step (fun v => ⟨q v, fun _ => univ, []⟩) Δ)^[t] start) with
        ⟨-, e, e'⟩ | ⟨-, e, e'⟩ <;> rw [e, e']
      · exact ih
      · simp only [ih.1, ih.2, inter_univ, Function.update_eq_self, prod_const, card_univ, Fintype.card_fin, List.not_mem_nil,
          false_and, exists_false, false_or, or_false, true_and]
        norm_num
  exact (this t).2

/-- One message, after which all marks are lost. -/
def lost {Pair : Type} (σ : List Bool → Message Pair) (Δ : Pair → Column → Digit) (s : State Pair) : State Pair :=
  {step σ Δ s with marked := ∅}

theorem chance_or {α : Type} [Fintype α] {E E' : α → Prop} (h : ∀ x, E x → ¬ E' x) :
    chance (fun x => E x ∨ E' x) = chance E + chance E' := by
  unfold chance
  rw [← add_div, ← Nat.cast_add, ← card_union_of_disjoint (disjoint_filter.2 fun x _ => h x)]
  congr 3
  ext
  simp

/-- Control: if marks are lost, two messages on one pair abort with chance `2^-99` at least. -/
theorem marks_needed : ∃ σ : List Bool → Message (Fin 1 × Fin 1),
    1 / 2 ^ 99 ≤ chance fun Δ : Fin 1 × Fin 1 → Column → Digit => ∃ t ≤ 2, ((lost σ Δ)^[t] start).abort := by
  have apart : ∀ Δ : Fin 1 × Fin 1 → Column → Digit, (∀ c, Δ (0, 0) c ∈ ladder 0 1 64) → ¬ ∀ c, Δ (0, 0) c ∈ ladder 64 1 64 :=
    fun Δ h h' => by
      obtain ⟨i, hi, e⟩ := mem_ladder.1 (h 0)
      obtain ⟨j, hj, e'⟩ := mem_ladder.1 (h' 0)
      omega
  let σ : List Bool → Message (Fin 1 × Fin 1) := fun v => ⟨(0, 0), fun _ => if v = [] then ladder 0 1 64 else ladder 64 1 64, []⟩
  refine ⟨σ, le_trans (le_of_eq ?_) (chance_mono (E := fun Δ => (∀ c, Δ (0, 0) c ∈ ladder 0 1 64) ∨
    ∀ c, Δ (0, 0) c ∈ ladder 64 1 64) fun Δ h => ?_)⟩
  · rw [chance_or apart, chance_in _ card_first, chance_in _ card_second]
    norm_num
  rcases h with h | h
  · exact ⟨1, by norm_num, abort_of_pass σ Δ start (Set.notMem_empty _) h (fun _ hC => absurd hC List.not_mem_nil)
      (.inl (prod_card card_first))⟩
  · have e : lost σ Δ start = ⟨[false], ∅, fun _ _ => univ, False⟩ := by
      rw [lost, step_of_fail σ Δ start (Set.notMem_empty _) fun h' => apart Δ h' h]
      rfl
    refine ⟨2, le_rfl, ?_⟩
    rw [Function.iterate_succ_apply', Function.iterate_one, e]
    exact abort_of_pass σ Δ ⟨[false], ∅, fun _ _ => univ, False⟩ (Set.notMem_empty _) h (fun _ hC => absurd hC List.not_mem_nil)
      (.inl (prod_card card_second))

end Glaze.Samples.Witness

end
