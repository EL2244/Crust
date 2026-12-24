import Seed.Statement.Game
import Seed.Proof.Tree
/-! # What the calls fix: facts on the states of the game -/
noncomputable section
namespace Seed.Uq
open Classical Finset Setup
variable {F S U V P K Y : Type} [Field F] {p : Setup F S U V P}

abbrev Rule (p : Setup F S U V P) (K : Type) := p.State K → S → V → Bool → Prop
/-- The state that the calls xs leave, newest call first. -/
def after (rule : Rule p K) (xs : List (p.Call K)) : p.State K := Tree.after (fun x σ => step σ rule x) {} xs
/-- The answers of the game. -/
def rep (rule : Rule p K) (real : Bool) : Tree.Rep (p.Draws K Y) (p.Call K) (Call.Reply Y) :=
  fun ω xs x => reply (after rule (x :: xs)) real ω x
/-- The calls of H(pad; ·) on a path. -/
def padCalls : List (p.Call K) → Finset (S × V × F × F × K)
  | [] => ∅
  | .hashPad s v j h k :: xs => insert (s, v, j, h, k) (padCalls xs)
  | _ :: xs => padCalls xs

variable {rule : Rule p K} {σ σ' σ'' : p.State K} {xs ys : List (p.Call K)} {x : p.Call K} {s : S}

theorem after_cons : after rule (x :: xs) = move (after rule xs) x ∨ after rule (x :: xs) = after rule xs := by
  have : after rule (x :: xs) = step (after rule xs) rule x := rfl
  rw [this, step]
  split_ifs
  · exact .inl rfl
  · exact .inr rfl

theorem padCalls_mono (x : p.Call K) (xs : List (p.Call K)) : padCalls xs ⊆ padCalls (x :: xs) := by
  cases x <;> simp [padCalls]
theorem mem_padCalls {v : V} {j h : F} {k : K} (hx : .hashPad s v j h k ∈ xs) : (s, v, j, h, k) ∈ padCalls xs := by
  induction xs with
  | nil => simp at hx
  | cons x xs ih =>
    rcases List.mem_cons.1 hx with rfl | hx
    · simp [padCalls]
    · exact padCalls_mono x xs (ih hx)
theorem asked_subset : (after rule xs).asked ⊆ padCalls xs := by
  induction xs with
  | nil => simp [after, Tree.after]
  | cons x xs ih =>
    rcases after_cons (rule := rule) (x := x) (xs := xs) with e | e <;> rw [e]
    · cases x with
      | hashPad => exact insert_subset_insert _ ih
      | _ => simp only [move, padCalls] <;> (try split_ifs) <;> exact ih
    · exact ih.trans (padCalls_mono x xs)

/-- Corruptions and records stay. -/
def Le (σ σ' : p.State K) : Prop := σ.corrupt ⊆ σ'.corrupt ∧ (∀ s D, σ.deal s = some D → σ'.deal s = some D) ∧
  ∀ s X, σ.fix s = some X → σ'.fix s = some X
theorem Le.refl (σ : p.State K) : Le σ σ := ⟨subset_rfl, fun _ _ h => h, fun _ _ h => h⟩
theorem Le.trans (h : Le σ σ') (h' : Le σ' σ'') : Le σ σ'' :=
  ⟨h.1.trans h'.1, fun s D e => h'.2.1 s D (h.2.1 s D e), fun s X e => h'.2.2 s X (h.2.2 s X e)⟩
theorem Le.corruptIn (h : Le σ σ') (s : S) : corruptIn σ s ⊆ corruptIn σ' s := fun _ hj =>
  mem_filter.2 ⟨(mem_filter.1 hj).1, h.1 (mem_filter.1 hj).2⟩
theorem le_move (σ : p.State K) (x : p.Call K) : Le σ (move σ x) := by
  cases x with
  | corrupt a => exact ⟨subset_insert _ _, fun _ _ h => h, fun _ _ h => h⟩
  | deal s D =>
    simp only [move]
    split_ifs with hc
    · refine ⟨subset_rfl, fun s' D' h => ?_, fun _ _ h => h⟩
      have : s' ≠ s := fun e => by subst e; simp [h] at hc
      simp [Function.update_of_ne this, h]
    · exact .refl σ
  | fix s X =>
    simp only [move]
    split_ifs with hc
    all_goals first
      | exact .refl σ
      | refine ⟨subset_rfl, fun _ _ h => h, fun s' X' h => ?_⟩
        have : s' ≠ s := fun e => by subst e; simp [h] at hc
        simp [Function.update_of_ne this, h]
  | _ => simp only [move] <;> (try split_ifs) <;> exact ⟨subset_rfl, fun _ _ h => h, fun _ _ h => h⟩
theorem le_cons (x : p.Call K) (xs : List (p.Call K)) : Le (after rule xs) (after rule (x :: xs)) := by
  rcases after_cons (rule := rule) (x := x) (xs := xs) with e | e <;> rw [e]
  · exact le_move _ x
  · exact .refl _
theorem le_of_suffix (hs : ys <:+ xs) : Le (after rule ys) (after rule xs) := by
  obtain ⟨l, rfl⟩ := hs
  induction l with
  | nil => exact .refl _
  | cons x l ih => exact ih.trans (le_cons x _)

/-- Exposed parties are corrupt, and held records passed their tests. -/
def Inv (σ : p.State K) : Prop := ∀ s, σ.exposed s ⊆ corruptIn σ s ∧ (∀ D, σ.deal s = some D → DealOk σ s D) ∧
  ∀ X, σ.fix s = some X → X.listed ⊆ p.committee s ∧ σ.deal s ≠ none
theorem inv_move (h : Inv σ) (x : p.Call K) : Inv (move σ x) := by
  cases x with
  | corrupt a =>
    have hl := le_move σ (.corrupt a)
    refine fun s => ⟨union_subset ((h s).1.trans (hl.corruptIn s)) fun j hj => ?_, fun D hD => ?_, (h s).2.2⟩
    · obtain ⟨h1, h2⟩ := mem_filter.1 hj
      exact mem_filter.2 ⟨(mem_sdiff.1 h1).1, h2 ▸ mem_insert_self _ _⟩
    · obtain ⟨h1, h2, h3, h4⟩ := (h s).2.1 D hD
      exact ⟨h1, h2, h3, h4.trans (hl.corruptIn s)⟩
  | deal s D =>
    simp only [move]
    split_ifs with hc
    swap
    · exact h
    refine fun s' => ⟨(h s').1, fun D' hD => ?_, fun X hX => ⟨((h s').2.2 X hX).1, ?_⟩⟩
    · by_cases e : s' = s
      · subst e
        obtain rfl : D = D' := by simpa using hD
        exact hc.2
      · exact (h s').2.1 D' (by simpa [Function.update_of_ne e] using hD)
    · by_cases e : s' = s
      · subst e; simp
      · simpa [Function.update_of_ne e] using ((h s').2.2 X hX).2
  | fix s X =>
    simp only [move]
    by_cases hc : σ.deal s ≠ none ∧ σ.fix s = none ∧ FixOk σ s X
    swap
    · rw [if_neg hc]; exact h
    rw [if_pos hc]
    refine fun s' => ⟨(h s').1, (h s').2.1, fun X' hX => ?_⟩
    by_cases e : s' = s
    · subst e
      obtain rfl : X = X' := by simpa using hX
      exact ⟨hc.2.2.1, hc.1⟩
    · exact (h s').2.2 X' (by simpa [Function.update_of_ne e] using hX)
  | _ => simp only [move] <;> (try split_ifs) <;> exact h
theorem inv_after (xs : List (p.Call K)) : Inv (after rule xs) := by
  induction xs with
  | nil => exact fun s => ⟨empty_subset _, fun _ h => by simp [after, Tree.after] at h,
      fun _ h => by simp [after, Tree.after] at h⟩
  | cons x xs ih =>
    rcases after_cons (rule := rule) (x := x) (xs := xs) with e | e <;> rw [e]
    · exact inv_move ih x
    · exact ih
end Seed.Uq
