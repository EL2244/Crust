import Refine.NunatakCores.Statement.Circuit
import Refine.NunatakCores.Statement.Coordinator
import Refine.NunatakCores.Statement.Pool
/-! # Counters on lists

The turns that shrink a column and the sweeps over items and attempts are recursions on a counter that starts at the length of the
list. Any larger starting count gives the same result. -/
noncomputable section
namespace Refine.NunatakCores.Counters
open Aeneas Aeneas.Std Rust nunatak_cores Classical

theorem length_out {α : Type} (l : List α) (i : ℕ) : (out l i).length = l.length - 1 := by
  unfold out; cases l.getLast? <;> simp

/-- A sweep whose hits lie inside a list and shorten it is the same at all counts that reach the end of the list. -/
theorem sweep_reach {φ : Type} {hit : Memory φ → ℕ → Prop} {act : Memory φ → ℕ → Memory φ} (len : Memory φ → ℕ)
    (h : ∀ m i, hit m i → i < len m ∧ len (act m i) < len m) :
    ∀ n n' i m, len m ≤ i + n → len m ≤ i + n' → Memory.sweep hit act n i m = Memory.sweep hit act n' i m := by
  have past : ∀ n i m, len m ≤ i → Memory.sweep hit act n i m = m := by
    intro n
    induction n with
    | zero => intro _ _ _; rfl
    | succ n ih => intro i m l; rw [Memory.sweep, if_neg fun c => by have := (h m i c).1; omega]; exact ih _ _ (by omega)
  intro n
  induction n with
  | zero => intro n' i m a _; rw [past n' i m a]; rfl
  | succ n ih =>
    intro n' i m a b
    cases n' with
    | zero => rw [past _ i m b]; rfl
    | succ n' =>
      simp only [Memory.sweep]
      split
      · have := h m i ‹_›; exact ih _ _ _ (by omega) (by omega)
      · exact ih _ _ _ (by omega) (by omega)
theorem items_closeHolder {φ : Type} (m : Memory φ) (s : Stand) : (m.closeHolder s).items.length = m.items.length := by
  rcases s with _ | _ | x <;> simp only [Memory.closeHolder]
  rcases m.attempt x.1 x.2 with _ | i <;> simp only [Option.elim, Memory.close]
  cases m.attempts[i]? <;> simp
/-- **Sweeps over memory.** The three sweeps give the same memory at each count from the length of their list on. -/
theorem sweeps_same {φ : Type} (m : Memory φ) (n : ℕ) :
    (m.attempts.length ≤ n → m.closeFlights = Memory.sweep (fun m i => ∃ a ∈ m.attempts[i]?, a.flight.isSome) Memory.close n 0 m) ∧
    (m.items.length ≤ n → ∀ x : Ident,
      m.dropNamed x = Memory.sweep (fun m i => ∃ h ∈ m.items[i]?, x.1 <+: h.id.1 ∧ h.id.2 = x.2) Memory.drop n 0 m) ∧
    (m.items.length ≤ n → m.fail = Memory.sweep (fun m i => ∃ h ∈ m.items[i]?, h.state = .locked) Memory.erase n 0 m) := by
  refine ⟨fun l => sweep_reach (·.attempts.length) ?_ _ _ _ _ (by omega) (by omega),
    fun l x => sweep_reach (·.items.length) ?_ _ _ _ _ (by omega) (by omega),
    fun l => sweep_reach (·.items.length) ?_ _ _ _ _ (by omega) (by omega)⟩
  all_goals
    rintro m i ⟨a, e, -⟩
    have e : _ = some a := e
    have := (List.getElem?_eq_some_iff.1 e).1
    refine ⟨this, ?_⟩
    simp only [Memory.close, Memory.drop, Memory.erase, e, Option.elim, items_closeHolder, length_out]
    omega

theorem board_reach : ∀ n n' i (b : Board), b.items.length ≤ i + n → b.items.length ≤ i + n' → Board.sweep n i b = Board.sweep n' i b := by
  have past : ∀ n i (b : Board), b.items.length ≤ i → Board.sweep n i b = b := by
    intro n
    induction n with
    | zero => intro _ _ _; rfl
    | succ n ih => intro i b l; simp [Board.sweep, List.getElem?_eq_none l, ih (i + 1) b (by omega)]
  intro n
  induction n with
  | zero => intro n' i m a _; rw [past n' i m a]; rfl
  | succ n ih =>
    intro n' i m a b
    cases n' with
    | zero => rw [past _ i m b]; rfl
    | succ n' =>
      simp only [Board.sweep]
      split
      · exact ih _ _ _ (by simp only [length_out]; omega) (by simp only [length_out]; omega)
      · exact ih _ _ _ (by omega) (by omega)
/-- **The sweep over a board** gives the same board at each count from the number of items on. -/
theorem board_same (b : Board) (n : ℕ) (l : b.items.length ≤ n) : Board.sweep b.items.length 0 b = Board.sweep n 0 b :=
  board_reach _ _ _ _ (by omega) (by omega)

variable {C B P : Type} (G : circuit.Gates C B P)
theorem first_then {α : Type} (column : List B) (f g : B × List B → Script C α)
    (h : ∀ x l, l.length + 1 = column.length → f (x, l) = g (x, l)) : Gate.first G column >>= f = Gate.first G column >>= g := by
  simp only [Gate.first, bind_assoc, pure_bind]
  refine congrArg _ (funext fun rounds => funext fun c => ?_)
  generalize rounds.idxOf (rounds.min?.getD 0) = i
  rcases e : column[i]? with _ | x
  · simp only [item, e, Bind.bind, StateT.bind, bind_fail]
  · have := (List.getElem?_eq_some_iff.1 e).1
    simp only [item, e, Bind.bind, StateT.bind, bind_ok]
    rw [h x _ (by rw [List.length_eraseIdx_of_lt this]; omega)]
theorem shrink_reach : ∀ n n' (column next : List B), column.length ≤ n + 1 → column.length ≤ n' + 1 →
    Gate.shrink G n column next = Gate.shrink G n' column next := by
  intro n
  induction n with
  | zero => intro n' column next a _; cases n' <;> simp [Gate.shrink, a]
  | succ n ih =>
    intro n' column next a b
    cases n' with
    | zero => simp [Gate.shrink, b]
    | succ n' =>
      simp only [Gate.shrink]
      split
      · rfl
      refine first_then G _ _ _ fun x l₁ e₁ => first_then G _ _ _ fun y l₂ (e₂ : l₂.length + 1 = l₁.length) => ?_
      dsimp only
      split
      · exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => ih _ _ _ (by simp) (by simp)))
      · refine first_then G _ _ _ fun z l₃ (e₃ : l₃.length + 1 = l₂.length) => ?_
        exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
          ih _ _ _ (by simp; omega) (by simp; omega)))))
/-- **Shrinking a column** is the same script at each count of turns from the length of the column on. -/
theorem shrink_same (column next : List B) (n : ℕ) (l : column.length ≤ n) :
    Gate.shrink G column.length column next = Gate.shrink G n column next := shrink_reach G _ _ _ _ (by omega) (by omega)
end Refine.NunatakCores.Counters
