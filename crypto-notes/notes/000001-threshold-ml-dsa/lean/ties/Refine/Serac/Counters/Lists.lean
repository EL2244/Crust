import Refine.Serac.Statement.Coordinator
import Refine.Serac.Statement.Keygen
import Refine.Serac.Statement.Pool
/-! # Counters on lists and on the levels of a tree

A sweep starts with as many steps as its list has entries, and the widths of a tree are read off eight halvings. Each larger count
gives the same result. -/
noncomputable section
namespace Refine.Serac.Counters
open Classical
open Refine.NunatakCores (Ident Stand out)

theorem length_out {α : Type} (l : List α) (i : ℕ) : (out l i).length = l.length - 1 := by
  unfold out; cases l.getLast? <;> simp
/-- A sweep whose hits lie inside a list and shorten it is the same at all counts that reach the end of the list. -/
theorem sweep_reach {μ : Type} {hit : μ → ℕ → Prop} {act : μ → ℕ → μ} (len : μ → ℕ) (h : ∀ m i, hit m i → i < len m ∧ len (act m i) < len m) :
    ∀ n n' i m, len m ≤ i + n → len m ≤ i + n' → sweep hit act n i m = sweep hit act n' i m := by
  have past : ∀ n i m, len m ≤ i → sweep hit act n i m = m := by
    intro n
    induction n with
    | zero => intro _ _ _; rfl
    | succ n ih => intro i m l; rw [sweep, if_neg fun c => by have := (h m i c).1; omega]; exact ih _ _ (by omega)
  intro n
  induction n with
  | zero => intro n' i m a _; rw [past n' i m a]; rfl
  | succ n ih =>
    intro n' i m a b
    cases n' with
    | zero => rw [past _ i m b]; rfl
    | succ n' =>
      simp only [sweep]
      split
      · have := h m i ‹_›; exact ih _ _ _ (by omega) (by omega)
      · exact ih _ _ _ (by omega) (by omega)
theorem items_closeHolder {φ : Type} (m : Memory φ) (s : Stand) : (m.closeHolder s).items.length = m.items.length := by
  rcases s with _ | _ | x <;> simp only [Memory.closeHolder]
  rcases m.attempt x.1 x.2 with _ | i <;> simp only [Option.elim, Memory.close]
  cases m.attempts[i]? <;> simp
/-- **The sweeps** of `without`, `closeFlights`, `dropNamed` and `pull` give the same at each count from the length of their list on. -/
theorem sweeps_same (n : ℕ) :
    (∀ (α : Type) (hit : α → Prop) (l : List α), l.length ≤ n → without hit l = sweep (fun l i => ∃ x ∈ l[i]?, hit x) out n 0 l) ∧
    (∀ (φ : Type) (m : Memory φ), m.attempts.length ≤ n →
      m.closeFlights = sweep (fun m i => ∃ a ∈ m.attempts[i]?, a.flight.isSome) Memory.close n 0 m) ∧
    (∀ (φ : Type) (m : Memory φ) (hit : Kept → Prop), m.items.length ≤ n →
      sweep (fun m i => ∃ h ∈ m.items[i]?, hit h) Memory.drop m.items.length 0 m = sweep (fun m i => ∃ h ∈ m.items[i]?, hit h) Memory.drop n 0 m) ∧
    ∀ hit items list, items.length ≤ n → pull hit items list =
      sweep (fun m i => ∃ h ∈ m.1[i]?, hit h) (fun m i => (out m.1 i, m.2 ++ (m.1[i]?.map (·.id)).toList)) n 0 (items, list) := by
  refine ⟨fun α hit l a => sweep_reach (·.length) ?_ _ _ _ _ (by omega) (by omega),
    fun φ m l => sweep_reach (·.attempts.length) ?_ _ _ _ _ (by omega) (by omega),
    fun φ m hit l => sweep_reach (·.items.length) ?_ _ _ _ _ (by omega) (by omega),
    fun hit items list l => sweep_reach (·.1.length) ?_ _ _ _ _ (by simp) (by simpa using l)⟩
  all_goals
    rintro m i ⟨a, e, -⟩
    have e : _ = some a := e
    have := (List.getElem?_eq_some_iff.1 e).1
    refine ⟨this, ?_⟩
    simp only [Memory.close, Memory.drop, Memory.erase, e, Option.elim, items_closeHolder, length_out]
    omega

/-- **The widths of a tree** on numbers of at most 256 bits are the same under each count of halvings from eight on. The trees of key
generation have 9 and 49 bits, and the claim on true values takes at most 128. -/
theorem widths_same (n m : ℕ) (h : n ≤ 256) (l : 8 ≤ m) :
    Keygen.widths n = ((List.range m).map fun i => (n + 2 ^ i - 1) / 2 ^ i).filter (1 < ·) := by
  induction m, l using Nat.le_induction with
  | base => rfl
  | succ m l ih =>
    have a : 2 ^ 8 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) l
    have b : (n + 2 ^ m - 1) / 2 ^ m < 2 := by rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega
    rw [List.range_succ, List.map_append, List.filter_append, ← ih]
    simp; omega
end Refine.Serac.Counters
