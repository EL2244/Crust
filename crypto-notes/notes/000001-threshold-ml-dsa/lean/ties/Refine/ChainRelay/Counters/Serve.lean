import Refine.ChainRelay.Proof.ServeAnswer
import Refine.ChainRelay.Spec.Runs
/-! # Serving ends by itself

A turn that answers or refuses removes one waiting ask, while a turn with no ask changes nothing. So a count of turns of at least the
number of waiting asks is never spent. -/
namespace Refine.ChainRelay.Counters
open Spec
variable (C : Conf) (now : ℕ)

theorem step {s : State} {i : ℕ} (h : next C s now = some i) : (serveOne C s now).waiting.length + 1 = s.waiting.length := by
  have hi := next_lt h
  rw [serveOne, h, (answer_frame now i).1, List.length_eraseIdx_of_lt hi]; omega
theorem rest {s : State} (h : next C s now = none) : serveOne C s now = s := by rw [serveOne, h]

theorem turns_rest (e : ℕ) {s : State} (h : next C s now = none) : ∀ k, turnsFrom C e now k s = []
  | 0 => rfl
  | k + 1 => by rw [turnsFrom, h, rest C now h, turns_rest e h k]; rfl
theorem bills_rest {s : State} (h : next C s now = none) : ∀ k, billsFrom C now k s = []
  | 0 => rfl
  | k + 1 => by rw [billsFrom, h, rest C now h, bills_rest h k]; rfl

theorem room (e k : ℕ) : ∀ (n : ℕ) (s : State), s.waiting.length = n →
    (serveOne C · now)^[n + k] s = (serveOne C · now)^[n] s ∧ billsFrom C now (n + k) s = billsFrom C now n s ∧
      turnsFrom C e now (n + k) s = turnsFrom C e now n s := by
  intro n
  induction n with
  | zero =>
    intro s hs
    have h : next C s now = none := Option.eq_none_iff_forall_ne_some.2 fun i h => by have := next_lt h; omega
    exact ⟨Function.iterate_fixed (rest C now h) _, bills_rest C now h _, turns_rest C now e h _⟩
  | succ n ih =>
    intro s hs
    cases h : next C s now with
    | none =>
      simp only [Function.iterate_fixed (f := (serveOne C · now)) (rest C now h), bills_rest C now h, turns_rest C now e h, and_self]
    | some i =>
      obtain ⟨a, b, c⟩ := ih _ (show (serveOne C s now).waiting.length = n by have := step C now h; omega)
      rw [Nat.add_right_comm n 1 k, Function.iterate_succ_apply, Function.iterate_succ_apply, billsFrom, billsFrom, turnsFrom, turnsFrom, b, c]
      exact ⟨a, rfl, rfl⟩

/-- Further turns after those of serve change nothing. -/
theorem serve_same (s : State) (k : ℕ) : (serveOne C · now)^[s.waiting.length + k] s = serve C s now := (room C now 0 k _ s rfl).1
/-- Further turns add no bill. -/
theorem bills_same (s : State) (k : ℕ) : billsFrom C now (s.waiting.length + k) s = billsFrom C now s.waiting.length s := (room C now 0 k _ s rfl).2.1
/-- Further turns take no ask. -/
theorem turns_same (e : ℕ) (s : State) (k : ℕ) : turnsFrom C e now (s.waiting.length + k) s = turnsFrom C e now s.waiting.length s :=
  (room C now e k _ s rfl).2.2
end Refine.ChainRelay.Counters
