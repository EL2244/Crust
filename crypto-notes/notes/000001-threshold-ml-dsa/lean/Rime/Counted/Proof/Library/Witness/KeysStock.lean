import Rime.Counted.Proof.Library.Witness.KeysStockCode
import Rime.Counted.Proof.Library.Witness.KeysStockServed
noncomputable section
set_option exponentiation.threshold 1100
set_option maxRecDepth 4000
namespace Cost.Met.Keys
open Classical Function Shared.Games Shared.GamesRime Shared.Games.Roster Shared.Games.Roster.Core Common
open Shared.Games.Roster.Core.Stock (X shake expandS fromSeed attempt loop Secret Big bounded sigEncode_length)

theorem leaves_up {Q α : Type} {R : Q → Type} {p : Prog Q R α} {P P' : α → Prop} (l : Leaves P p) (h : ∀ a, P a → P' a) :
    Leaves P' p := by
  induction p with
  | ret a => exact h a l
  | draw d k ih => exact fun b => ih b (l b)
  | ask x k ih => exact fun b => ih b (l b)
theorem leaves_pure {Q α : Type} {R : Q → Type} {P : α → Prop} {a : α} (h : P a) : Leaves P (pure a : Prog Q R α) := h
attribute [local irreducible] Leaves
abbrev Fair (o : Option Bytes) : Prop := ∀ y ∈ o, y.length ≤ 6675
theorem leaves_attempt (sk : Secret) (A : Big) (mu seed : Bytes) (kappa : ℕ) : Leaves Fair (attempt sk A mu seed kappa) :=
  leaves_after fun _ => leaves_after fun o => leaves_after fun _ => leaves_pure <| by
    split_ifs
    · rintro _ ⟨⟩
      exact (sigEncode_length ..).trans (by norm_num)
    · nofun
theorem leaves_loop {step : ℕ → X (Option Bytes)} (h : ∀ n, Leaves Fair (step n)) :
    ∀ left n, Leaves (fun r => Fair r.1 ∧ r.2 ≤ left + n) (loop step left n)
  | 0, _ => leaves_pure ⟨nofun, (Nat.zero_add _).ge⟩
  | left + 1, n => leaves_then (h n) fun r hr => by
    cases r with
    | none => rw [show left + 1 + n = left + (n + 1) by omega]; exact leaves_loop h left (n + 1)
    | some y => exact leaves_pure ⟨hr, by show n + 1 ≤ _; omega⟩
end Cost.Met.Keys
