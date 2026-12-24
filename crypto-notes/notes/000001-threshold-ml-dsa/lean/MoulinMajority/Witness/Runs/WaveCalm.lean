import MoulinMajority.Witness.Runs.KeyValKinds
import MoulinMajority.Witness.Runs.WaveLock
noncomputable section
namespace MoulinMajority.Witness
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {β : Type}
variable (t : Task G) (g : Oracles)

def AnyAsk : Ask → Prop := fun _ => True

theorem servedW_every (p : PostCommit G β) (h : EveryL (Calm1L t) AnyAsk p) :
    EveryL (Calm1L t) AnyAsk (servedW g p).2 ∧ ∀ x k, (servedW g p).2 ≠ .ask x k := by
  induction p with
  | done _ => exact ⟨h, fun _ _ h => by cases h⟩
  | fail => exact ⟨h, fun _ _ h => by cases h⟩
  | send m k _ => exact ⟨h, fun _ _ h => by cases h⟩
  | ask x k ih => exact ih _ (h.2 _)

theorem kinds_servedW {ks : List (Finset (Party G) × Bool)} (p : PostCommit G β) (h : Kinds ks p) : Kinds ks (servedW g p).2 := by
  induction p with
  | done _ => exact h
  | fail => exact h
  | send m k _ => exact h
  | ask x k ih => exact ih _ (h _)

variable (S : Finset (Party G)) (own : Party G → OutputShares) (q₀ : Party G → PostCommit G (Option ReadyBatch))

theorem lateAtW_every (hq : ∀ j, EveryL (Calm1L t) AnyAsk (q₀ j)) :
    ∀ n j, EveryL (Calm1L t) AnyAsk (lqW g t S own q₀ n j) ∧ ∀ x k, lqW g t S own q₀ n j ≠ .ask x k
  | 0, j => servedW_every t g _ (hq j)
  | n + 1, j => by
    have ih : EveryL (Calm1L t) AnyAsk (lateAtW g t S own q₀ n j).2 ∧ ∀ x k, (lateAtW g t S own q₀ n j).2 ≠ .ask x k :=
      lateAtW_every hq n j
    show EveryL (Calm1L t) AnyAsk (lateAtW g t S own q₀ (n + 1) j).2 ∧ ∀ x k, (lateAtW g t S own q₀ (n + 1) j).2 ≠ .ask x k
    simp only [lateAtW]
    generalize hq' : (lateAtW g t S own q₀ n j).2 = q at ih
    cases q with
    | send m k => exact servedW_every t g _ (ih.1.2 _ _)
    | done b => exact ⟨trivial, fun _ _ h => by cases h⟩
    | fail => exact ⟨trivial, fun _ _ h => by cases h⟩
    | ask x k => exact absurd rfl (ih.2 x k)

theorem kinds_lqW (ks : List (Finset (Party G) × Bool)) (hq : ∀ j, EveryL (Calm1L t) AnyAsk (q₀ j))
    (hk : ∀ j, Kinds ks (q₀ j)) : ∀ n j, Kinds (ks.drop n) (lqW g t S own q₀ n j)
  | 0, j => kinds_servedW g _ (hk j)
  | n + 1, j => by
    have ih : Kinds (ks.drop n) (lateAtW g t S own q₀ n j).2 := kinds_lqW ks hq hk n j
    have hna : ∀ x k, (lateAtW g t S own q₀ n j).2 ≠ .ask x k := (lateAtW_every t g S own q₀ hq n j).2
    show Kinds _ (lateAtW g t S own q₀ (n + 1) j).2
    simp only [lateAtW]
    generalize hq' : (lateAtW g t S own q₀ n j).2 = q at ih hna
    cases q with
    | send m k =>
      obtain ⟨e, s, ks', hks, -, -, hk'⟩ := ih
      have : ks.drop (n + 1) = ks' := by rw [← List.drop_drop, hks]; rfl
      rw [this]; exact kinds_servedW g _ (hk' _ _)
    | done b =>
      have h0 : ks.drop n = [] := ih
      show ks.drop (n + 1) = []
      rw [← List.drop_drop, h0]; rfl
    | fail => trivial
    | ask x k => exact absurd rfl (hna x k)
end MoulinMajority.Witness
