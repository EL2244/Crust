import OneRound.LowerBoundFull
import OneRound.SecureHashed

/-! The cap, the queries of the adversaries against the primitives and the step from the restricted game to the full
game, at concrete parameters. -/

open scoped Classical
open Finset Fintype

namespace OneRound.Witness

variable {X : Type} {Y : X → Type} [Fintype X] [∀ x, Fintype (Y x)] {Server : Type} [Fintype Server] {M : Finset Server}
  {C D I : Type} [Fintype C] [Fintype D] {V Key : Type} [Fintype V] [Fintype Key] [Nonempty Key]

namespace Tickets
open OneRound.Tickets

variable {W : Type} [Fintype W] [AddCommGroup V] {B : ℕ} {F : Key → Input Server V 4 3 → Alg Y V} {word : D ↪ W}
  {typed : I → D → W} (hN : card Server = 9) (A : (game B F M C word typed).Adversary)
include hN

/-- Seven honest servers, with caps 6 and 0. -/
theorem capped (hM : #M = 2) (real ω) : (B = 6 → (Scheme.Game.result A real ω).2.answers ≤ 42) ∧
    (B = 0 → (Scheme.Game.result A real ω).2.answers ≤ 0) := by
  constructor <;> rintro rfl <;> exact (OneRound.Tickets.capped A real ω).trans (by simp [hN, hM])

/-- 4 of 9 servers, three tickets for each set and two moves. -/
theorem queries (hF : ∀ k x, (F k x).Queries 1) (hA : ∀ key st, (A key st).Queries 2) (real r) :
    (keys A 11 13 17 real r).Queries 3405 := by
  simpa [hN, Nat.choose] using queries_keys hF A hA 11 13 17 real r

end Tickets

namespace Sharing
open OneRound.Sharing

variable {F : Type} [Field F] [Fintype F] {π : Params Y Server F} {PRF : Key → Label π → Alg Y F} {word : D ↪ F}
  {typed : I → D → F} (hN : card Server = 9) (A : (game π V PRF M C word typed).Adversary)
include hN

/-- Seven honest servers, with caps 6 and 0. -/
theorem capped (hM : #M = 2) (real ω) : (π.B = 6 → (Scheme.Game.result A real ω).2.answers ≤ 42) ∧
    (π.B = 0 → (Scheme.Game.result A real ω).2.answers ≤ 0) := by
  constructor <;> intro hB <;> exact (OneRound.Sharing.capped A real ω).trans (by simp [hN, hM, hB])

/-- 4 of 9 and 1 of 9 servers, `f₀ = 2` and three moves. -/
theorem queries {n} (hT : π.T = 4 ∧ n = 385 ∨ π.T = 1 ∧ n = 88) (hf : π.f₀ = 2) (hF : ∀ k ℓ, (PRF k ℓ).Queries 1)
    (com : ∀ c x ρ, (π.Com.commit c x ρ).Queries 1) (test : ∀ c γ x ω, (π.Com.opens c γ x ω).Queries 1)
    (hA : ∀ key st, (A key st).Queries 3) (star) :
    (∀ r, (keys A 11 13 17 star r).Queries n) ∧ (∀ J i r, (hider A 11 13 17 star J i r).Queries n) ∧
      ∀ r, (binder A 11 13 17 star r).Queries n := by
  obtain ⟨hT, rfl⟩ | ⟨hT, rfl⟩ := hT <;> exact
    ⟨fun r => by simpa [hN, hT, hf, Nat.choose] using queries_keys (by omega) hF com test A hA 11 13 17 star r,
      fun J i r => by simpa [hN, hT, hf, Nat.choose] using queries_hider (by omega) hF com test A hA 11 13 17 star J i r,
      fun r => by simpa [hN, hT, hf, Nat.choose] using queries_binder (by omega) hF com test A hA 11 13 17 star r⟩

end Sharing

/-- With one or more honest clients the advantage is kept, and with none if the adversary ignores the client's messages. -/
theorem advantage_full {W K : Type} [Fintype K] {T : ℕ} {P : Scheme Y Server T W K} (all : ∀ x, P.Public x) {S : Sets Server T}
    {word : D ↪ W} {M : Finset S.1} (A : (P.oneRound S word).Adversary M) (hA : A.Queries 3) :
    (∀ qU, Scheme.Game.advantage (A.full all (qU + 1)) = A.advantage) ∧
      (A.recoveries = 0 → Scheme.Game.advantage (A.full all 0) = A.advantage) :=
  ⟨fun qU => A.advantage_full all (qU + 1) hA (by simp), fun blind => A.advantage_full all 0 hA (by simp [blind])⟩

end OneRound.Witness
