import SeedEngine.Keyed.Statement.Counter
/-! # Streams in equal parts, each in counter mode under a key of its own

This file writes out one form of long streams. The stream of a seed is a table of blocks with one row for each part. A short function `F₀` gives a
key for each row, and the row holds the enciphered counters under this key. All other streams are values of `F₀`. -/
noncomputable section
namespace ExactSeeds.Joined
open Classical Function Common
open SeedEngine.Keyed (Parts Counter)

/-- At most `c₁` parts of at most `b₁` blocks for a seed in key generation or a batch, and `c₂` parts of `b₂` blocks for a seed in a run. -/
structure Cut where (c₁ b₁ c₂ b₂ : ℕ)
/-- The price of the squares of the blocks, at `2⁶⁶` starts and blocks of 128 bits, for batches of at most `size` attempts. -/
def Cut.price (z : Cut) (size : ℕ) : ℝ := (z.c₁ * z.b₁ ^ 2 + size * z.c₂ * z.b₂ ^ 2) / 2 ^ 63
/-- A label is that of a seed in key generation or a batch, of a seed in a run, or another one. -/
inductive Role | batch | run | other

namespace Role
variable (z : Cut) (Blk κ α : Type)
/-- The number of parts. -/
@[reducible] def count : Role → ℕ | batch => z.c₁ | run => z.c₂ | other => 1
/-- For a label with the stream `α`: one part, the value of `F₀`, the value after the generator of batches, and the whole stream. -/
@[reducible] def Row : Role → Type | batch => Fin z.b₁ → Blk | run => Fin z.b₂ → Blk | other => α
@[reducible] def Key : Role → Type | batch | run => κ | other => α
@[reducible] def Half : Role → Type | batch => Fin z.b₁ → Blk | run => κ | other => α
@[reducible] def Table : Role → Type | batch => Fin z.c₁ → Fin z.b₁ → Blk | run => Fin z.c₂ → Fin z.b₂ → Blk | other => α
instance [Fintype Blk] [Fintype α] : (r : Role) → Fintype (r.Row z Blk α) | batch | run | other => inferInstance
instance [Nonempty Blk] [Nonempty α] : (r : Role) → Nonempty (r.Row z Blk α) | batch | run | other => inferInstance
instance [Fintype κ] [Fintype α] : (r : Role) → Fintype (r.Key κ α) | batch | run | other => inferInstance
instance [Nonempty κ] [Nonempty α] : (r : Role) → Nonempty (r.Key κ α) | batch | run | other => inferInstance
instance [Fintype Blk] [Fintype κ] [Fintype α] : (r : Role) → Fintype (r.Half z Blk κ α) | batch | run | other => inferInstance
instance [Nonempty Blk] [Nonempty κ] [Nonempty α] : (r : Role) → Nonempty (r.Half z Blk κ α) | batch | run | other => inferInstance
/-- The rows make the table. -/
def join : (r : Role) → (Fin (r.count z) → r.Row z Blk α) ≃ r.Table z Blk α | batch | run => .refl _ | other => .funUnique _ _
variable {z Blk κ α} (enc : κ → Equiv.Perm Blk) (ctr₁ : Fin z.b₁ ↪ Blk) (ctr₂ : Fin z.b₂ ↪ Blk)
/-- The two generators encipher the counters at their own labels, and they change nothing elsewhere. -/
def first : (r : Role) → r.Key κ α → r.Half z Blk κ α | batch => fun k i => enc k (ctr₁ i) | run | other => id
def second : (r : Role) → r.Half z Blk κ α → r.Row z Blk α | run => fun k i => enc k (ctr₂ i) | batch | other => id
theorem plain [Fintype Blk] [Nonempty Blk] [Fintype κ] [Nonempty κ] [Fintype α] [Nonempty α] (r : Role) :
    (r ≠ batch → (unif (r.Key κ α)).map (r.first enc ctr₁) = unif _) ∧ (r ≠ run → (unif (r.Half z Blk κ α)).map (r.second enc ctr₂) = unif _) := by
  cases r <;> constructor <;> intro n <;> first | exact PMF.map_id _ | exact (n rfl).elim

variable {L : Type} [Fintype L] {Y : L → Type} [∀ l, Fintype (Y l)] [∀ l, Nonempty (Y l)] [Fintype Blk] [Nonempty Blk] (role : L → Role)
  (same : ∀ l, Y l = (role l).Table z Blk (Y l))
/-- One base label for each row, where the streams `Y` are such tables. -/
@[reducible] def rows : Parts L Y where
  B := (l : L) × Fin ((role l).count z)
  Z b := (role b.1).Row z Blk (Y b.1)
  count l := (role l).count z
  part l i := ⟨l, i⟩
  apart _ _ e := e
  join l := ((role l).join z Blk (Y l)).trans (.cast (same l).symm)
variable (κ) in
/-- The counters of the rows of batches and of runs. -/
def counter₁ : Counter {b : (rows role same).B // role b.1 = batch} (fun b => (role b.1.1).Half z Blk κ (Y b.1.1)) Blk :=
  ⟨fun _ => z.b₁, fun _ => ctr₁, fun b => .cast (by rw [b.2])⟩
def counter₂ : Counter {b : (rows role same).B // role b.1 = run} (fun b => (role b.1.1).Row z Blk (Y b.1.1)) Blk :=
  ⟨fun _ => z.b₂, fun _ => ctr₂, fun b => .cast (by rw [b.2])⟩
end Role
end ExactSeeds.Joined
