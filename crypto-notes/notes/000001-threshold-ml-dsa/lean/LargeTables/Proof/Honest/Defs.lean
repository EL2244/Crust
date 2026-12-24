import LargeTables.Proof.Rings.Error
import LargeTables.Statement.Engine.Honest

/-! # An honest batch: the states of all parties, and what holds of their points -/
noncomputable section
namespace LargeTables
open Finset Function Classical Common SeedEngine
namespace Setting
variable {G : Setting}
variable (G) in
/-- What stays fixed in an honest batch. -/
structure Fixed where
  P : G.Program
  B : Finset G.H
  t : G.Table
  rid : G.Dg
  priv : G.H → G.Priv
  given : G.H → (ρ : G.Rg) → G.Wire ρ → G.P ρ
  c : G.H → G.Drafts
variable (G) in
/-- What moves: the replies taken, slices, notes and the common view. -/
structure Moving where
  taken : ℕ
  slices : G.H → G.Pts
  note : G.H → G.Mac
  seen : G.Seen
  now : G.Dg
  formCoins : G.Coins
namespace Fixed
variable (F : G.Fixed)
def drafts (j : G.H) : G.Drafts := F.P.draft F.rid j (F.t.deal F.rid, F.priv j)
def live (M : G.Moving) (j : G.H) : G.Live := ⟨F.P, F.rid, F.priv j, F.given j, M.taken, M.slices j, M.seen, M.now, M.note j, M.formCoins⟩
def pts (sl : G.H → G.Pts) (j : G.H) : G.Pts := F.P.points j (F.drafts j) (F.given j) (sl j)
def msgs (M : G.Moving) (j : G.H) : G.Sent := (F.live M j).message F.t j
theorem points_live (M : G.Moving) (j : G.H) : (F.live M j).points F.t j = F.pts M.slices j := rfl
structure Ok : Prop where
  ok : G.Ok
  good : F.P.Good
  card : #F.B = G.f
  words : F.P.Words (fun j => F.drafts j - F.c j) F.priv
  given : ∀ ρ x, (∃ l, F.P.role ρ x = .stored l) ∨ (∃ ρ' g x' m, F.P.role ρ x = .carried ρ' g x' m) →
    (G.kind ρ).Fits univ ((F.P.shape ρ x).deg G.f) (F.given · ρ x)
/-- The round after which a row holds. -/
def rowRound {ρ : G.Rg} : G.Row ρ → ℕ
  | .value v => ((F.P.value ρ v).map fun u => F.P.round u.wire).getD 0
  | .guard x _ => F.P.slice x
  | .square l _ | .inverse l _ | .bits _ l _ _ => F.P.liftRound l
  | .further _ => F.P.depth
/-- After round r the wires that stand fit, those with slices lie in their domains, and the rows up to this round hold. -/
structure Alg (r : ℕ) (sl : G.H → G.Pts) : Prop where
  fits : ∀ ρ x, F.P.Stands r ρ x → (G.kind ρ).Fits univ G.f' (F.pts sl · ρ x)
  shaped : ∀ ρ (x : G.Held ρ), F.P.slice x ≠ 0 → F.P.slice x ≤ r → (G.kind ρ).Fits univ ((F.P.held x).deg G.f) (F.pts sl · ρ x) ∧
    (F.P.held x).values univ (F.pts sl · ρ x) ∈ (F.P.held x).domain
  rows : ∀ ρ (z : G.Row ρ), F.rowRound z ≤ r → F.P.rowValue (through univ (F.pts sl)) z = 0
  seeds : ∀ ρ (l : G.Lift ρ) j, F.P.slice (.seed l) ≠ 0 → 1 ≤ r → sl j ρ (.seed l) = -(F.c j).1 ρ (.seed l)
/-- The slices after the reply to round r + 1. -/
def next (M : G.Moving) : G.H → G.Pts := fun j ρ x => if F.P.slice x = M.taken + 1 then F.P.slices F.B F.c (F.msgs M) j ρ x else M.slices j ρ x
end Fixed
end Setting
end LargeTables
