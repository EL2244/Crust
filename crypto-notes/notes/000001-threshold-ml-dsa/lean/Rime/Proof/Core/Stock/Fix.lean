import Rime.Proof.Core.Spread
import Rime.Proof.Core.Stock.Spec
noncomputable section
namespace Shared.Games.Roster.Core.Stock
open Classical Finset Function Common Shared.Games.Roster.Core.Spread
open Shared.Games.Groups (le)
open Shared.Games.Groups.Stock (ball)
variable {α β : Type} {n : ℕ}

abbrev Table := (z : (Bytes ⊕ Rho) ⊕ shake.Z) → Two Shared shake.V z
variable (g : Table)
def hashAt (x : Bytes) : Out := g (.inl (.inl x))
def laterAt (x : Bytes) : Fin 384 → Fin 256 := g (.inr (.inr x))
def streamAt (x : Bytes) : Bytes := List.ofFn (hashAt g x) ++ List.ofFn (laterAt g x)
def blockAt (rho : Rho) : Mat := g (.inl (.inr rho))
def matAt (rho : Rho) : Big := fun i j => if h : i.val < 6 ∧ j.val < 5 then blockAt g rho ⟨i, h.1⟩ ⟨j, h.2⟩
  else g (.inr (.inl (rho, ⟨(i, j), h⟩)))
def shortAt (seed : Bytes) (n r : ℕ) : Vec n ℤ := fun i => bounded (streamAt g (seed ++ le 2 (r + i.divNat))) i.modNat
def maskAt (seed : Bytes) (kappa : ℕ) : Vec 7 ℤ := fun i =>
  unmask (streamAt g (seed ++ le 2 (kappa + i.divNat))) i.modNat
theorem at_bind {p : X α} {a : α} (h : fixed g p = .pure a) (f : α → X β) :
    fixed g (p >>= f) = fixed g (f a) := by rw [fixed_bind, h, PMF.pure_bind]
theorem at_each : ∀ (n : ℕ) (f : Fin n → X β) (v : Fin n → β), (∀ i, fixed g (f i) = .pure (v i)) →
    fixed g (each n f) = .pure v
  | 0, _, v, _ => congrArg PMF.pure (Subsingleton.elim _ _)
  | n + 1, f, v, h => by
    rw [each, at_bind g (h 0), at_bind g (at_each n _ _ fun i => h i.succ)]
    exact congrArg PMF.pure (Fin.cons_self_tail v)
theorem at_hash (x : Bytes) : fixed g (hash x) = .pure (hashAt g x) := rfl
theorem at_stream (x : Bytes) : fixed g (stream x) = .pure (streamAt g x) := rfl
theorem at_expandA (rho : Rho) : fixed g (expandA rho) = .pure (matAt g rho) := by
  refine (at_bind g (a := blockAt g rho) rfl _).trans (at_each g _ _ _ fun i => at_each g _ _ _ fun j => ?_)
  unfold matAt
  split_ifs <;> rfl
theorem at_expandS (seed : Bytes) (n r : ℕ) : fixed g (expandS seed n r) = .pure (shortAt g seed n r) :=
  at_bind g (at_each g _ _ _ fun _ => at_stream g _) _
theorem at_expandMask (seed : Bytes) (kappa : ℕ) : fixed g (expandMask seed kappa) = .pure (maskAt g seed kappa) :=
  at_bind g (at_each g _ _ _ fun _ => at_stream g _) _
def pubAt (rho : Rho) (s1 : Vec 7 ℤ) (s2 : Vec 8 ℤ) : Groups.Stock.Key :=
  let t := app (matAt g rho) (modq s1) + modq s2
  (rho, matAt g rho, fun i => .ofNat _ (((t i).val - modpm (t i).val 8192) / 8192).toNat)
def keyAt (xi : Rho) : Bytes × Secret :=
  let o := hashAt g (List.ofFn xi ++ [8, 7])
  let s1 := shortAt g ((take 96 o).drop 32) 7 0
  let s2 := shortAt g ((take 96 o).drop 32) 8 7
  let pk := (pubAt g (Spread.head o) s1 s2).encode
  (pk, ⟨Spread.head o, (take 128 o).drop 96, take 64 (hashAt g pk), s1, s2,
    fun i => modpm ((app (matAt g (Spread.head o)) (modq s1) + modq s2) i).val 8192⟩)
theorem at_fromSeed (xi : Rho) : fixed g (fromSeed xi) = .pure (keyAt g xi) := by
  unfold fromSeed
  simp only [Standard.power2Round_eq]
  rw [at_bind g (at_hash g _), at_bind g (at_expandA g _), at_bind g (at_expandS g ..), at_bind g (at_expandS g ..),
    at_bind g (at_hash g _)]
  rfl
theorem at_keygen : fixed g ident.keygen = (unif Rho).map (keyAt g) :=
  congrArg (PMF.bind _) (funext fun xi => at_fromSeed g xi)
end Shared.Games.Roster.Core.Stock
