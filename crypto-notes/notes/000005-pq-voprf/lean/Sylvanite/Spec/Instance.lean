import Sylvanite.Spec.Concrete
import Sylvanite.Spec.Nizk.Client
import Sylvanite.Spec.Nizk.Key
/-! The two proof systems of SPEC 7 and 8, with the order in which they read masks and coins. -/
namespace Sylvanite
open Nizk

section
variable {F : Type}
/-- The first `a` entries and the rest. -/
def cut (a b : ℕ) : (Fin (a + b) → F) ≃ (Fin a → F) × (Fin b → F) := (Fin.appendEquiv a b).symm
/-- `a` rows of `b` entries. -/
def rowsOf (a b : ℕ) : (Fin (a * b) → F) ≃ (Fin a → Fin b → F) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl F)).trans (Equiv.curry _ _ _)
end

namespace Nizk.KeyCfg
variable {P : Params} (c : KeyCfg P)

abbrev Coins := TailB.Coins (ZMod P.q) c.nr c.k c.l c.η c.ρ c.nb
abbrev nCoins : ℕ := c.nr * (c.l + 1) +
  (c.ρ * c.nb * (c.k + c.l + 1) + (c.ρ * (c.k + c.l + 1) + c.η * (c.k + c.l + 1)))

/-- Blinding coefficients of the rows, then the rows `B_(j,u)`, `A_j` and `M_j`. -/
noncomputable def coinsOf : (Fin c.nCoins → ZMod P.q) ≃ c.Coins :=
  ((cut _ _).trans ((rowsOf _ _).prodCongr ((cut _ _).trans
    (((rowsOf _ _).trans (rowsOf _ _)).prodCongr
    ((cut _ _).trans ((rowsOf _ _).prodCongr (rowsOf _ _))))))).trans
    { toFun := fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩, invFun := fun c => (c.r, c.B, c.A, c.M)
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }

end Nizk.KeyCfg

/-- `n` uniform field elements, read through `e`. -/
def readCoins {q n : ℕ} {α : Type} (bits : ℕ) (e : (Fin n → ZMod q) ≃ α) : Sampler (Option α) :=
  (Sampler.vec q bits n).bind fun o => .pure (o.map e)

open Classical in
noncomputable def proofs {P : Params} (H : Hashes P) {K : Type} [Field K] [Fintype K]
    [Algebra (ZMod P.q) K] (c : ClientCfg P K) (k : KeyCfg P) : Proofs P H where
  cl := c.sys H
  pk := k.sys H
  cert := k.C.Test
  clMask := c.maskOf
  pkMask y := fun i => y.getD i 0
  CCl := TailA.Coins (ZMod P.q) K c.nr c.k c.l c.η
  CPk := k.Coins
  proveCl := c.proveWith H
  provePk st ctx w y r := ((k.tail H).iop.comap (·, ctx)).prove romOracle st (k.table w y) r
  coinsCl := c.coins
  coinsPk := readCoins k.bits k.coinsOf

end Sylvanite
