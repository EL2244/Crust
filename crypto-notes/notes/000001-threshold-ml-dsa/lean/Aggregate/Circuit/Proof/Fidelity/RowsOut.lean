import Aggregate.Circuit.Statement.Fidelity.RowMeaning

open Finset hiding val

namespace Aggregate.Iop.Fidelity.Rows

open Aggregate.Iop.Fidelity.Top Aggregate.Iop.Fidelity.Tree Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Inner

variable {K R E : Type} [Field K] [Algebra (ZMod 2) K] [Field R] [Algebra K R] [Field E] [Algebra K E]

variable (φ : R →ₐ[K] E) (σ : ℕ → K) (M : Rm K)

def Lists (l : List (Lc R)) (n : ℕ) (f : ℕ → E) : Prop :=
  l.length = n ∧ ∀ i < n, pv φ σ (ofList l) i = f i

def Region (t : Items K) (π : Fin 2) (c : List (Lc R)) : Prop :=
  ∀ j < 2 ^ M.lclear, pv φ σ (ofList c) j = algebraMap K E ({ M with kw := [] }.clearWord t π j)

def Bits (bits sb : List (Lc R)) : Prop :=
  (∀ x < 2 ^ M.n, pv φ σ (ofList bits) x = if x ∈ M.bm then 1 else 0) ∧
    ∀ i ≤ M.n, pv φ σ (ofList sb) i = Iop.bitsOf M.s i

def Shows (x : C3Claim R) (c : Inner.Claim E) : Prop :=
  (∃ wc : ℕ × ℕ × ℕ → E, c.wcol = (M.onC3 wc 0 0 0 0).wcol ∧
    Lists φ σ x.wcol (shapeOf M [] []).cols.length fun i => wc ((shapeOf M [] []).cols.getD i 0)) ∧
  Lists φ σ x.wbit 64 c.wbit ∧ Lists φ σ x.prow (M.hc + 1) c.prow ∧ val φ σ x.value = c.val

def Leaves (w : Wire R) (c : Leaving E) (ty : Fin 5) (rb cb : ℕ) : Prop :=
  c.ty = ty ∧ Lists φ σ w.row rb c.pr ∧ Lists φ σ w.col cb c.pc ∧ val φ σ w.value = c.val

end Aggregate.Iop.Fidelity.Rows
