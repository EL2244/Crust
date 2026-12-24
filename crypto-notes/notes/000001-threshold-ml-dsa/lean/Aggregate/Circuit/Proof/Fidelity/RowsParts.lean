import Aggregate.Circuit.Proof.Fidelity.RowsOut
import Aggregate.Circuit.Statement.Fidelity.Value

open Finset hiding val

namespace Aggregate.Iop.Fidelity.Rows

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Top Aggregate.Iop.Fidelity.Tree Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Inner

variable {K R E : Type} [Field K] [Algebra (ZMod 2) K] [Field R] [Algebra K R] [Field E] [Algebra K E]
  (X : Model K R) (φ : R →ₐ[K] E) (σ : ℕ → K) (M : Rm K) (kw0 kw1 : List (ℕ × ℕ))

def TableOk : Prop :=
  ∀ (eta : List (Lc R)) (o : Tree.BotOut R), Spec X σ (tableCheck X.O (shapeOf M kw0 kw1) eta o) fun _ =>
    ∀ (η : ℕ → E) (b : Trees.BotOut E), Lists φ σ eta 9 η → (∀ t < 9, η t ≠ 0) →
      Ag φ σ 4 b.rb o.rb → Ag φ σ (M.cut + 8) b.tp o.tp → Ag φ σ (M.cut + 8) b.rt o.rt →
      b.dv = val φ σ o.dv →
      b.TableHolds (M.cut + 4) (M.leafH η)

def RankStartOk : Prop :=
  ∀ (chi : Lc R) (bits sb : List (Lc R)),
    Spec X σ (rankStart X.O (shapeOf M kw0 kw1) chi bits sb) fun step => Bits φ σ M bits sb →
      let χ := val φ σ chi
      let b : ℕ → E := fun x => if x ∈ M.bm then 1 else 0
      let s : ℕ → E := Iop.bitsOf M.s
      let p : ℕ → E := fun x => χ ^ 16 * ∏ y ∈ range x, (1 + b y * (χ + 1))
      bits.length = 2 ^ M.n ∧ sb.length = M.n + 1 ∧ (∀ i < M.n, s M.n * s i = 0) ∧
        p (2 ^ M.n) = ∏ i ∈ range (M.n + 1), (1 + s i * (χ ^ 2 ^ i + 1)) ∧
        Lists φ σ step (2 ^ M.n) fun x => p x + p (x + 1)

def RankEndOk : Prop :=
  ∀ (chi chip claim : Lc R) (step bits sb : List (Lc R)) (pt v : Pt R),
    Spec X σ (rankEnd X.O chi chip step bits sb claim (Tree.toList M.n pt) v) fun _ =>
      ∀ d : ℕ → E, Bits φ σ M bits sb → bits.length = 2 ^ M.n → sb.length = M.n + 1 →
      Lists φ σ step (2 ^ M.n) d → val φ σ chi ≠ 1 →
      (∀ i < M.n, (Iop.bitsOf M.s M.n : E) * Iop.bitsOf M.s i = 0) →
      let χ := val φ σ chi
      let χ' := val φ σ chip
      let q := pv φ σ pt
      ((χ + 1)⁻¹ * ∑ x ∈ range (2 ^ M.n), eqv M.n q x * d x +
        χ' * ∑ x ∈ range (2 ^ M.n), eqv M.n q x * χ' ^ x * (1 + if x ∈ M.bm then 1 else 0)) *
          val φ σ (v 0) +
      (∑ x ∈ range M.s, eqv M.n q x * χ ^ x +
        (∏ i ∈ range 4, (1 + q i * (1 + χ ^ 2 ^ i))) * ∏ i ∈ Ico 4 M.n, (1 + q i)) * val φ σ (v 1) =
      val φ σ claim

def CopyOk : Prop :=
  ∀ (zeta : Pt R) (c0 c1 : List (Lc R)),
    Spec X σ (copyClaim X.O (shapeOf M kw0 kw1) zeta c0 c1) fun x => ∀ (t : Items K) (u₀ : E),
      (∀ k ≤ M.lclear, pv φ σ zeta k = u₀ ^ 2 ^ k) → Region φ σ M t 0 c0 → Region φ σ M t 1 c1 →
      Shows φ σ M x (M.r8 t u₀)

def WeightsOk : Prop :=
  ∀ (g : ℕ) (p ww : Pt R), Spec X σ (weights X.O (shapeOf M kw0 kw1) g p ww) fun w =>
    Lists φ σ w (shapeOf M [] []).cols.length fun i =>
      M.region g (pv φ σ p) (pv φ σ ww) ((shapeOf M [] []).cols.getD i 0)

variable [Fintype E]

def CellsOk : Prop :=
  ∀ (pc : Pt R) (u : Lc R), SpecT X σ (r3 X.O (shapeOf M kw0 kw1) pc u) fun m c m' =>
    ∃ o, Runs X (M.r3 (pv φ σ pc) (val φ σ u)) (r3Steps X φ M) m o m' ∧ o.v = val φ σ c.v ∧
      o.va = val φ σ c.va ∧ (∀ k < M.lc + 5, o.xp k = pv φ σ c.xp k) ∧ o.pa = pv φ σ c.pa ∧
      o.lp = pv φ σ c.lp ∧ c.d.length = 64 ∧ o.d = vec 64 (pv φ σ (ofList c.d))

end Aggregate.Iop.Fidelity.Rows
