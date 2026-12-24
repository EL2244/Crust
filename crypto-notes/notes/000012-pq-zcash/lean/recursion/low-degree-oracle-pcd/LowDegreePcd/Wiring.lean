import LowDegreePcd.OneCurveIop
import LowDegreePcd.SlackLocator
import LowDegreePcd.CellTimeInduction
/-! The closure condition (H3) from an oracle-free wiring condition. -/
namespace LowDegreeOracle
open Finset Classical Module
noncomputable section

/-- any PCDBlocks whose relation implies an f-free circuit predicate, true rows and gate checks is Closed once that predicate forces the wiring condition on kids -/
theorem PCDBlocks.closed_of_wired {F Φ Y Ty Sym Blk Ix St Wit Cl C Pt W Dig N : Type*} [Field F] [AddCommGroup Φ]
    [Module F Φ] [AddCommGroup Y] [Module F Y] [Fintype Y] [PartialOrder Ty] [Fintype Blk] [DecidableEq Blk]
    (Z : PCDBlocks F Φ Y Ty Sym Blk Ix St Wit Cl C Pt W Dig N) (Circ : Ix → St → Wit → Prop)
    (Row : Wit → Cl → Prop)
    (hv : ∀ f ix x c, Z.O.Valid f ix x c → Circ ix x c ∧ (∀ z, Row c z → Z.O.tru f z) ∧
      ∀ g ∈ Z.O.gates c, g.2 (f (Z.Lc.ev g.1))) (ixs : N → Ix)
    (wired : ∀ x c, Circ (ixs (Z.which x)) x c → ∀ k ∈ Z.kids x c, Z.key k.1 = Z.key x ∧ Row c k.2.1 ∧
      ∀ q : Db W Y, (∀ w, ∀ g ∈ Z.O.gates c, g.1 = Z.Lc.cube w → ∃ y, q w = some (Z.o w + y) ∧ g.2 y) →
        Z.Accept q k.1 k.2.1 k.2.2.1 k.2.2.2) : Z.Closed ixs := by
  intro f x c v k hk
  obtain ⟨h1, h2, h3⟩ := hv f _ x c v
  obtain ⟨b1, b2, b3⟩ := wired x c h1 k hk
  refine ⟨b1, h2 _ b2, b3 _ fun w g hg e => ⟨_, PCDBlocks.tab_some.2 ⟨⟨g, hg, e⟩, rfl⟩, ?_⟩⟩
  have := h3 g hg
  rwa [e] at this

variable {K σ J N Cn A Sym Blk Ix St Wit Co : Type*} [Field K] [Fintype K] [Fintype J] [Fintype N]
  [Fintype Blk] [DecidableEq Blk] [Inhabited Wit]

/-- hypothesis hv for oneCurveIop -/
theorem gate_iop_valid [Fintype Cn] (t1 : A) (L L') (lamW : Word A Sym → List Wit) (hL lamP hL')
    (k0 : (Blk → Co) → Cn) (k1 c0) (V : Submodule K (MvPolynomial σ K)) [FiniteDimensional K V] (f0 D D' hV)
    {g : Gate1 K J N Cn} (rows : Wit → Rows1 σ g) (Ts hT X hD hf0 μ ε0 m0 m1 hε) :
    let O := oneCurveIop (Ix := Ix) (St := St) t1 L L' lamW hL lamP hL' k0 k1 c0 V f0 D D' hV rows Ts hT X hD hf0
      μ ε0 m0 m1 hε
    ∀ f ix x c, O.Valid f ix x c → X.Circ ix x c ∧
      (∀ z, (∃ n, (rows c).x n = z.1 ∧ (rows c).y n = z.2) → O.tru f z) ∧
      ∀ γ ∈ O.gates c, γ.2 (f (pev V γ.1)) := by
  rintro O f ix x c ⟨h1, h2⟩
  refine ⟨h1, ?_, fun γ h => ?_⟩
  · rintro z ⟨n, e1, e2⟩ j; rw [← e1, ← e2]; exact h2 n j
  · obtain ⟨n, -, rfl⟩ := List.mem_map.1 h
    intro j _; rw [← pol_val]; exact h2 n j

end
end LowDegreeOracle
#print axioms LowDegreeOracle.PCDBlocks.closed_of_wired
#print axioms LowDegreeOracle.gate_iop_valid
