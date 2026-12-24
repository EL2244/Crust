import Glaze.Vole.Statement.Chain
/-! # Checks by columns (Lemma P2)

Transfers and trees are ideal, so the columns that seeds expand to are given values where a corrupt party holds the seed and uniform ones where it does not. Columns are fixed before the weights, and the reply follows
them. In (b) the key is uniform and nothing before the check reads it. In a run the check of the trees reads the key first, and proofs/glaze-vole.md applies the
bound on the path where that check passes. Toward a corrupt prover or partner the claims give the set that passes, the extracted values and the chance of an
error on the path where the check passes.
They hold no game against a functionality. The bits that turn the choices, the corrections of a corrupt holder and the functionalities are left to that file. -/
noncomputable section
namespace Glaze.Vole.Columns
open Common Finset Function
open scoped Classical

/-! ## (a) The start -/
section Start
variable {F K N I : Type} [Field F] [Field K] [Algebra F K] [Fintype N] [Fintype I] (e : Module.Basis (Fin 5) F K) (χ : N → K)
/-- The weighted sum over the positions `N` and the five masks. -/
def bar (v : N ⊕ Fin 5 → F) : K := ∑ ν, v (.inl ν) • χ ν + ∑ b, v (.inr b) • e b
/-- A bit as an element of `F`. -/
def bit (b : Bool) : F := if b then 1 else 0
variable (r u : I → N ⊕ Fin 5 → F) (x : K) (z : I → K)
/-- The verifier's test of each column, where it holds `q_i = r⁰_i + Δ_i u_i`. -/
def Passes (Δ : I → Bool) : Prop := ∀ i, bar e χ (r i + (bit (Δ i) : F) • u i) = z i + (bit (Δ i) : F) • x
/-- The column that fits the reply, or zero. -/
def agreed : N ⊕ Fin 5 → F := if h : ∃ i, bar e χ (u i) = x then u h.choose else 0
/-- The one bit at which a column that does not fit can pass. -/
def forced (i : I) : Bool := decide (z i ≠ bar e χ (r i))
/-- The simulator's MACs. -/
def mac (g : I → K) (ν : N) : K := ∑ i, (r i (.inl ν) + if bar e χ (u i) = x then 0 else bit (forced e χ r z i) * (u i (.inl ν) - agreed e χ u x (.inl ν))) • g i
/-- Two columns differ and have equal sums. -/
def Clash : Prop := ∃ i j, u i ≠ u j ∧ bar e χ (u i) = bar e χ (u j)
end Start

/-- **Corrupt prover.** Two different columns have equal sums with chance at most `C(n, 2)/|K|`. Apart from that, for each reply the check passes on no key, or exactly on the keys with the forced bits at the columns that do
not fit, and on a pass the keys are `m' + u Δ` for values that do not read `Δ`. -/
def StartProver : Prop := ∀ (F K N I : Type) [Field F] [Field K] [Algebra F K] [Fintype K] [Fintype N] [Fintype I] (e : Module.Basis (Fin 5) F K) (r u : I → N ⊕ Fin 5 → F),
  chance (unif (N → K)) (fun χ => Clash e χ u) ≤ (Fintype.card I).choose 2 / Fintype.card K ∧
  ∀ χ x z, ¬ Clash e χ u → ((∀ Δ, ¬ Passes e χ r u x z Δ) ∨ ∀ Δ, Passes e χ r u x z Δ ↔ ∀ i, bar e χ (u i) ≠ x → Δ i = forced e χ r z i) ∧
    ∀ (g : I → K) Δ, Passes e χ r u x z Δ → ∀ ν, ∑ i, (r i (.inl ν) + bit (Δ i) * u i (.inl ν)) • g i =
      mac e χ r u x z g ν + agreed e χ u x (.inl ν) • ∑ i, (bit (Δ i) : F) • g i

/-- **Corrupt verifier.** It holds the columns `s` of its choice, and its weights follow the corrections by any rule. Corrections, reply and the prover's outputs have the distribution of uniform corrections, a uniform sum and uniform
values, with all else computed from the verifier's keys. -/
def StartVerifier : Prop := ∀ (F K N I : Type) [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K] [Fintype N] [Fintype I] (e : Module.Basis (Fin 5) F K)
    (g : I → K) (Δ : I → Bool) (s : I → N ⊕ Fin 5 → F) (χ : (I → N ⊕ Fin 5 → F) → N → K),
  (unif ((I → N ⊕ Fin 5 → F) × (N ⊕ Fin 5 → F))).map (fun y =>
    let r₀ i := if Δ i then y.1 i else s i; let r₁ i := if Δ i then s i else y.1 i; let c i := r₀ i - r₁ i + y.2
    (c, bar e (χ c) y.2, fun i => bar e (χ c) (r₀ i), fun ν => y.2 (.inl ν), fun ν => ∑ i, r₀ i (.inl ν) • g i)) =
  (unif ((I → N ⊕ Fin 5 → F) × K × (N → F))).map fun y =>
    let q i := s i + (bit (Δ i) : F) • y.1 i
    (y.1, y.2.1, fun i => bar e (χ y.1) (q i) - (bit (Δ i) : F) • y.2.1, y.2.2, fun ν => ∑ i, q i (.inl ν) • g i - y.2.2 ν • ∑ i, (bit (Δ i) : F) • g i)

/-! ## (b) A run -/
section Run
variable {K M : Type} [Field K] [Algebra (ZMod 2) K] [Fintype M] (β : Module.Basis (Fin 160) (ZMod 2) (Fin 20 → K)) (ω : M → Fin 20 → K)
/-- The weights of a row: fresh ones on the rows in use, and the fixed basis on the 160 masks. -/
def weight : M ⊕ Fin 160 → Fin 20 → K := Sum.elim ω β
/-- The 20 weighted sums of a column of bits and of a column of bytes. -/
def sums (y : M ⊕ Fin 160 → ZMod 2) : Fin 20 → K := ∑ ν, y ν • weight β ω ν
def sums' (r : M ⊕ Fin 160 → K) : Fin 20 → K := ∑ ν, r ν • weight β ω ν
variable (r : Fin 32 → M ⊕ Fin 160 → K) (y : Fin 32 → M ⊕ Fin 160 → ZMod 2) (x : Fin 20 → K) (z : Fin 32 → Fin 20 → K)
/-- The holder's test of each column, where it holds `q_i = r_i + δ_i y_i`. -/
def Holds (δ : Fin 32 → K) : Prop := ∀ i, sums' β ω (fun ν => r i ν + y i ν • δ i) = z i + δ i • x
/-- Exactly one value among the columns fits the reply. -/
def OneFits : Prop := ∃! v, v ∈ Set.range y ∧ sums β ω v = x
/-- The one byte at which a column that does not fit can pass. -/
def byte (i : Fin 32) : K := Classical.epsilon fun b => b • (sums β ω (y i) - x) = z i - sums' β ω (r i)
end Run

/-- **Corrupt partner**, over a field of 256 elements. The keys that pass form an affine set. For each rule for the reply, the check passes with no value or with several values that fit with chance at most
`2⁻¹⁶⁰ + 2⁻²⁵⁶ + 2⁻³⁰⁷`. If one value `v` fits, each pass has `q_i = r'_i + δ_i v` for `r'_i = r_i + b_i (y_i - v)`, which does not read the key. **Corrupt holder:** uniform masks make the sums uniform under all weights. -/
def Run : Prop := ∀ (K M : Type) [Field K] [Algebra (ZMod 2) K] [Fintype K] [Fintype M] (β : Module.Basis (Fin 160) (ZMod 2) (Fin 20 → K)), Fintype.card K = 256 →
  (∀ (r : Fin 32 → M ⊕ Fin 160 → K) (y : Fin 32 → M ⊕ Fin 160 → ZMod 2),
    (∀ ω x z, Chain.Affine {δ | Holds β ω r y x z δ}) ∧
    (∀ (x : (M → Fin 20 → K) → Fin 20 → K) (z : (M → Fin 20 → K) → Fin 32 → Fin 20 → K),
      chance (unif ((M → Fin 20 → K) × (Fin 32 → K))) (fun c => Holds β c.1 r y (x c.1) (z c.1) c.2 ∧ ¬ OneFits β c.1 y (x c.1)) ≤ 2⁻¹ ^ 160 + 2⁻¹ ^ 256 + 2⁻¹ ^ 307) ∧
    ∀ ω x z (h : OneFits β ω y x) δ, Holds β ω r y x z δ → ∀ i ν, r i ν + y i ν • δ i = (r i ν + (y i ν - h.choose ν) • byte β ω r y x z i) + h.choose ν • δ i) ∧
  ∀ (ω : M → Fin 20 → K) (y : M → ZMod 2), (unif (Fin 160 → ZMod 2)).map (fun μ => sums β ω (Sum.elim y μ)) = unif _

end Glaze.Vole.Columns
