import QuantumEngine.UnreadClockInstance
/-! The clock bound with no read (Val false). -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding hiding Flags
open QueryEngine QueryEngine.LayerBudget Classical
noncomputable section
namespace EngineResults
set_option synthInstance.maxSize 1024
variable {σ : Sig} {Key : Type} [Fintype Key]

/-- The bound on F1 for the clock: μ = μ(α), μ' = μ(π), π = ατν; ν = 4.05W²μ'²/δ_c makes the middle term δ_c. -/
theorem clock_nest_F1 {I : OneC σ} {r n t lb cm P x} (o : I.Ok r n t lb cm P x) [Nonempty σ.Val] {q qc Q : ℕ} {ϖ : ℕ → ℕ} {rb : ℝ}
    (hR : I.R = qc + rb) {c : ℕ → ℝ} (Λ : Labels I.𝒜 I.M.Lab c) (hl : Λ.lab = I.M.lab) {𝒵 : Finset σ.Pt}
    (few : I.L.Bud 𝒵 q qc Q) (hw : ∀ t a, (𝒵 ∩ I.𝒜.asks t a).card ≤ ϖ t) (hd : q ≤ I.d * I.g ^ 2) {kn : ℕ}
    (hk : ∀ j, (univ.filter fun s => I.sg.v s = j).card ≤ kn) (hz : ∀ z a, I.M.shows z a → z ∈ 𝒵)
    (hs : ∀ a, ((univ.filter fun z => I.M.shows z a).card : ℝ) ≤ rb) (Sr : σ.Pt → Finset σ.Val)
    (sub : ∀ z Z, I.M.ok Z (I.M.lvl z) ⊆ Sr z) (S8 : ∀ z ∈ 𝒵, dens Sr z ≤ 1 / 8) {θ qh μ μ' : ℝ} (θ0 : 0 ≤ θ)
    (hθ : ∀ Z i, I.α Z i * I.τβ Z i * dens (I.M.ok Z) i ≤ θ)
    (hq : ∑ j, ((min q (∑ s ∈ range (I.sg.tj j), ϖ s) : ℕ) : ℝ) ≤ (I.sg.n + 1) * qh) (hq2 : q ≤ 2 * qh)
    (m : Mu 𝒵 Sr I.M.shows qh qc (fun z Z => I.α Z (I.M.lvl z)) μ)
    (m' : Mu 𝒵 Sr I.M.shows qh qc (fun z Z => I.α Z (I.M.lvl z) * I.τ Z (I.M.lvl z) * I.ν) μ') :
    I.inst.P.F1 I.φ ≤ 1.0274 * (θ * (2 * I.d * I.g + √(qc + rb)) ^ 2 + 4.05 * (I.sg.n + 1) ^ 2 * μ' ^ 2 / I.ν
      + (I.sg.n + 1) * kn * (∑ s ∈ range I.𝒜.q, c (s + 1) ^ 2) * (2 * μ ^ 2)) :=
  o.f1_bound hR Λ hl few hw hd hk hz hs Sr sub S8 θ0 hθ hq hq2 m m'
theorem clock_nest_programs {I : OneC σ} {r n t lb cm P x} (o : I.Ok r n t lb cm P x) {Q : EU} (hQ : Q.Hyp P) (n0 : 0 < n) :
    ((I.inst.P.entryD cm r n).Valid I.M.hd ∧ (I.inst.P.entryH cm r n).Valid I.M.h) ∧
    ∀ p₀, p₀ = (I.eng r).priorV P Q n ∨ p₀ = (I.eng r).priorOneCopy P Q n →
      (grid P.J lb ((I.eng r).gameV P p₀)).Valid I.M.h ∧ ∀ c, ((I.eng r).findV P p₀).wt c ≤ ‖c‖ ^ 2 := o.programs hQ n0
/-- Non-vacuity of RestC (named label, bad sets; no zero bits, so not of clock_nest_F1). -/
theorem clock_nest_instance {X Y K Rs : Type} {k : ℕ} [Fintype X] [DecidableEq X] [LinearOrder X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
    [Fintype K] [Field K] [CharP K 2] [DecidableEq K] [Fintype Rs] [DecidableEq Rs] [Nonempty Rs] (x : X)
    {S : Option X → Finset (Vl K k Rs)} {ε : ℝ} (ε0 : 0 < ε) (ε1 : ε ≤ 1 / 2 ^ 20)
    (hS : ∀ Z, ((S Z).card : ℝ) ≤ ε * Fintype.card (Vl K k Rs)) :
    ∃ (I : OneC _) (N : NumU), I.M = NamedToy.M Y S ε ∧
      (S (some x)).card / Fintype.card (Vl K k Rs) - 31 / Fintype.card Y ≤ I.inst.p (fun _ => True) ∧
      RestC (fun _ : Unit => 1) N 1 ε (fun _ => I) (fun _ _ => False) (fun _ => I.prior N) ∧
      1 ≤ N.Q.C ∧ N.n * (1 + N.Q.e / N.Q.lam) ≤ 4 ∧ N.a 4 ≤ 1 / 4 ∧
      ∀ B, N.mainC 1 ε B + N.ph 4 / (1 - N.Q.δ) ≤ 4.008 * B + 4 * ε + 1 / 50 :=
  toyC x ε0 ε1 hS
variable {π : Key → ℝ} (π0 : ∀ k, 0 ≤ π k) (π1 : ∑ k, π k = 1) {ν : NumU} {a x : ℝ} {I : Key → OneC σ}
  {bad : ∀ κ, (I κ).M.U → Prop} {B : ℝ} (f1 : ∀ κ, (I κ).inst.P.F1 (I κ).φ ≤ B)
  (h : RestC π ν a x I bad fun κ => ((I κ).eng ν.r).priorV ν.P ν.Q ν.n) (hC : 1 ≤ ν.Q.C) {y : ℝ}
  (hy : ν.n * (1 + ν.Q.e / ν.Q.lam) ≤ y) (a1 : ν.a y ≤ 1 / 4) (Θ : ∀ κ, (I κ).M.U → Prop)
include π0 π1 f1 h hC hy a1
/-- The clock bound, Val false: no ψ, no √2, Hash as in nest_theorem. -/
theorem clock_nest_theorem : ∑ κ, π κ * (I κ).inst.p (Θ κ) ≤ ν.mainC a x B + ν.ph y / (1 - ν.Q.δ) :=
  h.bound π0 π1 f1 hC hy a1 Θ
theorem clock_nest_fixed [Unique Key] (small : ν.ph y < 1) : (I default).inst.b (Θ default)
    ≤ ν.mainC a x B + ν.n * (1 + ν.Q.e / ν.Q.lam) * ν.ph y / y / (1 - ν.Q.δ) := h.fixed π0 π1 f1 hC hy a1 Θ small

end EngineResults
