import QuantumEngine.TwoOracleJoin
/-! One statement from the real run to the hash games. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding
noncomputable section
namespace QueryEngine

open Classical
variable {W X Y Pt K Rs Pl Key : Type} {k : ℕ} [Fintype W] [Fintype X] [DecidableEq X] [Fintype Y] [Fintype Pt]
  [DecidableEq Pt] [Fintype K] [Field K] [CharP K 2] [DecidableEq K] [Fintype Rs] [DecidableEq Rs] [DecidableEq Y]
  [Nonempty Y] [LinearOrder X] [Nonempty Rs] [Fintype Key]
/-- The block proofs: flags, the reading Pf, rounds, bad sets, the validator's log and verdict, and the clause
good (the reader gives bodies that pass Check and Tie). -/
structure Seal (𝒯 : Two W X Y Pt (Vl K k Rs)) (pl : X → Pl) (Γ : ℕ) (β : Bg) where
  f : 𝒯.Fl β.d
  Lab : Type
  [fL : Fintype Lab]
  R : Reading pl Y Pt (Vl K k Rs) Lab Γ
  𝒵 : Finset Pt
  shows : Pt → W → Prop
  ok0 : Pt → Finset (Vl K k Rs)
  Bad : Pt → Lab → Finset (Vl K k Rs)
  log : W → DB X Y
  acc : W → (Pt → Vl K k Rs) → Prop
  good : B2 W X Y Pt (Vl K k Rs) → Prop
attribute [instance] Seal.fL
namespace Seal
variable {𝒯 : Two W X Y Pt (Vl K k Rs)} {pl : X → Pl} {Γ : ℕ} {β : Bg} (S : Seal 𝒯 pl Γ β)
structure Ok (ϵ : ℝ) : Prop where
  ϵ0 : 0 ≤ ϵ
  steps : 𝒯.q ≤ β.Qn
  bud : S.f.Bud S.𝒵 β.q β.qc β.Q
  shown : ∀ w, ((S.𝒵.filter fun z => S.shows z w).card : ℝ) ≤ β.rb
  ne : ∀ z, (S.ok0 z).Nonempty
  zero : ∀ z, ((S.ok0 z).card : ℝ) ≤ β.p * Fintype.card (Vl K k Rs)
  sub : ∀ z l, S.Bad z l ⊆ S.ok0 z
  dens : ∀ z l, ((S.Bad z l).card : ℝ) ≤ ϵ * Fintype.card (Vl K k Rs)
  len : ∀ w, (univ.filter fun x => S.log w x ≠ none).card ≤ β.Qn
  tr : 𝒯.True' S.log
  RB : ∀ b, S.acc b.1.1 b.2 → Cons pl (S.log b.1.1) b.1.2 →
    (∀ z ∈ S.𝒵, S.shows z b.1.1 → b.2 z ∉ S.Bad z (S.R.val z b)) → S.good b
/-- Π. -/
def Pi (b : B2 W X Y Pt (Vl K k Rs)) : Prop := S.acc b.1.1 b.2 ∧ Cons pl (S.log b.1.1) b.1.2 ∧ S.good b
end Seal
/-- κ. -/
def kap (β : Bg) (Γ N : ℕ) (ϵ : ℝ) : ℝ := (β.Lam * √ϵ + √(β.res Γ N)) ^ 2 + (2 * β.Qn + 32 / 9 * β.Qn ^ 3) / N
theorem Seal.Ok.kappa {𝒯 : Two W X Y Pt (Vl K k Rs)} {pl : X → Pl} {Γ : ℕ} {β : Bg} {S : Seal 𝒯 pl Γ β} {ϵ : ℝ}
    (o : S.Ok ϵ) : 𝒯.Pr S.acc - ‖pj S.Pi 𝒯.comp.φ‖ ^ 2 ≤ kap β Γ (Fintype.card Y) ϵ := by
  refine (QueryEngine.kappa S.R S.f β.hr β.hg o.ϵ0 o.bud β.hq S.shows o.shown S.ok0 o.ne β.p0 o.zero S.Bad o.sub o.dens S.log
    (k := β.Qn) (fun w => by exact_mod_cast o.len w) o.tr S.acc S.good o.RB).trans ?_
  have a : (𝒯.q : ℝ) ≤ β.Qn := by exact_mod_cast o.steps
  have p := β.p0
  have g := β.hg
  rw [kap, Bg.Lam, Bg.res]
  gcongr

/-- The numbers of one use. -/
structure Num where
  β : Bg
  (Γ r n t lb : ℕ)
  (e cb η ω0 Cd Ch Cf Xc Xb eT : ℝ)
  cm : ℕ → ℝ
  Φ : FPar
  P : EP
/-- The one-use bound, given F1 ≤ B. -/
def Num.from (ν : Num) (B : ℝ) : ℝ :=
  (B + ν.n * ∑ i ∈ range ν.r, ν.cm i * (ν.Cd + i * ν.Ch) + ν.eT) / ν.P.e1 + ν.ω0
    + (ν.ω0 + (ν.Φ.J / 2 * (ν.lb * ν.Cf) + ν.Xc + 4 * ν.P.C * ν.P.m ^ 2 * ν.Xb)
      / ((1 - ν.P.e2 - (ν.η + ν.Φ.ζ)) * (1 - (3 / 4) ^ ν.P.C)))
def Num.bound (ν : Num) (N : ℕ) : ℝ := ν.from (1.03 * (ν.β.Lam ^ 2 * ν.e + ν.cb * ν.β.res ν.Γ N))
variable (π : Key → ℝ)
/-- The hypotheses of the one-use bound on parameters and hash programs, for any filters and reads. -/
structure Rest {σ : Sig} (ν : Num) (I : Key → Inst σ) (Θ bad : ∀ κ, (I κ).M.U → Prop) : Prop where
  W : ∀ κ u, pj ((I κ).M.occ u) (I κ).φ ≠ 0 → ¬ bad κ u → (I κ).M.W u
  hb : ∑ κ, π κ * (I κ).p (bad κ) ≤ ν.Xb
  n0 : 0 < ν.n
  r0 : 0 < ν.r
  par : ν.P.Hyp
  hν : ν.P.ν = ν.Φ.ν
  c0 : 0 < 1 - ν.P.e2 - (ν.η + ν.Φ.ζ)
  hC : 1 ≤ ν.P.C
  ω : 0 ≤ ν.ω0
  hm : 1 ≤ 2 * ((1 - ν.P.δ) ^ 2 * (ν.ω0 / ν.n)) * ν.P.m ^ 2
  hδ : 4 * ν.P.C * ν.P.m ^ 2 * ν.P.ν * ν.P.δ ^ 2 ≤ (1 - ν.P.e2 - (ν.η + ν.Φ.ζ)) * (1 - (3 / 4) ^ ν.P.C) * ν.ω0
  he : ∑ κ, π κ * (I κ).P.eT (I κ).φ (Θ κ) ≤ ν.eT
  entry : AdvIn π I ν.cm ν.r ν.n ν.Cd ν.Ch
  run : AdvRun π I ν.Φ ν.lb (fun κ => (I κ).amp ν.Φ ν.P ν.n) ν.Cf ν.Xc
variable {𝒯 : Key → Two W X Y Pt (Vl K k Rs)} {pl : X → Pl}
structure Full (ν : Num) (U : ∀ κ, Use (𝒯 κ) pl ν.Γ ν.β) (Θ bad : ∀ κ, (U κ).M.U → Prop) : Prop
    extends Rest π ν (fun κ => (U κ).inst) Θ bad where
  ok : ∀ κ, (U κ).Ok ν.e ν.cb ν.η ν.cm ν.Φ ν.r ν.n ν.t ν.lb
variable {π} (π0 : ∀ κ, 0 ≤ π κ) (π1 : ∑ κ, π κ = 1)
include π0 π1
theorem Rest.bound {σ : Sig} {ν : Num} {I : Key → Inst σ} {Θ bad : ∀ κ, (I κ).M.U → Prop} (h : Rest π ν I Θ bad)
    (o : ∀ κ, (I κ).Ok ν.cm ν.Φ ν.r ν.n ν.t ν.lb ν.η) {B : ℝ} (f1 : ∀ κ, (I κ).P.F1 (I κ).φ ≤ B) :
    ∑ κ, π κ * (I κ).p (Θ κ) ≤ ν.from B :=
  main_amp_bound_bad o π0 π1 h.n0 f1 h.entry h.par h.hν h.r0 h.c0 h.he h.W ((sum_le_sum fun κ _ =>
    mul_le_mul_of_nonneg_left ((o κ).b_le h.n0 _) (π0 κ)).trans h.hb) h.hC h.ω h.hm h.hδ h.run
theorem Full.bound {ν : Num} {U : ∀ κ, Use (𝒯 κ) pl ν.Γ ν.β} {Θ bad : ∀ κ, (U κ).M.U → Prop} (h : Full π ν U Θ bad) :
    ∑ κ, π κ * (U κ).inst.p (Θ κ) ≤ ν.bound (Fintype.card Y) :=
  h.toRest.bound π0 π1 (fun κ => (h.ok κ).inst) fun κ => (h.ok κ).F1
/-- Pr[Win] ≤ Pr[Short] + κ + Σ of any bounds on the events e i of the final state. -/
theorem top0 {Γ : ℕ} {β : Bg} {ϵ Sh : ℝ} (S : ∀ κ, Seal (𝒯 κ) pl Γ β) (hS : ∀ κ, (S κ).Ok ϵ)
    {ι : Type} (s : Finset ι) (e : ι → Key → B2 W X Y Pt (Vl K k Rs) → Prop) (p : ι → ℝ)
    (h : ∀ i ∈ s, ∑ κ, π κ * ‖pj (e i κ) (𝒯 κ).comp.φ‖ ^ 2 ≤ p i) (win : Key → W → (Pt → Vl K k Rs) → Prop)
    (wa : ∀ κ w g, win κ w g → (S κ).acc w g) (short : Key → B2 W X Y Pt (Vl K k Rs) → Prop)
    (hs : ∑ κ, π κ * ‖pj (short κ) (𝒯 κ).comp.φ‖ ^ 2 ≤ Sh)
    (force : ∀ κ b, win κ b.1.1 b.2 → (S κ).Pi b → ¬ short κ b → ∃ i ∈ s, e i κ b) :
    ∑ κ, π κ * (𝒯 κ).Pr (win κ) ≤ Sh + kap β Γ (Fintype.card Y) ϵ + ∑ i ∈ s, p i := by
  have a := sum_le_sum fun κ (_ : κ ∈ univ) => mul_le_mul_of_nonneg_left ((split (𝒯 := 𝒯 κ) s (win κ) (S κ).acc (wa κ)
    (fun b => Cons pl ((S κ).log b.1.1) b.1.2 ∧ (S κ).good b) (short κ) (fun i => e i κ)
    fun b x y => force κ b x ⟨wa _ _ _ x, y⟩).trans (add_le_add (add_le_add le_rfl (hS κ).kappa) le_rfl)) (π0 κ)
  simp only [mul_add, sum_add_distrib, ← sum_mul, π1, one_mul, mul_sum s] at a
  rw [sum_comm] at a
  exact a.trans (add_le_add (add_le_add hs le_rfl) (sum_le_sum h))
theorem top {Γ : ℕ} {β : Bg} {ϵ Sh : ℝ} (S : ∀ κ, Seal (𝒯 κ) pl Γ β) (hS : ∀ κ, (S κ).Ok ϵ)
    {ι : Type} (s : Finset ι) (ν : ι → Num) (U : ∀ i κ, Use (𝒯 κ) pl (ν i).Γ (ν i).β)
    (Θ bad : ∀ i κ, (U i κ).M.U → Prop) (h : ∀ i ∈ s, Full π (ν i) (U i) (Θ i) (bad i))
    (win : Key → W → (Pt → Vl K k Rs) → Prop)
    (wa : ∀ κ w g, win κ w g → (S κ).acc w g) (short : Key → B2 W X Y Pt (Vl K k Rs) → Prop)
    (hs : ∑ κ, π κ * ‖pj (short κ) (𝒯 κ).comp.φ‖ ^ 2 ≤ Sh)
    (force : ∀ κ b, win κ b.1.1 b.2 → (S κ).Pi b → ¬ short κ b → ∃ i ∈ s, ∃ u, Θ i κ u ∧ (U i κ).M.occ u b) :
    ∑ κ, π κ * (𝒯 κ).Pr (win κ) ≤ Sh + kap β Γ (Fintype.card Y) ϵ + ∑ i ∈ s, (ν i).bound (Fintype.card Y) :=
  top0 π0 π1 S hS s (fun i κ b => ∃ u, Θ i κ u ∧ (U i κ).M.occ u b) _ (fun i hi => (h i hi).bound π0 π1) win wa short hs
    force

end QueryEngine
