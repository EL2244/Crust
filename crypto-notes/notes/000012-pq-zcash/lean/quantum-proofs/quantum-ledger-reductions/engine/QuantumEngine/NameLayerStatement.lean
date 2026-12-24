import QuantumEngine.NameLayerReadings
import QuantumEngine.RunToHashGames
/-! The whole statement for programs with name layers. -/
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
/-- res, with ρ = 16ΓQ² for any reading or 40Λσ² for readings that list their answers. -/
def Bg.resW (β : Bg) (ρ : ℝ) (N : ℕ) : ℝ := ρ * (min 1 (2 * √β.p + β.p) * β.Q) / N
section use
variable {𝒯 : Wide W X Y Pt (Vl K k Rs)}
/-- An event of accepted real runs that, on Π and off Short, forces one of the events e i. -/
theorem splitW {ι : Type} (s : Finset ι) (win acc : W → (Pt → Vl K k Rs) → Prop) (wa : ∀ w g, win w g → acc w g)
    (P short : B2 W X Y Pt (Vl K k Rs) → Prop) (e : ι → B2 W X Y Pt (Vl K k Rs) → Prop)
    (force : ∀ b, win b.1.1 b.2 → P b → ¬ short b → ∃ i ∈ s, e i b) :
    𝒯.Pr win ≤ ‖pj short 𝒯.comp.φ‖ ^ 2 + (𝒯.Pr acc - ‖pj (fun b => acc b.1.1 b.2 ∧ P b) 𝒯.comp.φ‖ ^ 2)
      + ∑ i ∈ s, ‖pj (e i) 𝒯.comp.φ‖ ^ 2 := by
  have a : 𝒯.Pr acc - ‖pj (fun b => acc b.1.1 b.2 ∧ P b) 𝒯.comp.φ‖ ^ 2
      = ‖pj (fun b => acc b.1.1 b.2 ∧ ¬ P b) 𝒯.comp.φ‖ ^ 2 := by
    rw [← 𝒯.comp_pr]
    simp only [← (pj_proj _).ev_eq]
    rw [pj_split _ P, ev_add, add_sub_cancel_left]
  rw [a, ← 𝒯.comp_pr]
  refine (pj_le_or (fun b h => ?_) _).trans (add_le_add (pj_le_or (fun b h => h) _) (pj_le_sumS s e _ fun b h => h))
  by_contra c
  push Not at c
  obtain ⟨i, hi, k⟩ := force b h (c.1.2 (wa _ _ h)) c.1.1
  exact c.2 i hi k

variable (pl : X → Pl) (Γ : ℕ) (β : Bg)
variable (𝒯) in
/-- One use of the engine on the program 𝒯: flags, data, a reading, the payment points, τ, a character, and
whether words are read. -/
structure UseW where
  f : 𝒯.Fl β.d
  M : Data (sig2 W X Y Pt K Rs k)
  R : Reading pl Y Pt (Vl K k Rs) M.Lab Γ
  𝒵 : Finset Pt
  ψ : AddChar K ℂ
  τ : M.Lab → ℕ → ℝ
  o : Prop
variable {pl Γ β} (U : UseW 𝒯 pl Γ β)
def UseW.std : Std U.M := ⟨_, LayerBudget.fw U.f.flags β.hr β.hg, U.ψ, U.τ, U.o⟩
def UseW.inst : Inst (sig2 W X Y Pt K Rs k) := ⟨U.M, U.std.ops, 𝒯.comp.φ⟩
structure UseW.Ok (ρ e cb η : ℝ) (cm : ℕ → ℝ) (Φ : FPar) (r n t lb : ℕ) : Prop where
  hyp : U.M.Hyp r n t lb
  lab : U.R.val = U.M.lab
  pay : ∀ z a, U.M.shows z a → z ∈ U.𝒵
  bud : U.f.Bud U.𝒵 β.q β.qc β.Q
  shown : ∀ a, ((univ.filter fun z => U.M.shows z a).card : ℝ) ≤ β.rb
  res : U.R.Res 𝒯 ρ
  zero : ∃ ok0 : Finset (Vl K k Rs), (∀ Z i, U.M.ok Z i ⊆ ok0) ∧ (ok0.card : ℝ) ≤ β.p * Fintype.card (Vl K k Rs)
  τ0 : ∀ Z i, 0 < U.τ Z i
  ε0 : ∀ Z i, 0 ≤ U.M.eps Z i
  e0 : 0 ≤ e
  e : ∀ Z i, U.std.ops.c Z i * (U.τ Z i * dens (U.M.ok Z) i) ≤ e
  cm0 : ∀ i, 0 < cm i
  cm1 : ∀ Z i, U.std.ops.c Z i ≤ cm i
  cb : ∀ i, cm i ≤ cb
  read : U.o → U.ψ ≠ 1 ∧ 3 ≤ Fintype.card K ∧ (∀ Z a a' x, (a, x) ∈ U.M.ok Z 0 → (a', x) ∈ U.M.ok Z 0) ∧ U.M.SY ∧
    0.03 + 2 / (Fintype.card K - 2) ≤ η
  none : ¬ U.o → ∀ u, U.M.valid u = ∅
  η0 : 0 ≤ η
  fit : U.std.ops.Fit Φ cm r t
variable {U} {ρ e cb η : ℝ} {cm : ℕ → ℝ} {Φ : FPar} {r n t lb : ℕ} (o : U.Ok ρ e cb η cm Φ r n t lb)
include o
theorem UseW.Ok.std : U.std.Hyp e cm :=
  ⟨LayerBudget.fw_diag _ β.hr β.hg, o.τ0, o.ε0, o.e0, o.e, o.cm0, o.cm1, fun c => ⟨(o.read c).1, (o.read c).2.1, (o.read c).2.2.1,
    (o.read c).2.2.2.1⟩, o.none⟩
theorem UseW.Ok.inst : U.inst.Ok cm Φ r n t lb η :=
  ⟨o.hyp, o.std.ok o.hyp, o.fit, 𝒯.comp.φ_norm, by
    show (if U.o then _ else _) ≤ _
    split_ifs with c; exacts [(o.read c).2.2.2.2, o.η0], o.std.sy⟩
theorem UseW.Ok.F1 : U.inst.P.F1 U.inst.φ
    ≤ 1.03 * (β.Lam ^ 2 * e + cb * β.resW ρ (Fintype.card Y)) := by
  obtain ⟨ok0, h0, hp⟩ := o.zero
  obtain ⟨c, Λ, el, hc⟩ := o.res.labels
  have a := Std.Hyp.F1 (σ := sig2 W X Y Pt K Rs k) (𝒜 := 𝒯.comp) U.f.flags β.hr β.hg (S := U.std) o.std o.hyp o.cb Λ (el.trans o.lab) o.bud.bud β.hq o.pay
    o.shown ok0 h0 β.p0 hp
  refine a.trans ?_
  have c0 : 0 ≤ cb := (o.cm0 0).le.trans (o.cb 0)
  have p := β.p0
  rw [Bg.Lam, Bg.resW, ← div_mul_eq_mul_div]
  gcongr
end use
/-- The block proofs: flags, the reading Pf, rounds, bad sets, the validator's log and verdict, and the clause
good (the reader gives bodies that pass Check and Tie). -/
structure SealW (𝒯 : Wide W X Y Pt (Vl K k Rs)) (pl : X → Pl) (Γ : ℕ) (β : Bg) where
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
attribute [instance] SealW.fL
namespace SealW
variable {𝒯 : Wide W X Y Pt (Vl K k Rs)} {pl : X → Pl} {Γ : ℕ} {β : Bg} (S : SealW 𝒯 pl Γ β)
structure Ok (ρ s ϵ : ℝ) : Prop where
  ϵ0 : 0 ≤ ϵ
  res : S.R.Res 𝒯 ρ
  steps : 𝒯.σ ^ 2 * 𝒯.tot 𝒯.q ≤ s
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
end SealW
/-- κ. -/
def kapW (β : Bg) (ρ s : ℝ) (N : ℕ) (ϵ : ℝ) : ℝ := (β.Lam * √ϵ + √(β.resW ρ N)) ^ 2 + (2 * β.Qn + 16 * s) / N
theorem SealW.Ok.kappa {𝒯 : Wide W X Y Pt (Vl K k Rs)} {pl : X → Pl} {Γ : ℕ} {β : Bg} {S : SealW 𝒯 pl Γ β} {ρ s ϵ : ℝ}
    (o : S.Ok ρ s ϵ) : 𝒯.Pr S.acc - ‖pj S.Pi 𝒯.comp.φ‖ ^ 2 ≤ kapW β ρ s (Fintype.card Y) ϵ := by
  refine (kappaW S.R S.f o.res β.hr β.hg o.ϵ0 o.bud β.hq S.shows o.shown S.ok0 o.ne β.p0 o.zero S.Bad o.sub o.dens S.log
    (k := β.Qn) (fun w => by exact_mod_cast o.len w) o.tr S.acc S.good o.RB).trans ?_
  have a := o.steps
  have p := β.p0
  have g := β.hg
  rw [kapW, Bg.Lam, Bg.resW, mul_assoc 16]
  gcongr

def Num.boundW (ν : Num) (ρ : ℝ) (N : ℕ) : ℝ := ν.from (1.03 * (ν.β.Lam ^ 2 * ν.e + ν.cb * ν.β.resW ρ N))
variable (π : Key → ℝ)
variable {𝒯 : Key → Wide W X Y Pt (Vl K k Rs)} {pl : X → Pl}
structure FullW (ν : Num) (ρ : ℝ) (U : ∀ κ, UseW (𝒯 κ) pl ν.Γ ν.β) (Θ bad : ∀ κ, (U κ).M.U → Prop) : Prop
    extends Rest π ν (fun κ => (U κ).inst) Θ bad where
  ok : ∀ κ, (U κ).Ok ρ ν.e ν.cb ν.η ν.cm ν.Φ ν.r ν.n ν.t ν.lb
variable {π} (π0 : ∀ κ, 0 ≤ π κ) (π1 : ∑ κ, π κ = 1)
include π0 π1
theorem FullW.bound {ν : Num} {ρ : ℝ} {U : ∀ κ, UseW (𝒯 κ) pl ν.Γ ν.β} {Θ bad : ∀ κ, (U κ).M.U → Prop} (h : FullW π ν ρ U Θ bad) :
    ∑ κ, π κ * (U κ).inst.p (Θ κ) ≤ ν.boundW ρ (Fintype.card Y) :=
  h.toRest.bound π0 π1 (fun κ => (h.ok κ).inst) fun κ => (h.ok κ).F1
/-- Pr[Win] ≤ Pr[Short] + κ + Σ of any bounds on the events e i of the final state. -/
theorem top0W {Γ : ℕ} {β : Bg} {ρ s' ϵ Sh : ℝ} (S : ∀ κ, SealW (𝒯 κ) pl Γ β) (hS : ∀ κ, (S κ).Ok ρ s' ϵ)
    {ι : Type} (s : Finset ι) (e : ι → Key → B2 W X Y Pt (Vl K k Rs) → Prop) (p : ι → ℝ)
    (h : ∀ i ∈ s, ∑ κ, π κ * ‖pj (e i κ) (𝒯 κ).comp.φ‖ ^ 2 ≤ p i) (win : Key → W → (Pt → Vl K k Rs) → Prop)
    (wa : ∀ κ w g, win κ w g → (S κ).acc w g) (short : Key → B2 W X Y Pt (Vl K k Rs) → Prop)
    (hs : ∑ κ, π κ * ‖pj (short κ) (𝒯 κ).comp.φ‖ ^ 2 ≤ Sh)
    (force : ∀ κ b, win κ b.1.1 b.2 → (S κ).Pi b → ¬ short κ b → ∃ i ∈ s, e i κ b) :
    ∑ κ, π κ * (𝒯 κ).Pr (win κ) ≤ Sh + kapW β ρ s' (Fintype.card Y) ϵ + ∑ i ∈ s, p i := by
  have a := sum_le_sum fun κ (_ : κ ∈ univ) => mul_le_mul_of_nonneg_left ((splitW (𝒯 := 𝒯 κ) s (win κ) (S κ).acc (wa κ)
    (fun b => Cons pl ((S κ).log b.1.1) b.1.2 ∧ (S κ).good b) (short κ) (fun i => e i κ)
    fun b x y => force κ b x ⟨wa _ _ _ x, y⟩).trans (add_le_add (add_le_add le_rfl (hS κ).kappa) le_rfl)) (π0 κ)
  simp only [mul_add, sum_add_distrib, ← sum_mul, π1, one_mul, mul_sum s] at a
  rw [sum_comm] at a
  exact a.trans (add_le_add (add_le_add hs le_rfl) (sum_le_sum h))
theorem topW {Γ : ℕ} {β : Bg} {ρ s' ϵ Sh : ℝ} (S : ∀ κ, SealW (𝒯 κ) pl Γ β) (hS : ∀ κ, (S κ).Ok ρ s' ϵ)
    {ι : Type} (s : Finset ι) (ν : ι → Num) (ρ' : ι → ℝ) (U : ∀ i κ, UseW (𝒯 κ) pl (ν i).Γ (ν i).β)
    (Θ bad : ∀ i κ, (U i κ).M.U → Prop) (h : ∀ i ∈ s, FullW π (ν i) (ρ' i) (U i) (Θ i) (bad i))
    (win : Key → W → (Pt → Vl K k Rs) → Prop)
    (wa : ∀ κ w g, win κ w g → (S κ).acc w g) (short : Key → B2 W X Y Pt (Vl K k Rs) → Prop)
    (hs : ∑ κ, π κ * ‖pj (short κ) (𝒯 κ).comp.φ‖ ^ 2 ≤ Sh)
    (force : ∀ κ b, win κ b.1.1 b.2 → (S κ).Pi b → ¬ short κ b → ∃ i ∈ s, ∃ u, Θ i κ u ∧ (U i κ).M.occ u b) :
    ∑ κ, π κ * (𝒯 κ).Pr (win κ) ≤ Sh + kapW β ρ s' (Fintype.card Y) ϵ + ∑ i ∈ s, (ν i).boundW (ρ' i) (Fintype.card Y) :=
  top0W π0 π1 S hS s (fun i κ b => ∃ u, Θ i κ u ∧ (U i κ).M.occ u b) _ (fun i hi => (h i hi).bound π0 π1) win wa short hs
    force

end QueryEngine
