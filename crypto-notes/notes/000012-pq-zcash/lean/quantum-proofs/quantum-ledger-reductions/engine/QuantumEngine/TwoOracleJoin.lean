import QuantumEngine.ModelKeyMean
import QuantumEngine.HistoryReading
/-! The join with the two-oracle model; parameters; validity of all programs. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding
noncomputable section
namespace QueryEngine

open Classical
/-- A budget for one oracle: d quantum layers that ask q points, qc classical queries, Q queries in all, Qn name
queries (steps), rb points shown, the weight g of a frame, and the density p of the common zero bits. -/
structure Bg where
  (d q qc Q Qn : ℕ)
  (rb g p : ℝ)
  hr : 0 < qc + rb
  hg : 0 < g
  hq : q ≤ d * g ^ 2
  p0 : 0 ≤ p
/-- Λ and res.  g = 1, d = q gives 2q + √(q_c + R); g = √(q/d) gives 2√(dq) + √(q_c + R). -/
def Bg.Lam (β : Bg) : ℝ := 2 * β.d * β.g + √(β.qc + β.rb)
def Bg.res (β : Bg) (Γ N : ℕ) : ℝ := 16 * Γ * β.Qn ^ 2 * (min 1 (2 * √β.p + β.p) * β.Q) / N
section two
variable (W X Y Pt K Rs : Type) (k : ℕ) [Fintype W] [Fintype X] [DecidableEq X] [Fintype Y] [Fintype Pt] [DecidableEq Pt]
  [Fintype K] [Field K] [CharP K 2] [DecidableEq K] [Fintype Rs] [DecidableEq Rs]
/-- The space of the two-oracle model: A = W × D. -/
abbrev sig2 : Sig := { A := W × DB X Y, Pt := Pt, K := K, Rs := Rs, k := k }
variable {W X Y Pt K Rs k} [DecidableEq Y] [Nonempty Y] [LinearOrder X] [Nonempty Rs] {𝒯 : Two W X Y Pt (Vl K k Rs)}
/-- An event of accepted real runs that, on Π and off Short, forces one of the events ev i. -/
theorem split {ι : Type} (s : Finset ι) (win acc : W → (Pt → Vl K k Rs) → Prop) (wa : ∀ w g, win w g → acc w g)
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

variable {Pl : Type} (pl : X → Pl) (Γ : ℕ) (β : Bg)
variable (𝒯) in
/-- One use of the engine on the program 𝒯: flags, data, a reading, the payment points, τ, a character, and
whether words are read. -/
structure Use where
  f : 𝒯.Fl β.d
  M : Data (sig2 W X Y Pt K Rs k)
  R : Reading pl Y Pt (Vl K k Rs) M.Lab Γ
  𝒵 : Finset Pt
  ψ : AddChar K ℂ
  τ : M.Lab → ℕ → ℝ
  o : Prop
variable {pl Γ β} (U : Use 𝒯 pl Γ β)
def Use.std : Std U.M := ⟨_, LayerBudget.fw U.f.flags β.hr β.hg, U.ψ, U.τ, U.o⟩
def Use.inst : Inst (sig2 W X Y Pt K Rs k) := ⟨U.M, U.std.ops, 𝒯.comp.φ⟩
structure Use.Ok (e cb η : ℝ) (cm : ℕ → ℝ) (Φ : FPar) (r n t lb : ℕ) : Prop where
  hyp : U.M.Hyp r n t lb
  lab : U.R.val = U.M.lab
  pay : ∀ z a, U.M.shows z a → z ∈ U.𝒵
  bud : U.f.Bud U.𝒵 β.q β.qc β.Q
  shown : ∀ a, ((univ.filter fun z => U.M.shows z a).card : ℝ) ≤ β.rb
  steps : 𝒯.q ≤ β.Qn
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
variable {U} {e cb η : ℝ} {cm : ℕ → ℝ} {Φ : FPar} {r n t lb : ℕ} (o : U.Ok e cb η cm Φ r n t lb)
include o
theorem Use.Ok.std : U.std.Hyp e cm :=
  ⟨LayerBudget.fw_diag _ β.hr β.hg, o.τ0, o.ε0, o.e0, o.e, o.cm0, o.cm1, fun c => ⟨(o.read c).1, (o.read c).2.1, (o.read c).2.2.1,
    (o.read c).2.2.2.1⟩, o.none⟩
theorem Use.Ok.inst : U.inst.Ok cm Φ r n t lb η :=
  ⟨o.hyp, o.std.ok o.hyp, o.fit, 𝒯.comp.φ_norm, by
    show (if U.o then _ else _) ≤ _
    split_ifs with c; exacts [(o.read c).2.2.2.2, o.η0], o.std.sy⟩
theorem Use.Ok.F1 : U.inst.P.F1 U.inst.φ
    ≤ 1.03 * (β.Lam ^ 2 * e + cb * β.res Γ (Fintype.card Y)) := by
  obtain ⟨ok0, h0, hp⟩ := o.zero
  have a := Std.Hyp.F1 (σ := sig2 W X Y Pt K Rs k) (𝒜 := 𝒯.comp) U.f.flags β.hr β.hg (S := U.std) o.std o.hyp o.cb (U.R.labels 𝒯) o.lab o.bud.bud β.hq o.pay
    o.shown ok0 h0 β.p0 hp
  rw [res_eq _ _ _ (Nat.cast_nonneg _), div_mul_eq_mul_div] at a
  refine a.trans ?_
  have c0 : 0 ≤ cb := (o.cm0 0).le.trans (o.cb 0)
  have a : (𝒯.comp.q : ℝ) ≤ β.Qn := by exact_mod_cast o.steps
  have p := β.p0
  rw [Bg.Lam, Bg.res]
  gcongr
end two

variable {σ : Sig}
/-- Two choices of τ. -/
theorem tau_flat {M : Data σ} (S : Std M) (no : ¬ S.o) {τ0 εh : ℝ} (hτ : 0 < τ0) (ne : ∀ Z i, (M.ok Z i).Nonempty)
    (hε : ∀ Z i, M.eps Z i * dens (M.ok Z) i ≤ εh) (e : ∀ Z i, S.τ Z i = τ0 / dens (M.ok Z) i) (Z : M.Lab) (i : ℕ) :
    0 < S.τ Z i ∧ S.ops.c Z i * (S.τ Z i * dens (M.ok Z) i) ≤ εh + τ0 ∧ S.ops.c Z i ≤ 1 + εh / τ0 := by
  have d : 0 < dens (M.ok Z) i := QuantumRewinding.dens_pos (ok := fun _ : Unit => M.ok Z i) (z := ()) (ne Z i)
  have c : S.ops.c Z i ≤ 1 + εh / τ0 := by
    simp only [Std.ops, if_neg no, ite_self, add_zero, e, div_div_eq_mul_div]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right (hε Z i) hτ.le)
  refine ⟨e Z i ▸ div_pos hτ d, ?_, c⟩
  rw [e, div_mul_cancel₀ _ d.ne']
  exact (mul_le_mul_of_nonneg_right c hτ.le).trans_eq (by field_simp; ring)
theorem tau_round {M : Data σ} (S : Std M) {e : ℝ} (ne : ∀ Z i, (M.ok Z i).Nonempty)
    (hε : ∀ Z i, M.eps Z i * dens (M.ok Z) i < e)
    (t : ∀ Z i, S.τ Z i = (e / dens (M.ok Z) i - M.eps Z i) / (1 + if i = 0 then S.ops.x else 0)) (Z : M.Lab) (i : ℕ) :
    0 < S.τ Z i ∧ S.ops.c Z i * (S.τ Z i * dens (M.ok Z) i) = e := by
  have d : 0 < dens (M.ok Z) i := QuantumRewinding.dens_pos (ok := fun _ : Unit => M.ok Z i) (z := ()) (ne Z i)
  have x : 0 < 1 + if i = 0 then S.ops.x else 0 := by simp only [Std.ops]; split_ifs <;> norm_num
  have p : 0 < S.τ Z i := t Z i ▸ div_pos (sub_pos.2 ((lt_div_iff₀ d).2 (hε Z i))) x
  refine ⟨p, ?_⟩
  have k := t Z i
  rw [eq_div_iff x.ne', eq_sub_iff_add_eq, eq_div_iff d.ne'] at k
  rw [← k, show S.ops.c Z i = 1 + M.eps Z i / S.τ Z i + if i = 0 then S.ops.x else 0 from rfl]
  field_simp; ring
theorem fit_ex {M : Data σ} (P : Ops M) {cm : ℕ → ℝ} (o : P.Ok cm) (r : ℕ) {t : ℕ} {ζ : ℝ} (ζ0 : 0 < ζ) (ζ1 : ζ ≤ 1)
    (t1 : 1 ≤ t) (tl : t ≤ Fintype.card M.Pl) : ∃ Φ : FPar, P.Fit Φ cm r t ∧ Φ.ν = P.x + ∑ i ∈ range r, cm i ∧ Φ.ζ = ζ ∧
      Φ.N = Fintype.card M.Pl ∧ Φ.N' = t ∧ Φ.J = ⌈Real.logb (5 / 4) (2 * t / ζ)⌉₊ := by
  obtain ⟨n, C, p⟩ := fillPar_ex (ν := P.x + ∑ i ∈ range r, cm i) (N := Fintype.card M.Pl) (N' := t)
    (add_nonneg o.x0 (sum_nonneg fun i _ => (o.cm0 i).le)) ζ0 ζ1 (by exact_mod_cast t1) (by exact_mod_cast tl)
  exact ⟨⟨_, _, _, _, _, n, C⟩, ⟨p, le_rfl, le_rfl, le_rfl⟩, rfl, rfl, rfl, rfl, rfl⟩
namespace Inst
variable {I : Inst σ} {cm : ℕ → ℝ} {Φ : FPar} {r n t lb : ℕ} {η : ℝ} (o : I.Ok cm Φ r n t lb η)
include o
theorem Ok.after {p₀ : Prog ℂ σ.Hs I.M.U} (w : ∀ c, p₀.wt c ≤ ‖c‖ ^ 2) :
    (∀ j l, ((I.P.eng Φ I.φ).game p₀ j l).Valid I.M.h) ∧ ∀ c, ((I.P.eng Φ I.φ).find p₀).wt c ≤ ‖c‖ ^ 2 :=
  ⟨Eng.game_valid (o.ops.eng I.φ o.hyp o.fit) w, fun c => (Eng.find_wt (o.ops.eng I.φ o.hyp o.fit) c).trans (w c)⟩
theorem Ok.starts (n0 : 0 < n) (r0 : 0 < r) {Q : EP} (hQ : Q.Hyp) (hν : Q.ν = Φ.ν) (c : ℂ) :
    (I.amp Φ Q n).wt c ≤ ‖c‖ ^ 2 ∧ (I.once Φ Q n).wt c ≤ ‖c‖ ^ 2 :=
  have n1 : (0 : ℝ) < n := by exact_mod_cast n0
  ⟨Eng.prior_wt hQ (hν ▸ o.ν_pos r0) (hν ▸ o.ops.eng I.φ o.hyp o.fit) n1 o.wt c,
    Eng.prior1_wt hQ (hν ▸ o.ν_pos r0) (hν ▸ o.ops.eng I.φ o.hyp o.fit) n1 o.wt c⟩
end Inst

end QueryEngine
