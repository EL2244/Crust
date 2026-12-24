import QuantumEngine.OneEnergyModel
import QuantumEngine.PeekUnderAmp
import QuantumEngine.RealisationIndependence
/-! The theorem for the flat energy (Section S4), averaged over the hash's key and applied to the two-oracle model, with a choice of parameters. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding hiding Flags
noncomputable section
namespace QueryEngine

open Classical
set_option synthInstance.maxSize 1024
attribute [local irreducible] Nest.prj Nest.H Nest.J Nest.j Nest.form
variable {σ : Sig} {Key : Type} [Fintype Key]
/-- The numbers: bounds on advantages (Cd, Ch entry; Cf Fill; Xc Find), δ_W = Xb, 𝐄 ν x_Θ ≤ xT. -/
structure NumU where
  (r n t lb : ℕ)
  cm : ℕ → ℝ
  P : UP
  Q : EU
  (Cd Ch Cf Xc Xb xT : ℝ)
namespace NumU
variable (ν : NumU)
/-- 𝐄Γ'/e, given the bound B. -/
def main (B : ℝ) : ℝ := (1.002 * (B + ν.n * ∑ i ∈ range ν.r, ν.cm i * (ν.Cd + i * ν.Ch)) + ν.xT) / ν.Q.e
def hash : ℝ := 1.63 * (ν.P.J * (ν.lb * ν.Cf)) + ν.Xc
def a (y : ℝ) : ℝ := (4 * ν.Q.m ^ 2 - 1) / (3 * y)
/-- p_h = (Hash + C b y (δ_W + δ))/(c₀ W₀). -/
def ph (y : ℝ) : ℝ := (ν.hash + ν.Q.C * (ν.a y * y) * (ν.Xb + ν.Q.δ))
  / (ν.Q.c0 ν.P ν.t * (1 - (1 - ν.a y * (1 - 1.1 * ν.a y)) ^ ν.Q.C))
end NumU
structure RestU (π : Key → ℝ) (ν : NumU) (I : Key → One σ) (Θ bad : ∀ κ, (I κ).M.U → Prop)
    (p₀ : ∀ κ, Prog ℂ ((I κ).Big ν.r) (I κ).M.U) : Prop where
  ok : ∀ κ, (I κ).Ok ν.r ν.n ν.t ν.lb ν.cm ν.P
  lam : ∀ κ, (I κ).lam = ν.Q.lam
  W : ∀ κ u, pj ((I κ).M.occ u) (I κ).φ ≠ 0 → ¬ bad κ u → (I κ).M.W u
  hb : ∑ κ, π κ * ((I κ).inst.b (bad κ) / ν.n) ≤ ν.Xb
  n0 : 0 < ν.n
  par : ν.Q.Hyp ν.P
  δ1 : ν.Q.δ < 1
  c0 : 0 < ν.Q.c0 ν.P ν.t
  hx : ∑ κ, π κ * ((I κ).ν * (I κ).xT (Θ κ)) ≤ ν.xT
  entry : AdvIn π (fun κ => (I κ).inst) ν.cm ν.r ν.n ν.Cd ν.Ch
  fill : |∑ κ, π κ * (grid ν.P.J ν.lb (((I κ).eng ν.r).gameV ν.P (p₀ κ))).diff 1| ≤ ν.Cf
  find : ∑ κ, π κ * (((I κ).eng ν.r).findV ν.P (p₀ κ)).pr
    (fun o => (I κ).M.CoT o.1 o.2.1 o.2.2 ∨ (I κ).M.CoB o.1 o.2.1 o.2.2) 1 ≤ ν.Xc
/-- Γ'. -/
def One.Gam (I : One σ) (Θ : I.M.U → Prop) : ℝ := 1.002 * I.inst.P.Gam I.φ + I.ν * I.xT Θ
theorem One.fit {r t : ℕ} {cm : ℕ → ℝ} {P : UP} (c : ∀ i, 0 < cm i) (h : P.Hyp) :
    ∃ Φ : FPar, ∀ (I : One σ) n lb, I.Ok r n t lb cm P → I.inst.Ok cm Φ r n t lb 1 := by
  have t0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  obtain ⟨n, C, p⟩ := fillPar_ex (ν := ∑ i ∈ range r, cm i) (ζ := 1) (N := P.ℓ + t + 1) (N' := t + 1)
    (sum_nonneg fun i _ => (c i).le) one_pos le_rfl (by linarith) (by linarith [h.ℓ1])
  exact ⟨⟨_, _, _, _, _, n, C⟩, fun I _ _ o => ⟨o.hyp, o.ops, ⟨p, (zero_add _).le, o.places.trans (by
    show _ ≤ P.ℓ + t + 1; linarith), by show _ ≤ (t : ℝ) + 1; linarith⟩, o.unit, le_rfl, o.sy⟩⟩
theorem One.Ok.xT0 {I : One σ} {r n t lb cm P} (o : I.Ok r n t lb cm P) (Θ : I.M.U → Prop) : 0 ≤ I.xT Θ :=
  sum_nonneg fun u _ => by split_ifs; exacts [(o.nest u).pos.nonneg _, le_rfl]
theorem One.Ok.Gam0 {I : One σ} {r n t lb cm P} (o : I.Ok r n t lb cm P) (Θ : I.M.U → Prop) : 0 ≤ I.Gam Θ :=
  add_nonneg (mul_nonneg (by norm_num) (sum_nonneg fun u _ => (o.ops.Fs_pos u).nonneg _)) (mul_nonneg o.ν0.le (o.xT0 Θ))
theorem One.Ok.programs {I : One σ} {r n t lb cm P} (o : I.Ok r n t lb cm P) {Q : EU} (hQ : Q.Hyp P) (n0 : 0 < n) :
    ((I.inst.P.entryD cm r n).Valid I.M.hd ∧ (I.inst.P.entryH cm r n).Valid I.M.h) ∧
    ∀ p₀, p₀ = (I.eng r).priorV P Q n ∨ p₀ = (I.eng r).priorOneCopy P Q n →
      (grid P.J lb ((I.eng r).gameV P p₀)).Valid I.M.h ∧ ∀ c, ((I.eng r).findV P p₀).wt c ≤ ‖c‖ ^ 2 := by
  obtain ⟨Φ, f⟩ := One.fit (σ := σ) (r := r) (t := t) o.cm0 o.par
  have n1 : (0 : ℝ) < n := by exact_mod_cast n0
  refine ⟨(f _ _ _ o).entry_valid, fun p₀ e => ?_⟩
  have w : ∀ c, p₀.wt c ≤ ‖c‖ ^ 2 := by
    rcases e with rfl | rfl
    exacts [(o.eng.prior hQ n1 o.wt (by positivity) fun s => gain_le hQ.m0 s (o.eng.kept_le hQ n1 o.wt) _).1,
      (o.eng.prior1 hQ n1 o.wt).1]
  exact ⟨grid_valid (o.eng.valid w), fun c => (o.eng.find_wt c).trans (w c)⟩
theorem weightsU {ν ε lam x α G : ℝ} (ν0 : 0 < ν) (ε0 : 0 < ε) (l0 : 0 < lam) (hα : α = 1 + √(ν * ε / (1 + lam)))
    (hG : G = 1 + ν * ε / (α - 1) + x / α) : 1 < α ∧ α * (G + lam) / ν = (√ε + √((1 + lam) / ν)) ^ 2 + x / ν := by
  have a := Real.sqrt_pos.2 ν0
  have b := Real.sqrt_pos.2 ε0
  have c := Real.sqrt_pos.2 (show 0 < 1 + lam by linarith)
  rw [Real.sqrt_div (by positivity), Real.sqrt_mul ν0.le] at hα
  refine ⟨hα ▸ lt_add_of_pos_right _ (by positivity), ?_⟩
  rw [Real.sqrt_div (by linarith), show G + lam = √(1 + lam) ^ 2 + ν * ε / (α - 1) + x / α by
    rw [hG, Real.sq_sqrt (by linarith)]; ring, hα, add_sub_cancel_left]
  have a2 := Real.sq_sqrt ν0.le
  have b2 := Real.sq_sqrt ε0.le
  generalize √ν = s at *
  generalize √ε = u at *
  generalize √(1 + lam) = v at *
  subst a2 b2
  field_simp; ring
namespace RestU
variable {π : Key → ℝ} (π0 : ∀ k, 0 ≤ π k) (π1 : ∑ k, π k = 1) {ν : NumU} {I : Key → One σ} {Θ bad : ∀ κ, (I κ).M.U → Prop}
  {B : ℝ} (f1 : ∀ κ, (I κ).inst.P.F1 (I κ).φ ≤ B)
section any
variable {p₀ : ∀ κ, Prog ℂ ((I κ).Big ν.r) (I κ).M.U} (h : RestU π ν I Θ bad p₀)
include h
theorem n1 : (0 : ℝ) < ν.n := by exact_mod_cast h.n0
theorem cov (κ u) (ne : ((I κ).eng ν.r).ψ u ≠ 0) (d : ¬ bad κ u) : ((I κ).eng ν.r).Cover 0 u :=
  (h.ok κ).cover (h.W κ u ((h.ok κ).occurs ne) d)
theorem low (κ) (Θ' : (I κ).M.U → Prop) : (1 - ν.Q.δ) * ((I κ).inst.b Θ' - (I κ).Gam Θ' / ν.Q.e)
    ≤ ν.n * (1 + ν.Q.e / ν.Q.lam) * ‖((I κ).eng ν.r).keptV ν.P ν.Q ν.n‖ ^ 2 := by
  have k := (h.ok κ).eng.low h.par h.n1 Θ' _ fun u _ => h.lam κ ▸ (h.ok κ).start u
  have := h.n1; have := h.par.e0; have := h.par.lam
  rw [← mul_div_assoc, div_le_iff₀' (by positivity), (h.ok κ).b_eq] at k
  exact le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left (div_le_div_of_nonneg_right ((h.ok κ).gam _) h.par.e0.le) _)
    (sub_pos.2 h.δ1).le) k
include π0 π1
theorem mean {W : Key → ℝ} {cap : ℝ} (c0 : 0 ≤ cap) (a : ∀ κ, ν.Q.c0 ν.P ν.t * W κ
    ≤ ((I κ).eng ν.r).hashV ν.P (p₀ κ) ν.lb 1 + cap * (((I κ).eng ν.r).b (bad κ) / ν.n + ν.Q.δ)) :
    ν.Q.c0 ν.P ν.t * ∑ κ, π κ * W κ ≤ ν.hash + cap * (ν.Xb + ν.Q.δ) := by
  obtain ⟨b1, b2⟩ := mean_grid (J := ν.P.J) (lb := ν.lb) h.fill
  have c : ∑ κ, π κ * (((I κ).eng ν.r).findV ν.P (p₀ κ)).pr (fun o => ((I κ).eng ν.r).Co o.1 o.2.1 o.2.2) 1 ≤ ν.Xc := h.find
  have d := mul_le_mul_of_nonneg_left h.hb c0
  have k := sum_le_sum fun κ (_ : κ ∈ univ) => mul_le_mul_of_nonneg_left (a κ) (π0 κ)
  simp only [fun κ => (h.ok κ).b_eq, Eng.hashV, grid_diff, mul_add (π _), sum_add_distrib, mul_left_comm (π _), ← mul_sum,
    ← sum_mul, π1, one_mul] at k
  rw [NumU.hash]
  linarith
include f1
theorem main : (∑ κ, π κ * (I κ).Gam (Θ κ)) / ν.Q.e ≤ ν.main B := by
  obtain ⟨k0⟩ : Nonempty Key := by
    by_contra c; rw [not_nonempty_iff] at c; simp at π1
  obtain ⟨Φ, f⟩ := One.fit (σ := σ) (r := ν.r) (t := ν.t) (h.ok k0).cm0 (h.ok k0).par
  refine div_le_div_of_nonneg_right ?_ h.par.e0.le
  simp only [One.Gam, mul_add (π _), sum_add_distrib, mul_left_comm (π _) (1.002 : ℝ), ← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (gam_mean (fun κ => f _ _ _ (h.ok κ)) π0 π1 h.n0 f1 h.entry) (by norm_num)) h.hx
end any
include π0 π1
section amp
variable (h : RestU π ν I Θ bad fun κ => ((I κ).eng ν.r).priorV ν.P ν.Q ν.n) (hC : 1 ≤ ν.Q.C) {y : ℝ}
  (hy : ν.n * (1 + ν.Q.e / ν.Q.lam) ≤ y) (a1 : ν.a y ≤ 1 / 4)
include h hC hy a1
theorem core : ∑ κ, π κ * min 1 (y * ‖((I κ).eng ν.r).keptV ν.P ν.Q ν.n‖ ^ 2) ≤ ν.ph y := by
  have := h.n1; have := h.par.e0; have := h.par.lam
  have y0 : 0 < y := lt_of_lt_of_le (by positivity) hy
  have m1 : (1 : ℝ) ≤ ν.Q.m := by exact_mod_cast h.par.m0
  have a0 : 0 < ν.a y := div_pos (by nlinarith) (by positivity)
  have e : ν.a y * y = (4 * ν.Q.m ^ 2 - 1) / 3 := by rw [NumU.a]; field_simp
  have l := fun κ => (h.ok κ).eng.kept_le h.par h.n1 (h.ok κ).wt
  rw [NumU.ph, le_div_iff₀' (mul_pos h.c0 (sub_pos.2 (pow_lt_one₀ (by nlinarith) (by nlinarith) (by omega)))), mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ h.c0.le) (h.mean π0 π1 (by positivity) fun κ =>
    ((h.ok κ).eng.prior h.par h.n1 (h.ok κ).wt (by positivity) (gain_lin h.par.m0 (l κ) e _)).2 _ (h.cov κ))
  rw [mul_sum]
  refine sum_le_sum fun κ _ => ?_
  rw [mul_left_comm, (h.ok κ).eng.amp_wt h.par h.n1 (h.ok κ).wt]
  exact mul_le_mul_of_nonneg_left (gain_conc h.par.m0 (l κ) e _ (sq_nonneg _) y0 a1) (π0 κ)
omit π0 π1 hC a1 in
theorem key (κ) (Θ' : (I κ).M.U → Prop) : (I κ).inst.p Θ'
    ≤ (I κ).Gam Θ' / ν.Q.e + min 1 (y * ‖((I κ).eng ν.r).keptV ν.P ν.Q ν.n‖ ^ 2) / (1 - ν.Q.δ) := by
  have d0 : 0 ≤ ν.Q.δ := le_trans (by positivity) h.par.err
  have d1 := sub_pos.2 h.δ1
  rw [← sub_le_iff_le_add', le_div_iff₀' d1]
  have e0 := div_nonneg ((h.ok κ).Gam0 Θ') h.par.e0.le
  have p1 : (I κ).inst.p Θ' ≤ 1 := ((pj_proj _).le _).trans_eq (h.ok κ).unit
  have pb : (I κ).inst.p Θ' ≤ (I κ).inst.b Θ' := Ops.p_le (P := (I κ).inst.P) (Φ := ⟨0, 0, 0, 0, 0, 0, 0⟩) _ _
  exact le_min ((mul_le_mul_of_nonneg_left ((sub_le_self _ e0).trans p1) d1.le).trans (by linarith))
    ((mul_le_mul_of_nonneg_left (sub_le_sub_right pb _) d1.le).trans ((h.low κ _).trans
      (mul_le_mul_of_nonneg_right hy (sq_nonneg _))))
include f1
theorem bound : ∑ κ, π κ * (I κ).inst.p (Θ κ) ≤ ν.main B + ν.ph y / (1 - ν.Q.δ) := by
  refine le_trans ?_ (add_le_add (h.main π0 π1 f1) (div_le_div_of_nonneg_right (h.core π0 π1 hC hy a1) (sub_pos.2 h.δ1).le))
  rw [sum_div, sum_div, ← sum_add_distrib]
  refine sum_le_sum fun κ _ => ?_
  rw [mul_div_assoc, mul_div_assoc, ← mul_add]
  exact mul_le_mul_of_nonneg_left (h.key hy κ _) (π0 κ)
theorem hits (Θ' : ∀ κ, (I κ).M.U → Prop) (c : ∀ κ, (I κ).S.o) {νm b Xh : ℝ} (ν0 : 0 < νm) (t1 : ∀ κ, (I κ).ν ≤ νm)
    (hit : ∀ κ, (I κ).M.U × (Fin σ.k → σ.K) → Prop) (hh : ∀ κ u, Θ' κ u → ∀ Ω ∈ (I κ).M.valid u, hit κ (u, Ω)) {m : ℕ}
    (hm : 0 < m) (e : b = (4 * m ^ 2 - 1) / (3 * (νm * ν.n / ν.Q.e))) (b1 : b ≤ 1 / 4)
    (hX : ∑ κ, π κ * ((I κ).S.peekA ν.n (I κ).φ (hit κ) m).pr (hit κ) 1 ≤ Xh) :
    ∑ κ, π κ * (I κ).inst.p (Θ' κ) ≤ ν.main B + Xh / (b * (1 - 1.1 * b)) + ν.ph y / (1 - ν.Q.δ) := by
  have e0 := h.par.e0
  have n1 := h.n1
  have l0 := h.par.lam
  have d1 := sub_pos.2 h.δ1
  have y0 : 0 < y := lt_of_lt_of_le (by positivity) hy
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have a0 : 0 < b := e ▸ div_pos (by nlinarith) (by positivity)
  have b0 : 0 < b * (1 - 1.1 * b) := mul_pos a0 (by linarith)
  refine le_trans ?_ (add_le_add (add_le_add (h.main π0 π1 f1) (div_le_div_of_nonneg_right hX b0.le))
    (div_le_div_of_nonneg_right (h.core π0 π1 hC hy a1) d1.le))
  rw [sum_div, sum_div, sum_div, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun κ _ => ?_
  rw [mul_div_assoc, mul_div_assoc, mul_div_assoc, ← mul_add, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (π0 κ)
  have o := h.ok κ
  have s := (le_div_iff₀' b0).2 ((Std.peekA_spec (hit κ) o.diag (o.read (c κ)).1 o.hyp o.unit hm).2 b _ (by positivity) e b1)
  rcases min_le_iff.1 s with s | s
  · exact (((pj_proj _).le _).trans_eq o.unit).trans (le_add_of_le_of_nonneg (le_add_of_nonneg_of_le
      (div_nonneg (o.Gam0 _) e0.le) s) (by positivity))
  · refine (h.key hy κ _).trans (add_le_add (le_trans ?_ (add_le_add le_rfl s)) le_rfl)
    rw [div_mul_eq_mul_div, ← add_div, mul_assoc]
    exact div_le_div_of_nonneg_right (add_le_add (le_add_of_nonneg_right (mul_nonneg o.ν0.le (o.xT0 _)))
      (mul_le_mul (t1 κ) (o.xT_le (c κ) h.n0 _ _ (hh κ)) (o.xT0 _) ν0.le)) e0.le
theorem fixed [Unique Key] (small : ν.ph y < 1) : (I default).inst.b (Θ default)
    ≤ ν.main B + ν.n * (1 + ν.Q.e / ν.Q.lam) * ν.ph y / y / (1 - ν.Q.δ) := by
  have b := h.core π0 π1 hC hy a1
  have g := h.main π0 π1 f1
  have := h.n1; have := h.par.e0; have := h.par.lam
  rw [Fintype.sum_unique] at π1 b g
  rw [π1, one_mul] at b g
  refine le_trans ?_ (add_le_add g le_rfl)
  rw [← sub_le_iff_le_add', le_div_iff₀' (sub_pos.2 h.δ1), mul_div_assoc]
  refine (h.low default _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [le_div_iff₀' (lt_of_lt_of_le (by positivity) hy)]
  exact (min_le_iff.1 b).resolve_left (not_le.2 small)
end amp
include f1
theorem advice (h : RestU π ν I Θ bad fun κ => ((I κ).eng ν.r).priorOneCopy ν.P ν.Q ν.n) : ∑ κ, π κ * (I κ).inst.b (Θ κ)
    ≤ ν.main B + ν.n * (1 + ν.Q.e / ν.Q.lam) * (ν.hash + ν.Xb + ν.Q.δ) / (ν.Q.c0 ν.P ν.t * (1 - ν.Q.δ)) := by
  have := h.n1; have := h.par.e0; have := h.par.lam
  have a := h.mean π0 π1 one_pos.le fun κ => by
    rw [one_mul]; exact ((h.ok κ).eng.prior1 h.par h.n1 (h.ok κ).wt).2 _ (h.cov κ)
  have b := sum_le_sum fun κ (_ : κ ∈ univ) => mul_le_mul_of_nonneg_left (h.low κ (Θ κ)) (π0 κ)
  simp only [mul_left_comm (π _), ← mul_sum, mul_sub (π _), sum_sub_distrib, ← mul_div_assoc, ← sum_div] at b
  refine le_trans ?_ (add_le_add (h.main π0 π1 f1) le_rfl)
  rw [← sub_le_iff_le_add', le_div_iff₀' (mul_pos h.c0 (sub_pos.2 h.δ1)), mul_assoc]
  refine (mul_le_mul_of_nonneg_left b h.c0.le).trans ?_
  rw [mul_left_comm, add_assoc, ← one_mul (ν.Xb + _)]
  exact mul_le_mul_of_nonneg_left a (by positivity)
end RestU

section two
variable {W X Y Pt K Rs Pl : Type} {k : ℕ} [Fintype W] [Fintype X] [DecidableEq X] [Fintype Y] [Fintype Pt]
  [DecidableEq Pt] [Fintype K] [Field K] [CharP K 2] [DecidableEq K] [Fintype Rs] [DecidableEq Rs] [DecidableEq Y]
  [Nonempty Y] [LinearOrder X] [Nonempty Rs] {pl : X → Pl} {𝒯 : Two W X Y Pt (Vl K k Rs)} {Γ : ℕ} {β : Bg} (U : Use 𝒯 pl Γ β)
def Use.one (ν e0 lam : ℝ) (α G : U.M.Lab → ℕ → ℝ) : One (sig2 W X Y Pt K Rs k) := ⟨U.M, U.std, 𝒯.comp.φ, ν, e0, lam, α, G⟩
/-- The clauses of Use.Ok on the run, and ε̄, ᾱ for the weights α. -/
structure Use.Pay (α : U.M.Lab → ℕ → ℝ) (e cb : ℝ) : Prop where
  lab : U.R.val = U.M.lab
  pay : ∀ z a, U.M.shows z a → z ∈ U.𝒵
  bud : U.f.Bud U.𝒵 β.q β.qc β.Q
  shown : ∀ a, ((univ.filter fun z => U.M.shows z a).card : ℝ) ≤ β.rb
  steps : 𝒯.q ≤ β.Qn
  zero : ∃ ok0 : Finset (Vl K k Rs), (∀ Z i, U.M.ok Z i ⊆ ok0) ∧ (ok0.card : ℝ) ≤ β.p * Fintype.card (Vl K k Rs)
  e0 : 0 ≤ e
  e : ∀ Z i, α Z i * (U.τ Z i * dens (U.M.ok Z) i) ≤ e
  c0 : 0 ≤ cb
  cb : ∀ Z i, α Z i ≤ cb
variable {U} in
theorem Use.Pay.f1_pay_bound {ν e0 lam e cb : ℝ} {α G : U.M.Lab → ℕ → ℝ} (p : U.Pay α e cb) {r n t lb cm P}
    (o : (U.one ν e0 lam α G).Ok r n t lb cm P) :
    (U.one ν e0 lam α G).inst.P.F1 𝒯.comp.φ ≤ 1.0274 * (β.Lam ^ 2 * e + cb * β.res Γ (Fintype.card Y)) := by
  obtain ⟨ok0, h0, hp⟩ := p.zero
  have h : U.M.Hyp r n t lb := o.hyp
  have α0 : ∀ Z i, 0 ≤ α Z i := fun Z i => zero_le_one.trans (o.α1 Z i).le
  have k := (U.R.labels 𝒯).forks U.f.flags β.hr β.hg p.e0 p.bud.bud β.hq (fun z Z => U.M.ok Z (U.M.lvl z))
    (fun _ _ => h.ok_ne _ _) (fun _ => ok0) (fun _ _ => h0 _ _) β.p0 (fun _ => hp) (fun z Z => U.M.Sel (U.M.fst z) Z) U.M.shows
    (fun a => le_trans (Nat.cast_le.2 (Finset.card_le_card (filter_subset_filter _ (subset_univ _)))) (p.shown a))
    (fun z Z b k k' => by
      have q := h.only _ _ _ k k'
      have := h.zero _ _ _ k _ q.1
      rwa [Data.coin, q.2] at this)
    (τ := fun z Z => U.τ Z (U.M.lvl z)) (w := fun z Z => α Z (U.M.lvl z)) (cb := cb) (fun _ _ => o.τ0 _ _)
    (fun _ _ => α0 _ _) (fun _ _ => p.cb _ _) p.c0 fun z Z => p.e _ _
  rw [res_eq _ _ _ (Nat.cast_nonneg _), div_mul_eq_mul_div, mul_comm e] at k
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (k.trans ?_) (by norm_num))
  · rw [Ops.F1, ← Finset.sum_subset (subset_univ U.𝒵) fun z _ n => Finset.sum_eq_zero fun Z _ => by
      rw [pj_false fun b k => n (p.pay _ _ k.1.2)]; simp, Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun Z _ => ?_
    rw [mul_left_comm, ← pj_mul, Module.End.mul_apply]
    unfold QueryEngine.LayerBudget.Labels.M
    rw [show (U.R.labels 𝒯).lab = U.M.lab from p.lab]
    exact mul_le_mul_of_nonneg_left ((Frames.ft_Pi _ (pj_proj _) _ _ _).trans_le
      (ftFrames _ (pj_proj _) (avg_proj z (h.ok_ne _ _)) (o.τ0 _ _) _)) (α0 _ _)
  · have c0 := p.c0
    have a : (𝒯.comp.q : ℝ) ≤ β.Qn := by exact_mod_cast p.steps
    have := β.p0
    rw [Bg.Lam, Bg.res]
    gcongr
end two

end QueryEngine
