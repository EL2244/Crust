import QuantumRewinding.PlaceInequality
import QuantumRewinding.EnergyChain
/-! Supplies, penalties and the coupled energy H'. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset
noncomputable section
namespace QuantumRewinding

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

section place
variable {Pl Vv : Type} [Fintype Pl] [DecidableEq Pl] [Fintype Vv] [DecidableEq Vv]
theorem amp_le {ι : Type} [Fintype ι] {J : E →ₗ[ℂ] F} (hJ : ∀ x, ‖J x‖ ^ 2 ≤ ‖x‖ ^ 2) (ξ : Reg ι E) :
    ‖amp J ξ‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by
  rw [reg_norm, reg_norm]; exact Finset.sum_le_sum fun i _ => hJ _
/-- The arithmetic of the Rate step. -/
theorem rate_arith {u0 u1 u2 x : ℝ} (h : u0 ≤ 2.03 * u1 + 1.03 * u2 + x) (h0 : 0 ≤ u0) (h2 : 0 ≤ u2) :
    5 / 4 * u0 - 6 / 14.21 * x ≤ 6 / 7 * (u0 + u1) + u2 := by linarith
theorem place_arith {a b t c θ x0 x1 r0 r1 U M A : ℝ} (lo : a - b - θ * x0 - r0 ≤ U)
    (up : M ≤ 1.03 * (t + θ * (A + x1) + r1)) (bt : b ≤ t) (hc : -(a + b) ≤ c) (hA : A ≤ x0) (a0 : 0 ≤ a)
    (θ0 : 0 ≤ θ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (hr : 0 ≤ r0) :
    5 / 4 * a ≤ a + t + c / 7 + 6 / 14.21 * (1.03 * (2 * θ * (x0 + x1) + (r0 + r1)) + (U - M)) := by
  have p1 := mul_le_mul_of_nonneg_left hA θ0
  have p2 := mul_nonneg θ0 h0
  have p3 := mul_nonneg θ0 h1
  have := rate_arith (u0 := a) (u1 := b) (u2 := t - b)
    (x := 1.03 * (2 * θ * (x0 + x1) + (r0 + r1)) + (U - M)) (by linarith) a0 (by linarith)
  linarith
/-- Energy, Rate and the arithmetic at one place, for one history. -/
theorem place_ineq (p : Pl) {J : E →ₗ[ℂ] F} {Θ : Vv → F →ₗ[ℂ] F} (h : Orth Θ) (hJ : ∀ x, ‖J x‖ ^ 2 ≤ ‖x‖ ^ 2)
    {μ' s ν'' : ℝ} (hμ : 0 < μ') (hs : 0 < s) (hν : 0 < ν'') {Δ : Reg (Bx Pl Vv) E →ₗ[ℂ] Reg (Bx Pl Vv) E}
    (hΔ : Δ.IsSymmetric) (cΔ : ∀ a b, mv p a b * Δ = Δ * mv p a b) {Ξ ϱ : Reg (Bx Pl Vv) E}
    (hϱ : Δ Ξ = (μ' : ℂ) • cpl p J Θ Ξ + ϱ) {Ft : Pr _ _ →ₗ[ℂ] Pr _ _} {X : Pr _ _ →ₗ[ℂ] Pr _ _}
    (hX : X = rateS (μ' * s) μ' ν'' (amp J) (amp (∑ m, Θ m)) Δ ∘ₗ (rateS (μ' * s) μ' ν'' (amp J) (amp (∑ m, Θ m)) Δ)†)
    (hF : ∀ x, ev (ridge ((μ' * s ^ 2 / ν'') ^ 2) X) x ≤ ev Ft x ∧
      ev Ft x ≤ 1.03 * ev (ridge ((μ' * s ^ 2 / ν'') ^ 2) X) x) :
    5 / 4 * ‖psi p J Θ Ξ‖ ^ 2 ≤ ev (amp (J† ∘ₗ (∑ m, Θ m) ∘ₗ J)) Ξ + ev (cpl p J Θ) Ξ / 7
      + 6 / 14.21 * (1.03 * (2 * s ^ 2 * ‖Ξ‖ ^ 2 + ‖ϱ‖ ^ 2 / (μ' * s) ^ 2)
        + (ev Ft (pr (psi p J Θ Ξ) 0) - ∑ m, ev Ft (pr (amp (Θ m) (psi p J Θ Ξ)) 0))) := by
  subst hX
  have row : ∀ b, Δ (mv p none b Ξ) = (μ' : ℂ) • mv p none b (cpl p J Θ Ξ) + mv p none b ϱ := fun b => by
    rw [← map_smul, ← map_add, ← hϱ]; exact (LinearMap.congr_fun (cΔ none b) Ξ).symm
  have lo := rate_lower hμ hs hν (tot_proj h) hΔ (psi'_fix p h Ξ) (by rw [row none, row_bot])
  have up := Finset.sum_le_sum fun m (_ : m ∈ univ) => (hF _).2.trans (mul_le_mul_of_nonneg_left
    (rate_upper hμ hs hν (amp_absorb h m (psi p J Θ Ξ)) (by rw [row (some m), row_val p h])) (by norm_num))
  have lo' := lo.trans (hF _).1
  have n1 := mv_norm p none Ξ
  have n2 := mv_norm p none ϱ
  rw [Fintype.sum_option] at n1 n2
  have a1 := (amp_orth h).sum_le univ (psi p J Θ Ξ)
  have a2 : ‖psi p J Θ Ξ‖ ^ 2 ≤ ‖mv p none none Ξ‖ ^ 2 := ((tot_proj h).le _).trans (amp_le hJ _)
  have b1 := psi'_le p (J := J) h Ξ
  have c1 := (cpl_abs p (J := J) h Ξ).1
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_div] at up
  rw [ev_tot p h, ← n1, ← n2, add_div]
  rw [← psi] at lo'
  exact place_arith lo' up b1 c1 (a1.trans a2) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (div_nonneg (sq_nonneg _) (sq_nonneg _))
end place

/-- A supply (ι = J, V_ω for ω ∈ s) with places: ω opens the places `opens ω`, with values `val ω p`. -/
structure Supply (E F Ω Pl Vv : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] where
  J : E →ₗ[ℂ] F
  V : Ω → F →ₗ[ℂ] F
  s : Finset Ω
  pl : Finset Pl
  opens : Ω → Finset Pl
  val : Ω → Pl → Vv
  con : ∀ x, ‖J x‖ ^ 2 ≤ ‖x‖ ^ 2
  orth : Orth V
  sub : ∀ ω, opens ω ⊆ pl

namespace Supply
open Classical
variable {Ω Pl Vv : Type} [Fintype Pl] [DecidableEq Pl] [Fintype Vv] [DecidableEq Vv] (S : Supply E F Ω Pl Vv)
/-- V̌_ω = ι† V_ω ι. -/
def Vc (ω : Ω) : E →ₗ[ℂ] E := S.J† ∘ₗ S.V ω ∘ₗ S.J
/-- The empty places that ω opens. -/
def emp (tb : Bx Pl Vv) (ω : Ω) : Finset Pl := (S.opens ω).filter fun p => tb p = none
/-- All places that ω opens are filled. -/
def full (tb : Bx Pl Vv) (ω : Ω) : Prop := ∀ p ∈ S.opens ω, tb p ≠ none
def Pen (μ : ℝ) (tb : Bx Pl Vv) : E →ₗ[ℂ] E :=
  ∑ ω ∈ S.s, ((min 1 (μ * (S.emp tb ω).card) : ℝ) : ℂ) • S.Vc ω
def act (μ : ℝ) (tb : Bx Pl Vv) (ω : Ω) : Prop := μ * (S.emp tb ω).card < 1
/-- Θ_(p,m). -/
def Th (μ : ℝ) (tb : Bx Pl Vv) (p : Pl) (m : Vv) : F →ₗ[ℂ] F :=
  ∑ ω ∈ ((S.s.filter (S.act μ tb)).filter fun ω => p ∈ S.emp tb ω).filter fun ω => S.val ω p = m, S.V ω
/-- H'. -/
def Hp (H : E →ₗ[ℂ] E) (μ : ℝ) (tb : Bx Pl Vv) : Reg (Bx Pl Vv) E →ₗ[ℂ] Reg (Bx Pl Vv) E :=
  amp (H + S.Pen μ tb) + ((μ / 7 : ℝ) : ℂ) • ∑ p ∈ S.pl, cpl p S.J (S.Th μ tb p)
def merge (tb β : Bx Pl Vv) : Bx Pl Vv := fun p => (tb p).or (β p)

theorem Vc_pos (ω : Ω) : Pos (S.Vc ω) := (S.orth.proj ω).pos.conj _
theorem Vc_le (t : Finset Ω) (y : E) : ∑ ω ∈ t, ev (S.Vc ω) y ≤ ‖y‖ ^ 2 := by
  simp only [Vc, ev_conj, fun ω => (S.orth.proj ω).ev_eq]
  exact (S.orth.sum_le t _).trans (S.con y)
variable (μ : ℝ) (tb : Bx Pl Vv)
theorem Th_orth (p : Pl) : Orth (S.Th μ tb p) :=
  ⟨fun _ => S.orth.sum _, fun m m' ne => by
    rw [Th, Th, S.orth.mul_sum, Finset.disjoint_iff_inter_eq_empty.1
      (Finset.disjoint_filter.2 fun ω _ h k => ne (h.symm.trans k)), Finset.sum_empty]⟩
theorem Th_sum (Q : Pl → Prop) [DecidablePred Q] (y : E) :
    ∑ p ∈ S.pl, (if Q p then ev (S.J† ∘ₗ (∑ m, S.Th μ tb p m) ∘ₗ S.J) y else 0)
      = ∑ ω ∈ S.s, if S.act μ tb ω then ((S.emp tb ω).filter Q).card * ev (S.Vc ω) y else 0 := by
  have e : ∀ p, (if Q p then ev (S.J† ∘ₗ (∑ m, S.Th μ tb p m) ∘ₗ S.J) y else 0)
      = ∑ ω ∈ S.s.filter (S.act μ tb), if p ∈ (S.emp tb ω).filter Q then ev (S.Vc ω) y else 0 := fun p => by
    simp only [Th, Finset.sum_fiberwise, ev_conj, ev_sum, Vc, mem_filter (p := Q)]
    split_ifs with q
    · simp only [q, and_true]; exact Finset.sum_filter _ _
    · simp [q]
  simp only [e]
  rw [Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have sub : (S.emp tb ω).filter Q ⊆ S.pl := (filter_subset _ _).trans ((filter_subset _ _).trans (S.sub ω))
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 sub, Finset.sum_const, nsmul_eq_mul]
/-- ⟨V̌'⟩. -/
def inact (y : E) : ℝ := ∑ ω ∈ S.s, if S.act μ tb ω then 0 else ev (S.Vc ω) y
theorem inact_nonneg (y : E) : 0 ≤ S.inact μ tb y :=
  Finset.sum_nonneg fun ω _ => by split_ifs; exacts [le_rfl, (S.Vc_pos ω).nonneg y]
theorem pen_eq (y : E) : ev (S.Pen μ tb) y
    = S.inact μ tb y + μ * ∑ p ∈ S.pl, ev (S.J† ∘ₗ (∑ m, S.Th μ tb p m) ∘ₗ S.J) y := by
  have := S.Th_sum μ tb (fun _ => True) y
  simp only [if_true, Finset.filter_true] at this
  rw [this, Pen, ev_sum, inact, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [ev_smul]; unfold act
  split_ifs with a
  · rw [min_eq_right a.le]; ring
  · rw [min_eq_left (not_lt.1 a)]; ring
theorem pen_merge (μ2 : ℝ) (β : Bx Pl Vv) (y : E) : ev (S.Pen μ2 (merge tb β)) y ≤ S.inact μ tb y
    + μ2 * ∑ p ∈ S.pl, if β p = none then ev (S.J† ∘ₗ (∑ m, S.Th μ tb p m) ∘ₗ S.J) y else 0 := by
  have := S.Th_sum μ tb (fun p => β p = none) y
  rw [this, Pen, ev_sum, inact, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ω _ => ?_
  have v := (S.Vc_pos ω).nonneg y
  have e : S.emp (merge tb β) ω = (S.emp tb ω).filter fun p => β p = none := by
    ext p; simp [emp, merge, and_assoc]
  rw [ev_smul, e]
  split_ifs
  · rw [zero_add, ← mul_assoc]; refine mul_le_mul_of_nonneg_right ?_ v; convert min_le_right _ _
  · simpa using mul_le_mul_of_nonneg_right (min_le_left 1 _) v
theorem pen_le {c : ℝ} (hc : 0 ≤ c) (h : ∀ ω ∈ S.s, min 1 (μ * (S.emp tb ω).card) ≤ c) (y : E) :
    ev (S.Pen μ tb) y ≤ c * ‖y‖ ^ 2 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (S.Vc_le S.s y) hc)
  rw [Pen, ev_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun ω hω => by
    rw [ev_smul]; exact mul_le_mul_of_nonneg_right (h ω hω) ((S.Vc_pos ω).nonneg y)
theorem pen_pos (hμ : 0 ≤ μ) : Pos (S.Pen μ tb) :=
  Pos.sum _ fun ω _ => (S.Vc_pos ω).smul (le_min one_pos.le (by positivity))
theorem pen_top (hμ : 1 ≤ μ) : S.Pen μ tb = ∑ ω ∈ S.s, S.Vc ω - ∑ ω ∈ S.s.filter (S.full tb), S.Vc ω := by
  rw [Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  split_ifs with f
  · have : S.emp tb ω = ∅ := Finset.filter_eq_empty_iff.2 f
    simp [this]
  · have : (1 : ℝ) ≤ (S.emp tb ω).card := by
      exact_mod_cast Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 fun e => f (Finset.filter_eq_empty_iff.1 e))
    rw [min_eq_left (by nlinarith)]; simp
variable (H : E →ₗ[ℂ] E)
theorem ev_Hp (Ξ : Reg (Bx Pl Vv) E) : ev (S.Hp H μ tb) Ξ = ∑ β, (ev H (Ξ β) + S.inact μ tb (Ξ β))
    + μ * ∑ p ∈ S.pl, (ev (amp (S.J† ∘ₗ (∑ m, S.Th μ tb p m) ∘ₗ S.J)) Ξ + ev (cpl p S.J (S.Th μ tb p)) Ξ / 7) := by
  simp only [Hp, ev_add, ev_smul, ev_sum (X := fun p => cpl p S.J (S.Th μ tb p)), ev_amp, pen_eq,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
  rw [Finset.sum_comm (s := S.pl)]; ring
theorem Hp_range {ν : ℝ} (hH : Pos H) (hν : ∀ x, ev H x ≤ ν * ‖x‖ ^ 2) (hμ : 0 ≤ μ) :
    Pos (S.Hp H μ tb) ∧ ∀ Ξ, ev (S.Hp H μ tb) Ξ ≤ (ν + 2) * ‖Ξ‖ ^ 2 := by
  have b : ∀ Ξ p, 0 ≤ ev (amp (S.J† ∘ₗ (∑ m, S.Th μ tb p m) ∘ₗ S.J)) Ξ + ev (cpl p S.J (S.Th μ tb p)) Ξ / 7 ∧
      ev (amp (S.J† ∘ₗ (∑ m, S.Th μ tb p m) ∘ₗ S.J)) Ξ + ev (cpl p S.J (S.Th μ tb p)) Ξ / 7
        ≤ 2 * ev (amp (S.J† ∘ₗ (∑ m, S.Th μ tb p m) ∘ₗ S.J)) Ξ := fun Ξ p => by
    have h := S.Th_orth μ tb p
    have := cpl_abs p (J := S.J) h Ξ
    have := psi'_le p (J := S.J) h Ξ
    rw [ev_tot p h]
    constructor <;> nlinarith [sq_nonneg ‖psi p S.J (S.Th μ tb p) Ξ‖, sq_nonneg ‖psi' p S.J (S.Th μ tb p) Ξ‖]
  refine ⟨⟨(amp_sym (hH.add (S.pen_pos μ tb hμ)).sym).add (sym_rsmul (Finset.sum_induction _ IsSymmetric
    (fun _ _ => IsSymmetric.add) IsSymmetric.zero fun p _ => cpl_sym p (S.Th_orth μ tb p)) _), fun Ξ => ?_⟩, fun Ξ => ?_⟩
  · rw [ev_Hp]
    exact add_nonneg (Finset.sum_nonneg fun β _ => add_nonneg (hH.nonneg _) (S.inact_nonneg μ tb _))
      (mul_nonneg hμ (Finset.sum_nonneg fun p _ => (b Ξ p).1))
  · have t := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p (_ : p ∈ S.pl) => (b Ξ p).2) hμ
    rw [ev_Hp]
    refine (add_le_add le_rfl t).trans ?_
    simp only [ev_amp, ← Finset.mul_sum]
    rw [Finset.sum_comm, reg_norm, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun β _ => ?_
    have := S.pen_le μ tb one_pos.le (fun _ _ => min_le_left _ _) (Ξ β)
    rw [pen_eq] at this
    nlinarith [hν (Ξ β), S.inact_nonneg μ tb (Ξ β)]
end Supply

end QuantumRewinding
