import QuantumRewinding.GfillPlace
import QuantumRewinding.FillEpoch
/-! One epoch of gfill.  The programs are those of fill, run with the energy H + 1 − V̂ and ν' = ν + 8/7. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset
noncomputable section
namespace QuantumRewinding

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

namespace Supply
open Classical
variable {Ω Pl Vv : Type} [Fintype Pl] [DecidableEq Pl] [Fintype Vv] [DecidableEq Vv] (S : Supply E F Ω Pl Vv)
  (H : E →ₗ[ℂ] E) (ν c : ℝ)
  (dp : (Reg (Bx Pl Vv) E →ₗ[ℂ] Reg (Bx Pl Vv) E) → Prog (Reg (Bx Pl Vv) E) (Reg (Bx Pl Vv) E) ℝ)
  (Tst : ℝ → (Tri E F Pl Vv →ₗ[ℂ] Tri E F Pl Vv) → (Tri E F Pl Vv →ₗ[ℂ] Tri E F Pl Vv))
/-- H + 1 − V̂. -/
def gH : E →ₗ[ℂ] E := H + (1 - ∑ ω ∈ S.s, S.Vc ω)
/-- B†, with γ = μ/7, ϑ = c/μ, ν'' = ν + 3/2. -/
def gS (μ : ℝ) (tb : Bx Pl Vv) (e : ℝ) (p : Pl) : Pr (Reg (Bx Pl Vv) F) (Reg (Bx Pl Vv) E) →ₗ[ℂ] Tri E F Pl Vv :=
  rateS (μ / 7 * √(c / μ)) (μ / 7) (ν + 3 / 2) (amp S.J) (amp (∑ m, S.Th μ tb p m))
    (S.Del (S.gH H) (ν - 6 / 7) μ tb e p)
/-- The effect of Test for τ = (γϑ/ν'')² and B†B. -/
def gT (μ : ℝ) (tb : Bx Pl Vv) (e : ℝ) (p : Pl) : Tri E F Pl Vv →ₗ[ℂ] Tri E F Pl Vv :=
  Tst ((c / 7 / (ν + 3 / 2)) ^ 2) (S.gS H ν c μ tb e p ∘ₗ (S.gS H ν c μ tb e p)†)
/-- rej′ − rej for one history: acceptance of (ψ,ψ',0), minus that with m measured. -/
def gdiff (μ : ℝ) (tb : Bx Pl Vv) (e : ℝ) (Ξ : Reg (Bx Pl Vv) E) : ℝ := ∑ p ∈ S.pl,
  (ev (S.gT H ν c Tst μ tb e p) (pr (psi p S.J (S.Th μ tb p) Ξ) (pr (psi' p S.J (S.Th μ tb p) Ξ) 0))
    - ∑ m, ev (S.gT H ν c Tst μ tb e p) (pr (amp (S.Th μ tb p m) (psi p S.J (S.Th μ tb p) Ξ))
      (pr (amp (S.Th μ tb p m) (psi' p S.J (S.Th μ tb p) Ξ)) 0)))
def gups (μ : ℝ) (tb : Bx Pl Vv) (x : E) : ℝ :=
  (dp (scale (ν - 6 / 7 + 2) (S.Hp (S.gH H) μ tb))).ex (S.gdiff H ν c Tst μ tb) (emb x)
end Supply

/-- Test is correct on every effect. -/
def TstAll (Tst : ℝ → (G →ₗ[ℂ] G) → (G →ₗ[ℂ] G)) : Prop := ∀ τ X, 0 < τ → Pos X → X ≼ 1 → ∀ x,
  ev (ridge τ X) x ≤ ev (Tst τ X) x ∧ ev (Tst τ X) x ≤ 1.03 * ev (ridge τ X) x ∧ ev (Tst τ X) x ≤ ‖x‖ ^ 2

namespace Supply
open Classical
variable {Ω Pl Vv : Type} [Fintype Pl] [DecidableEq Pl] [Fintype Vv] [DecidableEq Vv] (S : Supply E F Ω Pl Vv)
  {H : E →ₗ[ℂ] E} {ν c μ : ℝ}
  {dp : (Reg (Bx Pl Vv) E →ₗ[ℂ] Reg (Bx Pl Vv) E) → Prog (Reg (Bx Pl Vv) E) (Reg (Bx Pl Vv) E) ℝ}
  {Tst : ℝ → (Tri E F Pl Vv →ₗ[ℂ] Tri E F Pl Vv) → (Tri E F Pl Vv →ₗ[ℂ] Tri E F Pl Vv)}
theorem gH_pos (hH : Pos H) : Pos (S.gH H) :=
  hH.add ⟨sym_one.sub (Pos.sum _ fun ω _ => S.Vc_pos ω).sym, fun x => by
    rw [ev_sub, ev_one, ev_sum]; linarith [S.Vc_le S.s x]⟩
theorem cpl_tot (μ : ℝ) (tb : Bx Pl Vv) (p : Pl) (Ξ : Reg (Bx Pl Vv) E) :
    |ev (cpl p S.J (S.Th μ tb p)) Ξ| ≤ ev (amp (S.J† ∘ₗ (∑ m, S.Th μ tb p m) ∘ₗ S.J)) Ξ ∧
      ev (amp (S.J† ∘ₗ (∑ m, S.Th μ tb p m) ∘ₗ S.J)) Ξ ≤ ‖Ξ‖ ^ 2 := by
  have h := S.Th_orth μ tb p
  have a := cpl_abs p (J := S.J) h Ξ
  have b := psi'_le p (J := S.J) h Ξ
  refine ⟨by rw [ev_tot p h, abs_le]; constructor <;> linarith [a.1, a.2], ?_⟩
  rw [ev_amp, reg_norm]
  exact Finset.sum_le_sum fun β _ => by
    rw [ev_conj, (h.sum univ).ev_eq]; exact ((h.sum univ).le _).trans (S.con _)
/-- H'/ν' is an effect for ν' = ν + 8/7. -/
theorem gHp_range (hH : Pos H) (hle : ∀ x, ev H x ≤ ν * ‖x‖ ^ 2) (hμ : 0 ≤ μ) (tb : Bx Pl Vv) :
    Pos (S.Hp (S.gH H) μ tb) ∧ ∀ Ξ, ev (S.Hp (S.gH H) μ tb) Ξ ≤ (ν - 6 / 7 + 2) * ‖Ξ‖ ^ 2 := by
  have v0 : ∀ x, 0 ≤ ∑ ω ∈ S.s, ev (S.Vc ω) x := fun x => Finset.sum_nonneg fun ω _ => (S.Vc_pos ω).nonneg x
  refine ⟨(S.Hp_range μ tb (S.gH H) (ν := ν + 1) (S.gH_pos hH) (fun x => ?_) hμ).1, fun Ξ => ?_⟩
  · rw [gH, ev_add, ev_sub, ev_one, ev_sum]; linarith [hle x, v0 x]
  · have t := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p (_ : p ∈ S.pl) =>
      show ev (amp (S.J† ∘ₗ (∑ m, S.Th μ tb p m) ∘ₗ S.J)) Ξ + ev (cpl p S.J (S.Th μ tb p)) Ξ / 7
        ≤ 8 / 7 * ev (amp (S.J† ∘ₗ (∑ m, S.Th μ tb p m) ∘ₗ S.J)) Ξ by
      linarith [(abs_le.1 (S.cpl_tot μ tb p Ξ).1).2]) hμ
    rw [ev_Hp]
    refine (add_le_add le_rfl t).trans ?_
    simp only [ev_amp, ← Finset.mul_sum]
    rw [Finset.sum_comm, reg_norm, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun β _ => ?_
    have p : ev (S.Pen μ tb) (Ξ β) ≤ ∑ ω ∈ S.s, ev (S.Vc ω) (Ξ β) := by
      rw [Pen, ev_sum]
      exact Finset.sum_le_sum fun ω _ => by
        rw [ev_smul]; exact mul_le_of_le_one_left ((S.Vc_pos ω).nonneg _) (min_le_left _ _)
    rw [pen_eq] at p
    rw [gH, ev_add, ev_sub, ev_one, ev_sum]
    nlinarith [hle (Ξ β), S.inact_nonneg μ tb (Ξ β), S.Vc_le S.s (Ξ β)]
/-- B†B is an effect, so Test applies. -/
theorem gS_le (hH : Pos H) (hν : 0 ≤ ν) (hle : ∀ x, ev H x ≤ ν * ‖x‖ ^ 2) (hμ : 0 < μ) (h1 : μ ≤ 1) (hc : c ≤ μ)
    (tb : Bx Pl Vv) (e : ℝ) {p : Pl} (hp : p ∈ S.pl) : S.gS H ν c μ tb e p ∘ₗ (S.gS H ν c μ tb e p)† ≼ 1 := by
  refine gram_le_one (rateS_contr' (L := ν + 9 / 7) (by positivity) (by positivity) (by nlinarith) (by positivity)
    (by linarith) (Real.sqrt_nonneg _) (Real.sqrt_le_one.2 ((div_le_one hμ).2 hc)) (amp_le S.con)
    (tot_proj (S.Th_orth μ tb p)) (S.Del_sym tb (S.gH_pos hH) hμ.le e p) fun Ξ => ?_)
  have r := S.gHp_range hH hle hμ.le tb
  have r0 := r.1.nonneg Ξ
  have r1 := r.2 Ξ
  have k := abs_le.1 ((S.cpl_tot μ tb p Ξ).1.trans (S.cpl_tot μ tb p Ξ).2)
  have e0 : 0 ≤ clip (ν - 6 / 7 + 2) e := le_max_left _ _
  have e1 : clip (ν - 6 / 7 + 2) e ≤ ν - 6 / 7 + 2 := max_le (by linarith) (min_le_left _ _)
  have : ev (S.Del (S.gH H) (ν - 6 / 7) μ tb e p) Ξ = μ / 7 * ev (cpl p S.J (S.Th μ tb p)) Ξ
      + (clip (ν - 6 / 7 + 2) e * ‖Ξ‖ ^ 2 - ev (S.Hp (S.gH H) μ tb) Ξ) := by
    rw [ev, S.Del_eq tb e hp, inner_add_right, inner_sub_right, Complex.add_re, Complex.sub_re, re_smul_right,
      re_smul_right, nsq]; rfl
  have x0 : 0 ≤ ‖Ξ‖ ^ 2 := by positivity
  rw [this, abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left k.1 hμ.le, mul_le_mul_of_nonneg_left k.2 hμ.le,
    mul_nonneg e0 x0, mul_le_mul_of_nonneg_right e1 x0, mul_le_mul_of_nonneg_right h1 x0]
theorem ghist (hH : Pos H) (hν : 0 ≤ ν) (hle : ∀ x, ev H x ≤ ν * ‖x‖ ^ 2) (c0 : 0 < c) (hc : c ≤ μ) (h1 : μ ≤ 1)
    (hT : TstAll Tst) (tb : Bx Pl Vv) (e : ℝ) (Ξ : Reg (Bx Pl Vv) E) {κ : ℝ}
    (hκ : κ = (0.672 * S.pl.card * c) * ‖Ξ‖ ^ 2
      + (0.461 * S.pl.card * 49 / c) * ‖(clip (ν - 6 / 7 + 2) e : ℂ) • Ξ - S.Hp (S.gH H) μ tb Ξ‖ ^ 2
      + (0.461 * μ) * S.gdiff H ν c Tst μ tb e Ξ) :
    ∑ β, ev (S.gH H + S.Pen (5 / 4 * μ) (merge tb β)) (Ξ β) ≤ ev (S.Hp (S.gH H) μ tb) Ξ + κ ∧ 0 ≤ κ := by
  have hμ : 0 < μ := c0.trans_le hc
  have s0 : 0 < √(c / μ) := Real.sqrt_pos.2 (by positivity)
  have s2 : √(c / μ) ^ 2 = c / μ := Real.sq_sqrt (by positivity)
  have eτ : μ / 7 * √(c / μ) ^ 2 / (ν + 3 / 2) = c / 7 / (ν + 3 / 2) := by rw [s2]; field_simp
  have pl := fun p (hp : p ∈ S.pl) => gplace p (S.Th_orth μ tb p) S.con
    (μ' := μ / 7) (ν'' := ν + 3 / 2) (by positivity) s0 (by positivity)
    (S.Del_sym (ν := ν - 6 / 7) tb (S.gH_pos hH) hμ.le e p) (S.Del_comm tb e p) (S.Del_eq tb e hp Ξ)
    (Ft := S.gT H ν c Tst μ tb e p) rfl
    (by rw [eτ]; exact hT _ _ (by positivity) (Pos.gram _) (S.gS_le hH hν hle hμ h1 hc tb e hp)) rfl
  have a : ∀ p, ‖psi p S.J (S.Th μ tb p) Ξ‖ ^ 2
      = ∑ β, if β p = none then ev (S.J† ∘ₗ (∑ m, S.Th μ tb p m) ∘ₗ S.J) (Ξ β) else 0 := fun p => by
    rw [psi, ← mv_amp, ← mv_amp, mv_norm_self]
    simp only [ev_conj, ((S.Th_orth μ tb p).sum univ).ev_eq, amp_ap]
  have m := Finset.sum_le_sum fun β (_ : β ∈ univ) => S.pen_merge μ tb (5 / 4 * μ) β (Ξ β)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm] at m
  simp only [← a] at m
  have p1 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp => (pl p hp).1) hμ.le
  have p2 := mul_nonneg hμ.le (Finset.sum_nonneg fun p hp => (pl p hp).2)
  have e1 : ∀ (x r : ℝ) (u : Pl → ℝ), μ * ∑ p ∈ S.pl, (0.672 * (√(c / μ) ^ 2 * x)
      + 0.461 * (r / (μ / 7 * √(c / μ)) ^ 2) + 0.461 * u p)
      = (0.672 * S.pl.card * c) * x + (0.461 * S.pl.card * 49 / c) * r + (0.461 * μ) * ∑ p ∈ S.pl, u p := fun x r u => by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, mul_pow, s2]; field_simp; ring
  rw [Finset.sum_add_distrib, mul_add μ, e1, ← Finset.mul_sum] at p1
  rw [e1] at p2
  simp only [ev_Hp, ev_add (S.gH H), Finset.sum_add_distrib (s := univ), hκ, gdiff]
  exact ⟨by linarith, p2⟩
end Supply

end QuantumRewinding
