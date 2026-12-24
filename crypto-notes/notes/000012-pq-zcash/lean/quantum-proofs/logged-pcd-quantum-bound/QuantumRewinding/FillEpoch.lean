import QuantumRewinding.CoupledEnergy
/-! The epoch of the procedure Fill, and the one-epoch bound. -/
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
/-- The space of triples on which Test runs in the games. -/
abbrev Tri (E F Pl Vv : Type) := Pr (Reg (Bx Pl Vv) F) (Pr (Reg (Bx Pl Vv) F) (Reg (Bx Pl Vv) E))
/-- Add empty boxes. -/
def emb : E →ₗ[ℂ] Reg (Bx Pl Vv) E := col fun β => if β = fun _ => none then 1 else 0
theorem emb_ap (x : E) (β : Bx Pl Vv) : (emb x : Reg (Bx Pl Vv) E) β = if β = fun _ => none then x else 0 := by
  simp only [emb, col_ap]; split_ifs <;> rfl
theorem emb_sum (f : E → ℝ) (h : f 0 = 0) (x : E) : ∑ β : Bx Pl Vv, f ((emb x : Reg (Bx Pl Vv) E) β) = f x := by
  rw [Finset.sum_eq_single (fun _ => none) (fun β _ ne => by rw [emb_ap, if_neg ne, h]) (by simp), emb_ap, if_pos rfl]
theorem emb_norm (x : E) : ‖(emb x : Reg (Bx Pl Vv) E)‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [reg_norm]; exact emb_sum (fun y => ‖y‖ ^ 2) (by simp) x

variable (H : E →ₗ[ℂ] E) (ν c : ℝ)
  (dp : (Reg (Bx Pl Vv) E →ₗ[ℂ] Reg (Bx Pl Vv) E) → Prog (Reg (Bx Pl Vv) E) (Reg (Bx Pl Vv) E) ℝ)
  (Tst : ℝ → (Tri E F Pl Vv →ₗ[ℂ] Tri E F Pl Vv) → (Tri E F Pl Vv →ₗ[ℂ] Tri E F Pl Vv))
/-- One epoch: empty boxes, Dephase for 1/4 + H'/2ν', measure the boxes into the table. -/
def epoch (μ : ℝ) (tb : Bx Pl Vv) : Prog E E (Bx Pl Vv) :=
  ((Prog.one () emb).bind fun _ => dp (scale (ν + 2) (S.Hp H μ tb))).bind fun _ => Prog.meas (merge tb) cmp
/-- Δ: e' − H' without the coupling at p. -/
def Del (μ : ℝ) (tb : Bx Pl Vv) (e : ℝ) (p : Pl) : Reg (Bx Pl Vv) E →ₗ[ℂ] Reg (Bx Pl Vv) E :=
  (clip (ν + 2) e : ℂ) • 1 - (amp (H + S.Pen μ tb) + ((μ / 7 : ℝ) : ℂ) • ∑ p' ∈ S.pl.erase p, cpl p' S.J (S.Th μ tb p'))
/-- The map S of the Rate step, with ϑ = c/μ. -/
def rS (μ : ℝ) (tb : Bx Pl Vv) (e : ℝ) (p : Pl) : Pr (Reg (Bx Pl Vv) F) (Reg (Bx Pl Vv) E) →ₗ[ℂ] Tri E F Pl Vv :=
  rateS (μ / 7 * √(c / μ)) (μ / 7) (ν + 3) (amp S.J) (amp (∑ m, S.Th μ tb p m)) (S.Del H ν μ tb e p)
/-- The effect of the second stage: Test for τ = (μ'ϑ/ν'')² and S S†. -/
def rT (μ : ℝ) (tb : Bx Pl Vv) (e : ℝ) (p : Pl) : Tri E F Pl Vv →ₗ[ℂ] Tri E F Pl Vv :=
  Tst ((c / 7 / (ν + 3)) ^ 2) (S.rS H ν c μ tb e p ∘ₗ (S.rS H ν c μ tb e p)†)
/-- υ: chance that Test accepts (ψ,0,0), minus that with the value m measured. -/
def ups (μ : ℝ) (tb : Bx Pl Vv) (x : E) : ℝ :=
  (dp (scale (ν + 2) (S.Hp H μ tb))).ex (fun e Ξ => ∑ p ∈ S.pl,
    (ev (S.rT H ν c Tst μ tb e p) (pr (psi p S.J (S.Th μ tb p) Ξ) 0)
      - ∑ m, ev (S.rT H ν c Tst μ tb e p) (pr (amp (S.Th μ tb p m) (psi p S.J (S.Th μ tb p) Ξ)) 0))) (emb x)
/-- Test is correct on the operators of the epoch. -/
def TstOk (μ : ℝ) : Prop := ∀ tb e, ∀ p ∈ S.pl, ∀ x,
  ev (ridge ((c / 7 / (ν + 3)) ^ 2) (S.rS H ν c μ tb e p ∘ₗ (S.rS H ν c μ tb e p)†)) x ≤ ev (S.rT H ν c Tst μ tb e p) x ∧
  ev (S.rT H ν c Tst μ tb e p) x ≤
    1.03 * ev (ridge ((c / 7 / (ν + 3)) ^ 2) (S.rS H ν c μ tb e p ∘ₗ (S.rS H ν c μ tb e p)†)) x

variable {H ν c dp Tst} {μ : ℝ} (tb : Bx Pl Vv)
theorem Del_sym (hH : Pos H) (hμ : 0 ≤ μ) (e : ℝ) (p : Pl) : (S.Del H ν μ tb e p).IsSymmetric :=
  (sym_rsmul sym_one _).sub ((amp_sym (hH.add (S.pen_pos μ tb hμ)).sym).add (sym_rsmul
    (Finset.sum_induction _ IsSymmetric (fun _ _ => IsSymmetric.add) IsSymmetric.zero
      fun p _ => cpl_sym p (S.Th_orth μ tb p)) _))
theorem Del_comm (e : ℝ) (p : Pl) (a b : Option Vv) :
    mv p a b * S.Del H ν μ tb e p = S.Del H ν μ tb e p * mv p a b := by
  refine Commute.sub_right (Commute.smul_right (Commute.one_right _) _) (Commute.add_right ?_
    (Commute.smul_right (Commute.sum_right _ _ _ fun p' hp => ?_) _))
  · exact LinearMap.ext fun ξ => mv_amp p a b _ ξ
  · exact cpl_comm p' (Finset.ne_of_mem_erase hp).symm a b
theorem Del_eq (e : ℝ) {p : Pl} (hp : p ∈ S.pl) (Ξ : Reg (Bx Pl Vv) E) : S.Del H ν μ tb e p Ξ
    = ((μ / 7 : ℝ) : ℂ) • cpl p S.J (S.Th μ tb p) Ξ + ((clip (ν + 2) e : ℂ) • Ξ - S.Hp H μ tb Ξ) := by
  rw [Hp, ← Finset.add_sum_erase _ _ hp, Del]
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, smul_add]
  abel
theorem hist_ineq (hH : Pos H) (hν : 0 ≤ ν) (hc : 0 < c) (hμ : 0 < μ) (hT : S.TstOk H ν c Tst μ) (e : ℝ)
    (Ξ : Reg (Bx Pl Vv) E) :
    ∑ β, ev (H + S.Pen (5 / 4 * μ) (merge tb β)) (Ξ β) ≤ ev (S.Hp H μ tb) Ξ
      + (6 / 14.21 * 1.03 * S.pl.card * 2 * c) * ‖Ξ‖ ^ 2
      + (6 / 14.21 * 1.03 * S.pl.card * 49 / c) * ‖(clip (ν + 2) e : ℂ) • Ξ - S.Hp H μ tb Ξ‖ ^ 2
      + (6 / 14.21 * μ) * ∑ p ∈ S.pl, (ev (S.rT H ν c Tst μ tb e p) (pr (psi p S.J (S.Th μ tb p) Ξ) 0)
        - ∑ m, ev (S.rT H ν c Tst μ tb e p) (pr (amp (S.Th μ tb p m) (psi p S.J (S.Th μ tb p) Ξ)) 0)) := by
  have s0 : 0 < √(c / μ) := Real.sqrt_pos.2 (by positivity)
  have s2 : √(c / μ) ^ 2 = c / μ := Real.sq_sqrt (by positivity)
  have eτ : μ / 7 * √(c / μ) ^ 2 / (ν + 3) = c / 7 / (ν + 3) := by rw [s2]; field_simp
  have pl := Finset.sum_le_sum fun p (hp : p ∈ S.pl) => place_ineq p (S.Th_orth μ tb p) S.con
    (μ' := μ / 7) (ν'' := ν + 3) (by positivity) s0 (by positivity) (S.Del_sym (ν := ν) tb hH hμ.le e p)
    (S.Del_comm tb e p) (S.Del_eq tb e hp Ξ) (Ft := S.rT H ν c Tst μ tb e p) rfl (by rw [eτ]; exact hT tb e p hp)
  have a : ∀ p, ‖psi p S.J (S.Th μ tb p) Ξ‖ ^ 2
      = ∑ β, if β p = none then ev (S.J† ∘ₗ (∑ m, S.Th μ tb p m) ∘ₗ S.J) (Ξ β) else 0 := fun p => by
    rw [psi, ← mv_amp, ← mv_amp, mv_norm_self]
    simp only [ev_conj, ((S.Th_orth μ tb p).sum univ).ev_eq, amp_ap]
  have m := Finset.sum_le_sum fun β (_ : β ∈ univ) => S.pen_merge μ tb (5 / 4 * μ) β (Ξ β)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm] at m
  simp only [← a] at m
  have pl2 := mul_le_mul_of_nonneg_left pl hμ.le
  rw [mul_pow, s2, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib (f := fun _ => 1.03 * _),
    Finset.sum_const, nsmul_eq_mul] at pl2
  simp only [ev_Hp, ev_add, Finset.sum_add_distrib (s := univ)]
  have e1 : ∀ x r : ℝ, μ * (6 / 14.21 * (S.pl.card * (1.03 * (2 * (c / μ) * x + r / ((μ / 7) ^ 2 * (c / μ))))))
      = (6 / 14.21 * 1.03 * S.pl.card * 2 * c) * x + (6 / 14.21 * 1.03 * S.pl.card * 49 / c) * r := fun x r => by
    field_simp; ring
  rw [mul_add μ, mul_add (6 / 14.21 : ℝ), mul_add μ, e1] at pl2
  linarith
theorem ev_Hp_emb (x : E) : ev (S.Hp H μ tb) (emb x) = ev (H + S.Pen μ tb) x := by
  have z : ∀ p m, mv p none (some m) (emb x : Reg (Bx Pl Vv) E) = 0 := fun p m => by
    ext1 β
    rw [mv_ap, emb_ap, if_neg (c := Function.update β p (some m) = _) fun e => by simpa using congrFun e p]
    simp
  have : ∀ p, ev (cpl p S.J (S.Th μ tb p)) (emb x) = 0 := fun p => by
    rw [ev_cpl p (S.Th_orth μ tb p), psi']; simp [z]
  rw [Hp, ev_add, ev_smul, ev_sum, ev_amp, emb_sum _ (ev_zero' _)]; simp [this]
theorem epoch_ex (f : Bx Pl Vv → E → ℝ) (x : E) : (S.epoch H ν dp μ tb).ex f x
    = (dp (scale (ν + 2) (S.Hp H μ tb))).ex (fun _ Ξ => ∑ β, f (merge tb β) (Ξ β)) (emb x) := by
  simp only [epoch, Prog.ex_bind, Prog.ex_one, Prog.ex_meas]; rfl
theorem epoch_wt (x : E) : (S.epoch H ν dp μ tb).wt x = (dp (scale (ν + 2) (S.Hp H μ tb))).wt (emb x) := by
  simp only [Prog.wt, epoch_ex, ← reg_norm]
/-- One epoch passes from μ to 5μ/4. -/
theorem epoch_bound {δ : ℝ} (hH : Pos H) (hν : 0 ≤ ν) (hc : 0 < c) (hμ : 0 < μ) (hT : S.TstOk H ν c Tst μ)
    (d : DephH (S.Hp H μ tb) (ν + 2) δ (c / 7) (dp (scale (ν + 2) (S.Hp H μ tb)))) (x : E) :
    (‖x‖ ^ 2 - (S.epoch H ν dp μ tb).wt x) + (S.epoch H ν dp μ tb).ex (fun t y => ev (H + S.Pen (5 / 4 * μ) t) y) x
      ≤ ev (H + S.Pen μ tb) x + (δ + 4 / 3 * (c * S.pl.card)) * ‖x‖ ^ 2 + 6 / 14.21 * μ * S.ups H ν c dp Tst μ tb x := by
  have t := Prog.ex_mono_on (dp (scale (ν + 2) (S.Hp H μ tb))) (emb x) ⊤ (fun _ => trivial)
    fun e Ξ _ => S.hist_ineq tb hH hν hc hμ hT e Ξ
  simp only [Prog.ex_plus, Prog.ex_cmul] at t
  have d1 := d.wt_le (emb x)
  have d2 := d.stop (emb x)
  have d3 := d.energy (emb x)
  have d4 := d.res (emb x)
  rw [emb_norm] at d1 d2 d4
  rw [ev_Hp_emb] at d3
  have N0 : (0 : ℝ) ≤ S.pl.card := Nat.cast_nonneg _
  have m1 := mul_le_mul_of_nonneg_left d1 (show 0 ≤ 6 / 14.21 * 1.03 * S.pl.card * 2 * c by positivity)
  have m2 := mul_le_mul_of_nonneg_left d4 (show 0 ≤ 6 / 14.21 * 1.03 * S.pl.card * 49 / c by positivity)
  have e : 6 / 14.21 * 1.03 * S.pl.card * 49 / c * ((c / 7) ^ 2 * ‖x‖ ^ 2)
      = 6 / 14.21 * 1.03 * (c * S.pl.card * ‖x‖ ^ 2) := by field_simp; ring
  have p : 0 ≤ c * S.pl.card * ‖x‖ ^ 2 := by positivity
  rw [epoch_wt, epoch_ex, ups]
  rw [e] at m2
  simp only [Prog.wt] at *
  nlinarith
end Supply

end QuantumRewinding
