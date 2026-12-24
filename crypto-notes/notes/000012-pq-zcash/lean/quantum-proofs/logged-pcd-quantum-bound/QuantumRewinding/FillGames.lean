import QuantumRewinding.Gfill
import QuantumRewinding.FillProcedure
import QuantumRewinding.PreimageChains
/-! The collapsing games of Fill, one for each epoch and link, for fill and gfill. -/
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
section gen
variable {Ω Pl Vv : Type} [Fintype Pl] [DecidableEq Pl] [Fintype Vv] [DecidableEq Vv] (S : Supply E F Ω Pl Vv)
  (H : E →ₗ[ℂ] E) (ν : ℝ)
  (dp : (Reg (Bx Pl Vv) E →ₗ[ℂ] Reg (Bx Pl Vv) E) → Prog (Reg (Bx Pl Vv) E) (Reg (Bx Pl Vv) E) ℝ)
/-- Run Fill up to the vector Ξ of epoch j and sum f(μ, table, e, Ξ) over histories. -/
def atEp (f : ℝ → Bx Pl Vv → ℝ → Reg (Bx Pl Vv) E → ℝ) : ℕ → ℝ → Bx Pl Vv → E → ℝ
  | 0, μ, tb, x => if μ < 1 then (dp (scale (ν + 2) (S.Hp H μ tb))).ex (f μ tb) (emb x) else 0
  | j + 1, μ, tb, x => if μ < 1 then (S.epoch H ν dp μ tb).ex (fun t y => atEp f j (5 / 4 * μ) t y) x else 0
variable {H ν dp}
theorem atEp_tele (f : ℕ → ℝ → Bx Pl Vv → ℝ → Reg (Bx Pl Vv) E → ℝ) (k j : ℕ) : ∀ μ tb x,
    S.atEp H ν dp (fun μ tb e Ξ => ∑ l ∈ range k, (f l μ tb e Ξ - f (l + 1) μ tb e Ξ)) j μ tb x
      = ∑ l ∈ range k, (S.atEp H ν dp (f l) j μ tb x - S.atEp H ν dp (f (l + 1)) j μ tb x) := by
  induction j with
  | zero => intro μ tb x; simp only [atEp]; split_ifs; exacts [by simp only [Prog.ex_sum, Prog.ex_minus], by simp]
  | succ j ih =>
    intro μ tb x; simp only [atEp, ih]; split_ifs; exacts [by simp only [Prog.ex_sum, Prog.ex_minus], by simp]
theorem atEp_le {f : ℝ → Bx Pl Vv → ℝ → Reg (Bx Pl Vv) E → ℝ} (hf : ∀ μ tb e Ξ, 0 < μ → f μ tb e Ξ ≤ ‖Ξ‖ ^ 2)
    (hw : ∀ μ tb y, 0 < μ → (dp (scale (ν + 2) (S.Hp H μ tb))).wt y ≤ ‖y‖ ^ 2) (j : ℕ) :
    ∀ μ tb x, 0 < μ → S.atEp H ν dp f j μ tb x ≤ ‖x‖ ^ 2 := by
  induction j with
  | zero =>
    intro μ tb x hμ; rw [atEp]; split_ifs
    · rw [← emb_norm (Pl := Pl) (Vv := Vv)]
      exact le_trans (Prog.ex_mono _ _ fun a => hf _ _ _ _ hμ) (hw μ tb _ hμ)
    · exact sq_nonneg _
  | succ j ih =>
    intro μ tb x hμ; rw [atEp]; split_ifs
    · refine le_trans (Prog.ex_mono (g := fun _ y => ‖y‖ ^ 2) _ _ fun a => ih _ _ _ (by positivity)) ?_
      rw [← Prog.wt, epoch_wt, ← emb_norm (Pl := Pl) (Vv := Vv)]; exact hw μ tb _ hμ
    · exact sq_nonneg _
/-- The states √μ(ψ, ψ', 0) that a first stage leaves, over the places, weigh at most ‖Ξ‖². -/
theorem stage_weight {μ : ℝ} (hμ : 0 ≤ μ) (tb : Bx Pl Vv) (Ξ : Reg (Bx Pl Vv) E) :
    μ * ∑ p ∈ S.pl, (‖psi p S.J (S.Th μ tb p) Ξ‖ ^ 2 + ‖psi' p S.J (S.Th μ tb p) Ξ‖ ^ 2) ≤ ‖Ξ‖ ^ 2 := by
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (g := fun p =>
    ev (amp (S.J† ∘ₗ (∑ m, S.Th μ tb p m) ∘ₗ S.J)) Ξ) fun p _ => ?_) hμ) ?_
  · rw [ev_tot p (S.Th_orth μ tb p)]; exact add_le_add le_rfl (psi'_le p (S.Th_orth μ tb p) Ξ)
  · simp only [ev_amp]
    rw [Finset.sum_comm, reg_norm, Finset.mul_sum]
    refine Finset.sum_le_sum fun β _ => ?_
    have := S.pen_le μ tb one_pos.le (fun _ _ => min_le_left _ _) (Ξ β)
    rw [pen_eq] at this
    linarith [S.inact_nonneg μ tb (Ξ β)]
/-- Only values ω[p] of the supply occur in a game. -/
theorem Th_support {μ : ℝ} {tb : Bx Pl Vv} {p : Pl} {m : Vv} (h : S.Th μ tb p m ≠ 0) :
    ∃ ω ∈ S.s, p ∈ S.opens ω ∧ S.val ω p = m := by
  obtain ⟨ω, hω, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  simp only [mem_filter, emp] at hω
  exact ⟨ω, hω.1.1.1, hω.1.2.1, hω.2⟩
theorem sum_psi (μ : ℝ) (tb : Bx Pl Vv) (p : Pl) (Ξ : Reg (Bx Pl Vv) E) :
    ∑ m, amp (S.Th μ tb p m) (psi p S.J (S.Th μ tb p) Ξ) = psi p S.J (S.Th μ tb p) Ξ ∧
    ∑ m, amp (S.Th μ tb p m) (psi' p S.J (S.Th μ tb p) Ξ) = psi' p S.J (S.Th μ tb p) Ξ := by
  rw [← LinearMap.sum_apply, ← LinearMap.sum_apply, amp_sum]
  exact ⟨(tot_proj (S.Th_orth μ tb p)).ap _, psi'_fix p (S.Th_orth μ tb p) Ξ⟩
end gen

variable {Ω Pl Str : Type} {k : ℕ} [Fintype Pl] [DecidableEq Pl] [Fintype Str] [DecidableEq Str]
  (S : Supply E F Ω Pl (Fin k → Str)) (H : E →ₗ[ℂ] E) (ν c : ℝ)
  (dp : (Reg (Bx Pl (Fin k → Str)) E →ₗ[ℂ] Reg (Bx Pl (Fin k → Str)) E) →
    Prog (Reg (Bx Pl (Fin k → Str)) E) (Reg (Bx Pl (Fin k → Str)) E) ℝ)
  (Tst : ℝ → (Tri E F Pl (Fin k → Str) →ₗ[ℂ] Tri E F Pl (Fin k → Str)) →
    (Tri E F Pl (Fin k → Str) →ₗ[ℂ] Tri E F Pl (Fin k → Str)))
/-- For fill: chance that Test accepts √μ(ψ,0,0) in epoch j with the first l links measured. -/
def eAcc (l : ℕ) : ℕ → ℝ → Bx Pl (Fin k → Str) → E → ℝ := S.atEp H ν dp fun μ tb e Ξ => μ * ∑ p ∈ S.pl,
  hyb (fun y => ev (S.rT H ν c Tst μ tb e p) (pr y 0)) (fun m => amp (S.Th μ tb p m) (psi p S.J (S.Th μ tb p) Ξ)) l
/-- For gfill: chance that Test accepts √μ(ψ,ψ',0) in epoch j with the first l links measured. -/
def gAcc (l : ℕ) : ℕ → ℝ → Bx Pl (Fin k → Str) → E → ℝ :=
  S.atEp (S.gH H) (ν - 6 / 7) dp fun μ tb e Ξ => μ * ∑ p ∈ S.pl,
    hyb (fun y : Reg _ F × Reg _ F => ev (S.gT H ν c Tst μ tb e p) (pr y.1 (pr y.2 0)))
      (fun m => (amp (S.Th μ tb p m) (psi p S.J (S.Th μ tb p) Ξ), amp (S.Th μ tb p m) (psi' p S.J (S.Th μ tb p) Ξ))) l
theorem gap_links (j : ℕ) : ∀ μ tb x, S.gap H ν c dp Tst j μ tb x
    = ∑ l ∈ range k, (S.eAcc H ν c dp Tst l j μ tb x - S.eAcc H ν c dp Tst (l + 1) j μ tb x) := by
  intro μ tb x
  refine Eq.trans ?_ (S.atEp_tele (fun l μ tb e Ξ => μ * ∑ p ∈ S.pl,
    hyb (fun y => ev (S.rT H ν c Tst μ tb e p) (pr y 0))
      (fun m => amp (S.Th μ tb p m) (psi p S.J (S.Th μ tb p) Ξ)) l) k j μ tb x)
  induction j generalizing μ tb x with
  | zero =>
    simp only [gap, atEp, ups, ← Prog.ex_cmul, ← mul_sub, ← Finset.mul_sum, ← Finset.sum_sub_distrib]
    congr 2; funext e Ξ; congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← hyb_tele (ev_zero' _), (S.sum_psi μ tb p Ξ).1]
  | succ j ih => simp only [gap, atEp, ih]
theorem ggap_links (j : ℕ) : ∀ μ tb x, S.ggap H ν c dp Tst j μ tb x
    = ∑ l ∈ range k, (S.gAcc H ν c dp Tst l j μ tb x - S.gAcc H ν c dp Tst (l + 1) j μ tb x) := by
  intro μ tb x
  refine Eq.trans ?_ (S.atEp_tele (fun l μ tb e Ξ => μ * ∑ p ∈ S.pl,
    hyb (fun y : Reg _ F × Reg _ F => ev (S.gT H ν c Tst μ tb e p) (pr y.1 (pr y.2 0)))
      (fun m => (amp (S.Th μ tb p m) (psi p S.J (S.Th μ tb p) Ξ),
        amp (S.Th μ tb p m) (psi' p S.J (S.Th μ tb p) Ξ))) l) k j μ tb x)
  induction j generalizing μ tb x with
  | zero =>
    simp only [ggap, atEp, gups, ← Prog.ex_cmul, ← mul_sub, ← Finset.mul_sum, ← Finset.sum_sub_distrib]
    congr 2; funext e Ξ; congr 1
    rw [Finset.sum_comm, gdiff]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← hyb_tele (ev_zero' _), Prod.fst_sum, Prod.snd_sum, (S.sum_psi μ tb p Ξ).1, (S.sum_psi μ tb p Ξ).2]
  | succ j ih => simp only [ggap, atEp, ih]
end Supply

theorem tstStd_all : TstAll (tstStd (G := G)) := fun τ X hτ h k x => by
  obtain ⟨a, b, -⟩ := rlz_spec h k
  exact ⟨(tstStd_ok hτ h k x).1, (tstStd_ok hτ h k x).2, test_le_one (piso_of a rfl) b (tpar_spec hτ).pos.le _ x⟩

end QuantumRewinding
