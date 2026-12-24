import QuantumRewinding.EpochChain
import QuantumRewinding.EffectRealisation
/-! Fill with Dephase and Test in place. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset
noncomputable section
namespace QuantumRewinding

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

open Classical in
/-- A fixed realisation (ι, Y) of every effect X. -/
def rlz (X : G →ₗ[ℂ] G) : (G →ₗ[ℂ] Reg Bool G) × (Reg Bool G →ₗ[ℂ] Reg Bool G) :=
  if h : Pos X ∧ X ≼ 1 then ((realise h.1 h.2).choose, (realise h.1 h.2).choose_spec.choose) else (0, 0)
theorem rlz_spec {X : G →ₗ[ℂ] G} (h : Pos X) (k : X ≼ 1) :
    (rlz X).1† ∘ₗ (rlz X).1 = 1 ∧ Proj (rlz X).2 ∧ (rlz X).1† ∘ₗ (rlz X).2 ∘ₗ (rlz X).1 = X := by
  rw [rlz, dif_pos ⟨h, k⟩]; exact (realise h k).choose_spec.choose_spec
open Classical in
/-- Parameters of Test for τ. -/
def tpar (τ : ℝ) : ℝ × ℕ := if h : 0 < τ then ((test_param h).choose, Nat.find (test_param h).choose_spec) else (0, 0)
open Classical in
theorem tpar_spec {τ : ℝ} (h : 0 < τ) : TestPar τ (tpar τ).1 (tpar τ).2 := by
  rw [tpar, dif_pos h]
  obtain ⟨a, b, c, d⟩ := Nat.find_spec (test_param h).choose_spec
  exact ⟨a, b, c, d⟩
/-- Dephase and Test for an effect X. -/
def dpStd (n C : ℕ) (X : G →ₗ[ℂ] G) : Prog G G ℝ := dephase (rlz X).1 (rlz X).2 n C
def tstStd (τ : ℝ) (X : G →ₗ[ℂ] G) : G →ₗ[ℂ] G := test (rlz X).1 (rlz X).2 (tpar τ).1 (tpar τ).2
theorem dpStd_ok {n : ℕ} (hn : 2 ≤ n) (C : ℕ) :
    Supply.DpOk (dpStd (G := G) n C) ((3 / 4) ^ C) (Real.pi / (2 * n)) := fun X hX h => by
  obtain ⟨a, b, c⟩ := rlz_spec ⟨hX, fun x => le_trans (by positivity) (h x).1⟩ fun x => by
    rw [ev_one]; nlinarith [(h x).2, sq_nonneg ‖x‖]
  have := dephase_spec a b hn C
  rwa [c] at this
theorem tstStd_ok {τ : ℝ} (hτ : 0 < τ) {X : G →ₗ[ℂ] G} (h : Pos X) (k : X ≼ 1) (x : G) :
    ev (ridge τ X) x ≤ ev (tstStd τ X) x ∧ ev (tstStd τ X) x ≤ 1.03 * ev (ridge τ X) x := by
  obtain ⟨a, b, c⟩ := rlz_spec h k
  have := test_bounds (piso_of a rfl) b hτ (tpar_spec hτ) x (LinearMap.congr_fun a x)
  rwa [c] at this

/-- The parameters of Fill: J epochs, window n, C turns. -/
structure FillPar (ν ζ N N' : ℝ) (J n C : ℕ) : Prop where
  ν0 : 0 ≤ ν
  ζ0 : 0 < ζ
  ζ1 : ζ ≤ 1
  N1 : 1 ≤ N'
  NN : N' ≤ N
  epochs : 2 * N' / ζ ≤ (5 / 4) ^ J
  window : Real.pi * (ν + 2) / n ≤ ζ / (28 * J * N)
  two : 2 ≤ n
  turns : (3 / 4) ^ C ≤ ζ / (6 * J)

theorem FillPar.J0 {ν ζ N N' : ℝ} {J n C : ℕ} (p : FillPar ν ζ N N' J n C) : 0 < J := by
  rcases Nat.eq_zero_or_pos J with e | e
  · have := p.turns; rw [e] at this; simp at this
    exact absurd this (not_le.2 (by positivity))
  · exact e

namespace Supply
variable {Ω Pl Vv : Type} [Fintype Pl] [DecidableEq Pl] [Fintype Vv] [DecidableEq Vv] (S : Supply E F Ω Pl Vv)
/-- Test applies: S S† is an effect. -/
theorem tst_ok {H : E →ₗ[ℂ] E} {ν c μ : ℝ} (hH : Pos H) (hν : 0 ≤ ν) (hle : ∀ x, ev H x ≤ ν * ‖x‖ ^ 2)
    (hc : 0 < c) (cμ : c ≤ μ) (μ1 : μ < 1) : S.TstOk H ν c tstStd μ := by
  intro tb e p hp
  have μ0 : 0 < μ := hc.trans_le cμ
  have o := S.Th_orth μ tb p
  refine tstStd_ok (by positivity) (Pos.gram _) (gram_le_one (rateS_contr hν (by positivity) (by linarith)
    (Real.sqrt_nonneg _) (Real.sqrt_le_one.2 ((div_le_one μ0).2 cμ)) (amp_le S.con) (tot_proj o)
    (S.Del_sym tb hH μ0.le e p) fun Ξ => ?_))
  have r := S.Hp_range μ tb H hH hle μ0.le
  have r1 := r.1.nonneg Ξ
  have r2 := r.2 Ξ
  have a := cpl_abs p (J := S.J) o Ξ
  have b := psi'_le p (J := S.J) o Ξ
  have t := ev_tot p (J := S.J) o Ξ
  have t2 : ev (amp (S.J† ∘ₗ (∑ m, S.Th μ tb p m) ∘ₗ S.J)) Ξ ≤ ‖Ξ‖ ^ 2 := by
    rw [ev_amp, reg_norm]
    exact Finset.sum_le_sum fun β _ => by
      rw [ev_conj, (o.sum univ).ev_eq]; exact ((o.sum univ).le _).trans (S.con _)
  have e1 : ev (S.Del H ν μ tb e p) Ξ
      = μ / 7 * ev (cpl p S.J (S.Th μ tb p)) Ξ + (clip (ν + 2) e * ‖Ξ‖ ^ 2 - ev (S.Hp H μ tb) Ξ) := by
    rw [ev, S.Del_eq tb e hp, inner_add_right, inner_sub_right, Complex.add_re, Complex.sub_re, re_smul_right,
      re_smul_right, nsq]; rfl
  have c0 : 0 ≤ clip (ν + 2) e := le_max_left _ _
  have c1 : clip (ν + 2) e ≤ ν + 2 := max_le (by linarith) (min_le_left _ _)
  have l : -‖Ξ‖ ^ 2 ≤ ev (cpl p S.J (S.Th μ tb p)) Ξ := by linarith [a.1]
  have u : ev (cpl p S.J (S.Th μ tb p)) Ξ ≤ ‖Ξ‖ ^ 2 := by linarith [a.2]
  have n0 := sq_nonneg ‖Ξ‖
  rw [e1]
  clear a b t t2 e1 r
  generalize ev (cpl p S.J (S.Th μ tb p)) Ξ = x at *
  generalize ev (S.Hp H μ tb) Ξ = y at *
  generalize ‖Ξ‖ ^ 2 = w at *
  rw [abs_le]; constructor <;> nlinarith [mul_nonneg c0 n0, mul_le_mul_of_nonneg_right c1 n0]

def Fill (H : E →ₗ[ℂ] E) (ν ζ N' : ℝ) (J n C : ℕ) : Prog E E (Bx Pl Vv) :=
  S.fill H ν (dpStd n C) J (ζ / (2 * N')) fun _ => none
/-- μυ for epoch j of Fill on the input x: Test accepts unmeasured, minus Test accepts with the value measured. -/
def Gap (H : E →ₗ[ℂ] E) (ν ζ N N' : ℝ) (J n C : ℕ) (j : ℕ) (x : E) : ℝ :=
  S.gap H ν (ζ / (4 * J * N)) (dpStd n C) tstStd j (ζ / (2 * N')) (fun _ => none) x

variable {H : E →ₗ[ℂ] E} {ν ζ N N' : ℝ} {J n C : ℕ}
theorem window_ok (p : FillPar ν ζ N N' J n C) : 2 * (ν + 2) * (Real.pi / (2 * n)) ≤ ζ / (4 * J * N) / 7 := by
  have := p.window
  calc _ = Real.pi * (ν + 2) / n := by field_simp
    _ ≤ _ := this
    _ = _ := by rw [div_div]; congr 1; ring
/-- The bound for Fill, pointwise in the input. -/
theorem Fill_spec (hH : Pos H) (hle : ∀ x, ev H x ≤ ν * ‖x‖ ^ 2) (p : FillPar ν ζ N N' J n C)
    (hN : (S.pl.card : ℝ) ≤ N) (hop : ∀ ω ∈ S.s, ((S.opens ω).card : ℝ) ≤ N') :
    FillSpec H S.Vc S.s S.full ζ (S.Fill H ν ζ N' J n C)
      fun x => 6 / 14.21 * ∑ j ∈ range J, S.Gap H ν ζ N N' J n C j x := by
  have ζ0 := p.ζ0
  have N1 : 0 < N' := one_pos.trans_le p.N1
  have N0 : 0 < N := N1.trans_le p.NN
  have J1 : (1 : ℝ) ≤ J := by exact_mod_cast p.J0
  refine S.fill_spec hH p.ν0 hle (dpStd_ok p.two C) (by positivity) (window_ok p) ζ0 hN N0 N1 hop p.J0 ?_ rfl
    (by positivity) p.turns fun μ h1 h2 => S.tst_ok hH p.ν0 hle (by positivity) (le_trans ?_ h1) h2
  · have := p.epochs
    rw [div_le_iff₀ ζ0] at this
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]; linarith
  · exact div_le_div_of_nonneg_left ζ0.le (by positivity) (by nlinarith [p.NN])
/-- The entries of the table are values ω[p]. -/
theorem Fill_ent (hH : Pos H) (hle : ∀ x, ev H x ≤ ν * ‖x‖ ^ 2) (p : FillPar ν ζ N N' J n C) (h) (x : E)
    (ne : (S.Fill H ν ζ N' J n C).K h x ≠ 0) : S.ent ((S.Fill H ν ζ N' J n C).out h) :=
  (S.fill_inv hH p.ν0 hle (dpStd_ok p.two C) (by positivity) (window_ok p) (𝒦 := ⊤) (fun _ _ => trivial)
    (fun _ _ _ _ => trivial) J _ _ (div_pos p.ζ0 (by linarith [p.N1])) h x trivial).2 (fun _ _ e => by simp at e) ne
end Supply

end QuantumRewinding
