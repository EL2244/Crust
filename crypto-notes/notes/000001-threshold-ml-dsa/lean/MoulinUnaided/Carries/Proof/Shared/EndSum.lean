import MoulinUnaided.Carries.Proof.Shared.Plan
import MoulinUnaided.Proof.Shared.EndSum
open _root_.Common Moulin.Base Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Shared.End
open Classical Finset
open Moulin.Engine.End
open scoped ENNReal
variable {G : Setup} {F : Face G} {α : Type} {ν : Naming G}
variable {H : Bytes → Out} {ρ : Rules G} {𝒜 : Adv F ν α} {U : Upper F} {event : α → U.σ → Prop}

section
variable (ν H ρ 𝒜 U event)
def IsolatesAtC : Prop := ∀ i back (s : Crs ν.N), s.Rings →
  ∃ (σ : Type) (pre : PMF (Option (Scene G × Party G × σ))) (h : Network G σ) (g : Kept G → σ → ℝ≥0∞), (∀ a u, g a u ≤ 1) ∧
    (∀ y, some y ∈ pre.support → y.1.Ok y.2.1 ∧ ∃ π, y.1.s = ν.str (s.withTrapdoor π) y.1.t) ∧
    ∀ own, distM H (solveC ν ρ 𝒜 U event i back s own) true =
      mean pre (·.elim 0 fun y => worth true h (y.1.run y.2.1 own) y.2.2 g)
def HopsAtC : Prop := ∀ i back, let w := wonC ν H ρ 𝒜 U event i back
  let by' {ι : Type} (pre : ι → M (Crs ν.N × Code _)) := solverC ν ρ 𝒜 U event i back pre
  |w (coveredRealC) - w (coveredFlatC)| ≤ lwe H 1 Q 1 3 (fun A b => by' (forCkC ν) (A, b)) ∧
  |w (stagedC 0) - w (stagedC 1)| ≤ ∑ n ∈ univ \ ν.N.C, lwe H 16 Q0 6 38 (fun A b => by' (forRkC ν n) (A, b)) ∧
  |w (stagedC 1) - w (stagedC 2)| ≤ lwe H 1 Q 1 1 (fun A b => by' (forUkC ν) (A, b)) ∧
  |w (stagedC 2) - w (stagedC 3)| ≤ lwe H 1 Q 1 177 (fun A b => by' (forSkC ν) (A, b))
def RedrawsAtC : Prop := ∀ i, wonC ν H ρ 𝒜 U event i false (stagedC 3) = wonC ν H ρ 𝒜 U event i true (stagedC 3)
end

theorem won_leC (hI : IsolatesAtC ν H ρ 𝒜 U event) (i back) {own own' : Code G} {c ε : ℝ} (hc : 0 ≤ c)
    (hε : 0 ≤ ε) {e : Crs G → ℝ≥0∞} {e' : Crs ν.N → ℝ≥0∞} (he : ∀ (s : Crs ν.N) π t, e (ν.str (s.withTrapdoor π) t) = e' s)
    (hm : mean (stringP ν.N) e' ≤ .ofReal ε)
    (h : ∀ (D : Scene G) j, D.Ok j → Dom (.ofReal c) (e D.s) (D.run j own) (D.run j own')) :
    wonC ν H ρ 𝒜 U event i back own ≤ c * wonC ν H ρ 𝒜 U event i back own' + ε := by
  unfold wonC PrM
  rw [← ENNReal.toReal_ofReal hc, ← ENNReal.toReal_ofReal hε, ← ENNReal.toReal_mul]
  rw [← ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (PMF.apply_ne_top _ _)) ENNReal.ofReal_ne_top]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (PMF.apply_ne_top _ _), ENNReal.ofReal_ne_top⟩) (le_trans ?_ (add_le_add le_rfl hm))
  rw [lawM_true, lawM_true, lawM_string, ← mean_mul, ← mean_add]
  refine mean_mono _ fun s hs' => ?_
  obtain ⟨σ, pre, hub, g, hg, hp, law⟩ := hI i back s (rings hs')
  rw [law, law, ← mean_mul, mean_add_const]
  refine mean_mono _ ?_
  rintro (_ | y) hy
  · exact zero_le
  · obtain ⟨ok, π, hπ⟩ := hp y hy
    have := h y.1 y.2.1 ok σ hub y.2.2 g hg
    rwa [hπ, he] at this
variable (ν H ρ 𝒜 U event) in
def hopTermsC (i : ℕ) (back : Bool) : ℝ := lwe H 1 Q 1 3 (fun A b => solverC ν ρ 𝒜 U event i back (forCkC ν) (A, b)) +
  ∑ n ∈ univ \ ν.N.C, lwe H 16 Q0 6 38 (fun A b => solverC ν ρ 𝒜 U event i back (forRkC ν n) (A, b)) +
  lwe H 1 Q 1 1 (fun A b => solverC ν ρ 𝒜 U event i back (forUkC ν) (A, b)) +
  lwe H 1 Q 1 177 (fun A b => solverC ν ρ 𝒜 U event i back (forSkC ν) (A, b))
theorem hopTerms_nonnegC (i back) : 0 ≤ hopTermsC ν H ρ 𝒜 U event i back :=
  add_nonneg (add_nonneg (add_nonneg (lwe_nonneg ..) (sum_nonneg fun _ _ => lwe_nonneg ..)) (lwe_nonneg ..)) (lwe_nonneg ..)
theorem one_runC (h5 : IsolatesAtC ν H ρ 𝒜 U event) (h6 : CoversC) (h7 : FormsC) (h8 : Tails) (h9 : HopsAtC ν H ρ 𝒜 U event)
    (h10 : RedrawsAtC ν H ρ 𝒜 U event) (i : ℕ) : wonC ν H ρ 𝒜 U event i false (fun D => D.partyC) ≤
      twice ^ 2 * wonC ν H ρ 𝒜 U event i true (fun D => D.partyC) +
      twice ^ 2 * (hopTermsC ν H ρ 𝒜 U event i false + hopTermsC ν H ρ 𝒜 U event i true + 2 * (7 * 2 ^ (-139 : ℝ))) := by
  obtain ⟨a1, a2, a3, a4⟩ := h9 i false
  obtain ⟨b1, b2, b3, b4⟩ := h9 i true
  rw [← h10 i] at b4
  have ex (x : ℝ) : 1 ≤ Real.exp (2 ^ x) := Real.one_le_exp (by positivity)
  refine there_back (ex _) (ex _) (by positivity)
    (won_leC h5 i false (Real.exp_pos _).le le_rfl (e := 0) (e' := 0) (fun _ _ _ => rfl) (by simp [mean])
      fun D j ok => (h6 G D j ok).1)
    a1 (won_leC h5 i false (Real.exp_pos _).le (by positivity) (e := fun s => long true s + pow2 (-139))
      (fun _ _ _ => by rw [long_str]) (tail_mean h8 ν.N) fun D j ok => (h7 G D j ok).1) a2 a3 a4 b4 b3 b2
    (won_leC h5 i true (Real.exp_pos _).le (by positivity) (e := fun s => grow (-83) * (long true s + pow2 (-139)))
      (e' := fun s => grow (-83) * (long true s + pow2 (-139))) (fun _ _ _ => by rw [long_str]) ?_
      fun D j ok => (h7 G D j ok).2) b1
    (won_leC h5 i true (Real.exp_pos _).le le_rfl (e := 0) (e' := 0) (fun _ _ _ => rfl) (by simp [mean])
      fun D j ok => (h6 G D j ok).2)
  rw [mean_mul, ENNReal.ofReal_mul (Real.exp_pos _).le, grow]
  gcongr; exact tail_mean h8 ν.N

theorem whole_atC (h1 : chanceC ν H ρ 𝒜 U event ≤ ∑ n ∈ range (32 * ν.N.n), lwe H 16 Q0 6 6 (toPlantC ν ρ 𝒜 U event n) +
      plantedC ν H ρ 𝒜 U event fun _ _ => realC ρ)
    (h2 : plantedC ν H ρ 𝒜 U event (fun _ _ => realC ρ) ≤
      gameAtC ν H ρ 𝒜 U event 0 none false + soundnessError ρ.nb + 128 * #ν.cover / 2 ^ 295)
    (h3 : ∀ i, gameAtC ν H ρ 𝒜 U event i none false ≤
      Real.exp (2 ^ (-75.791 : ℝ)) * gameAtC ν H ρ 𝒜 U event i (some fun D => D.partyC) false)
    (h4 : ∀ i, gameAtC ν H ρ 𝒜 U event i (some fun D => D.partyC) false - wonC ν H ρ 𝒜 U event i false (fun D => D.partyC) ≤
      gameAtC ν H ρ 𝒜 U event (i + 1) none false - wonC ν H ρ 𝒜 U event i true (fun D => D.partyC) ∧
      wonC ν H ρ 𝒜 U event i true (fun D => D.partyC) ≤ gameAtC ν H ρ 𝒜 U event (i + 1) none false)
    (h5 : IsolatesAtC ν H ρ 𝒜 U event) (h6 : CoversC) (h7 : FormsC) (h8 : Tails) (h9 : HopsAtC ν H ρ 𝒜 U event)
    (h10 : RedrawsAtC ν H ρ 𝒜 U event) (h11 : gameAtC ν H ρ 𝒜 U event ρ.nb none false = boxedAtC ν H ρ 𝒜 U event) :
    chanceC ν H ρ 𝒜 U event ≤ boundC ν H ρ 𝒜 U event (boxedAtC ν H ρ 𝒜 U event) := by
  set g : ℕ → ℝ := fun i => gameAtC ν H ρ 𝒜 U event i none false
  set T : ℕ → ℝ := fun i => hopTermsC ν H ρ 𝒜 U event i false + hopTermsC ν H ρ 𝒜 U event i true + 2 * (7 * 2 ^ (-139 : ℝ))
  have ex (x : ℝ) : 1 ≤ Real.exp (2 ^ x) := Real.one_le_exp (by positivity)
  have hK : 1 ≤ twice ^ 2 := one_le_pow₀ (one_le_mul_of_one_le_of_one_le (ex _) (ex _))
  have hT (i) : 0 ≤ T i := add_nonneg (add_nonneg (hopTerms_nonnegC ..) (hopTerms_nonnegC ..)) (by positivity)
  have step (i) : g i ≤ Real.exp (2 ^ (-75.791 : ℝ)) * twice ^ 2 * (g (i + 1) + T i) := by
    refine (h3 i).trans ?_
    rw [mul_assoc]; gcongr
    obtain ⟨a, b⟩ := h4 i
    have c := one_runC h5 h6 h7 h8 h9 h10 i
    nlinarith [mul_le_mul_of_nonneg_left b (sub_nonneg.2 hK)]
  have hr : (Real.exp (2 ^ (-75.791 : ℝ)) * twice ^ 2) ^ ρ.nb ≤ factor ρ.nb := by
    rw [twice, ← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_nat_mul, factor]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by exact_mod_cast rate) (Nat.cast_nonneg _))
  have hS := sum_nonneg (s := range ρ.nb) fun i _ => hT i
  have chain : g 0 ≤ factor ρ.nb * (g ρ.nb + ∑ i ∈ range ρ.nb, T i) :=
    (unroll (one_le_mul_of_one_le_of_one_le (ex _) hK) hT step ρ.nb).trans
      (mul_le_mul_of_nonneg_right hr (add_nonneg (PrM_mem ..).1 hS))
  have hide_eq : hideC ν H ρ 𝒜 U event = ∑ i ∈ range ρ.nb, T i + ρ.nb * (2 * 2 ^ (-139 : ℝ)) := by
    have : (2 : ℝ) ^ (-135 : ℝ) = 16 * 2 ^ (-139 : ℝ) := by
      rw [show (-135 : ℝ) = 4 + -139 by norm_num, Real.rpow_add two_pos]; norm_num
    simp only [hideC, T, Fintype.sum_bool, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, hopTermsC, this]; ring
  have hR : 0 < factor ρ.nb := Real.exp_pos _
  unfold boundC plantTermC
  have a := h1
  have b := h2
  have c : g ρ.nb = boxedAtC ν H ρ 𝒜 U event := h11
  have e : (128 * #ν.cover : ℝ) / 2 ^ 294 = 2 * (128 * #ν.cover / 2 ^ 295) := by
    rw [show (295 : ℕ) = 294 + 1 from rfl, pow_succ]; field_simp
  have f : 0 ≤ factor ρ.nb * (ρ.nb * (2 * 2 ^ (-139 : ℝ))) :=
    mul_nonneg hR.le (mul_nonneg (Nat.cast_nonneg _) (by positivity))
  have y0 : (0 : ℝ) ≤ 128 * #ν.cover / 2 ^ 295 :=
    div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (pow_nonneg zero_le_two _)
  rw [hide_eq, e]; rw [c] at chain
  simp only [g] at chain
  generalize (128 * #ν.cover : ℝ) / 2 ^ 295 = y, (ρ.nb : ℝ) * (2 * 2 ^ (-139 : ℝ)) = u at b f y0 ⊢
  linarith
theorem wholeC (h1 : PlantsC) (h2 : StopsC) (h3 : DrawsC) (h4 : SplitsC) (h5 : IsolatesC) (h6 : CoversC) (h7 : FormsC)
    (h8 : Tails) (h9 : HopsC) (h10 : RedrawsC) (h11 : EndsC) : WholeC := fun G F α ν H ρ 𝒜 U event hs =>
  whole_atC (h1 G F α ν H ρ 𝒜 U event hs) (h2 G F α ν H ρ 𝒜 U event hs) (h3 G F α ν H ρ 𝒜 U event hs)
    (h4 G F α ν H ρ 𝒜 U event hs) (h5 G F α ν H ρ 𝒜 U event hs) h6 h7 h8 (h9 G F α ν H ρ 𝒜 U event hs)
    (h10 G F α ν H ρ 𝒜 U event hs) (h11 G F α ν H ρ 𝒜 U event hs)
end MoulinUnaided.Engine.Shared.End
