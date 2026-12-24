import Ml87.Glaze.Moulin.Proof.Engine.BaseEach
import Ml87.Glaze.Moulin.Proof.Engine.EndSum
import Ml87.Glaze.MoulinUnaided.Proof.Shared.Plan
-- A copy of `MoulinUnaided.Proof.Shared.EndSum`, cut to what is used here, with no constant changed.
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
def IsolatesAt : Prop := ∀ i back (s : Crs ν.N), s.Rings →
  ∃ (σ : Type) (pre : PMF (Option (Scene G × Party G × σ))) (h : Network G σ) (g : Kept G → σ → ℝ≥0∞), (∀ a u, g a u ≤ 1) ∧
    (∀ y, some y ∈ pre.support → y.1.Ok y.2.1 ∧ ∃ π, y.1.s = ν.str (s.withTrapdoor π) y.1.t) ∧
    ∀ own, distM H (solve ν ρ 𝒜 U event i back s own) true =
      mean pre (·.elim 0 fun y => worth true h (y.1.run y.2.1 own) y.2.2 g)
def HopsAt : Prop := ∀ i back, let w := won ν H ρ 𝒜 U event i back
  let by' {ι : Type} (pre : ι → M (Crs ν.N × Code _)) := solver ν ρ 𝒜 U event i back pre
  |w (coveredReal) - w (coveredFlat)| ≤ lwe H 1 Q 1 3 (fun A b => by' (forCk ν) (A, b)) ∧
  |w (staged 0) - w (staged 1)| ≤ ∑ n ∈ univ \ ν.N.C, lwe H 16 Q0 6 38 (fun A b => by' (forRk ν n) (A, b)) ∧
  |w (staged 1) - w (staged 2)| ≤ lwe H 1 Q 1 1 (fun A b => by' (forUk ν) (A, b)) ∧
  |w (staged 2) - w (staged 3)| ≤ lwe H 1 Q 1 177 (fun A b => by' (forSk ν) (A, b))
def RedrawsAt : Prop := ∀ i, won ν H ρ 𝒜 U event i false (staged 3) = won ν H ρ 𝒜 U event i true (staged 3)
end

theorem won_le (hI : IsolatesAt ν H ρ 𝒜 U event) (i back) {own own' : Code G} {c ε : ℝ} (hc : 0 ≤ c)
    (hε : 0 ≤ ε) {e : Crs G → ℝ≥0∞} {e' : Crs ν.N → ℝ≥0∞} (he : ∀ (s : Crs ν.N) π t, e (ν.str (s.withTrapdoor π) t) = e' s)
    (hm : mean (stringP ν.N) e' ≤ .ofReal ε)
    (h : ∀ (D : Scene G) j, D.Ok j → Dom (.ofReal c) (e D.s) (D.run j own) (D.run j own')) :
    won ν H ρ 𝒜 U event i back own ≤ c * won ν H ρ 𝒜 U event i back own' + ε := by
  unfold won PrM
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
def hopTerms (i : ℕ) (back : Bool) : ℝ := lwe H 1 Q 1 3 (fun A b => solver ν ρ 𝒜 U event i back (forCk ν) (A, b)) +
  ∑ n ∈ univ \ ν.N.C, lwe H 16 Q0 6 38 (fun A b => solver ν ρ 𝒜 U event i back (forRk ν n) (A, b)) +
  lwe H 1 Q 1 1 (fun A b => solver ν ρ 𝒜 U event i back (forUk ν) (A, b)) +
  lwe H 1 Q 1 177 (fun A b => solver ν ρ 𝒜 U event i back (forSk ν) (A, b))
theorem hopTerms_nonneg (i back) : 0 ≤ hopTerms ν H ρ 𝒜 U event i back :=
  add_nonneg (add_nonneg (add_nonneg (lwe_nonneg ..) (sum_nonneg fun _ _ => lwe_nonneg ..)) (lwe_nonneg ..)) (lwe_nonneg ..)
theorem long_str (s : Crs ν.N) (π : Trapdoor ν.N) (t : Moulin.Engine.Task G) : long true (ν.str (s.withTrapdoor π) t) = long true s := by
  have one (l : Moulin.Engine.Dist) : lawOf (portLaw true) (elt 1 (draw (G := G) l)) = lawOf (portLaw true) (elt 1 (draw (G := ν.N) l)) :=
    lawOf_elt_congr _ _ 1 ((lawOf_call _ (Port.draw l)).trans (lawOf_call _ (Port.draw l)).symm)
  unfold long
  simp only [lawD_eq, lawOf_bind, lawOf_pure]
  rw [lawOf_family_congr _ _ fun _ : Fin 4 => one _, lawOf_family_congr _ _ fun _ : Fin 176 => one _]
  rfl
theorem one_run (h5 : IsolatesAt ν H ρ 𝒜 U event) (h6 : Covers) (h7 : Forms) (h8 : Tails) (h9 : HopsAt ν H ρ 𝒜 U event)
    (h10 : RedrawsAt ν H ρ 𝒜 U event) (i : ℕ) : won ν H ρ 𝒜 U event i false (fun D => D.party) ≤
      twice ^ 2 * won ν H ρ 𝒜 U event i true (fun D => D.party) +
      twice ^ 2 * (hopTerms ν H ρ 𝒜 U event i false + hopTerms ν H ρ 𝒜 U event i true + 2 * (7 * 2 ^ (-139 : ℝ))) := by
  obtain ⟨a1, a2, a3, a4⟩ := h9 i false
  obtain ⟨b1, b2, b3, b4⟩ := h9 i true
  rw [← h10 i] at b4
  have ex (x : ℝ) : 1 ≤ Real.exp (2 ^ x) := Real.one_le_exp (by positivity)
  refine there_back (ex _) (ex _) (by positivity)
    (won_le h5 i false (Real.exp_pos _).le le_rfl (e := 0) (e' := 0) (fun _ _ _ => rfl) (by simp [mean])
      fun D j ok => (h6 G D j ok).1)
    a1 (won_le h5 i false (Real.exp_pos _).le (by positivity) (e := fun s => long true s + pow2 (-139))
      (fun _ _ _ => by rw [long_str]) (tail_mean h8 ν.N) fun D j ok => (h7 G D j ok).1) a2 a3 a4 b4 b3 b2
    (won_le h5 i true (Real.exp_pos _).le (by positivity) (e := fun s => grow (-83) * (long true s + pow2 (-139)))
      (e' := fun s => grow (-83) * (long true s + pow2 (-139))) (fun _ _ _ => by rw [long_str]) ?_
      fun D j ok => (h7 G D j ok).2) b1
    (won_le h5 i true (Real.exp_pos _).le le_rfl (e := 0) (e' := 0) (fun _ _ _ => rfl) (by simp [mean])
      fun D j ok => (h6 G D j ok).2)
  rw [mean_mul, ENNReal.ofReal_mul (Real.exp_pos _).le, grow]
  gcongr; exact tail_mean h8 ν.N

theorem whole_at (h1 : chance ν H ρ 𝒜 U event ≤ ∑ n ∈ range (32 * ν.N.n), lwe H 16 Q0 6 6 (toPlant ν ρ 𝒜 U event n) +
      planted ν H ρ 𝒜 U event fun _ _ => real ρ)
    (h2 : planted ν H ρ 𝒜 U event (fun _ _ => real ρ) ≤
      gameAt ν H ρ 𝒜 U event 0 none false + soundnessError ρ.nb + 128 * #ν.cover / 2 ^ 295)
    (h3 : ∀ i, gameAt ν H ρ 𝒜 U event i none false ≤
      Real.exp (2 ^ (-75.791 : ℝ)) * gameAt ν H ρ 𝒜 U event i (some fun D => D.party) false)
    (h4 : ∀ i, gameAt ν H ρ 𝒜 U event i (some fun D => D.party) false - won ν H ρ 𝒜 U event i false (fun D => D.party) ≤
      gameAt ν H ρ 𝒜 U event (i + 1) none false - won ν H ρ 𝒜 U event i true (fun D => D.party) ∧
      won ν H ρ 𝒜 U event i true (fun D => D.party) ≤ gameAt ν H ρ 𝒜 U event (i + 1) none false)
    (h5 : IsolatesAt ν H ρ 𝒜 U event) (h6 : Covers) (h7 : Forms) (h8 : Tails) (h9 : HopsAt ν H ρ 𝒜 U event)
    (h10 : RedrawsAt ν H ρ 𝒜 U event) (h11 : gameAt ν H ρ 𝒜 U event ρ.nb none false = boxedAt ν H ρ 𝒜 U event) :
    chance ν H ρ 𝒜 U event ≤ bound ν H ρ 𝒜 U event (boxedAt ν H ρ 𝒜 U event) := by
  set g : ℕ → ℝ := fun i => gameAt ν H ρ 𝒜 U event i none false
  set T : ℕ → ℝ := fun i => hopTerms ν H ρ 𝒜 U event i false + hopTerms ν H ρ 𝒜 U event i true + 2 * (7 * 2 ^ (-139 : ℝ))
  have ex (x : ℝ) : 1 ≤ Real.exp (2 ^ x) := Real.one_le_exp (by positivity)
  have hK : 1 ≤ twice ^ 2 := one_le_pow₀ (one_le_mul_of_one_le_of_one_le (ex _) (ex _))
  have hT (i) : 0 ≤ T i := add_nonneg (add_nonneg (hopTerms_nonneg ..) (hopTerms_nonneg ..)) (by positivity)
  have step (i) : g i ≤ Real.exp (2 ^ (-75.791 : ℝ)) * twice ^ 2 * (g (i + 1) + T i) := by
    refine (h3 i).trans ?_
    rw [mul_assoc]; gcongr
    obtain ⟨a, b⟩ := h4 i
    have c := one_run h5 h6 h7 h8 h9 h10 i
    nlinarith [mul_le_mul_of_nonneg_left b (sub_nonneg.2 hK)]
  have hr : (Real.exp (2 ^ (-75.791 : ℝ)) * twice ^ 2) ^ ρ.nb ≤ factor ρ.nb := by
    rw [twice, ← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_nat_mul, factor]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by exact_mod_cast rate) (Nat.cast_nonneg _))
  have hS := sum_nonneg (s := range ρ.nb) fun i _ => hT i
  have chain : g 0 ≤ factor ρ.nb * (g ρ.nb + ∑ i ∈ range ρ.nb, T i) :=
    (unroll (one_le_mul_of_one_le_of_one_le (ex _) hK) hT step ρ.nb).trans
      (mul_le_mul_of_nonneg_right hr (add_nonneg (PrM_mem ..).1 hS))
  have hide_eq : hide ν H ρ 𝒜 U event = ∑ i ∈ range ρ.nb, T i + ρ.nb * (2 * 2 ^ (-139 : ℝ)) := by
    have : (2 : ℝ) ^ (-135 : ℝ) = 16 * 2 ^ (-139 : ℝ) := by
      rw [show (-135 : ℝ) = 4 + -139 by norm_num, Real.rpow_add two_pos]; norm_num
    simp only [hide, T, Fintype.sum_bool, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, hopTerms, this]; ring
  have hR : 0 < factor ρ.nb := Real.exp_pos _
  unfold bound plantTerm
  have a := h1
  have b := h2
  have c : g ρ.nb = boxedAt ν H ρ 𝒜 U event := h11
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
theorem whole (h1 : Plants) (h2 : Stops) (h3 : Draws) (h4 : Splits) (h5 : Isolates) (h6 : Covers) (h7 : Forms)
    (h8 : Tails) (h9 : Hops) (h10 : Redraws) (h11 : Ends) : Whole := fun G F α ν H ρ 𝒜 U event hs =>
  whole_at (h1 G F α ν H ρ 𝒜 U event hs) (h2 G F α ν H ρ 𝒜 U event hs) (h3 G F α ν H ρ 𝒜 U event hs)
    (h4 G F α ν H ρ 𝒜 U event hs) (h5 G F α ν H ρ 𝒜 U event hs) h6 h7 h8 (h9 G F α ν H ρ 𝒜 U event hs)
    (h10 G F α ν H ρ 𝒜 U event hs) (h11 G F α ν H ρ 𝒜 U event hs)
end MoulinUnaided.Engine.Shared.End
