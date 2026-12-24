import Graupel.Proof.Delivery.HintMorePlan
import Graupel.Proof.Delivery.HintWeighs
/-! # Graupel: the chance that the score is small and two coefficients take hints

Given the values at the two coefficients, the other places are nearly uniform, so the score is small with a chance that a
product of two factors bounds. Each coefficient then crosses the edge of a bucket on its own. In different polynomials the
two bounds read different parts of the key and of the other terms, so their means multiply. In one polynomial the
product is at most the mean of the squares. -/
noncomputable section
namespace Graupel.Luck.Hint.Twice
open Classical Finset Function Common Graupel.Luck.Hint.Weighs Graupel.Luck.Hint.More
open scoped BigOperators

/-! ## Means -/
theorem two_out {Ω P : Type} [Fintype Ω] [Fintype P] {N n : ℕ} (hN : N = n + 2) {ρ : ℝ} (hρ : 0 ≤ ρ) {i j : Fin N}
    (ne : i ≠ j) (g : Fin N → Ω → P) (hg : ∀ l p, 𝔼 x, ind (g l x = p) ≤ ρ / Fintype.card P) (f : P → ℕ) (T : ℕ)
    (H H' : Ω → Prop) : 𝔼 w : Fin N → Ω, ind (∑ l, f (g l (w l)) ≤ T ∧ H (w i) ∧ H' (w j)) ≤
      ρ ^ n * 𝔼 x, 𝔼 y, cdf f n (T - f (g i x) - f (g j y)) * ind (H x) * ind (H' y) := by
  subst hN
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq ne.symm
  rw [mean_split i, mul_expect]
  refine Hint.Weighs.mean_mono fun x => ?_
  simp only [Fin.sum_univ_succAbove _ i, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  by_cases hx : H x
  · simp only [show ind (H x) = 1 from if_pos hx, mul_one]
    refine le_trans (Hint.Weighs.mean_mono fun w => ?_) (one_out hρ j (fun l => g (i.succAbove l)) (fun l => hg _) f (T - f (g i x)) H')
    unfold ind
    split_ifs with a b
    · exact le_rfl
    · exact absurd ⟨Nat.le_sub_of_add_le ((add_comm _ _).trans_le a.1), a.2.2⟩ b
    all_goals norm_num
  · simp [ind, hx]
/-- Two functions that read different parts of a point have independent values. -/
theorem mean_apart {α : Type} [Fintype α] [Nonempty α] (mix : α → α → α) (back : ∀ x y, mix (mix x y) (mix y x) = x)
    {F G : α → ℝ} (hF : ∀ x y, F (mix x y) = F x) (hG : ∀ x y, G (mix y x) = G x) :
    𝔼 x, F x * G x = (𝔼 x, F x) * 𝔼 x, G x := by
  let σ (z : α × α) : α × α := (mix z.1 z.2, mix z.2 z.1)
  have inv : Involutive σ := fun z => Prod.ext (back _ _) (back _ _)
  have e : 𝔼 z : α × α, F z.1 * G z.1 = 𝔼 z : α × α, F z.1 * G z.2 :=
    Fintype.expect_equiv inv.toPerm _ _ fun z => by
      show _ = F (mix z.1 z.2) * G (mix z.2 z.1)
      rw [hF, hG]
  rw [mean_pair, mean_pair] at e
  simp only [Fintype.expect_const, ← mul_expect] at e
  rw [e, expect_mul]
theorem scale_local {R : Type} [CommRing R] (c : Fin 256 → ℤ) {v v' : Vec 6 R} {i : Place}
    (h : ∀ p : Place, p.divNat = i.divNat → v p = v' p) : scale c v i = scale c v' i := by
  unfold scale ringMul
  refine sum_congr (Eq.refl _) fun e _ => ?_
  rw [h _ (congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i.divNat, e)))]

/-! ## One coefficient -/
/-- The others' points, the second column and the key. -/
abbrev Outer := (Party → Point) × Point × Point
variable (S : Finset Party) (V : Vec 6 ℤ) (c : Challenge) (g : ZMod 512)
/-- The second part less c t0 and less the errors of rounding, for the value a of the first column. -/
def shift (i : Place) (z : Outer) (a : Fq) : ℝ :=
  V i - (err a + (∑ l ∈ S, err (z.1 l i) + err (rot g z.2.1 i))) - scale c (low z.2.2) i
def mix (u : Fin 6) (z z' : Outer) : Outer :=
  (fun l p => if p.divNat = u then z.1 l p else z'.1 l p, fun p => if p.divNat = u then z.2.1 p else z'.2.1 p,
    fun p => if p.divNat = u then z.2.2 p else z'.2.2 p)
theorem mix_back (u : Fin 6) (z z' : Outer) : mix u (mix u z z') (mix u z' z) = z := by
  refine Prod.ext (funext₂ fun l p => ?_) (Prod.ext (funext fun p => ?_) (funext fun p => ?_))
  all_goals by_cases h : p.divNat = u <;> simp only [mix, h, if_true, if_false]
theorem shift_local {i : Place} {z z' : Outer} (h : ∀ p : Place, p.divNat = i.divNat →
    (∀ l, z.1 l p = z'.1 l p) ∧ z.2.1 p = z'.2.1 p ∧ z.2.2 p = z'.2.2 p) (a : Fq) : shift S V c g i z a = shift S V c g i z' a := by
  have r : rot g z.2.1 i = rot g z'.2.1 i := scale_local _ fun p hp => (h p hp).2.1
  have t : scale c (low z.2.2) i = scale c (low z'.2.2) i := scale_local _ fun p hp => by
    rw [low_form, low_form, (h p hp).2.2]
  simp only [shift, r, t, (h i rfl).1]
/-- A parabola above the mean over the key gives a bound on the mean over all terms. -/
theorem mean_shift (i : Place) (Φ : ℝ → ℝ) {a b : ℝ} (hb : 0 ≤ b)
    (h : ∀ x : ℝ, 𝔼 t : Point, Φ (x - scale c (low t) i) ≤ a + b * x ^ 2) :
    𝔼 z : Outer, 𝔼 u : Fq, Φ (shift S V c g i z u) ≤ a + b * (V i ^ 2 + (#S + 2) * 65536) := by
  let η (r : Party → Point) (a1 : Point) (u : Fq) : ℝ := err u + (∑ l ∈ S, err (r l i) + err (rot g a1 i))
  calc _ ≤ 𝔼 r, 𝔼 a1, 𝔼 u, (a + b * (V i - η r a1 u) ^ 2) := by
        simp only [mean_pair, shift]
        exact Hint.Weighs.mean_mono fun r => Hint.Weighs.mean_mono fun a1 => (mean_swap _).trans_le (Hint.Weighs.mean_mono fun u => h (V i - η r a1 u))
    _ = a + b * 𝔼 z : (Party → Point) × Point × Fq, (V i - η z.1 z.2.1 z.2.2) ^ 2 := by
        simp only [mean_pair, expect_add_distrib, Fintype.expect_const, ← mul_expect]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left (errors S g i _) hb)
variable {ψ : ℕ → ℝ} (mono : Monotone ψ) (pos : ∀ d, 0 ≤ ψ d) (geo : Geometry)
/-- The bound of Geometry. -/
def edge (ψ : ℕ → ℝ) (x : ℝ) : ℝ := 16 / q * climb ψ (|x| + 260)
def dist (p : Fin 1024) : ℕ := min p.val (1024 - p.val)
include mono pos geo in
theorem crossing (i : Place) (r : Party → Point) (b t : Point) (a : Fq) :
    𝔼 v : Fq, ψ (dist (place (round1 v + round1 a + others S r b i))) * ind (Crosses S V c i r b t (v, a)) ≤
      edge ψ (V i - (err a + (∑ j ∈ S, err (r j i) + err (b i))) - scale c (low t) i) := by
  have key := geo (digit a.val + (∑ l ∈ S, digit (r l i).val + digit (b i).val) : ℕ)
    (a.val + (∑ l ∈ S, (r l i).val + (b i).val) : ℕ) ((V - scale c (low t)) i)
    (fun p => ψ (dist p)) ψ mono pos fun _ => le_rfl
  have x (v : Fq) : (((2 ^ 15 * v.val + q) / (2 * q) : ℕ) : ZMod (2 ^ 14)) +
      (((digit a.val + (∑ l ∈ S, digit (r l i).val + digit (b i).val) : ℕ) : ℤ) : ZMod (2 ^ 14)) =
      round1 v + round1 a + others S r b i := by
    rw [Int.cast_natCast, Nat.cast_add, Nat.cast_add, Nat.cast_sum, add_assoc]
    simp only [others, round1, digit]
  have y : (((a.val + (∑ l ∈ S, (r l i).val + (b i).val) : ℕ) : ℤ) : Fq) = a + (∑ l ∈ S, r l i + b i) := by
    rw [Int.cast_natCast, Nat.cast_add, Nat.cast_add, Nat.cast_sum]
    simp only [ZMod.natCast_zmod_val]
  simp only [x, y] at key
  simp only [Crosses]
  refine key.trans (le_of_eq (congrArg (fun u : ℝ => 16 / q * climb ψ (|u| + 260)) ?_))
  simp only [err_eq, Pi.sub_apply, sum_sub_distrib, ← mul_sum, show ((q : ℕ) : ℝ) = 8380417 by norm_num [q]]
  push_cast
  ring

/-! ## Two coefficients -/
include mono pos geo in
theorem inner {T : ℕ} {K : ℝ} (hK : 0 ≤ K) (env : EnvelopeTwo T ψ K) (k : Fin 8192) {i j : Place} (ne : i ≠ j) (z : Outer) :
    𝔼 v : Point, 𝔼 a0 : Point, ind (coarse (digits S (v, z.1, a0, z.2.1, z.2.2) k) ≤ T ∧
      hints S V c (v, z.1, a0, z.2.1, z.2.2) k i ∧ hints S V c (v, z.1, a0, z.2.1, z.2.2) k j) ≤
      1.0002 * K * ((𝔼 a, edge ψ (shift S V c (k.val / 512 : ℕ) i z a)) * 𝔼 a, edge ψ (shift S V c (k.val / 512 : ℕ) j z a)) := by
  obtain ⟨r, a1, t⟩ := z
  simp only [coarse, digits_eq, hints_iff, shift]
  generalize rot (k.val / 512 : ℕ) a1 = b
  have turn (F : Point → ℝ) : 𝔼 a0 : Point, F (rot (k.val : ZMod 512) a0) = 𝔼 a, F a :=
    Fintype.expect_bijective (rot (k.val : ZMod 512)) (bijective_iff_has_inverse.2
      ⟨rot (-(k.val : ZMod 512)), rot_neg_rot _, rot_rot_neg _⟩) _ _ fun _ => rfl
  let F (v a : Point) : ℝ := ind (∑ l, up (place (round1 (v l) + round1 (a l) + others S r b l)) ≤ T ∧
    Crosses S V c i r b t (v i, a i) ∧ Crosses S V c j r b t (v j, a j))
  refine (expect_congr rfl fun v _ => turn (F v)).trans_le ((mean_zip F).trans_le ?_)
  let at' (l : Place) (x : Fq × Fq) : Fin 1024 := place (round1 x.1 + round1 x.2 + others S r b l)
  let A (l : Place) (x : Fq × Fq) : ℝ := ψ (dist (at' l x)) * ind (Crosses S V c l r b t x)
  have A0 (l x) : 0 ≤ A l x := mul_nonneg (pos _) (ind_nonneg _)
  have one (l : Place) : 𝔼 x, A l x ≤
      𝔼 a, edge ψ (V l - (err a + (∑ j ∈ S, err (r j l) + err (b l))) - scale c (low t) l) := by
    rw [mean_pair, mean_swap]
    exact Hint.Weighs.mean_mono fun a => crossing S V c mono pos geo l r b t a
  have power : ((1 : ℝ) + 1 / 10 ^ 8) ^ 1534 ≤ 1.0002 :=
    (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)).trans (small_power.trans (by norm_num))
  have nonneg (l : Place) : 0 ≤ 𝔼 x, A l x := expect_nonneg fun x _ => A0 l x
  refine (two_out (Ω := Fq × Fq) (n := 1534) (ρ := 1 + 1 / 10 ^ 8) (by norm_num) (by norm_num) ne at'
    (fun l p => near (others S r b l) p) up T (Crosses S V c i r b t) (Crosses S V c j r b t)).trans ?_
  have split : 𝔼 x, 𝔼 y, cdf up 1534 (T - up (at' i x) - up (at' j y)) * ind (Crosses S V c i r b t x) *
      ind (Crosses S V c j r b t y) ≤ K * ((𝔼 x, A i x) * 𝔼 y, A j y) := by
    rw [expect_mul, mul_expect]
    refine Hint.Weighs.mean_mono fun x => ?_
    rw [mul_expect, mul_expect]
    refine Hint.Weighs.mean_mono fun y => ?_
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (env (dist (at' i x)) (dist (at' j y)))
      (ind_nonneg _)) (ind_nonneg _)).trans_eq ?_
    simp only [A]
    ring
  rw [mul_assoc]
  refine mul_le_mul power (split.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (one i) (one j) (nonneg j) ((nonneg i).trans (one i))) hK)) ?_ (by norm_num)
  exact expect_nonneg fun _ _ => expect_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (expect_nonneg fun _ _ => ind_nonneg _) (ind_nonneg _)) (ind_nonneg _)

theorem weighsTwo : WeighsTwo := fun T ψ α β a b K mono pos hα hβ _ hb hK geo env smooth square S V c k i j ne good => by
  have order (F : Model → ℝ) : 𝔼 m, F m = 𝔼 z : Outer, 𝔼 v, 𝔼 a0, F (v, z.1, a0, z.2.1, z.2.2) := by
    simp only [mean_pair]
    rw [mean_swap]
    refine expect_congr rfl fun r _ => ?_
    calc _ = 𝔼 v, 𝔼 a1, 𝔼 t, 𝔼 a0, F (v, r, a0, a1, t) :=
          expect_congr rfl fun v _ => (mean_swap _).trans (expect_congr rfl fun a1 _ => mean_swap _)
      _ = _ := (mean_swap _).trans (expect_congr rfl fun a1 _ => mean_swap _)
  let g : ZMod 512 := (k.val / 512 : ℕ)
  let B (l : Place) (z : Outer) : ℝ := 𝔼 u, edge ψ (shift S V c g l z u)
  intro x
  rw [order]
  refine (Hint.Weighs.mean_mono fun z => inner S V c mono pos geo hK env k ne z).trans ?_
  rw [← mul_expect]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num) hK)
  show 𝔼 z, B i z * B j z ≤ _
  split_ifs with same
  · have sq (l : Place) : 𝔼 z : Outer, 𝔼 u, edge ψ (shift S V c g l z u) ^ 2 ≤ a + b * x l :=
      mean_shift S V c g l (fun y => edge ψ y ^ 2) hb fun y => square c l y good
    have each (z : Outer) : B i z * B j z ≤
        (𝔼 u, edge ψ (shift S V c g i z u) ^ 2 + 𝔼 u, edge ψ (shift S V c g j z u) ^ 2) / 2 := by
      have e : (𝔼 u, edge ψ (shift S V c g i z u) ^ 2 + 𝔼 u, edge ψ (shift S V c g j z u) ^ 2) / 2 =
          𝔼 u, 𝔼 u', (edge ψ (shift S V c g i z u) ^ 2 + edge ψ (shift S V c g j z u') ^ 2) / 2 := by
        simp only [← expect_div, expect_add_distrib, Fintype.expect_const]
      rw [e, expect_mul]
      refine Hint.Weighs.mean_mono fun u => ?_
      rw [mul_expect]
      exact Hint.Weighs.mean_mono fun u' => by nlinarith [sq_nonneg (edge ψ (shift S V c g i z u) - edge ψ (shift S V c g j z u'))]
    refine (Hint.Weighs.mean_mono each).trans ?_
    rw [← expect_div, expect_add_distrib]
    linarith [sq i, sq j]
  · have one (l : Place) : 𝔼 z, B l z ≤ α + β * x l := mean_shift S V c g l (edge ψ) hβ fun y => smooth c l y good
    have B0 (l : Place) : 0 ≤ 𝔼 z, B l z := expect_nonneg fun _ _ => expect_nonneg fun _ _ =>
      mul_nonneg (by positivity) (sum_nonneg fun _ _ => pos _)
    rw [mean_apart (mix i.divNat) (mix_back i.divNat)
      (fun z z' => expect_congr rfl fun u _ => congrArg (edge ψ) (shift_local S V c g (fun p hp => by
        simp only [mix, hp, if_true, implies_true, and_self]) u))
      (fun z z' => expect_congr rfl fun u _ => congrArg (edge ψ) (shift_local S V c g (fun p hp => by
        simp only [mix, hp, if_neg (Ne.symm same), implies_true, and_self]) u))]
    exact mul_le_mul (one i) (one j) (B0 j) ((B0 i).trans (one i))
end Graupel.Luck.Hint.Twice
