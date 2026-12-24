import Target.ThinListDef
import Target.ThinListA
/-! The computed thresholds follow the binomial law. -/
namespace MlDsa.Target
open Skel Skel.Dist
/-- Weights of the sizes a + j and a - j in fixed point, from the ratios of neighbouring chances, rounded down. -/
def rise (L a Q : Nat) : Nat → Nat
  | 0 => 2 ^ Q
  | j + 1 => rise L a Q j * ((L - (a + j)) * a) / ((a + j + 1) * (L - a))
def fall (L a Q : Nat) : Nat → Nat
  | 0 => 2 ^ Q
  | j + 1 => fall L a Q j * ((a - j) * (L - a)) / ((L - (a - j) + 1) * a)
/-- The weight of the size a - h + i. -/
def share (L a h Q i : Nat) : Nat := if i < h then fall L a Q (h - i) else rise L a Q (i - h)
/-- Threshold i: the first i weights, each scaled so that all 2 h + 1 sum to at most 2^P. -/
def listed (L a h P Q i : Nat) : Nat :=
  let W := ((List.range (2 * h + 1)).map (share L a h Q)).sum
  ((List.range (min i (2 * h + 1))).map fun j => 2 ^ P * share L a h Q j / W).sum
theorem orbit_get {f : Nat → Nat → Nat} {g : Nat → Nat} (h : ∀ j, g (j + 1) = f j (g j)) (n : Nat) :
    (orbit f (g 0) n).size = n + 1 ∧ ∀ j ≤ n, (orbit f (g 0) n).getD j 0 = g j := by
  induction n with
  | zero => exact ⟨rfl, fun j hj => by rw [Nat.le_zero.1 hj]; rfl⟩
  | succ n ih =>
    rw [orbit, List.range_succ, List.foldl_append, ← orbit, List.foldl_cons, List.foldl_nil, ih.2 n (Nat.le_refl n), ← h]
    refine ⟨by rw [Array.size_push, ih.1], fun j hj => ?_⟩
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_push, ih.1]
    split
    · next e => rw [e]; rfl
    · rw [← Array.getD_eq_getD_getElem?, ih.2 j (by omega)]
theorem thresholds_get (L a h P Q i : Nat) : (thresholds L a h P Q).getD (min i (2 * h + 1)) 0 = listed L a h P Q i := by
  have u := (orbit_get (f := fun j x => x * ((L - (a + j)) * a) / ((a + j + 1) * (L - a))) (g := rise L a Q) (fun _ => rfl) h).2
  have d := (orbit_get (f := fun j x => x * ((a - j) * (L - a)) / ((L - (a - j) + 1) * a)) (g := fall L a Q) (fun _ => rfl) h).2
  have w : ∀ (v : Nat → Nat) (F : Nat → Nat) n, n ≤ 2 * h + 1 → (∀ j < 2 * h + 1, v j = share L a h Q j) →
      (List.range n).map (fun j => F (v j)) = (List.range n).map fun j => F (share L a h Q j) := fun v F n hn hv =>
    List.map_congr_left fun j hj => by rw [hv j (Nat.lt_of_lt_of_le (List.mem_range.1 hj) hn)]
  unfold thresholds listed
  extract_lets up down v W W'
  have hv : ∀ j < 2 * h + 1, v j = share L a h Q j := fun j hj => by
    unfold v share
    split
    · exact d _ (by omega)
    · exact u _ (by omega)
  have s : ∀ n, ((List.range n).map v).sum = (List.range n).foldl (· + v ·) 0 := fun n => by
    induction n <;> simp [List.range_succ, *]
  rw [show W' = W from (congrArg List.sum (w v id _ (Nat.le_refl _) hv).symm).trans (s _), ← w v (2 ^ P * · / W) _ (Nat.min_le_right ..) hv]
  exact (orbit_get (f := fun j x => x + 2 ^ P * v j / W) (g := fun n => ((List.range n).map fun j => 2 ^ P * v j / W).sum) (fun j => by simp [List.range_succ]) _).2 _
    (Nat.min_le_right ..)
namespace Ls

theorem floor_step {x u v : Nat} {y y' e : Rat} (v0 : 0 < v) (huv : u ≤ v) (hy : v * y' = u * y) (lo : x ≤ y) (hi : y ≤ x + e) (e0 : 0 ≤ e) :
    ((x * u / v : Nat) : Rat) ≤ y' ∧ y' ≤ (x * u / v : Nat) + (e + 1) := by
  have a : ((x * u / v * v : Nat) : Rat) ≤ (x * u : Nat) := Rat.natCast_le_natCast.2 (Nat.div_mul_le_self ..)
  have b : ((x * u : Nat) : Rat) ≤ (v * (x * u / v + 1) : Nat) := Rat.natCast_le_natCast.2 (Nat.le_of_lt (Nat.lt_mul_div_succ _ v0))
  have u0 : (0 : Rat) ≤ u := Rat.natCast_nonneg
  have p : (0 : Rat) < v := Rat.natCast_pos.2 v0
  have c := Rat.mul_le_mul_of_nonneg_left lo u0
  have d := Rat.mul_le_mul_of_nonneg_left hi u0
  have f := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 huv) e0
  rw [Rat.natCast_mul, Rat.natCast_mul] at a b
  rw [Rat.natCast_add] at b
  simp only [Rat.natCast_ofNat] at b
  generalize ((x * u / v : Nat) : Rat) = z at *
  exact ⟨Rat.le_of_mul_le_mul_left (by grind) p, Rat.le_of_mul_le_mul_left (by grind) p⟩
theorem chain {x u v : Nat → Nat} {y : Nat → Rat} {h : Nat} (x0 : (x 0 : Rat) = y 0) (xs : ∀ j, x (j + 1) = x j * u j / v j)
    (hs : ∀ j < h, 0 < v j ∧ u j ≤ v j ∧ v j * y (j + 1) = u j * y j) {j : Nat} (hj : j ≤ h) : x j ≤ y j ∧ y j ≤ x j + (j : Rat) := by
  induction j with
  | zero => rw [x0]; exact ⟨Rat.le_refl, by simp⟩
  | succ j ih =>
    have ⟨a, b, c⟩ := hs j hj
    have i := ih (Nat.le_of_succ_le hj)
    rw [xs, Rat.natCast_add]
    exact floor_step a b c i.1 i.2 Rat.natCast_nonneg
theorem chain_zero {u v : Nat → Nat} {y : Nat → Rat} {h : Nat} (y0 : y 0 = 0)
    (hs : ∀ j < h, 0 < v j ∧ u j ≤ v j ∧ v j * y (j + 1) = u j * y j) {j : Nat} (hj : j ≤ h) : y j = 0 := by
  induction j with
  | zero => exact y0
  | succ j ih =>
    have ⟨a, _, c⟩ := hs j hj
    rw [ih (Nat.le_of_succ_le hj), Rat.mul_zero] at c
    exact (Rat.mul_eq_zero.1 c).resolve_left (Rat.ne_of_gt (Rat.natCast_pos.2 a))
theorem cast_sub {a b : Nat} (h : b ≤ a) : ((a - b : Nat) : Rat) = a - b := by
  have : ((a - b + b : Nat) : Rat) = a := by rw [Nat.sub_add_cancel h]
  rw [Rat.natCast_add] at this
  grind
variable {L a h P Q : Nat}
theorem ratio (hL : a < L) {k : Nat} (hk : k ≤ L) (w : Rat) : (((k + 1) * (L - a) : Nat) : Rat) * (w * (binomial L a).Pr (· == k + 1)) =
    (((L - k) * a : Nat) : Rat) * (w * (binomial L a).Pr (· == k)) := by
  have r := binomial_ratio (by omega) (Nat.le_of_lt hL) k
  have i := Rat.mul_inv_cancel (L : Rat) (Rat.ne_of_gt (Rat.natCast_pos.2 (by omega)))
  rw [Rat.natCast_mul, Rat.natCast_mul, cast_sub hk, cast_sub (Nat.le_of_lt hL), Rat.natCast_add]
  simp only [Rat.natCast_ofNat]
  generalize (binomial L a).Pr (· == k + 1) = s at *
  generalize (binomial L a).Pr (· == k) = t at *
  generalize (L : Rat)⁻¹ = z at *
  have e : (k + 1 : Rat) * (L - a) * s = (L - k) * a * t := by
    have := congrArg (fun x => (L : Rat) * x) r
    grind
  grind
theorem up_steps (hL : a < L) (hh : a + h ≤ L) (w : Rat) : ∀ j < h, 0 < (a + j + 1) * (L - a) ∧ (L - (a + j)) * a ≤ (a + j + 1) * (L - a) ∧
    (((a + j + 1) * (L - a) : Nat) : Rat) * (w * (binomial L a).Pr (· == a + (j + 1))) =
      (((L - (a + j)) * a : Nat) : Rat) * (w * (binomial L a).Pr (· == a + j)) := fun j hj =>
  ⟨Nat.mul_pos (by omega) (by omega), Nat.mul_comm .. ▸ Nat.mul_le_mul (by omega) (by omega), ratio hL (by omega) w⟩
theorem down_steps (a0 : 0 < a) (hL : a < L) (ha : h ≤ a) (w : Rat) : ∀ j < h, 0 < (L - (a - j) + 1) * a ∧
    (a - j) * (L - a) ≤ (L - (a - j) + 1) * a ∧ (((L - (a - j) + 1) * a : Nat) : Rat) * (w * (binomial L a).Pr (· == a - (j + 1))) =
      (((a - j) * (L - a) : Nat) : Rat) * (w * (binomial L a).Pr (· == a - j)) := fun j hj => by
  refine ⟨Nat.mul_pos (by omega) a0, Nat.mul_comm .. ▸ Nat.mul_le_mul (by omega) (by omega), ?_⟩
  have r := ratio hL (k := a - (j + 1)) (by omega) w
  rw [show a - (j + 1) + 1 = a - j by omega, show L - (a - (j + 1)) = L - (a - j) + 1 by omega] at r
  exact r.symm
theorem sum_div (l : List Nat) (f : Nat → Nat) (c W : Nat) : (l.map fun j => c * f j / W).sum * W ≤ c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have := Nat.div_mul_le_self (c * f x) W
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, Nat.add_mul, Nat.mul_add]
    omega
theorem cast_sum (l : List Nat) (f : Nat → Nat) : lsum l (fun j => (f j : Rat)) = ((l.map f).sum : Nat) := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.map_cons, List.sum_cons, Rat.natCast_add, ← ih]; rfl
theorem le_sum {l : List Nat} (f : Nat → Nat) {x : Nat} (hx : x ∈ l) : f x ≤ (l.map f).sum := by
  induction l with
  | nil => cases hx
  | cons y l ih =>
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 hx with e | e
    · rw [e]; omega
    · have := ih e; omega
theorem total_ge : 2 ^ Q ≤ ((List.range (2 * h + 1)).map (share L a h Q)).sum := by
  have := le_sum (share L a h Q) (List.mem_range.2 (show h < 2 * h + 1 by omega))
  rwa [share, if_neg (Nat.lt_irrefl h), Nat.sub_self] at this
theorem listed_succ {i : Nat} (hi : i < 2 * h + 1) : listed L a h P Q (i + 1) =
    listed L a h P Q i + 2 ^ P * share L a h Q i / ((List.range (2 * h + 1)).map (share L a h Q)).sum := by
  simp only [listed]
  rw [Nat.min_eq_left hi, Nat.min_eq_left (Nat.le_of_lt hi), List.range_succ (n := i), List.map_append, List.sum_append]
  simp
theorem listed_mono (i : Nat) : listed L a h P Q i ≤ listed L a h P Q (i + 1) := by
  by_cases hi : i < 2 * h + 1
  · rw [listed_succ hi]; exact Nat.le_add_right ..
  · simp only [listed]
    rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]
    exact Nat.le_refl _
theorem listed_top : listed L a h P Q (2 * h + 1) ≤ 2 ^ P := by
  simp only [listed]
  rw [Nat.min_self]
  exact Nat.le_of_mul_le_mul_right (sum_div ..) (Nat.lt_of_lt_of_le (Nat.two_pow_pos Q) total_ge)
theorem check (hQ : 2 ^ P * h ≤ 2 ^ Q) {i : Nat} (hi : i < 2 * h + 1) : 2 ^ P * ((share L a h Q i : Rat) + h) ≤
    ((listed L a h P Q (i + 1) : Rat) - listed L a h P Q i + 2) * lsum (List.range (2 * h + 1)) fun j => (share L a h Q j : Rat) := by
  have t := total_ge (L := L) (a := a) (h := h) (Q := Q)
  rw [cast_sum, listed_succ hi]
  generalize ((List.range (2 * h + 1)).map (share L a h Q)).sum = W at *
  have b := Nat.lt_mul_div_succ (2 ^ P * share L a h Q i) (Nat.lt_of_lt_of_le (Nat.two_pow_pos Q) t)
  generalize 2 ^ P * share L a h Q i / W = s at *
  have c : 2 ^ P * (share L a h Q i + h) ≤ (s + 2) * W := by
    rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm s]
    rw [Nat.mul_succ] at b
    omega
  have d := Rat.natCast_le_natCast.2 c
  rw [Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_add, Rat.natCast_add, Rat.natCast_pow] at d
  rw [Rat.natCast_add]
  simp only [Rat.natCast_ofNat] at d
  grind
end Ls

/-- **The computed thresholds.** -/
theorem listed_steps {L a h P Q : Nat} (a0 : 0 < a) (hL : a < L) (ha : h ≤ a) (hh : a + h ≤ L) (hQ : 2 ^ P * h ≤ 2 ^ Q) :
    Steps (binomial L a) (listed L a h P Q) (a - h) (2 * h + 1) P := by
  by_cases z : (binomial L a).Pr (· == a) = 0
  · refine ⟨by simp [listed], Ls.listed_mono, Ls.listed_top, fun i hi => ?_⟩
    have e : 1 * (binomial L a).Pr (· == a - h + i) = 0 := by
      by_cases c : i < h
      · rw [show a - h + i = a - (h - i) by omega]
        exact Ls.chain_zero (y := fun j => 1 * (binomial L a).Pr (· == a - j)) (by simp only [Nat.sub_zero, z, Rat.mul_zero])
          (Ls.down_steps a0 hL ha 1) (by omega)
      · rw [show a - h + i = a + (i - h) by omega]
        exact Ls.chain_zero (y := fun j => 1 * (binomial L a).Pr (· == a + j)) (by simp only [Nat.add_zero, z, Rat.mul_zero])
          (Ls.up_steps hL hh 1) (by omega)
    have m := Rat.natCast_le_natCast.2 (Ls.listed_mono (L := L) (a := a) (h := h) (P := P) (Q := Q) i)
    rw [Rat.one_mul] at e
    rw [e]
    grind
  · have p : 0 < (binomial L a).Pr (· == a) := Rat.lt_of_le_of_ne (E_nonneg _ fun _ => ind_nonneg _) (Ne.symm z)
    generalize hw : ((2 ^ Q : Nat) : Rat) * ((binomial L a).Pr (· == a))⁻¹ = w
    have w0 : 0 < w := hw ▸ Rat.mul_pos (Rat.natCast_pos.2 (Nat.two_pow_pos Q)) (Rat.inv_pos.2 p)
    have s : ((2 ^ Q : Nat) : Rat) = w * (binomial L a).Pr (· == a) := by rw [← hw, Rat.mul_assoc, Rat.inv_mul_cancel _ z, Rat.mul_one]
    have b : ∀ i < 2 * h + 1, (share L a h Q i : Rat) ≤ w * (binomial L a).Pr (· == a - h + i) ∧
        w * (binomial L a).Pr (· == a - h + i) ≤ share L a h Q i + (h : Rat) := fun i hi => by
      unfold share
      split
      · rw [show a - h + i = a - (h - i) by omega]
        have c := Ls.chain (x := fall L a Q) (y := fun j => w * (binomial L a).Pr (· == a - j)) s (fun _ => rfl)
          (Ls.down_steps a0 hL ha w) (Nat.sub_le h i)
        exact ⟨c.1, Rat.le_trans c.2 (Rat.add_le_add_left.2 (Rat.natCast_le_natCast.2 (Nat.sub_le h i)))⟩
      · rw [show a - h + i = a + (i - h) by omega]
        have c := Ls.chain (x := rise L a Q) (y := fun j => w * (binomial L a).Pr (· == a + j)) s (fun _ => rfl)
          (Ls.up_steps hL hh w) (show i - h ≤ h by omega)
        exact ⟨c.1, Rat.le_trans c.2 (Rat.add_le_add_left.2 (Rat.natCast_le_natCast.2 (by omega)))⟩
    exact steps_of_check w0 (fun i => share L a h Q i) (fun i => share L a h Q i + (h : Rat)) (fun i hi => (b i hi).1)
      (fun i hi => (b i hi).2) (by simp [listed]) Ls.listed_mono Ls.listed_top fun i hi => Ls.check hQ hi
end MlDsa.Target
