import Ogive.Proof.Integers.WeightsExp
/-! # The weights on one side of a centre -/
namespace Ogive.Ints.Fx

/-- The working value v stands for t, up to k relative errors of 2^-80 and, below, j times four units. -/
def Counted (k j : ℕ) (v : ℕ) (t : ℝ) : Prop := t * (1 - k / 2 ^ 80) - j / 2 ^ 125 ≤ (v : ℝ) / 2 ^ 127 ∧ (v : ℝ) / 2 ^ 127 ≤ t * (1 + k / 2 ^ 80)
variable {k k' j j' a b : ℕ} {s t : ℝ}
theorem Rel.counted (h : Rel (k / 2 ^ 80) a s) : Counted k 0 a s := ⟨by simpa using h.ge, h.le⟩
theorem Counted.mono (h : Counted k j a s) (hs : 0 ≤ s) (hk : k ≤ k') (hj : j ≤ j') : Counted k' j' a s := by
  have hk : (k : ℝ) / 2 ^ 80 ≤ k' / 2 ^ 80 := by gcongr
  have hj : (j : ℝ) / 2 ^ 125 ≤ j' / 2 ^ 125 := by gcongr
  have := mul_le_mul_of_nonneg_left hk hs
  exact ⟨by linarith [h.1], by linarith [h.2]⟩
theorem small (hk : k ≤ 1024) : 0 ≤ (k : ℝ) / 2 ^ 80 ∧ (k : ℝ) / 2 ^ 80 ≤ 1 / 2 ^ 70 := by
  have : (k : ℝ) ≤ 1024 := by exact_mod_cast hk
  exact ⟨by positivity, by rw [div_le_iff₀ (by positivity)]; linarith⟩
theorem product_ge {x y S T α β : ℝ} (x0 : 0 ≤ x) (y0 : 0 ≤ y) (hS : 0 ≤ S ∧ S ≤ 1) (hT : T ≤ 1) (α0 : 0 ≤ α) (β0 : 0 ≤ β)
    (hx : S - α ≤ x) (hy : T - β ≤ y) : S * T - α - β ≤ x * y := by
  rcases le_total y 1 with c | c
  · nlinarith [mul_le_mul_of_nonneg_left hy hS.1, mul_le_mul_of_nonneg_left hx y0, mul_le_mul_of_nonneg_left c α0,
      mul_le_mul_of_nonneg_left hS.2 β0]
  · nlinarith [mul_le_mul_of_nonneg_left c x0, mul_le_mul_of_nonneg_left hT hS.1]
/-- A product, from a lower bound on the exact product of the working values. -/
theorem Counted.mul_of (h : Counted k j a s) (h' : Counted k' j' b t) (hs : 0 ≤ s) (ht : 0 ≤ t) (hk : k ≤ 1024) (hk' : k' ≤ 1024)
    (lo : s * (1 - k / 2 ^ 80) * (t * (1 - k' / 2 ^ 80)) - j / 2 ^ 125 - j' / 2 ^ 125 ≤ (a : ℝ) / 2 ^ 127 * (b / 2 ^ 127)) :
    Counted (k + k' + 1) (j + j' + 1) (mul a b) (s * t) := by
  have u := mul_le_real a b; have l := le_mul_real a b
  have hi : (a : ℝ) / 2 ^ 127 * (b / 2 ^ 127) ≤ s * (1 + k / 2 ^ 80) * (t * (1 + k' / 2 ^ 80)) :=
    mul_le_mul h.2 h'.2 (by positivity) (by positivity)
  obtain ⟨e0, e1⟩ := small hk; obtain ⟨f0, f1⟩ := small hk'
  have p : (k : ℝ) / 2 ^ 80 * (k' / 2 ^ 80) ≤ 1 / 2 ^ 80 := (mul_le_mul e1 f1 f0 (by positivity)).trans (by norm_num)
  have st := mul_nonneg hs ht
  have q := mul_le_mul_of_nonneg_left p st
  have q0 := mul_nonneg st (mul_nonneg e0 f0)
  unfold Counted
  push_cast
  simp only [add_div]
  generalize (k : ℝ) / 2 ^ 80 = x, (k' : ℝ) / 2 ^ 80 = y, (j : ℝ) / 2 ^ 125 = z, (j' : ℝ) / 2 ^ 125 = w at *
  exact ⟨by nlinarith, by nlinarith⟩
theorem Counted.mul (h : Counted k j a s) (h' : Counted k' j' b t) (hs : 0 ≤ s ∧ s ≤ 1) (ht : 0 ≤ t ∧ t ≤ 1) (hk : k ≤ 1024) (hk' : k' ≤ 1024) :
    Counted (k + k' + 1) (j + j' + 1) (mul a b) (s * t) := by
  obtain ⟨e0, e1⟩ := small hk; obtain ⟨f0, f1⟩ := small hk'
  refine h.mul_of h' hs.1 ht.1 hk hk' (product_ge (by positivity) (by positivity) ⟨mul_nonneg hs.1 (by linarith), ?_⟩ ?_
    (by positivity) (by positivity) h.1 h'.1)
  · nlinarith [mul_nonneg hs.1 e0]
  · nlinarith [mul_nonneg ht.1 f0]
theorem Counted.mul_zero (h : Counted k 0 a s) (h' : Counted k' 0 b t) (hs : 0 ≤ s) (ht : 0 ≤ t) (hk : k ≤ 1024) (hk' : k' ≤ 1024) :
    Counted (k + k' + 1) 1 (Ogive.mul a b) (s * t) := by
  obtain ⟨e0, e1⟩ := small hk; obtain ⟨f0, f1⟩ := small hk'
  refine h.mul_of h' hs ht hk hk' ?_
  have x := h.1; have y := h'.1
  simp only [Nat.cast_zero, zero_div, sub_zero] at x y ⊢
  exact mul_le_mul x y (mul_nonneg ht (by linarith)) (by positivity)
theorem Counted.inside (h : Counted k j a s) (hs : 0 ≤ s) (hk : k ≤ 1024) (hj : j ≤ 1024) : Inside (a >>> 15) s := by
  obtain ⟨l, u⟩ := h.mono hs hk hj
  have lo : (a : ℝ) < 2 ^ 15 * ((a >>> 15 : ℕ) + 1) := by
    have : a < 2 ^ 15 * (a >>> 15 + 1) := by rw [Nat.shiftRight_eq_div_pow]; omega
    exact_mod_cast this
  have hi : (2 ^ 15 * (a >>> 15 : ℕ) : ℝ) ≤ a := by
    have : 2 ^ 15 * (a >>> 15) ≤ a := by rw [Nat.shiftRight_eq_div_pow]; omega
    exact_mod_cast this
  unfold Inside
  generalize ((a >>> 15 : ℕ) : ℝ) = x at *
  norm_num at l u lo hi ⊢
  constructor <;> linarith

/-- The chain of weights and ratios. -/
theorem chain {h : ℕ} (hh : h ≤ 9) (F : ℕ → ℕ × ℕ) (m : ℕ → ℕ) (W A M : ℕ → ℝ)
    (hF : ∀ i, F (i + 1) = (mul (F i).1 (F i).2, mul (F i).2 (m i))) (hW : ∀ i, W (i + 1) = W i * A i) (hA : ∀ i, A (i + 1) = A i * M i)
    (W0 : 0 ≤ W 0 ∧ W 0 ≤ 1) (A0 : 0 ≤ A 0 ∧ A 0 ≤ 1) (w0 : Counted 82 1 (F 0).1 (W 0)) (a0 : Counted 7 1 (F 0).2 (A 0))
    (hm : ∀ i, i + 2 < h → (0 ≤ M i ∧ M i ≤ 1) ∧ Counted 5 0 (m i) (M i)) (i : ℕ) (hi : i < h) :
    ((0 ≤ W i ∧ W i ≤ 1) ∧ Counted (82 + 70 * i) (1 + 15 * i) (F i).1 (W i)) ∧
      (i + 1 < h → (0 ≤ A i ∧ A i ≤ 1) ∧ Counted (7 + 6 * i) (1 + i) (F i).2 (A i)) := by
  induction i with
  | zero => exact ⟨⟨W0, w0⟩, fun _ => ⟨A0, a0⟩⟩
  | succ i ih =>
    obtain ⟨⟨u, v⟩, x⟩ := ih (by omega)
    obtain ⟨x, y⟩ := x hi
    rw [hF, hW, hA]
    refine ⟨⟨⟨mul_nonneg u.1 x.1, mul_le_one₀ u.2 x.1 x.2⟩, (v.mul y u x (by omega) (by omega)).mono (mul_nonneg u.1 x.1) (by omega) (by omega)⟩,
      fun l => ?_⟩
    obtain ⟨z, z'⟩ := hm i l
    exact ⟨⟨mul_nonneg x.1 z.1, mul_le_one₀ x.2 z.1 z.2⟩, (y.mul z' x z (by omega) (by omega)).mono (mul_nonneg x.1 z.1) (by omega) (by omega)⟩

/-- One side, where Y is the distance of its first point without the long gap. -/
theorem side_near {γ : Grid} {κ : ℝ} (S : Sized γ κ) {Tm g1 g2 w a cx : ℕ} {Y gam lam τ : ℝ} (lo : -1 ≤ Y) (hi : Y ≤ γ.D + 1) (hcx : cx ≤ γ.h)
    (egam : gam = Real.exp (-(2 * κ * γ.D ^ 2))) (elam : lam = Real.exp (-(2 * κ * γ.D))) (eτ : τ = κ * (2 * (Y + cx * γ.D) + 1))
    (hw : Units 80 w (γ.c / 2 ^ 64 * Real.exp (-κ * Y ^ 2))) (ha : Units 5 a (Real.exp (-κ * (2 * Y * γ.D + γ.D ^ 2))))
    (hg : Units 1 γ.gam gam) (hl : Units 1 γ.lam lam)
    (hT : cx < γ.h → Units 1 Tm (Real.exp (-τ)) ∧ Units 5 g1 (gam * Real.exp (-τ)) ∧ Units 5 g2 (gam * lam * Real.exp τ)) (i : ℕ) (ih : i < γ.h) :
    Inside (γ.side Tm g1 g2 w a cx)[i]! (γ.c / 2 ^ 64 * Real.exp (-κ * (Y + i * γ.D + if cx ≤ i then (1 : ℝ) else 0) ^ 2)) := by
  have κ0 := (rate_pos S).le
  obtain ⟨⟨h2, h9, _, eD, _, _, hc⟩, _, ⟨w1, _, w3, _⟩⟩ := S
  subst egam elam
  have eD : (16 : ℝ) ≤ γ.D := by exact_mod_cast eD
  have hc : (γ.c : ℝ) / 2 ^ 64 ≤ 1 := by rw [div_le_one (by positivity)]; exact_mod_cast (by omega : γ.c ≤ 2 ^ 64)
  have c0 : 0 ≤ (γ.c : ℝ) / 2 ^ 64 := by positivity
  have low {x : ℝ} (h : 0 ≤ x) : 0 ≤ Real.exp (-x) ∧ Real.exp (-x) ≤ 1 := ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩
  have pos (x : ℝ) := (Real.exp_pos x).le
  let Z (i : ℕ) : ℝ := Y + i * γ.D + if cx ≤ i then (1 : ℝ) else 0
  let m (i : ℕ) : ℕ := if cx = i + 2 then g1 else if cx = i + 1 then g2 else γ.gam
  let F (i : ℕ) : ℕ × ℕ := (List.range i).foldl (fun (y : ℕ × ℕ) (i : ℕ) => (mul y.1 y.2, mul y.2 (m i)))
    (if cx = 0 then (mul w Tm, mul a γ.lam) else if cx = 1 then (w, mul a Tm) else (w, a))
  have side : (γ.side Tm g1 g2 w a cx)[i]! = (F i).1 >>> 15 := by
    rw [show γ.side Tm g1 g2 w a cx = (List.range γ.h).map fun i => (F i).1 >>> 15 from rfl, getElem!_pos _ _ (by simpa using ih)]
    simp
  have key := chain h9 F m (fun i => γ.c / 2 ^ 64 * Real.exp (-κ * Z i ^ 2)) (fun i => Real.exp (-(κ * (Z (i + 1) ^ 2 - Z i ^ 2))))
    (fun i => Real.exp (-(κ * (Z (i + 2) ^ 2 - 2 * Z (i + 1) ^ 2 + Z i ^ 2))))
    (fun i => by simp only [F, List.range_succ, List.foldl_concat])
    (fun i => by rw [mul_assoc, ← Real.exp_add]; congr 2; ring) (fun i => by rw [← Real.exp_add]; congr 1; ring)
    ⟨by positivity, mul_le_one₀ hc (pos _) (by rw [neg_mul]; exact (low (by positivity)).2)⟩ (low (mul_nonneg κ0 ?_)) ?_ ?_ ?_ i ih
  · rw [side]; exact key.1.2.inside key.1.1.1 (by omega) (by omega)
  · simp only [Z]
    split_ifs <;> first | omega | (push_cast; nlinarith)
  · simp only [F, Z, List.range_zero, List.foldl_nil, Nat.le_zero]
    split_ifs with c c'
    · have := hw.counted.mul_zero (hT (by omega)).1.counted (by positivity) (pos _) (by omega) (by omega)
      rw [mul_assoc, ← Real.exp_add] at this
      convert this using 3
      simp only [eτ, c]; push_cast; ring
    all_goals simpa using hw.counted.mono (by positivity) (by omega : 80 ≤ 82) (by omega : 0 ≤ 1)
  · simp only [F, Z, List.range_zero, List.foldl_nil, Nat.le_zero, zero_add]
    split_ifs with c c' c'' c''' <;> try omega
    · have := ha.counted.mul_zero hl.counted (pos _) (pos _) (by omega) (by omega)
      rw [← Real.exp_add] at this
      convert this using 2
      push_cast; ring
    · have := ha.counted.mul_zero (hT (by omega)).1.counted (pos _) (pos _) (by omega) (by omega)
      rw [← Real.exp_add] at this
      convert this using 2
      simp only [eτ, show cx = 1 by omega]; push_cast; ring
    · convert ha.counted.mono (pos _) (by omega : 5 ≤ 7) (by omega : 0 ≤ 1) using 2
      push_cast; ring
  · intro i l
    have i0 : (0 : ℝ) ≤ i := by positivity
    have D0 : (0 : ℝ) ≤ γ.D := by positivity
    by_cases c : cx = i + 2
    · have e : κ * (Z (i + 2) ^ 2 - 2 * Z (i + 1) ^ 2 + Z i ^ 2) = 2 * κ * γ.D ^ 2 + τ := by
        simp only [Z, eτ, if_pos c.le, if_neg (show ¬ cx ≤ i + 1 by omega), if_neg (show ¬ cx ≤ i by omega)]
        rw [c]; push_cast; ring
      have t0 : 0 ≤ τ := eτ ▸ mul_nonneg κ0 (by rw [c]; push_cast; nlinarith [mul_nonneg i0 D0])
      simp only [m, if_pos c, e]
      refine ⟨low (by positivity), ?_⟩
      rw [neg_add, Real.exp_add]; exact (hT (by omega)).2.1.counted
    by_cases c' : cx = i + 1
    · have e : κ * (Z (i + 2) ^ 2 - 2 * Z (i + 1) ^ 2 + Z i ^ 2) = 2 * κ * γ.D ^ 2 + 2 * κ * γ.D + -τ := by
        simp only [Z, eτ, if_pos c'.le, if_pos (show cx ≤ i + 2 by omega), if_neg (show ¬ cx ≤ i by omega)]
        rw [c']; push_cast; ring
      have cx' : (cx : ℝ) ≤ γ.h := by exact_mod_cast hcx
      have t0 : τ ≤ κ * (2 * (γ.h + 1) * γ.D + 3) :=
        eτ ▸ mul_le_mul_of_nonneg_left (by nlinarith [mul_le_mul_of_nonneg_right cx' D0]) κ0
      have t1 : 0 ≤ 2 * κ * γ.D := by positivity
      simp only [m, if_neg c, if_pos c', e]
      refine ⟨low (by norm_num at w1 w3 ⊢; linarith), ?_⟩
      rw [neg_add, neg_add, neg_neg, Real.exp_add, Real.exp_add]; exact (hT (by omega)).2.2.counted
    · have e : κ * (Z (i + 2) ^ 2 - 2 * Z (i + 1) ^ 2 + Z i ^ 2) = 2 * κ * γ.D ^ 2 := by
        simp only [Z]
        split_ifs <;> first | omega | (push_cast; ring)
      simp only [m, if_neg c, if_neg c', e]
      exact ⟨low (by positivity), hg.counted.mono (pos _) (by omega) le_rfl⟩
end Ogive.Ints.Fx
