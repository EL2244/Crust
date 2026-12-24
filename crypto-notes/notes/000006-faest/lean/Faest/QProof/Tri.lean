import Faest.QProof.Es
/-! The triangle inequality for square roots, without roots. -/
namespace Faest
theorem mul_le_mul' {a b c d : Rat} (h : a ≤ c) (k : b ≤ d) (hb : 0 ≤ b) (hc : 0 ≤ c) : a * b ≤ c * d :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h hb) (Rat.mul_le_mul_of_nonneg_left k hc)
theorem sq_pos (x : Rat) : 0 ≤ x * x := by
  rcases Rat.nonneg_total x with h | h
  · exact Rat.mul_nonneg h h
  · have := Rat.mul_nonneg h h; grind
theorem pow_two_nonneg (x : Rat) : 0 ≤ x ^ 2 := by have := sq_pos x; grind
theorem one_div_pos {t : Rat} (h : 0 < t) : 0 < 1 / t := by rw [Rat.div_def, Rat.one_mul]; exact Rat.inv_pos.mpr h
theorem div_pos' {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by rw [Rat.div_def]; exact Rat.mul_pos ha (Rat.inv_pos.mpr hb)
theorem cauchy_aux {x y r : Rat} (hr : 0 ≤ r) (h : ∀ t : Rat, 2 * t * x ≤ y + t * t * r) : x ^ 2 ≤ r * y := by
  by_cases z : r = 0
  · subst z
    by_cases x0 : x = 0
    · subst x0; grind
    · have := h ((y + 1) / (2 * x))
      have e : 2 * ((y + 1) / (2 * x)) * x = y + 1 := by grind
      grind
  · have k := Rat.mul_le_mul_of_nonneg_left (h (x / r)) hr
    have e1 : r * (2 * (x / r) * x) = 2 * x ^ 2 := by grind
    have e2 : r * (y + x / r * (x / r) * r) = r * y + x ^ 2 := by grind
    grind

theorem frac1 {s x t : Rat} (ht : t ≠ 0) (hx : x ≠ 0) : (1 + t) * s / (t * x) * (x * x) = (1 + 1 / t) * (s * x) := by
  have h1 := Rat.mul_inv_cancel t ht
  have h2 := Rat.mul_inv_cancel x hx
  rw [Rat.div_def, Rat.div_def, Rat.inv_mul_rev]
  generalize t⁻¹ = i at *
  generalize x⁻¹ = j at *
  grind
theorem frac2 {y d z : Rat} (hd : d ≠ 0) : y / d * (d / z) = y / z := by
  have h1 := Rat.mul_inv_cancel d hd
  simp only [Rat.div_def]
  generalize d⁻¹ = i at *
  generalize z⁻¹ = j at *
  grind

section
variable {a a' b b' c c' e m m' : Rat}
theorem Tri.of_le (h : a ≤ b + c * c * m) (hb : 0 ≤ b) (hm : 0 ≤ m) : Tri a b c m := by
  intro t ht
  have h1 := Rat.mul_nonneg (Rat.le_of_lt ht) hb
  have h2 := Rat.mul_nonneg (Rat.le_of_lt (one_div_pos ht)) (Rat.mul_nonneg (sq_pos c) hm)
  grind
theorem Tri.mono (h : Tri a b c m) (ha : a' ≤ a) (hb : b ≤ b') (hc : 0 ≤ c ∧ c ≤ c') (hm : 0 ≤ m ∧ m ≤ m') : Tri a' b' c' m' := by
  intro t ht
  have h0 := h t ht
  have p := one_div_pos ht
  have h1 := Rat.mul_le_mul_of_nonneg_left hb (show 0 ≤ 1 + t by grind)
  have c0 : 0 ≤ c' := Rat.le_trans hc.1 hc.2
  have h2 : c * c * m ≤ c' * c' * m' := mul_le_mul' (mul_le_mul' hc.2 hc.2 hc.1 c0) hm.2 hm.1 (sq_pos c')
  have h3 := Rat.mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 + 1 / t by grind)
  grind
theorem Tri.trans (h : Tri a b c m) (k : Tri b e c' m) (hc : 0 < c) (hc' : 0 < c') (hm : 0 ≤ m) : Tri a e (c + c') m := by
  have _ := hm
  intro t ht
  have tc := Rat.mul_pos ht hc
  have tc' := Rat.mul_pos ht hc'
  have d1 : 0 < c + c' + t * c' := by grind
  have d2 : 0 < c + c' := by grind
  have l := div_pos' tc d1
  have h1 := h _ l
  have h2 := Rat.mul_le_mul_of_nonneg_left (k _ (div_pos' tc' d2)) (show 0 ≤ 1 + t * c / (c + c' + t * c') by grind)
  have n1 := Rat.ne_of_gt d1
  have n2 := Rat.ne_of_gt d2
  have n3 := Rat.ne_of_gt ht
  have n4 := Rat.ne_of_gt hc
  have n5 := Rat.ne_of_gt hc'
  have e1 : 1 + t * c / (c + c' + t * c') = (1 + t) * (c + c') / (c + c' + t * c') := by grind
  have e2 : 1 + t * c' / (c + c') = (c + c' + t * c') / (c + c') := by grind
  have e3 : 1 + 1 / (t * c' / (c + c')) = (c + c' + t * c') / (t * c') := by grind
  have e4 : 1 + 1 / (t * c / (c + c' + t * c')) = (1 + t) * (c + c') / (t * c) := by grind
  have f1 : (1 + t) * (c + c') / (c + c' + t * c') * ((c + c' + t * c') / (c + c')) = 1 + t := by grind
  have f2 : (1 + t) * (c + c') / (c + c' + t * c') * ((c + c' + t * c') / (t * c')) * (c' * c') = (1 + 1 / t) * ((c + c') * c') := by rw [frac2 n1, frac1 n3 n5]
  have f3 : (1 + t) * (c + c') / (t * c) * (c * c) = (1 + 1 / t) * ((c + c') * c) := frac1 n3 n4
  rw [e4, e1] at h1
  rw [e3, e2, e1] at h2
  clear e1 e2 e3 e4 l h k
  generalize (1 + t) * (c + c') / (c + c' + t * c') = L at *
  generalize (c + c' + t * c') / (c + c') = X1 at *
  generalize (c + c' + t * c') / (t * c') = X2 at *
  generalize (1 + t) * (c + c') / (t * c) = X3 at *
  generalize 1 + 1 / t = Y at *
  rw [Rat.mul_add, ← Rat.mul_assoc L X1, f1, ← Rat.mul_assoc L X2, ← Rat.mul_assoc _ (c' * c'), f2] at h2
  rw [← Rat.mul_assoc X3, f3] at h1
  clear f1 f2 f3
  grind
theorem Tri.add (h : Tri a b c m) (k : Tri a' b' c m') : Tri (a + a') (b + b') c (m + m') := by
  intro t ht
  have := h t ht
  have := k t ht
  grind
theorem Tri.lsum {ι : Type} {l : List ι} {f g h : ι → Rat} (k : ∀ i ∈ l, Tri (f i) (g i) c (h i)) :
    Tri (lsum l f) (lsum l g) c (lsum l h) := by
  intro t ht
  have := lsum_mono (l := l) fun i hi => k i hi t ht
  rwa [lsum_add, lsum_mul_left, lsum_mul_left, lsum_mul_left] at this
theorem Tri.avg {ι : Type} [Enum ι] {f g h : ι → Rat} (k : ∀ i, Tri (f i) (g i) c (h i)) :
    Tri (avg f) (avg g) c (avg h) := by
  intro t ht
  have := avg_mono fun i => k i t ht
  rwa [avg_add, avg_mul_left, avg_mul_left, avg_mul_left] at this
theorem Tri.Es_on {n : Nat} {L} {H : Fn n} {f g h : Fn n → Rat} (k : ∀ H', Same L H H' → Tri (f H') (g H') c (h H')) :
    Tri (Es L f H) (Es L g H) c (Es L h H) := by
  intro t ht
  have := Es_mono_on fun H' s => k H' s t ht
  rwa [Es_add, Es_mul_left, Es_mul_left, Es_mul_left] at this
theorem Tri.Es {n : Nat} {L} {H : Fn n} {f g h : Fn n → Rat} (k : ∀ H', Tri (f H') (g H') c (h H')) :
    Tri (Es L f H) (Es L g H) c (Es L h H) := Tri.Es_on fun H' _ => k H'
theorem Tri.expect {ι : Type} (p : Prog Sig.empty ι) {f g h : ι → Rat} (k : ∀ i, Tri (f i) (g i) c (h i)) :
    Tri (p.expect f) (p.expect g) c (p.expect h) := by
  intro t ht
  have := Prog.expect_mono p fun i => k i t ht
  rwa [Prog.expect_add, Prog.expect_mul_left, Prog.expect_mul_left, Prog.expect_mul_left] at this
theorem Tri.zero (h : Tri a 0 c m) (hm : 0 ≤ m) : a ≤ c * c * m := by
  have x0 := Rat.mul_nonneg (sq_pos c) hm
  unfold Tri at h
  generalize c * c * m = X at *
  refine Rat.not_lt.mp fun lt => ?_
  have d : 0 < a - X := by grind
  have d' : 0 < X + 1 := by grind
  have k := Rat.mul_le_mul_of_nonneg_left (h _ (div_pos' d' d)) (Rat.le_of_lt d')
  have n1 := Rat.ne_of_gt d
  have n2 := Rat.ne_of_gt d'
  have e : (X + 1) * ((1 + (X + 1) / (a - X)) * 0 + (1 + 1 / ((X + 1) / (a - X))) * X) = (X + 1) * X + (a - X) * X := by grind
  rw [e] at k
  grind
theorem Tri.sq (x y : Rat) : Tri ((x + y) ^ 2) (x ^ 2) 1 (y ^ 2) := by
  intro t ht
  have k := Rat.mul_nonneg (Rat.le_of_lt (one_div_pos ht)) (sq_pos (t * x - y))
  have n := Rat.ne_of_gt ht
  have e : 1 / t * ((t * x - y) * (t * x - y)) = t * x ^ 2 - 2 * (x * y) + 1 / t * y ^ 2 := by grind
  rw [e] at k
  generalize 1 / t = u at *
  grind
/-- Trade the last two places: c^2 m is all that counts. -/
theorem Tri.scale (h : Tri a b c m) (k : c * c * m ≤ c' * c' * m') : Tri a b c' m' := by
  intro t ht
  have := h t ht
  have p := one_div_pos ht
  have := Rat.mul_le_mul_of_nonneg_left k (show 0 ≤ 1 + 1 / t by grind)
  grind
theorem Tri.left (h : Tri a b c m) (ha : a' ≤ a) : Tri a' b c m := fun t ht => Rat.le_trans ha (h t ht)
theorem Tri.right (h : Tri a b c m) (hb : b ≤ b') : Tri a b' c m := fun t ht => by
  have := h t ht
  have := Rat.mul_le_mul_of_nonneg_left hb (show 0 ≤ 1 + t by grind)
  grind
theorem Tri.of_le' (h : a ≤ b) (hb : 0 ≤ b) (hm : 0 ≤ m) : Tri a b c m :=
  Tri.of_le (by have := Rat.mul_nonneg (sq_pos c) hm; grind) hb hm
theorem Tri.refl (hb : 0 ≤ b) (hm : 0 ≤ m) : Tri b b c m := Tri.of_le' Rat.le_refl hb hm
/-- With radius zero, `Tri` is `≤`. -/
theorem Tri.le_of_zero (h : Tri a b 0 m) (hb : 0 ≤ b) : a ≤ b := by
  have _ := hb
  refine Rat.not_lt.mp fun lt => ?_
  have d : 0 < a - b := by grind
  have d' : 0 < b + 1 := by grind
  have k := h _ (div_pos' d d')
  have n := Rat.ne_of_gt d'
  have e : (a - b) / (b + 1) * b = (a - b) - (a - b) / (b + 1) := by grind
  have := div_pos' d d'
  generalize (a - b) / (b + 1) = t at *
  generalize 1 / t = u at *
  grind
/-- `trans` for radii that may be zero. -/
theorem Tri.trans' (h : Tri a b c m) (k : Tri b e c' m) (hc : 0 ≤ c) (hc' : 0 ≤ c') (hm : 0 ≤ m)
    (hb : 0 ≤ b) (he : 0 ≤ e) : Tri a e (c + c') m := by
  rcases Rat.le_iff_lt_or_eq.1 hc with p | p
  · rcases Rat.le_iff_lt_or_eq.1 hc' with p' | p'
    · exact h.trans k p p' hm
    · subst p'; rw [Rat.add_zero]; exact h.right (k.le_of_zero he)
  · subst p; rw [Rat.zero_add]; exact k.left (h.le_of_zero hb)
/-- A squared bound in terms of any upper bound `r` on the root of `b`. -/
theorem Tri.le_sq {r : Rat} (h : Tri a b c 1) (hb : 0 ≤ b) (hr : 0 < r) (hB : b ≤ r * r) (hc : 0 ≤ c) :
    a ≤ (r + c) ^ 2 := by
  rcases Rat.le_iff_lt_or_eq.1 hc with p | p
  · have k := (h.right hB) _ (div_pos' p hr)
    have n1 := Rat.ne_of_gt p
    have n2 := Rat.ne_of_gt hr
    have e1 : (1 + c / r) * (r * r) = r * r + c * r := by grind
    have e2 : (1 + 1 / (c / r)) * (c * c * 1) = c * c + c * r := by grind
    rw [e1, e2] at k; grind
  · subst p; have := h.le_of_zero hb; grind
theorem Tri.root {rt : Rat → Rat} {B : Rat} (hrt : Ctx.IsRoot rt) (h : Tri a b c 1) (hb : 0 ≤ b) (hB : b ≤ B)
    (hc : 0 ≤ c) : a ≤ (rt B + c) ^ 2 :=
  have k := hrt B (Rat.le_trans hb hB)
  h.le_sq hb k.1 (Rat.le_trans hB k.2) hc
theorem Tri.mul_left {s : Rat} (hs : 0 ≤ s) (h : Tri a b c m) : Tri (s * a) (s * b) c (s * m) := fun t ht => by
  have := Rat.mul_le_mul_of_nonneg_left (h t ht) hs
  grind
/-- `√a ≤ √b + √x` and `√x ≤ c √m`. -/
theorem Tri.of_one {x : Rat} (h : Tri a b 1 x) (k : x ≤ c * c * m) : Tri a b c m := h.scale (by grind)
end

end Faest
