import Flurry.Proof.Figures
import Nilas.Proof.AtRows
/-! # The bound in numbers for quantum adversaries -/
set_option exponentiation.threshold 1100
noncomputable section
open Common
namespace Flurry.Setup
open Classical Finset Function

/-- The root form costs a factor 1.008 and 126 times the square of the terms beside the root. -/
theorem guarded_root {G : Setting} {qS qD : ℕ} {b : Losses} {rest rest' x : ℝ} (h : rest ≤ rest') (h0 : 0 ≤ rest') (hx : 0 ≤ x) :
    guarded G qS qD b rest x ≤ b.collide + (qD ^ 2 / 2 ^ 384 + G.N ^ 2 / 2 ^ 256) +
      (1.008 * (rest' + G.N * qS / 2 ^ 256 + b.pairE) + 126 * (x + b.pairX) ^ 2) := by
  unfold guarded
  refine add_le_add le_rfl ?_
  have y0 : 0 ≤ rest' + G.N * qS / 2 ^ 256 + b.pairE := by positivity
  have h1 : √(rest + G.N * qS / 2 ^ 256 + b.pairE) ≤ √(rest' + G.N * qS / 2 ^ 256 + b.pairE) := Real.sqrt_le_sqrt (by linarith)
  have h2 := Real.sq_sqrt y0
  have h3 : (√(rest + G.N * qS / 2 ^ 256 + b.pairE) + x + b.pairX) ^ 2 ≤
      (√(rest' + G.N * qS / 2 ^ 256 + b.pairE) + (x + b.pairX)) ^ 2 := by
    rw [add_assoc]; gcongr
  generalize √(rest' + G.N * qS / 2 ^ 256 + b.pairE) = r at *
  nlinarith [sq_nonneg (r - 125 * (x + b.pairX))]
theorem beside_sq {x y a : ℝ} (hx : x ^ 2 ≤ 4 * (a * (1 / 2 ^ 320))) (hy : y ^ 2 ≤ 4 * (a * (1 / 2 ^ 256))) :
    126 * (x + 0 + y) ^ 2 ≤ 505 * (a / 2 ^ 256) := by
  have a0 : 0 ≤ a := by nlinarith [sq_nonneg y]
  have : (x + 0 + y) ^ 2 ≤ 1025 * x ^ 2 + (1 + 1 / 1024) * y ^ 2 := by nlinarith [sq_nonneg (32 * x - y / 32)]
  linarith
theorem quantum_sum {L c3 c dc a b e f g : ℝ} (S0 : 0 ≤ L) (h3 : 0 ≤ c3) (c0 : 0 ≤ c) (d0 : 0 ≤ dc) (ha : a ≤ 15 * c3 / 2 ^ 512)
    (hb : b ≤ 1 / 2 ^ 200) (he : e ≤ 1 / 2 ^ 200) (hf : f ≤ 1 / 2 ^ 180) (hg : g ≤ c * (1 / 2 ^ 256)) {y : ℝ}
    (hy : y ≤ 505 * (dc / 2 ^ 256)) : a + (b + e) + (1.008 * (1 / 2 ^ 200 + c * (1 / 2 ^ 319) + c * (1 / 2 ^ 320) +
      27 * c3 / 2 ^ 512 + 1.0005 * (2 * (1 / 2 ^ 333) + 1.0005 * (1 / 2 ^ 156 + (1.622 * L + 1 / 2 ^ 200))) + f + g) + y) ≤
      1.64 * L + c3 / 2 ^ 506 + (dc + c) / 2 ^ 247 + 3 / 2 ^ 157 := by
  linarith
/-- The root of the step to uniform pair keys joins the root of the game below. -/
theorem hashing_root {G : Setting} {qS qD m : ℕ} {b : Losses} {r : Rules} {rest rest' x t e : ℝ} (h : rest ≤ rest') (h0 : 0 ≤ rest')
    (hx : 0 ≤ x) (t0 : 0 ≤ t) (he : r.hideE 1 m (1 / 2 ^ 256) ≤ e) (e0 : 0 ≤ e) (X0 : 0 ≤ r.hideX 1 m (1 / 2 ^ 256)) :
    hashing r m (t + guarded G qS qD b rest x) ≤ 1.008 * (t + e + (b.collide + (qD ^ 2 / 2 ^ 384 + G.N ^ 2 / 2 ^ 256)) +
      (rest' + G.N * qS / 2 ^ 256 + b.pairE)) + 126 * (x + b.pairX + r.hideX 1 m (1 / 2 ^ 256)) ^ 2 := by
  unfold hashing guarded
  have y0 : 0 ≤ rest' + G.N * qS / 2 ^ 256 + b.pairE := by positivity
  have c0 : (0 : ℝ) ≤ b.collide + (qD ^ 2 / 2 ^ 384 + G.N ^ 2 / 2 ^ 256) := by positivity
  have z0 : (0 : ℝ) ≤ x + b.pairX := by positivity
  have h1 : √(rest + G.N * qS / 2 ^ 256 + b.pairE) ≤ √(rest' + G.N * qS / 2 ^ 256 + b.pairE) := Real.sqrt_le_sqrt (by linarith)
  rw [add_assoc (√_)]
  generalize rest' + G.N * qS / 2 ^ 256 + b.pairE = y at *
  generalize (b.collide : ℝ) + (qD ^ 2 / 2 ^ 384 + G.N ^ 2 / 2 ^ 256) = a at *
  generalize x + (b.pairX : ℝ) = z at *
  generalize r.hideX 1 m (1 / 2 ^ 256) = X at *
  have u0 := Real.sqrt_nonneg (rest + G.N * qS / 2 ^ 256 + b.pairE)
  generalize √(rest + G.N * qS / 2 ^ 256 + b.pairE) = u at *
  have s2 := Real.sq_sqrt (show 0 ≤ t + e + a + y by positivity)
  have h2 : u ≤ √(t + e + a + y) := h1.trans (Real.sqrt_le_sqrt (by linarith))
  have h3 : u ^ 2 ≤ y := (pow_le_pow_left₀ u0 h1 2).trans_eq (Real.sq_sqrt y0)
  have s0 := Real.sqrt_nonneg (t + e + a + y)
  generalize √(t + e + a + y) = s at *
  have h4 : √(t + (a + (u + z) ^ 2) + r.hideE 1 m (1 / 2 ^ 256)) ≤ s + z :=
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [mul_le_mul_of_nonneg_left h2 z0]⟩
  calc _ ≤ (s + (z + X)) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    _ ≤ _ := by nlinarith [sq_nonneg (s - 125 * (z + X))]
theorem beside_three {x y z a : ℝ} (hx : x ^ 2 ≤ 4 * (a * (1 / 2 ^ 320))) (hy : y ^ 2 ≤ 4 * (a * (1 / 2 ^ 256)))
    (hz : z ^ 2 ≤ 4 * (a * (1 / 2 ^ 256))) : 126 * (x + 0 + y + z) ^ 2 ≤ 2020 * (a / 2 ^ 256) := by
  have a0 : 0 ≤ a := by nlinarith [sq_nonneg y]
  have : (x + 0 + y + z) ^ 2 ≤ 1025 * x ^ 2 + (1 + 1 / 1024) * (y + z) ^ 2 := by nlinarith [sq_nonneg (32 * x - (y + z) / 32)]
  have : (y + z) ^ 2 ≤ 2 * y ^ 2 + 2 * z ^ 2 := by nlinarith [sq_nonneg (y - z)]
  linarith
theorem hashed_sum {L t c3 c dc a b e f g : ℝ} (S0 : 0 ≤ L) (t0 : 0 ≤ t) (h3 : 0 ≤ c3) (c0 : 0 ≤ c) (d0 : 0 ≤ dc)
    (ha : a ≤ 15 * c3 / 2 ^ 512) (hb : b ≤ 1 / 2 ^ 200) (he : e ≤ 1 / 2 ^ 200) (hf : f ≤ 1 / 2 ^ 180) (hg : g ≤ c * (1 / 2 ^ 256)) {y : ℝ}
    (hy : y ≤ 2020 * (dc / 2 ^ 256)) : 1.008 * (t + c * (1 / 2 ^ 256) + (a + (b + e)) + (1 / 2 ^ 200 + c * (1 / 2 ^ 319) + c * (1 / 2 ^ 320) +
      27 * c3 / 2 ^ 512 + 1.0005 * (2 * (1 / 2 ^ 333) + 1.0005 * (1 / 2 ^ 156 + (1.622 * L + 1 / 2 ^ 200))) + f + g)) + y ≤
      1.01 * t + 1.64 * L + c3 / 2 ^ 506 + (dc + c) / 2 ^ 245 + 3 / 2 ^ 157 := by
  linarith
/-- The bound with any upper bounds on the advantages of the solvers for keys, and a quarter of the last term to spare. -/
theorem quantum_of (H : Adversaries) (N T U : ℕ) (C : Finset (Fin N)) (h1 : #C < T) (h2 : T ≤ N) (h3 : N ≤ 128) :
    let G := Rows.setting true N T U C
    ∀ (I : SigScheme Bytes fun _ => Out) [Inhabited I.Sig] (K : Kem Bytes (fun _ => Out) PairKey) (S : Strings G K) qI,
    S.Apart → Bounded I K qI → ∀ (w q d h qS qD v c : ℕ) (𝒜 : Quantum.Attacker _ (Move G I K) Move.Reply (Output G I w)),
    𝒜.Caps Move.isHash 1 q d h → Moves 𝒜.shadow qS qD v → q + h + (mine G (2 * qS) + 7 * w + 2 * (qI + 1) * N ^ 2 * (qS + 2)) ≤ c →
    d ≤ q → c ≤ 2 ^ 256 → qS ≤ 2 ^ 64 → qD ≤ 2 ^ 64 → U + v ≤ 2 ^ 64 → let ℬ := toIdeal S 𝒜.shadow
    ∀ x : ℕ → ℝ, (∀ τ, |World.rom.mlwe65 (toKey 25 6 Strong.Past (Strong.wrap ℬ) τ)| ≤ x τ) →
    chance S 𝒜.shadow ≤ ∑ p ∈ Cᶜ, I.euf World.rom.env (toEuf S 𝒜.shadow p) +
      ∑ x ∈ pairs G, (K.cca World.rom.env (toKem S 𝒜.shadow x) + failure K) +
      1.01 * (if 1 < w then World.rom.msis65 (Strong.toMsis ℬ) else 0) +
      1.64 * ∑ τ ∈ range U, (x τ + World.rom.stmsis65 (Strong.toSis ℬ τ)) +
      c ^ 3 / 2 ^ 506 + (d + 1) * c / 2 ^ 245 + 3 / 2 ^ 157 := by
  intro G I _ K S qI ap bd w q d h qS qD v c 𝒜 caps mv hq hd hc hS hD hU ℬ x hx
  have fit := Rows.fit true N T U C h1 h2 (by simp only [Common.q]; omega)
  have keeps : G.Keeps 25 6 := Rows.keeps true N T U C
  have wide : G.Wide := (Rows.rowsFit.1 true N T U C h1 h2 (by simp only [Common.q]; omega)).2.2
  refine ((H G _ 25 6 fit keeps I K S qI ap bd w qS qD v q).2 𝒜 d h caps mv).trans ?_
  simp only [bound, Strong.terms, add_assoc (_ + ∑ x ∈ pairs G, _)]
  refine add_le_add le_rfl ?_
  set L := ∑ τ ∈ range U, (x τ + World.rom.stmsis65 (Strong.toSis ℬ τ))
  have s0 (τ) : 0 ≤ World.rom.stmsis65 (Strong.toSis ℬ τ) := ENNReal.toReal_nonneg
  have S0 : 0 ≤ L := sum_nonneg fun τ _ => add_nonneg ((abs_nonneg _).trans (hx τ)) (s0 τ)
  have v64 : (v : ℝ) ≤ 2 ^ 64 := by exact_mod_cast (by omega : v ≤ 2 ^ 64)
  have r1 : rounding v ≤ 1.0005 := exp_small (by positivity) (by rw [div_le_iff₀ (by positivity)]; linarith)
  have r0 : 1 ≤ rounding v := Real.one_le_exp (by positivity)
  have e1 : Real.exp (v / 2 ^ 97) ≤ 1.0005 := exp_small (by positivity) (by rw [div_le_iff₀ (by positivity)]; linarith)
  have p1 : (1 + 1 / 2 ^ 77 : ℝ) ^ (G.U + v) ≤ 1.0005 := by
    refine (pow_le_pow_left₀ (by positivity) (b := Real.exp (1 / 2 ^ 77)) (by linarith [Real.add_one_le_exp (1 / 2 ^ 77 : ℝ)]) _).trans ?_
    rw [← Real.exp_nat_mul]
    have : ((G.U + v : ℕ) : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hU
    exact exp_small (by positivity) (by rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith)
  have U64 : (G.U : ℝ) ≤ 2 ^ 64 := by exact_mod_cast (by omega : U ≤ 2 ^ 64)
  have k1 : keyTerms 25 6 Strong.Past (Strong.wrap ℬ) v (fun τ => World.rom.stmsis65 (Strong.toSis ℬ τ)) ≤
      1.622 * L + 1 / 2 ^ 200 := by
    refine le_trans (sum_le_sum fun τ _ => (one_key r0 r1 (Real.exp_pos _).le Rows.rowsFit.2.1 (s0 τ) (by positivity)).trans
      (add_le_add (mul_le_mul_of_nonneg_left (add_le_add (hx τ) le_rfl) (by norm_num)) le_rfl)) ?_
    rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
    exact add_le_add le_rfl (twins U64)
  set n₀ := 2 * (qI + 1) * N ^ 2 * (qS + 2)
  set m := mine G (2 * qS)
  have hN : q + h + (m + 1 * (7 * w) + 1 * n₀) ≤ c := by omega
  have N7 : (N : ℝ) ≤ 128 := by exact_mod_cast h3
  have S64 : (qS : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hS
  have D64 : (qD : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hD
  have c0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have up {x y : ℝ} (h : x ≤ y) (h0 : 0 ≤ y) : (x.toNNReal : ℝ) ≤ y := by rw [Real.coe_toNNReal']; exact max_le h h0
  have up2 {x y : ℝ} (h0 : 0 ≤ x) (h : x ^ 2 ≤ y) : (x.toNNReal : ℝ) ^ 2 ≤ y := by rwa [Real.coe_toNNReal _ h0]
  have pos (μ : ℝ) (o) : 0 ≤ (Rules.quantum q d h).hideX 1 o μ := by simp only [Rules.quantum, Gains.quantum]; positivity
  have D320 : (qD : ℝ) / 2 ^ 384 ≤ 1 / 2 ^ 320 := by rw [div_le_iff₀ (by positivity)]; linarith
  set b := Losses.of (((Rules.quantum q d h).under id (2 * (qI + 1) * G.N ^ 2 * (qS + 2))).under id (7 * w)) m G.N qD v with hb
  have b1 : (b.collide : ℝ) ≤ 15 * c ^ 3 / 2 ^ 512 := up (Nilas.Rows.collide_le hN hd) (by positivity)
  have b2 : (b.pairE : ℝ) ≤ c * (1 / 2 ^ 256) := up (Nilas.Rows.hideE_le (d := d) hN (by positivity)) (by positivity)
  have b3 : (b.seedE : ℝ) ≤ c * (1 / 2 ^ 320) :=
    up ((Nilas.Rows.hideE_le (d := d) hN (by positivity)).trans (mul_le_mul_of_nonneg_left D320 c0)) (mul_nonneg c0 (by norm_num))
  have b4 : (b.factorE : ℝ) ≤ 27 * c ^ 3 / 2 ^ 512 := up (Nilas.Rows.factor_le (d := d) hN) (by positivity)
  have b5 : (b.point : ℝ) ≤ 2 * (1 / 2 ^ 333) := up (by
    refine ShortLived.Rows.set_le (q := q) (d := d) (h := h) (k := 2) (n := m + 2 * (7 * w) + 2 * n₀) (s := 2 ^ 257) ?_
      (by positivity) (by positivity) ?_ (by norm_num)
    · exact_mod_cast (by omega : 2 * q + (m + 2 * (7 * w) + 2 * n₀ + 2 * h) ≤ 2 ^ 257)
    · calc _ ≤ (2 : ℝ) ^ 257 * (16 * (128 + 1) * 2 ^ 64 / 2 ^ 1000) := by gcongr; exact N7
        _ ≤ _ := by norm_num) (by positivity)
  have x1 : (b.pairX : ℝ) ^ 2 ≤ 4 * (d * c * (1 / 2 ^ 256)) := up2 (pos _ 0) (Nilas.Rows.hideX_sq (d := d) hN (by positivity))
  have x2 : (b.seedX : ℝ) ^ 2 ≤ 4 * (d * c * (1 / 2 ^ 320)) :=
    up2 (pos _ 0) ((Nilas.Rows.hideX_sq (d := d) hN (by positivity)).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left D320 (mul_nonneg (Nat.cast_nonneg _) c0)) (by norm_num)))
  have df : deferred Strong.Past (Strong.wrap ℬ) v ≤ 1 / 2 ^ 156 := by
    rw [deferred, if_pos wide, div_le_iff₀ (by positivity)]; linarith
  have inner : (1 + 1 / 2 ^ 77 : ℝ) ^ (G.U + v) * (b.point + Real.exp (v / 2 ^ 97) * (deferred Strong.Past (Strong.wrap ℬ) v +
      keyTerms 25 6 Strong.Past (Strong.wrap ℬ) v fun τ => World.rom.stmsis65 (Strong.toSis ℬ τ))) ≤
      1.0005 * (2 * (1 / 2 ^ 333) + 1.0005 * (1 / 2 ^ 156 + (1.622 * L + 1 / 2 ^ 200))) :=
    (mul_le_mul_of_nonneg_left (add_le_add b5 ((mul_le_mul_of_nonneg_left (add_le_add df k1) (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_right e1 (by positivity)))) (by positivity)).trans (mul_le_mul_of_nonneg_right p1 (by positivity))
  obtain ⟨t1, t2, -, t4, t5⟩ := smalls (m := 0) N7 S64 D64 (by norm_num)
  have t3 : (m : ℝ) * (2 * qS : ℕ) / 2 ^ 384 ≤ c * (1 / 2 ^ 319) := by
    have : (m : ℝ) ≤ c := by exact_mod_cast (by omega : m ≤ c)
    push_cast
    calc _ ≤ (c : ℝ) * (2 * 2 ^ 64) / 2 ^ 384 := by gcongr
      _ = _ := by ring
  unfold Flurry.terms
  have hN' : q + h + (m + 1 * n₀) ≤ c := by omega
  refine (hashing_root (e := c * (1 / 2 ^ 256)) (rest' := 1 / 2 ^ 200 + c * (1 / 2 ^ 319) + c * (1 / 2 ^ 320) + 27 * c ^ 3 / 2 ^ 512 +
    1.0005 * (2 * (1 / 2 ^ 333) + 1.0005 * (1 / 2 ^ 156 + (1.622 * L + 1 / 2 ^ 200))))
    (add_le_add (add_le_add (add_le_add (add_le_add t1 t3) b3) b4) inner) (by have := pow_nonneg c0 3; linarith) (by positivity)
    (twin_nonneg ℬ) (Nilas.Rows.hideE_le (d := d) hN' (by positivity)) (mul_nonneg c0 (by norm_num)) (pos _ 0)).trans
    ((hashed_sum S0 (twin_nonneg ℬ) (by positivity) c0 (by positivity) b1 t2 t4 t5 b2
      (beside_three x2 x1 (Nilas.Rows.hideX_sq (d := d) hN' (by positivity)))).trans_eq (by ring))
theorem quantumFigures_of (H : Adversaries) : QuantumFigures := by
  intro N T U C h1 h2 h3 G I _ K S qI ap bd w q d h qS qD v c 𝒜 caps mv hq hd hc hS hD hU
  exact (quantum_of H N T U C h1 h2 h3 I K S qI ap bd w q d h qS qD v c 𝒜 caps mv hq hd hc hS hD hU _ fun _ => le_rfl).trans
    (add_le_add le_rfl (by norm_num))
end Flurry.Setup
