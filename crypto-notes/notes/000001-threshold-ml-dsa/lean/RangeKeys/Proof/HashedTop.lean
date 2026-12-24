import RangeKeys.Proof.HashedCount
import RangeKeys.Proof.HashedDraw
import RangeKeys.Proof.ListsSim
import RangeKeys.Proof.ListsQuantum
import Common.Hops.Proof.Mono
/-! # The claims on names that are digests, from the hops -/
set_option exponentiation.threshold 1100
noncomputable section
namespace RangeKeys.Hashed
open Common Common.Hop ShortLived RangeKeys.Lists Classical Finset Function
open scoped BigOperators
variable {G : Setting} {B : Book G} {X : Full.Dealing G} {E : Fin G.f ↪ Party G} {w : ℕ}

theorem reduces_of (h1 : Splits) (h2 : Collides) (h3 : Factors) (h4 : Simulates) : Reduces := by
  intro G B X c E w hB 𝒜 n m v hA hv
  refine ⟨?_, fun F => ⟨pool_fit hB _, (counts G B X c F E w hB 𝒜 n m hA).1, (counts G B X c F E w hB 𝒜 n m hA).2.1 v hv⟩⟩
  have a := h1 G B X E w hB 𝒜
  have b := h2 G B X 𝒜 n v hA.1 hv
  have d := h3 G B X c 𝒜 n v hA.1 hv
  have e : (𝔼 F, keptAt c F 𝒜) ≤ 𝔼 F, Full.chance (toFixed c F E 𝒜) InSession := expect_le_expect fun F _ =>
    (h4 G B X c F E w hB 𝒜).trans (Lists.simulates (bare G) _ _ E 0 (pool_fit hB _) _)
  rw [price]; linarith
theorem unforgeable_of (h : Reduces) (few : FewSessions) : Unforgeable := by
  intro G B X c E w hB hX W eS μ fit 𝒜 n m v hA hv
  obtain ⟨a, b⟩ := h G B X c E w hB 𝒜 n m v hA hv
  refine a.trans (add_le_add le_rfl (expect_le_expect fun F _ => ?_))
  obtain ⟨f, k, u⟩ := b F
  obtain ⟨p, r⟩ := Lists.counts (bare G) _ (bareDealing X) E 0 f _ _ m _ k u
  exact few (bare (bare G)) (bareDealing (bareDealing X)) E 0 (bare_fit f.base) hX W eS μ fit _ _ m _ _ p
    (Lists.opens (bare G) _ _ E _) r
theorem parts_card (c : Cut G) : (c.M : ℝ) * 2 ^ G.N = 2 ^ 512 := by
  have := Fintype.card_congr c.parts
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_pi, ZMod.card, prod_const, card_univ] at this
  have e : c.M * 2 ^ G.N = 2 ^ 512 := this.symm.trans (by norm_num)
  exact_mod_cast e
theorem over_parts (c : Cut G) (x : ℝ) : x / c.M = x * 2 ^ G.N / 2 ^ 512 := by
  have h := parts_card c
  have m : (c.M : ℝ) ≠ 0 := fun z => by rw [z, zero_mul] at h; exact absurd h (by positivity)
  rw [← h, mul_div_mul_right _ _ (by positivity)]
theorem shown_added (c : Cut G) (F) (n : ℕ) : (shown c F B).added 0 (n + 2) = ((G.N + 4) * G.Λ + 3 * G.N + 4) * (n + 4) := by
  simp [Pool.added]
theorem le_more (n m : ℕ) : 2 * (n + 2) ≤ B.more w n m ∧ m ≤ (bare G).extra 0 (sent G (n + 2)) m := by
  refine ⟨?_, ?_⟩
  · unfold Book.more; nlinarith [Nat.zero_le (((G.N + 4) * G.Λ + 3 * G.N) * (n + 4)), Nat.zero_le (B.added w n),
      Nat.zero_le ((bare G).extra 0 (sent G (n + 2)) m)]
  · unfold Setting.extra; nlinarith [Nat.zero_le (2 * G.N * G.Λ + G.N * 0), Nat.zero_le (sent G (n + 2))]
/-- The mean of the signed lattice terms, at solvers that draw the functions. -/
theorem few_le {r : Row} (hr : G.OnRow r) (c : Cut G) (𝒜 : Adversary B X) (m : ℕ) :
    (𝔼 F, latticeFew (G := bare (bare G)) E (toStart c F E 𝒜) B.most r.widths (1 / 2 ^ 77)) ≤ lattice c E 𝒜 m r.widths 0 1.004 := by
  obtain ⟨-, -, -, fac⟩ := Rows.rowsFit r hr.1 G.L
  rw [← hr.signer] at fac
  simp only [lattice, latticeFew, zero_mul, zero_add, expect_sum_comm, expect_add_distrib, ← mul_expect, mlwe_drawn, stmsis_drawn, mul_sum]
  exact sum_le_sum fun τ _ => Rows.lattice_le (fac hr.2.2.2.2.2.2) _ (expect_nonneg fun _ _ => Rows.stmsis_nonneg _)
theorem lattice_nonneg (c : Cut G) (𝒜 : Adversary B X) (m : ℕ) (W : Widths) : 0 ≤ lattice c E 𝒜 m W 0 1 := by
  simp only [lattice, zero_mul, zero_add, one_mul]
  exact sum_nonneg fun _ _ => add_nonneg (le_max_left _ _) (Rows.stmsis_nonneg _)
theorem lattice_eq (c : Cut G) (𝒜 : Adversary B X) (m : ℕ) (W : Widths) (x y : ℝ) :
    lattice c E 𝒜 m W x y = x * msisTerm c E 𝒜 m + y * lattice c E 𝒜 m W 0 1 := by simp only [lattice, zero_mul, zero_add, one_mul]
/-- The signed side for one signer at each rank bounds a sum of chances. -/
theorem side_nonneg {G : Setting} {X : Full.Dealing G} {E} (H : Hops) (rc : RankCounts) (hG : G.Fit E w) {W eS μ}
    (fit : G.signer.Fit W eS μ) {𝒜 : Full.Adversary G X} {n m : ℕ} (u : ℕ) {v : Rules} (hA : Full.Asks 𝒜 n m)
    (hv : v.Bounds Full.Move.isHash 𝒜) :
    0 ≤ u * v.set 2 (4 * G.L + 8 * m + 4 + G.extra w n m) G.L (G.L * μ) + latticeFew E (Full.toBase E 𝒜) u W eS := by
  have hB := Full.toBase_asks E hA
  have hvB := Full.toBase_bounds (E := E) hA hv
  refine (sum_nonneg fun _ _ => ENNReal.toReal_nonneg).trans ((sum_le_sum fun j (_ : j ∈ range u) => H.one G.signer W eS μ fit _ m _
    (rc G E w hG _ n m _ hB hvB j).2 (rc G E w hG _ n m _ hB hvB j).1).trans (le_of_eq ?_))
  simp only [latticeFew, Rules.under, add_assoc, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, one_mul, mul_zero, add_zero]
  rfl
theorem price_counted (c : Cut G) {k n t : ℕ} (ht : k + 2 * (n + 2) ≤ t) :
    price c (Rules.counted k) n ≤ t ^ 2 * 2 ^ G.N / 2 ^ 511 := by
  simp only [price, Rules.counted, Gains.counted, over_parts, Nat.cast_one, one_mul]
  have x1 : (k : ℝ) + (2 * (n + 2) : ℕ) ≤ t := by exact_mod_cast ht
  have x2 : (k : ℝ) + (n + 2 : ℕ) ≤ t := by exact_mod_cast (show k + (n + 2) ≤ t by omega)
  have x0 : (0 : ℝ) ≤ k + (2 * (n + 2) : ℕ) := by positivity
  have x3 : (0 : ℝ) ≤ k + (n + 2 : ℕ) := by positivity
  generalize (k : ℝ) + (2 * (n + 2) : ℕ) = x at x0 x1
  generalize (k : ℝ) + (n + 2 : ℕ) = z at x2 x3
  have p : (1 : ℝ) ≤ 2 ^ G.N := one_le_pow₀ one_le_two
  have y : x * (x - 1) / 2 ≤ t ^ 2 / 2 := by nlinarith
  have y' : z * (z - 1) / 2 ≤ t ^ 2 / 2 := by nlinarith
  have y0 : (0 : ℝ) ≤ t ^ 2 / 2 := by positivity
  rw [mul_one_div, ← mul_div_assoc, ← add_div, show (t : ℝ) ^ 2 * 2 ^ G.N / 2 ^ 511 = 2 * (t ^ 2 * 2 ^ G.N) / 2 ^ 512 by ring]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right y' (zero_le_one.trans p), mul_le_mul_of_nonneg_left p y0]
theorem price_quantum (c : Cut G) {k d h n t : ℕ} (ht : k + h + 2 * (n + 2) ≤ t) (hd : d ≤ k) :
    price c (Rules.quantum k d h) n ≤ t ^ 3 * 2 ^ G.N / 2 ^ 506 + t ^ 3 / 2 ^ 508 := by
  have x1 : (k : ℝ) + h + (2 * (n + 2) : ℕ) ≤ t := by exact_mod_cast ht
  have x3 : (k : ℝ) + h + (n + 2 : ℕ) ≤ t := by exact_mod_cast (show k + h + (n + 2) ≤ t by omega)
  have x2 : (d : ℝ) ≤ k := by exact_mod_cast hd
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have h0 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have o0 : (0 : ℝ) ≤ (2 * (n + 2) : ℕ) := Nat.cast_nonneg _
  have o1 : (0 : ℝ) ≤ (n + 2 : ℕ) := Nat.cast_nonneg _
  simp only [price, Rules.quantum, Gains.quantum, Nat.cast_one, one_mul, mul_one, show max ((2 : ℝ) - 1) 0 = 1 by norm_num]
  generalize ((2 * (n + 2) : ℕ) : ℝ) = o at x1 o0 ⊢
  generalize ((n + 2 : ℕ) : ℝ) = o' at x3 o1 ⊢
  have r1 : √(2 * (d + h) * (k + h)) ≤ 3 / 2 * t := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  have r2 : (2 * √(2 * (d + h) * (k + h)) + o) ^ 2 * ((k + h + o) * (1 / 2 ^ 512)) ≤ (4 * t) ^ 2 * (t * (1 / 2 ^ 512)) := by
    gcongr; linarith
  have r3 : Real.pi ^ 2 * (2 * k + (o' + h)) ^ 3 / (3 * c.M) ≤ t ^ 3 * 2 ^ G.N / 2 ^ 507 := by
    rw [← div_div, over_parts]
    have : Real.pi ^ 2 * (2 * k + (o' + h)) ^ 3 / 3 ≤ 32 * t ^ 3 := by
      have p : Real.pi ^ 2 ≤ 12 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
      calc _ ≤ 12 * (2 * (t : ℝ)) ^ 3 / 3 := by gcongr; linarith
        _ = _ := by ring
    calc _ ≤ 32 * (t : ℝ) ^ 3 * 2 ^ G.N / 2 ^ 512 := by gcongr
      _ = _ := by ring
  have r4 : (4 * (t : ℝ)) ^ 2 * (t * (1 / 2 ^ 512)) = t ^ 3 / 2 ^ 508 := by ring
  have r5 : (t : ℝ) ^ 3 * 2 ^ G.N / 2 ^ 506 = 2 * (t ^ 3 * 2 ^ G.N / 2 ^ 507) := by ring
  linarith
theorem atRows_of (H : Hops) (ranks : Ranks) (rc : RankCounts) (h : Reduces) : AtRows := by
  intro G B X c E w hB hX r hr hU 𝒜 k n m t hA hk ht ht'
  obtain ⟨fit, -⟩ := Rows.rowsFit r hr.1 G.L
  rw [← hr.signer] at fit
  obtain ⟨a, b⟩ := h G B X c E w hB 𝒜 n m _ hA ((rulesMeet _ _ _ _ _).1 𝒜 k hk)
  obtain ⟨m0, m1⟩ := le_more (B := B) (w := w) n m
  have t0 : (t : ℝ) ≤ 2 ^ 130 := by exact_mod_cast ht'
  have one (F) : Full.chance (toFixed c F E 𝒜) InSession ≤ ((if m ≤ 1 then 0 else World.rom.msis65 (toMsis (toStart c F E 𝒜))) +
      latticeFew (G := bare (bare G)) E (toStart c F E 𝒜) B.most r.widths (1 / 2 ^ 77)) + 1 / 2 ^ 249 := by
    obtain ⟨f, as, -⟩ := b F
    obtain ⟨p, d⟩ := Lists.counts (bare G) _ (bareDealing X) E 0 f _ _ m _ as
      ((rulesMeet _ _ _ _ _).1 _ _ ((counts G B X c F E w hB 𝒜 n m hA).2.2 k hk))
    rw [counted_under, shown_added] at d
    have e := few_gains H ranks rc (bare (bare G)) (bareDealing (bareDealing X)) E 0 (bare_fit f.base) hX _ _ _ fit _ _ _ m _ p
      (Lists.opens (bare G) _ _ E _) d
    have c0 : 2 * ((k + B.added w n + ((G.N + 4) * G.Λ + 3 * G.N + 4) * (n + 4) : ℕ) : ℝ) +
        ((bare G).extra 0 (sent G (n + 2)) m : ℕ) ≤ 2 ^ 130 := by
      refine le_trans ?_ t0
      exact_mod_cast (show _ ≤ t by unfold Book.more at ht; omega)
    have c1 : (m : ℝ) ≤ 2 ^ 130 := by exact_mod_cast (show m ≤ 2 ^ 130 by unfold Book.more at ht; omega)
    have c2 : (G.L : ℝ) ≤ 4640 := by exact_mod_cast hr.2.2.2.2.2.2.trans (Rows.cap_le r hr.1)
    have c3 : (B.most : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hU
    change _ ≤ (if m ≤ 1 then 0 else World.rom.msis65 (toMsis (toStart c F E 𝒜))) +
      latticeFew (G := bare (bare G)) E (toStart c F E 𝒜) B.most r.widths (1 / 2 ^ 77) + (2 * _ + ((bare G).extra 0 (sent G (n + 2)) m : ℕ) : ℝ) ^ 2 / 2 ^ 512 +
      2 * (2 * _ + ((bare G).extra 0 (sent G (n + 2)) m : ℕ) : ℝ) / q ^ 17 +
      B.most * G.L * ((2 * _ + ((bare G).extra 0 (sent G (n + 2)) m : ℕ) : ℝ) + 4 * G.L + 8 * m + 4) * _ at e
    have z : (0 : ℝ) ≤ 2 * ((k + B.added w n + ((G.N + 4) * G.Λ + 3 * G.N + 4) * (n + 4) : ℕ) : ℝ) +
        ((bare G).extra 0 (sent G (n + 2)) m : ℕ) := by positivity
    generalize 2 * ((k + B.added w n + ((G.N + 4) * G.Λ + 3 * G.N + 4) * (n + 4) : ℕ) : ℝ) +
        ((bare G).extra 0 (sent G (n + 2)) m : ℕ) = s at e c0 z
    have t1 : s ^ 2 / 2 ^ 512 ≤ (2 ^ 130) ^ 2 / 2 ^ 512 := by gcongr
    have t2 : 2 * s / (q : ℝ) ^ 17 ≤ 2 * 2 ^ 130 / (q : ℝ) ^ 17 := by gcongr
    have t3 : (B.most : ℝ) * G.L * (s + 4 * G.L + 8 * m + 4) * (16 / 2 ^ 1000) ≤
        2 ^ 40 * 4640 * (2 ^ 130 + 4 * 4640 + 8 * 2 ^ 130 + 4) * (16 / 2 ^ 1000) := by gcongr
    have t4 : ((2 : ℝ) ^ 130) ^ 2 / 2 ^ 512 + 2 * 2 ^ 130 / (q : ℝ) ^ 17 +
        2 ^ 40 * 4640 * (2 ^ 130 + 4 * 4640 + 8 * 2 ^ 130 + 4) * (16 / 2 ^ 1000) ≤ 1 / 2 ^ 249 := by norm_num [q]
    linarith
  have e := expect_le_expect (s := univ) fun F _ => one F
  rw [expect_add_distrib, expect_add_distrib, expect_const univ_nonempty, msisTerm_eq] at e
  have l := few_le (E := E) hr c 𝒜 m
  have pr := price_counted c (k := k) (n := n) (t := t) (by omega)
  rw [lattice_eq] at l ⊢
  linarith
theorem quantum_under (k d h a b : ℕ) {j : ℕ} (hj : 1 ≤ j) : let v := ((Rules.quantum k d h).under (max · 1) a).under id b
    let v' := (Rules.quantum k d h).under id (a + b)
    v.hideX j = v'.hideX j ∧ v.hideE j = v'.hideE j ∧ v.collide j = v'.collide j ∧ v.factor j = v'.factor j ∧ v.set j = v'.set j := by
  simp only [Rules.under, Gains.under, id, max_eq_left hj]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (funext n; congr 1; ring)
theorem under_again (v : Rules) (a : ℕ) : (v.under (max · 1) 0).under (max · 1) a = v.under (max · 1) a := by
  simp only [Rules.under, Gains.under, max_assoc, max_self, mul_zero, add_zero]
theorem price_again (c : Cut G) (v : Rules) (n : ℕ) : price c (v.under (max · 1) 0) n = price c v n := by
  simp only [price, Rules.under, Gains.under, max_self, mul_zero, add_zero]
theorem rest_again (c : Cut G) (F) (𝒜 : Adversary B X) (W eS μ n m) (v : Rules) :
    rest c F E 𝒜 W eS μ w n m (v.under (max · 1) 0) = rest c F E 𝒜 W eS μ w n m v := by simp only [rest, under_again]
/-- The rules, read at weights of at least 1. -/
theorem rules_again {I Q α : Type} {R : Q → Type} {o : Q → Bool} {A : I → Prog Q R α} {v : Rules} (h : v.Bounds o A) :
    (v.under (max · 1) 0).Bounds o A := ⟨under_mono h.1 fun _ => le_max_left .., fun _ _ m μ hμ =>
  (h.2 _ _ m μ hμ).mono (le_max_left ..) (Nat.le_add_right ..) le_rfl le_rfl le_rfl⟩
theorem quantum_weighed (H : Hops) (rc : RankCounts) (hR : Reduces) (hQ : Unforgeable) : ∀ (G : Setting) (B : Book G)
    (X : Full.Dealing G) (c : Cut G) E w, B.Fit E w → X.Fit → ∀ row, G.OnRow row → B.most ≤ 2 ^ 40 →
    ∀ (𝒜 : Adversary B X) (k d h n m t : ℕ), ((Rules.quantum k d h).under (max · 1) 0).Bounds Move.isHash 𝒜 → Asks 𝒜 n m →
    k + h + B.more w n m ≤ t → d ≤ k → t ≤ 2 ^ 256 → chance 𝒜 ≤ forged 𝒜 + lattice c E 𝒜 m row.widths 1.001 1.007 +
      (t ^ 3 / 2 ^ 503 + (d + 1) * t / 2 ^ 377 + 1 / 2 ^ 269 + t ^ 3 * 2 ^ G.N / 2 ^ 506 + t ^ 3 / 2 ^ 508) := by
  intro G B X c E w hB hX r hr hU 𝒜 k d h n m t caps hA hc hd hc'
  obtain ⟨fit, -⟩ := Rows.rowsFit r hr.1 G.L
  rw [← hr.signer] at fit
  have b := hQ G B X c E w hB hX _ _ _ fit _ n m _ hA caps
  simp only [price_again, rest_again] at b
  obtain ⟨m0, m1⟩ := le_more (B := B) (w := w) n m
  have n3 : (0 : ℝ) ≤ t ^ 3 := by positivity
  have one (F) : rest c F E 𝒜 r.widths (1 / 2 ^ 77) (16 / 2 ^ 1000) w n m (.quantum k d h) ≤
      (1.001 * (if m ≤ 1 then 0 else World.rom.msis65 (toMsis (toStart c F E 𝒜))) +
        1.001 * 1.001 * latticeFew (G := bare (bare G)) E (toStart c F E 𝒜) B.most r.widths (1 / 2 ^ 77)) +
      (t ^ 3 / 2 ^ 503 + (d + 1) * t / 2 ^ 377 + 1 / 2 ^ 269) := by
    obtain ⟨f, as, u⟩ := (hR G B X c E w hB _ n m _ hA caps).2 F
    rw [under_again] at u
    obtain ⟨p₁, p₂⟩ := Lists.counts (bare G) _ (bareDealing X) E 0 f _ _ m _ as u
    have p := side_nonneg (G := bare (bare G)) (X := bareDealing (bareDealing X)) H rc (bare_fit f.base) fit B.most p₁ p₂
    obtain ⟨e1, e2, -, e4, -⟩ := quantum_under k d h (B.added w n) (((G.N + 4) * G.Λ + 3 * G.N + 4) * (n + 4)) le_rfl
    obtain ⟨-, -, e3, -, e5⟩ := quantum_under k d h (B.added w n) (((G.N + 4) * G.Λ + 3 * G.N + 4) * (n + 4)) one_le_two
    simp only [rest, innerFew, liftFew, shown_added, e1, e2, e3, e4, e5] at p ⊢
    unfold Book.more at hc
    rw [show (bare G).extra 0 (sent G (n + 2)) m = (bare (bare G)).extra 0 (sent G (n + 2)) m from rfl] at hc m1
    change 0 ≤ _ * Rules.set _ 2 (4 * G.L + 8 * m + 4 + (bare (bare G)).extra 0 (sent G (n + 2)) m) G.L _ +
      latticeFew (G := bare (bare G)) E (toStart c F E 𝒜) B.most r.widths (1 / 2 ^ 77) at p
    generalize (bare (bare G)).extra 0 (sent G (n + 2)) m = o at hc m1 p ⊢
    generalize B.added w n + ((G.N + 4) * G.Λ + 3 * G.N + 4) * (n + 4) = a at hc p ⊢
    have hc : k + h + 2 * a + o ≤ t := by omega
    have c1 : (G.L : ℝ) ≤ 4640 := by exact_mod_cast hr.2.2.2.2.2.2.trans (Rows.cap_le r hr.1)
    have c2 : (k + h + 2 * a + o : ℝ) ≤ 2 ^ 256 := by exact_mod_cast hc.trans hc'
    have c3 : (m : ℝ) ≤ 2 ^ 256 := by exact_mod_cast (show m ≤ 2 ^ 256 by omega)
    have c4 : (B.most : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hU
    have g : ((Rules.quantum k d h).under id a).set 2 (4 * G.L + 8 * m + 4 + o) G.L (G.L * (16 / 2 ^ 1000)) ≤ 2 * (1 / 2 ^ 361) := by
      refine Rows.set_le (d := d) (s := 2 ^ 260) ?_ (by positivity) (by positivity) ?_ (by norm_num)
      · have : (0 : ℝ) ≤ o := Nat.cast_nonneg _
        have : (0 : ℝ) ≤ a := Nat.cast_nonneg _
        simp only [id]; push_cast; linarith [show (4 * 4640 + 4 : ℝ) ≤ 2 ^ 256 by norm_num]
      · calc _ ≤ (2 : ℝ) ^ 260 * (4640 * (16 / 2 ^ 1000)) := by gcongr
          _ ≤ _ := by norm_num
    have g' := (mul_le_mul_of_nonneg_left g (Nat.cast_nonneg B.most)).trans (show _ ≤ (2 : ℝ) ^ 40 * (2 * (1 / 2 ^ 361)) by gcongr)
    have i := inner_lift hc le_rfl p hd
    have z : 0 ≤ if m ≤ 1 then 0 else World.rom.msis65 (toMsis (toStart c F E 𝒜)) := by
      split; exacts [le_rfl, ENNReal.toReal_nonneg]
    have dc : (0 : ℝ) ≤ (d + 1) * t := by positivity
    have j := outer_lift (d := d) hc (add_le_add (le_refl (if m ≤ 1 then 0 else World.rom.msis65 (toMsis (toStart c F E 𝒜)))) i)
      (by positivity)
    simp only [liftFew] at j
    refine j.trans ?_
    linarith
  have e := expect_le_expect (s := univ) fun F _ => one F
  rw [expect_add_distrib, expect_add_distrib, expect_const univ_nonempty, ← mul_expect, ← mul_expect, msisTerm_eq] at e
  have l := few_le (E := E) hr c 𝒜 m
  have z := lattice_nonneg (E := E) c 𝒜 m r.widths
  have pr := price_quantum c (h := h) (n := n) (t := t) (by omega) hd
  rw [lattice_eq] at l ⊢
  linarith
theorem quantum_core (H : Hops) (rc : RankCounts) (hR : Reduces) (hQ : Unforgeable) : ∀ (G : Setting) (B : Book G)
    (X : Full.Dealing G) (c : Cut G) E w, B.Fit E w → X.Fit → ∀ row, G.OnRow row → B.most ≤ 2 ^ 40 →
    ∀ (𝒜 : Adversary B X) (k d h n m t : ℕ), (Rules.quantum k d h).Bounds Move.isHash 𝒜 → Asks 𝒜 n m →
    k + h + B.more w n m ≤ t → d ≤ k → t ≤ 2 ^ 256 → chance 𝒜 ≤ forged 𝒜 + lattice c E 𝒜 m row.widths 1.001 1.007 +
      (t ^ 3 / 2 ^ 503 + (d + 1) * t / 2 ^ 377 + 1 / 2 ^ 269 + t ^ 3 * 2 ^ G.N / 2 ^ 506 + t ^ 3 / 2 ^ 508) :=
  fun G B X c E w hB hX r hr hU 𝒜 k d h n m t caps =>
    quantum_weighed H rc hR hQ G B X c E w hB hX r hr hU 𝒜 k d h n m t (rules_again caps)
theorem atRowsQuantum_of (H : Hops) (rc : RankCounts) (hR : Reduces) (hQ : Unforgeable) : AtRowsQuantum :=
  fun G B X c E w hB hX r hr hU 𝒜 k d h n m t caps =>
    quantum_core H rc hR hQ G B X c E w hB hX r hr hU _ k d h n m t ((rulesMeet _ _ _ _ _).2 𝒜 k d h caps)
theorem met : Met := by
  intro G E w hG hC hU n most pre
  have cd : Fintype.card Dig = 2 ^ 512 := by simp only [Fintype.card_pi, Fintype.card_fin, prod_const, card_univ]; norm_num
  refine ⟨?_, ⟨2 ^ (512 - G.N), Fintype.equivOfCardEq ?_⟩, rfl⟩
  · obtain ⟨code, hc⟩ : ∃ code : (Party G → Option (Fin G.N)) × Bytes × Bytes → Bytes, Injective code :=
      let ⟨c, hc⟩ := exists_injective_nat ((Party G → Option (Fin G.N)) × Bytes × Bytes)
      ⟨fun l => List.replicate (c l) 0, fun _ _ e => hc (by simpa using congrArg List.length e)⟩
    refine ⟨Fintype.equivFinOfCardEq (cd.trans hU.symm), code, hG, hC, fun d pk terms d' pk' terms' e => ?_, hc⟩
    have e : pre ++ List.ofFn d ++ pk.encode ++ terms = pre ++ List.ofFn d' ++ pk'.encode ++ terms' := e
    simp only [List.append_assoc, List.append_cancel_left_eq] at e
    obtain ⟨e1, e2⟩ := List.append_inj e (by simp)
    obtain ⟨e2, e3⟩ := List.append_inj e2 (by rw [PK.length_encode, PK.length_encode])
    exact ⟨List.ofFn_injective e1, e2, e3⟩
  · have := hG.size.2
    rw [cd]; simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_pi, ZMod.card, prod_const, card_univ]
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
end RangeKeys.Hashed
