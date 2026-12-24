import RangeKeys.Statement.Tight
import RangeKeys.Proof.ListsQuantum
import RangeKeys.Proof.FullQuantum
import ShortLived.Proof.ManyRows
/-! # The tight reading at the rows, with numbers -/
set_option exponentiation.threshold 1100
noncomputable section
namespace RangeKeys.Tight
open Common Common.Hop ShortLived RangeKeys.Lists Finset Real
variable {G : Setting} (E : Fin G.f ↪ Party G) (𝒜 : RangeKeys.Adversary G) (W : Widths) {u m : ℕ}

theorem oneTarget_nonneg : 0 ≤ oneTarget E 𝒜 u W := add_nonneg (sum_nonneg fun _ _ => le_max_left _ _) (Rows.stmsis_nonneg _)
/-- The side for many signers, from bounds on its three gains. -/
theorem side_le (hL : G.L ≤ 4640) (hu : u ≤ 2 ^ 40) (v : Rules) {e f : ℝ} (e0 : 0 ≤ e) (f0 : 0 ≤ f)
    (h1 : v.set 1 (5 * u * G.L + 4 * G.L + 8 * m + 8) G.L (G.L * (16 / 2 ^ 1000)) ≤ e)
    (h2 : v.collide 1 (5 * u * G.L + 2) (1 / 2 ^ 512) + max 0 (v.search 1 (5 * u * G.L + 2) (u / 2 ^ 512)) ≤ f) :
    Many.sideRules G.signer W Many.sigma0 (1 / 2 ^ 77) (16 / 2 ^ 1000) u m (toMany E 𝒜) v ≤
      (1 + 1 / 2 ^ 23) * oneTarget E 𝒜 u W + (2 ^ 41 * e + 1.0001 / 2 ^ 150 + 1.0001 * f) := by
  have c1 : (G.L : ℝ) ≤ 4640 := by exact_mod_cast hL
  have c3 : (u : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hu
  have g8 : (G.L * (u * G.L) * (16 / 2 ^ 1000) : ℝ) ≤ 1 / 2 ^ 800 :=
    calc _ ≤ (4640 * (2 ^ 40 * 4640) * (16 / 2 ^ 1000) : ℝ) := by gcongr
      _ ≤ _ := by norm_num
  have s := Many.shape_le G.signer hL hu (fun j => Many.mlweG Many.sigma0 (Many.toKeyG W Many.sigma0 u j (toMany E 𝒜)))
    (Rows.stmsis_nonneg (Many.toSisMany W u (toMany E 𝒜))) (add_le_add g8 h1) (by positivity) h2 f0
  simp only [Many.sideRules, oneTarget, add_assoc] at s ⊢
  linarith
theorem row_facts {r : Row} (hr : G.OnRow r) : G.signer.Fit r.widths (1 / 2 ^ 77) (16 / 2 ^ 1000) ∧
    Many.Splits G.signer r.widths Many.sigma0 ∧ G.L ≤ 4640 :=
  ⟨hr.signer ▸ (Rows.rowsFit r hr.1 G.L).1, hr.signer ▸ (Many.rowsSplit_all r hr.1 G.L hr.2.2.2.2.2.2).1,
    hr.2.2.2.2.2.2.trans (Rows.cap_le r hr.1)⟩
theorem le_extra (w n m : ℕ) : 8 * m ≤ G.extra w n m := by
  unfold Setting.extra; nlinarith [Nat.zero_le (2 * G.N * G.Λ + G.N * w), Nat.zero_le n, Nat.zero_le (m * n)]

/-! ## Classical adversaries -/
/-- The value `y` is bounded as the side for many signers is, by `p` and the gains of `v`. -/
def Sided (G : Setting) (u m : ℕ) (v : Rules) (y p : ℝ) : Prop := ∀ e f : ℝ, 0 ≤ e → 0 ≤ f →
  v.set 1 (5 * u * G.L + 4 * G.L + 8 * m + 8) G.L (G.L * (16 / 2 ^ 1000)) ≤ e →
  v.collide 1 (5 * u * G.L + 2) (1 / 2 ^ 512) + max 0 (v.search 1 (5 * u * G.L + 2) (u / 2 ^ 512)) ≤ f →
  y ≤ (1 + 1 / 2 ^ 23) * p + (2 ^ 41 * e + 1.0001 / 2 ^ 150 + 1.0001 * f)
theorem counted_core {y p : ℝ} (hL : G.L ≤ 4640) (hu : u ≤ 2 ^ 40) {c : ℕ} (hc : c ≤ 2 ^ 130) (hm : 8 * m ≤ c)
    (hs : Sided G u m (.counted c) y p) : y + c ^ 2 / 2 ^ 512 + 2 * c / q ^ 17 ≤ (1 + 1 / 2 ^ 23) * p + 1 / 2 ^ 149 := by
  have uL : u * G.L ≤ 2 ^ 40 * 4640 := Nat.mul_le_mul hu hL
  have c1 : (G.L : ℝ) ≤ 4640 := by exact_mod_cast hL
  have c2 : (c : ℝ) ≤ 2 ^ 130 := by exact_mod_cast hc
  have c3 : (u : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hu
  have x1 : ((1 : ℕ) * c + (5 * u * G.L + 4 * G.L + 8 * m + 8 : ℕ) : ℝ) ≤ 2 ^ 132 := by
    exact_mod_cast (show 1 * c + (5 * u * G.L + 4 * G.L + 8 * m + 8) ≤ 2 ^ 132 by rw [Nat.mul_assoc]; omega)
  have x2 : ((1 : ℕ) * c + (5 * u * G.L + 2 : ℕ) : ℝ) ≤ 2 ^ 131 := by
    exact_mod_cast (show 1 * c + (5 * u * G.L + 2) ≤ 2 ^ 131 by rw [Nat.mul_assoc]; omega)
  have x0 : (0 : ℝ) ≤ (1 : ℕ) * c + (5 * u * G.L + 2 : ℕ) := by positivity
  have s := hs (1 / 2 ^ 800) (1 / 2 ^ 250) (by positivity) (by positivity)
    (by
      simp only [Rules.counted]
      calc _ ≤ (2 ^ 132 * (4640 * (16 / 2 ^ 1000)) : ℝ) := by gcongr
        _ ≤ _ := by norm_num)
    (by
      simp only [Rules.counted, Gains.counted]
      generalize ((1 : ℕ) * c + (5 * u * G.L + 2 : ℕ) : ℝ) = x at x0 x2
      have a : x * (x - 1) / 2 * (1 / 2 ^ 512) ≤ 2 ^ 131 * 2 ^ 131 / 2 * (1 / 2 ^ 512) := by
        gcongr ?_ / 2 * _; nlinarith
      have b : x * (u / 2 ^ 512) ≤ 2 ^ 131 * (2 ^ 40 / 2 ^ 512) := by gcongr
      have b' : max 0 (x * (u / 2 ^ 512)) ≤ 2 ^ 131 * (2 ^ 40 / 2 ^ 512) := max_le (by positivity) b
      linarith)
  have t1 : (c : ℝ) ^ 2 / 2 ^ 512 ≤ (2 ^ 130) ^ 2 / 2 ^ 512 := by gcongr
  have t2 : 2 * (c : ℝ) / (q : ℝ) ^ 17 ≤ 2 * 2 ^ 130 / (q : ℝ) ^ 17 := by gcongr
  have t3 : 2 * 2 ^ 130 / (q : ℝ) ^ 17 ≤ 1 / 2 ^ 250 := by norm_num [q]
  linarith
theorem counted_le (hL : G.L ≤ 4640) (hu : u ≤ 2 ^ 40) {c : ℕ} (hc : c ≤ 2 ^ 130) (hm : 8 * m ≤ c) :
    Many.sideRules G.signer W Many.sigma0 (1 / 2 ^ 77) (16 / 2 ^ 1000) u m (toMany E 𝒜) (.counted c) + c ^ 2 / 2 ^ 512 +
      2 * c / q ^ 17 ≤ (1 + 1 / 2 ^ 23) * oneTarget E 𝒜 u W + 1 / 2 ^ 149 :=
  counted_core hL hu hc hm fun _ _ => side_le E 𝒜 W hL hu _
theorem fullAtRows_of (hC : FullClassically) : FullAtRows := by
  intro G X E w hG hX r hr 𝒜 k n m u Ev hE hA hN hk hu hc
  obtain ⟨fit, split, hL⟩ := row_facts hr
  have b := hC G X E w hG hX _ _ _ _ fit split 𝒜 k n m u Ev hE hA hN hk
  have s := counted_le E (Full.toBase E 𝒜) r.widths hL hu hc ((le_extra w n m).trans (Nat.le_add_left _ _))
  simp only at b
  linarith
theorem listsAtRows_of (hC : ListsClassically) : ListsAtRows := by
  intro G Y X E w hY hX r hr hu 𝒜 k n m hA hk hc
  obtain ⟨fit, split, hL⟩ := row_facts hr
  have b := hC G Y X E w hY hX _ _ _ _ fit split 𝒜 k n m hA hk
  have s := counted_le (G := bare G) E (toFirst E 𝒜) r.widths hL hu hc
    ((le_extra (G := bare G) 0 (sent G n) m).trans (Nat.le_add_left _ _))
  simp only at b
  linarith

/-! ## Quantum adversaries -/
theorem search_le {k d h X c : ℕ} (hc : k + h + X ≤ c) (hd : d ≤ k) (hu : u ≤ c) (n1 : 1 ≤ c) :
    (Rules.quantum k d h).search 2 X (u / 2 ^ 512) ≤ 20 * c ^ 3 / 2 ^ 512 := by
  have c1 : (k + h + X : ℝ) ≤ c := by exact_mod_cast hc
  have c2 : (d : ℝ) ≤ k := by exact_mod_cast hd
  have c4 : (1 : ℝ) ≤ c := by exact_mod_cast n1
  have c5 : (u : ℝ) ≤ c := by exact_mod_cast hu
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  have : (0 : ℝ) ≤ X := Nat.cast_nonneg _
  simp only [Rules.quantum, Gains.quantum, Nat.cast_ofNat]
  generalize hμ : (u / 2 ^ 512 : ℝ) = μ
  have h0 : 0 ≤ μ := hμ ▸ by positivity
  have hμ' : μ ≤ c / 2 ^ 512 := hμ ▸ by gcongr
  have a2 : √((X + 2 * h) * μ) ^ 2 = (X + 2 * h) * μ := sq_sqrt (by positivity)
  have b2 : √(2 * d * k * μ) ^ 2 = 2 * d * k * μ := sq_sqrt (by positivity)
  have a : ((X + 2 * h) * μ : ℝ) ≤ 2 * (c * c) * (c / 2 ^ 512) := by gcongr; nlinarith
  have b : (2 * d * k * μ : ℝ) ≤ 2 * (c * c) * (c / 2 ^ 512) := by
    have kc : (k : ℝ) ≤ c := by linarith
    have dk : (d * k : ℝ) ≤ c * c := by gcongr; linarith
    exact mul_le_mul (by linarith) hμ' h0 (by positivity)
  have e : (20 * c ^ 3 / 2 ^ 512 : ℝ) = 10 * (2 * (c * c) * (c / 2 ^ 512)) := by ring
  nlinarith [sq_nonneg (√((X + 2 * h) * μ) - 2 * √(2 * d * k * μ))]
theorem quantum_side {y p : ℝ} (hL : G.L ≤ 4640) (hu : u ≤ 2 ^ 40) {k d h a c o : ℕ} (m8 : 8 * m ≤ o)
    (hc : k + h + 2 * a + o + 30000 * (u + 1) ≤ c) (hd : d ≤ k) (hc' : c ≤ 2 ^ 256)
    (hs : Sided G u m (((Rules.quantum k d h).under id a).under (max · 2) o) y p) :
    y ≤ (1 + 1 / 2 ^ 23) * p + (2 ^ 41 * (2 * (1 / 2 ^ 361)) + 1.0001 / 2 ^ 150 + 1.0001 * (291 * c ^ 3 / 2 ^ 512)) := by
  have uL : u * G.L ≤ u * 4640 := Nat.mul_le_mul_left _ hL
  have c1 : (G.L : ℝ) ≤ 4640 := by exact_mod_cast hL
  have n3 : (0 : ℝ) ≤ c ^ 3 := by positivity
  have hX : k + h + (5 * u * G.L + 2 + 1 * o + 2 * a) ≤ c := by rw [Nat.mul_assoc]; omega
  exact hs (2 * (1 / 2 ^ 361)) (291 * c ^ 3 / 2 ^ 512) (by positivity) (by positivity)
    (by
      show (Rules.quantum k d h).set 2 (5 * u * G.L + 4 * G.L + 8 * m + 8 + 1 * o + 2 * a) G.L _ ≤ _
      have : 2 * k + (5 * u * G.L + 4 * G.L + 8 * m + 8 + 1 * o + 2 * a + 2 * h) ≤ 2 ^ 260 := by rw [Nat.mul_assoc]; omega
      refine Rows.set_le (d := d) (s := 2 ^ 260) (by exact_mod_cast this) (by positivity) (by positivity) ?_ (by norm_num)
      calc _ ≤ (2 : ℝ) ^ 260 * (4640 * (16 / 2 ^ 1000)) := by gcongr
        _ ≤ _ := by norm_num)
    (by
      show (Rules.quantum k d h).collide 2 (5 * u * G.L + 2 + 1 * o + 2 * a) _ +
        max 0 ((Rules.quantum k d h).search 2 (5 * u * G.L + 2 + 1 * o + 2 * a) _) ≤ _
      have g1 := Solver.collide_le hX hd
      have g2 := max_le (show (0 : ℝ) ≤ 20 * c ^ 3 / 2 ^ 512 by positivity) (search_le (u := u) hX hd (by omega) (by omega))
      linarith)
/-- The whole lift, for a value `s` of the terms outside. -/
theorem quantum_le (hL : G.L ≤ 4640) (hu : u ≤ 2 ^ 40) {k d h a c w n : ℕ}
    (hc : k + h + 2 * a + G.extra w n m + 30000 * (u + 1) ≤ c) (hd : d ≤ k) (hc' : c ≤ 2 ^ 256) {s : ℝ} (s0 : 0 ≤ s) :
    liftFew ((Rules.quantum k d h).under id a) 0 0 (s + inner E 𝒜 u W Many.sigma0 (1 / 2 ^ 77) (16 / 2 ^ 1000) w n m
      ((Rules.quantum k d h).under id a)) ≤
      1.001 * s + 1.003 * oneTarget E 𝒜 u W + (c ^ 3 / 2 ^ 502 + (d + 1) * c / 2 ^ 377 + 1 / 2 ^ 149) := by
  have m8 := le_extra (G := G) w n m
  simp only [inner, lifted]
  generalize G.extra w n m = o at hc m8
  have n3 : (0 : ℝ) ≤ c ^ 3 := by positivity
  have dc : (0 : ℝ) ≤ (d + 1) * c := by positivity
  have side := quantum_side hL hu m8 hc hd hc' fun _ _ => side_le E 𝒜 W (m := m) hL hu _
  have p := oneTarget_nonneg E 𝒜 W (u := u)
  have hc2 : k + h + 2 * a + o ≤ c := by omega
  have i := inner_lift hc2 side (by positivity) hd
  have j := outer_lift (d := d) hc2 (add_le_add (le_refl s) i) (by positivity)
  linarith
theorem under_zero (v : Rules) : v.under id 0 = v := rfl
theorem fullAtRowsQuantum_of (hR : FullRules) : FullAtRowsQuantum := by
  intro G X E w hG hX r hr 𝒜 k d h n m u c Ev hE caps hA hN hu hc hd hc'
  obtain ⟨fit, split, hL⟩ := row_facts hr
  exact (hR G X E w hG hX _ _ _ _ fit split _ n m u _ Ev hE hA hN ((rulesMeet _ _ _ _ _).2 𝒜 k d h caps)).trans
    (under_zero (.quantum k d h) ▸ quantum_le E _ r.widths hL hu (a := 0) (by omega) hd hc' (Full.outer_nonneg _ m))
theorem listsAtRowsQuantum_of (hQ : ListsQuantumly) : ListsAtRowsQuantum := by
  intro G Y X E w hY hX r hr hu 𝒜 k d h n m c caps hA hc hd hc'
  obtain ⟨fit, split, hL⟩ := row_facts hr
  have b := hQ G Y X E w hY hX _ _ _ _ fit split 𝒜 k d h n m caps hA
  have z : 0 ≤ if m ≤ 1 then 0 else World.rom.msis65 (toMsis (toFirst E 𝒜.shadow)) := by
    split; exacts [le_rfl, ENNReal.toReal_nonneg]
  have s := quantum_le (G := bare G) E (toFirst E 𝒜.shadow) r.widths hL hu hc hd hc' z
  simp only [bound] at b
  linarith
end RangeKeys.Tight
