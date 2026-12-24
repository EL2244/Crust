import RangeKeys.Proof.ShapesTop
import RangeKeys.Proof.TightRows
/-! # Shapes: the numbers at the rows, for the one-target reading and against quantum adversaries -/
set_option exponentiation.threshold 1100
noncomputable section
namespace RangeKeys.Shapes
open Common Common.Hop ShortLived RangeKeys.Lists Classical Finset Function Real

theorem lists_numbers {G : Setting} {Y : Pool G} {X : Full.Dealing G} {E : Fin G.f ↪ Party G} {w : ℕ} (r : Row) (hr : G.OnRow r)
    (hU : Y.most ≤ 2 ^ 40) (ℬ : Lists.Adversary Y X) {k d h n m c : ℕ} {x : ℝ}
    (b : x ≤ Lists.bound E ℬ r.widths (1 / 2 ^ 77) (16 / 2 ^ 1000) w n m (.quantum k d h))
    (hc : k + h + 2 * Y.added w n + (bare G).extra 0 (sent G n) m ≤ c) (hd : d ≤ k) (hc' : c ≤ 2 ^ 256) :
    x ≤ forged ℬ + 1.001 * (if m ≤ 1 then 0 else World.rom.msis65 (toMsis (toFirst E ℬ))) +
      1.007 * stockFew (G := bare G) E (toFirst E ℬ) Y.most r.widths + (c ^ 3 / 2 ^ 503 + (d + 1) * c / 2 ^ 377 + 1 / 2 ^ 269) := by
  obtain ⟨-, -, -, fac⟩ := Rows.rowsFit r hr.1 G.L
  rw [← hr.signer] at fac
  have l : latticeFew (G := bare G) E (toFirst E ℬ) Y.most r.widths (1 / 2 ^ 77) ≤
      1.004 * stockFew (G := bare G) E (toFirst E ℬ) Y.most r.widths := by
    refine le_of_le_of_eq ?_ (mul_sum ..).symm
    exact sum_le_sum fun τ _ => Rows.lattice_le (fac hr.2.2.2.2.2.2) _ (Rows.stmsis_nonneg _)
  have p : 0 ≤ stockFew (G := bare G) E (toFirst E ℬ) Y.most r.widths :=
    sum_nonneg fun _ _ => add_nonneg (le_max_left _ _) (Rows.stmsis_nonneg _)
  have m1 : m ≤ (bare G).extra 0 (sent G n) m := by
    unfold Setting.extra; nlinarith [Nat.zero_le (2 * G.N * G.Λ + G.N * 0), Nat.zero_le (sent G n)]
  simp only [Lists.bound, innerFew] at b
  generalize (bare G).extra 0 (sent G n) m = o at b hc m1
  generalize Y.added w n = a at b hc
  have c1 : (G.L : ℝ) ≤ 4640 := by exact_mod_cast hr.2.2.2.2.2.2.trans (Rows.cap_le r hr.1)
  have c2 : (k + h + 2 * a + o : ℝ) ≤ 2 ^ 256 := by exact_mod_cast hc.trans hc'
  have c3 : (m : ℝ) ≤ 2 ^ 256 := by exact_mod_cast (show m ≤ 2 ^ 256 by omega)
  have c4 : (Y.most : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hU
  have g : ((Rules.quantum k d h).under id a).set 2 (4 * G.L + 8 * m + 4 + o) G.L (G.L * (16 / 2 ^ 1000)) ≤ 2 * (1 / 2 ^ 361) := by
    refine Rows.set_le (d := d) (s := 2 ^ 260) ?_ (by positivity) (by positivity) ?_ (by norm_num)
    · have : (0 : ℝ) ≤ o := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ a := Nat.cast_nonneg _
      simp only [id]; push_cast; linarith [show (4 * 4640 + 4 : ℝ) ≤ 2 ^ 256 by norm_num]
    · calc _ ≤ (2 : ℝ) ^ 260 * (4640 * (16 / 2 ^ 1000)) := by gcongr
        _ ≤ _ := by norm_num
  have g' := (mul_le_mul_of_nonneg_left g (Nat.cast_nonneg Y.most)).trans (show _ ≤ (2 : ℝ) ^ 40 * (2 * (1 / 2 ^ 361)) by gcongr)
  have i := inner_lift hc (add_le_add g' l) (by positivity) hd
  have z : 0 ≤ if m ≤ 1 then 0 else World.rom.msis65 (toMsis (toFirst E ℬ)) := by
    split; exacts [le_rfl, ENNReal.toReal_nonneg]
  generalize (if m ≤ 1 then 0 else World.rom.msis65 (toMsis (toFirst E ℬ))) = s at b z ⊢
  have n3 : (0 : ℝ) ≤ c ^ 3 := by positivity
  have dc : (0 : ℝ) ≤ (d + 1) * c := by positivity
  have j := outer_lift (d := d) hc (add_le_add (le_refl s) i) (by positivity)
  linarith
theorem tight_numbers {G : Setting} {Y : Pool G} {X : Full.Dealing G} {E : Fin G.f ↪ Party G} {w : ℕ} (r : Row) (hr : G.OnRow r)
    (hu : Y.most ≤ 2 ^ 40) (ℬ : Lists.Adversary Y X) {k d h n m c : ℕ} {x : ℝ}
    (b : x ≤ Tight.bound E ℬ r.widths Many.sigma0 (1 / 2 ^ 77) (16 / 2 ^ 1000) w n m (.quantum k d h))
    (hc : k + h + 2 * Y.added w n + (bare G).extra 0 (sent G n) m + 30000 * (Y.most + 1) ≤ c) (hd : d ≤ k) (hc' : c ≤ 2 ^ 256) :
    x ≤ forged ℬ + 1.001 * (if m ≤ 1 then 0 else World.rom.msis65 (toMsis (toFirst E ℬ))) +
      1.003 * Tight.oneTarget (G := bare G) E (toFirst E ℬ) Y.most r.widths + (c ^ 3 / 2 ^ 502 + (d + 1) * c / 2 ^ 377 + 1 / 2 ^ 149) := by
  obtain ⟨-, -, hL⟩ := Tight.row_facts hr
  have z : 0 ≤ if m ≤ 1 then 0 else World.rom.msis65 (toMsis (toFirst E ℬ)) := by
    split; exacts [le_rfl, ENNReal.toReal_nonneg]
  have s := Tight.quantum_le (G := bare G) E (toFirst E ℬ) r.widths hL hu hc hd hc' z
  simp only [Tight.bound] at b
  linarith

theorem tightAtRows_of (h : Tight.ListsAtRows) : TightAtRows := fun G Y sh Z E w hY hX r hr hU 𝒜 k n m hA hk hc =>
  have ⟨a, b, c, _⟩ := reduces G Y sh Z 𝒜
  a.trans (h G Y _ E w hY hX r hr hU _ k n m (b n m hA) (c k hk) hc)
theorem atRowsQuantum_of (h : Unforgeable) (meet : Hop.RulesMeet) : AtRowsQuantum := by
  intro G Y sh Z E w hY hX r hr hU 𝒜 k d j n m c caps hA hc hd hc'
  obtain ⟨fit, split, -⟩ := Tight.row_facts hr
  have v := (meet _ _ _ _ _).2 𝒜 k d j caps
  have b := h G Y sh Z E w hY hX _ _ _ fit 𝒜.shadow n m _ hA v
  refine ⟨lists_numbers r hr hU _ b.1 (by omega) hd hc', tight_numbers r hr hU _ (b.2 _ split) hc hd hc'⟩
end RangeKeys.Shapes
