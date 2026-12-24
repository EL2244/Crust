import Sylvanite.Proof.Math.Sample.Ladder
import Sylvanite.Proof.Math.Sample.Pool
import Sylvanite.Proof.Math.Sample.Table
/-! The law of `gauss` on uniform coin words. -/
namespace Sylvanite.Sample

open scoped ENNReal
open Sylvanite.Privacy Sylvanite.Spec.Sample

theorem climb_append (l : Ladder) {a : List ℤ} (ha : a.length = l.length + 1) (b : List ℤ) :
    climb l (a ++ b) = climb l a := by
  obtain _ | ⟨x, xs⟩ := a
  · simp at ha
  · have h : xs.length = l.length := by simpa using ha
    have := List.zip_append (l₁ := l) (r₁ := []) (l₂ := xs) (r₂ := b) h.symm
    simp only [List.append_nil, List.zip_nil_left] at this
    simp only [List.cons_append, climb, this]

/-- Outputs made from disjoint runs of independent samples are independent. -/
theorem chunks_law (p : PMF ℤ) (l : Ladder) (n r : ℕ) :
    (iid p (n * (l.length + 1) + r)).map
        (fun b => (List.range n).map fun i => climb l (b.drop (i * (l.length + 1)))) =
      iid ((iid p (l.length + 1)).map (climb l)) n := by
  induction n with
  | zero => exact PMF.map_const _ _
  | succ n ih =>
    rw [show (n + 1) * (l.length + 1) + r = l.length + 1 + (n * (l.length + 1) + r) by ring,
      iid_add, iid_succ _ n, ← ih, PMF.map_bind, PMF.bind_map]
    refine bind_congr_support _ fun a ha => ?_
    have hl := length_of_mem_iid ha
    simp only [PMF.map_comp, Function.comp_def]
    congr 1; funext b
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, zero_mul, List.drop_zero,
      climb_append l hl]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp, Nat.succ_eq_add_one]
    rw [show (i + 1) * (l.length + 1) = a.length + i * (l.length + 1) by rw [hl]; ring,
      ← List.drop_drop, List.drop_left]

theorem loss_pow {m : ℕ} (hm : m ≤ 2 ^ 17) :
    ((1 + 1 / 2 ^ 130) * (1 + 13 / 16 / 2 ^ 116) : ℝ≥0∞) ^ m ≤ 1 + m / 2 ^ 116 := by
  have key : ∀ k : ℕ, k ≤ 2 ^ 17 →
      ((1 + 1 / 2 ^ 130) * (1 + 13 / 16 / 2 ^ 116) : ℝ) ^ k ≤ 1 + k / 2 ^ 116 := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk' : (k : ℝ) ≤ 2 ^ 17 := by exact_mod_cast (Nat.le_succ k).trans hk
      have h0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      calc _ ≤ (1 + k / 2 ^ 116) * ((1 + 1 / 2 ^ 130) * (1 + 13 / 16 / 2 ^ 116) : ℝ) := by
            rw [pow_succ]; gcongr; exact ih (by omega)
        _ ≤ _ := by push_cast; linarith
  have := ENNReal.ofReal_le_ofReal (key m hm)
  rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity)] at this
  simpa [ENNReal.ofReal_div_of_pos, ENNReal.ofReal_pow, ENNReal.ofReal_inv_of_pos] using this

theorem W_pos {l : Ladder} (hl : l.okFrom 1 = true) : 0 < l.W := by
  suffices ∀ (l : Ladder) (W : ℤ), 0 < W → l.okFrom W = true →
      0 < l.foldl (fun W z => z.1 ^ 2 * W + z.2 ^ 2) W from this l 1 one_pos hl
  intro l
  induction l with
  | nil => intro W h _; exact h
  | cons z l ih =>
    intro W h hok
    simp only [Ladder.okFrom, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨h1, h2⟩, -⟩, -⟩, hok⟩ := hok
    exact ih _ (by positivity) hok

theorem okFrom_of_ok {l : Ladder} (hl : l.ok = true) : l.okFrom 1 = true := by
  simp only [Ladder.ok, Bool.and_eq_true] at hl; exact hl.1

theorem width_pos {l : Ladder} (hl : l.ok = true) : 0 < width l := by
  have : (0 : ℝ) < l.W := by exact_mod_cast W_pos (okFrom_of_ok hl)
  have := s0_pos
  unfold width; positivity

theorem width_sq_bounds {l : Ladder} (hl : l.ok = true) :
    2143.08 * (l.W : ℝ) < width l ^ 2 ∧ width l ^ 2 < 2143.10 * (l.W : ℝ) := by
  have hW : (0 : ℝ) < l.W := by exact_mod_cast W_pos (okFrom_of_ok hl)
  rw [width, mul_pow, Real.sq_sqrt hW.le]
  exact ⟨mul_lt_mul_of_pos_right s0_sq_bounds.1 hW, mul_lt_mul_of_pos_right s0_sq_bounds.2 hW⟩

/-- `gauss` on uniform coins against independent Gaussians of the ladder's width, as lists. -/
theorem gauss_dom_list {l : Ladder} {n W : ℕ} (hl : l.ok = true)
    (hn : n * (l.length + 1) ≤ 2 ^ 17) (hW : gaussWords l n ≤ W) :
    Dom (1 + (n * (l.length + 1) : ℕ) / 2 ^ 116) (overflow (n * (l.length + 1) + 1))
      ((words W).map (gauss l n)) (iid (dGauss (width l) 0) n) := by
  set M := n * (l.length + 1) with hM
  have h1 := (base_dom ((M + 1) / 2)).map
    fun b => (List.range n).map fun i => climb l (b.drop (i * (l.length + 1)))
  obtain ⟨r, hr⟩ : ∃ r, 2 * ((M + 1) / 2) = M + r := ⟨2 * ((M + 1) / 2) - M, by omega⟩
  rw [← words_map_take_of_le (a := 32 + (M + 1) / 2) hW, PMF.map_comp, PMF.map_comp] at h1
  conv at h1 => enter [4]; rw [hr, hM, chunks_law]
  have h2 := (((base1_dom.iid (l.length + 1)).map (climb l)).trans
    (climb_dom s0_sq_bounds.1 (okFrom_of_ok hl)))
  rw [mul_zero, add_zero] at h2
  refine (h1.trans (h2.iid n)).mono ?_ ?_
  · refine le_trans ?_ (loss_pow hn)
    rw [one_mul, hM, mul_comm n, pow_mul, mul_pow _ _ (l.length + 1)]
    gcongr
    · exact le_self_add
    · omega
  · rw [mul_zero, zero_add]; exact overflow_mono (by omega)

/-- With a ladder of `L` steps, no event is more than `1 + n (L + 1) / 2^116` times as likely for the output of
`gauss` as for the discrete Gaussian on ℤ^n, up to the chance that the pool runs out. -/
theorem gauss_dom {l : Ladder} {n W : ℕ} (hl : l.ok = true)
    (hn : n * (l.length + 1) ≤ 2 ^ 17) (hW : gaussWords l n ≤ W) :
    Dom (1 + (n * (l.length + 1) : ℕ) / 2 ^ 116) (overflow (n * (l.length + 1) + 1))
      ((words W).map fun c => toFn n (gauss l n c)) (dGaussVec (fun _ : Fin n => width l) 0) := by
  have := (gauss_dom_list hl hn hW).map (toFn n)
  rw [PMF.map_comp, iid, ← List.ofFn_const, seqL_map_toFn] at this
  rw [dGaussVec_eq_piPMF fun _ => width_pos hl]
  exact this

/-- Statistical distance of `gauss` from the discrete Gaussian on ℤ^n. -/
theorem gauss_close {l : Ladder} {n W : ℕ} (hl : l.ok = true)
    (hn : n * (l.length + 1) ≤ 2 ^ 17) (hW : gaussWords l n ≤ W) :
    Close ((n * (l.length + 1) : ℕ) / 2 ^ 116 + overflow (n * (l.length + 1) + 1))
      ((words W).map fun c => toFn n (gauss l n c)) (dGaussVec (fun _ : Fin n => width l) 0) :=
  (gauss_dom hl hn hW).close

end Sylvanite.Sample
