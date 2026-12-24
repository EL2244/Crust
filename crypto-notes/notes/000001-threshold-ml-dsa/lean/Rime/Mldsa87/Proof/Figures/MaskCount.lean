import Rime.Proof.Lemmas.Sampler.Mask

open scoped BigOperators
open Finset

namespace Rime.Mldsa87.Samp
open Rime.Lemmas.Sampler

def maskCalls (w : ℕ) : ℕ := 1791 / maskC w + 1

def maskQ (n c w : ℕ) (x : ℕ → ℕ) (k : Fin n × Fin c) (v : Fin w → Fin 256) : Prop :=
  (k.1 : ℕ) * c + k.2 < 1792 → (∑ i : Fin w, (v i : ℕ) * 256 ^ (i : ℕ)) % qM = x (k.1 * c + k.2)

instance (n c w : ℕ) (x : ℕ → ℕ) (k : Fin n × Fin c) : DecidablePred (maskQ n c w x k) :=
  fun _ => by unfold maskQ; infer_instance

theorem mask_law (w : ℕ) (hw1 : 1 ≤ w) (hw : w ≤ 136) (x : ℕ → ℕ) :
    ((univ.filter fun ω : Fin (maskCalls w) → Fin 136 → Fin 256 =>
        ∀ p ∈ range 1792, maskVal (Fof ω) w p = x p).card : ℝ) / 256 ^ (maskCalls w * 136) =
      ∏ p ∈ range 1792, maskLaw qM (8 * w) (x p) := by
  classical
  set c := maskC w with hc
  set n := maskCalls w with hn
  have hc1 : 1 ≤ c := by
    rw [hc, maskC]; exact (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have hcw : c * w ≤ 136 := by rw [hc, maskC]; exact Nat.div_mul_le_self 136 w
  have hnc : 1792 ≤ n * c := by
    rw [hn, maskCalls]
    have := Nat.lt_div_mul_add (a := 1791) (b := c) (by omega)
    nlinarith
  have key := card_windows (ι := Fin n × Fin 136) (α := Fin 256) (maskPos n c w hcw)
    (maskPos_inj n c w hcw hw1) (maskQ n c w x)
  have hval : ∀ (ω : Fin n → Fin 136 → Fin 256) (t : Fin n) (s : Fin c),
      maskVal (Fof ω) w (t * c + s) =
        (∑ i : Fin w, ((Function.uncurry ω) (maskPos n c w hcw ((t, s), i)) : ℕ) * 256 ^ (i : ℕ)) % qM := by
    intro ω t s
    have hdiv : ((t : ℕ) * c + s) / c = t := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt s.isLt, zero_add]
    have hmod : ((t : ℕ) * c + s) % c = s := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt s.isLt]
    unfold maskVal leInt
    rw [← hc, hdiv, hmod, ← Fin.sum_univ_eq_sum_range (fun i => Fof ω t (w * s + i) * 256 ^ i)]
    refine congrArg (· % qM) ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    have hlt : w * (s : ℕ) + i < 136 := (maskPos n c w hcw ((t, s), i)).2.isLt
    show Fof ω t (w * s + i) * 256 ^ (i : ℕ) = _
    rw [Fof, dif_pos t.isLt, dif_pos hlt]
    rfl
  have hcard : (univ.filter fun ω : Fin n → Fin 136 → Fin 256 =>
        ∀ p ∈ range 1792, maskVal (Fof ω) w p = x p).card =
      (univ.filter fun ω : Fin n × Fin 136 → Fin 256 =>
        ∀ k, maskQ n c w x k (fun j => ω (maskPos n c w hcw (k, j)))).card := by
    refine Finset.card_equiv (Equiv.curry (Fin n) (Fin 136) (Fin 256)).symm fun ω => ?_
    simp only [mem_filter, mem_univ, true_and, mem_range]
    constructor
    · rintro h ⟨t, s⟩ hp
      have := h _ hp
      rw [hval] at this
      exact this
    · intro h p hp
      have ht : p / c < n := by
        rw [hn, maskCalls]; exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
      have hs : p % c < c := Nat.mod_lt _ (by omega)
      have hpe : (p / c) * c + p % c = p := by rw [mul_comm]; exact Nat.div_add_mod p c
      have h' := h (⟨p / c, ht⟩, ⟨p % c, hs⟩) (by simpa [hpe] using hp)
      have hv := hval ω ⟨p / c, ht⟩ ⟨p % c, hs⟩
      simp only [hpe] at hv h'
      rw [hv]
      exact h'
  have hQ : ∀ k : Fin n × Fin c, (univ.filter (maskQ n c w x k)).card =
      if (k.1 : ℕ) * c + k.2 < 1792 then winCount w qM (x (k.1 * c + k.2)) else 256 ^ w := by
    intro k
    split_ifs with h
    · unfold winCount; refine congrArg Finset.card ?_; ext v
      simp only [mem_filter, mem_univ, true_and, maskQ]
      exact ⟨fun h' => h' h, fun h' _ => h'⟩
    · have : univ.filter (maskQ n c w x k) = univ := Finset.filter_true_of_mem fun v _ h' => absurd h' h
      rw [this, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hprod : ∏ k : Fin n × Fin c, (univ.filter (maskQ n c w x k)).card =
      (∏ p ∈ range 1792, winCount w qM (x p)) * (256 ^ w) ^ (n * c - 1792) := by
    rw [Fintype.prod_equiv (finProdFinEquiv (m := n) (n := c)) _
      (fun p : Fin (n * c) => if (p : ℕ) < 1792 then winCount w qM (x p) else 256 ^ w)]
    · rw [Fin.prod_univ_eq_prod_range (fun p => if p < 1792 then winCount w qM (x p) else 256 ^ w),
        ← Finset.prod_range_mul_prod_Ico _ hnc]
      refine congrArg₂ (· * ·) ?_ ?_
      · exact Finset.prod_congr rfl fun p hp => by rw [if_pos (mem_range.1 hp)]
      · rw [Finset.prod_congr rfl (g := fun _ => 256 ^ w), prod_const, Nat.card_Ico]
        intro p hp; rw [if_neg (not_lt.2 (mem_Ico.1 hp).1)]
    · intro k
      rw [hQ k]
      simp only [finProdFinEquiv_apply_val]
      have : (k.1 : ℕ) * c + k.2 = k.2 + c * k.1 := by ring
      rw [this]
  rw [hcard]
  rw [hprod, Fintype.card_fin, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at key
  have hw' : (256 : ℝ) ^ (n * c * w) ≠ 0 := by positivity
  have keyR : ((univ.filter fun ω : Fin n × Fin 136 → Fin 256 =>
        ∀ k, maskQ n c w x k (fun j => ω (maskPos n c w hcw (k, j)))).card : ℝ) * 256 ^ (n * c * w) =
      256 ^ (n * 136) * ((∏ p ∈ range 1792, (winCount w qM (x p) : ℝ)) * (256 ^ w) ^ (n * c - 1792)) := by
    exact_mod_cast key
  have hsplit : (256 : ℝ) ^ (n * c * w) = (256 ^ w) ^ (n * c - 1792) * (256 ^ w) ^ 1792 := by
    rw [← pow_add, Nat.sub_add_cancel hnc, ← pow_mul, mul_comm w]
  rw [hsplit] at keyR
  have hpos1 : (0 : ℝ) < (256 ^ w) ^ (n * c - 1792) := by positivity
  have hpos2 : (0 : ℝ) < (256 ^ w) ^ 1792 := by positivity
  have hpos3 : (0 : ℝ) < 256 ^ (n * 136) := by positivity
  rw [div_eq_iff hpos3.ne']
  have e1 : ∏ p ∈ range 1792, maskLaw qM (8 * w) (x p) =
      (∏ p ∈ range 1792, (winCount w qM (x p) : ℝ)) / (256 ^ w) ^ 1792 := by
    rw [Finset.prod_congr rfl (fun p _ => (winCount_div w qM (x p)).symm), Finset.prod_div_distrib,
      prod_const, card_range]
  have h5 : ((univ.filter fun ω : Fin n × Fin 136 → Fin 256 =>
        ∀ k, maskQ n c w x k (fun j => ω (maskPos n c w hcw (k, j)))).card : ℝ) * (256 ^ w) ^ 1792 =
      256 ^ (n * 136) * ∏ p ∈ range 1792, (winCount w qM (x p) : ℝ) := by
    apply mul_right_cancel₀ hpos1.ne'
    calc _ = _ * ((256 ^ w) ^ (n * c - 1792) * (256 ^ w) ^ 1792) := by ring
      _ = _ := keyR
      _ = _ := by ring
  rw [e1, div_mul_eq_mul_div, eq_div_iff hpos2.ne', h5]
  ring

end Rime.Mldsa87.Samp
