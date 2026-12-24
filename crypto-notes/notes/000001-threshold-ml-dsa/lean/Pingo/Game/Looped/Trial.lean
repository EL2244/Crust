import Pingo.Game.Looped.Ends
import Pingo.Game.Looped.Tail
import Pingo.Scores.Proof.Meets
import Pingo.Lasting.Proof.Lines
/-! The masses of a trial, and of the loop. -/
noncomputable section
namespace Pingo.Game.Looped
open Classical Finset Real Common Coin Relation Scores Pingo.Looped
open scoped ENNReal

theorem choice (m : ℕ) (a b : ℝ≥0∞) : (m + 1) * mean (unif (Fin (m + 1))) (fun u => if u = 0 then a else b) = a + m * b := by
  rw [mean_unif, Fin.sum_univ_succ, Fintype.card_fin, Nat.cast_succ, ENNReal.mul_div_cancel (by simp) (by simp)]
  simp

theorem mean_ite {β : Type} (P : Prop) [Decidable P] (p q : PMF β) (g : β → ℝ≥0∞) :
    mean (if P then p else q) g = if P then mean p g else mean q g := by split_ifs <;> rfl

theorem tsum_option {β : Type} (f : Option β → ℝ≥0∞) : ∑' o, f o = f none + ∑' y, f (some y) := by
  rw [ENNReal.tsum_eq_add_tsum_ite none, ← (Option.some_injective β).tsum_eq fun o h => by cases o <;> simp_all]
  simp

theorem chain (k : ℕ) (P : ℤ → Prop) (e : ℤ) :
    2 ^ k * mean halves (fun g => mean (digitsLaw low high) fun j => ind (P (g - k) ∧ 256 * (g - k : ℤ) + j = e)) =
      if -k ≤ e / 256 ∧ P (e / 256) then coinInf e else 0 := by
  simp only [ind_and, mean_mul, Coin.Proof.mean_shift]
  have z (g : ℕ) (h : (g : ℤ) - k ≠ e / 256) : halves g * (ind (P (g - k)) * digitsLaw low high (e - 256 * (g - k : ℤ))) = 0 := by
    rw [Coin.Proof.digitsLaw_zero _ _ (by omega), mul_zero, mul_zero]
  by_cases c : -k ≤ e / 256
  · obtain ⟨g, hg⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ e / 256 + k by omega)
    rw [mean, tsum_eq_single g fun g' h => z g' (by omega), show (g : ℤ) - k = e / 256 by omega, ← mul_assoc]
    by_cases p : P (e / 256)
    · rw [if_pos ⟨c, p⟩, ind_pos p, one_mul, coinInf, coinPart, Coin.Proof.continued_eq, if_pos (Set.mem_univ _),
        show e - 256 * (e / 256) = e % 256 by omega, show halves g = _ from (Coin.Proof.two_zpow_neg g).symm, ← zpow_natCast,
        ← ENNReal.zpow_add (by simp) (by simp)]
      congr 2; omega
    · rw [if_neg fun h => p h.2, ind_neg p, zero_mul, mul_zero]
  · rw [if_neg fun h => c h.1, mean, tsum_congr fun g => z g (by omega), tsum_zero, mul_zero]

variable {Γ : Family} {C : Finset (Party Γ)} {A : Team Γ} {e : Party Γ → Option Early} {c : Challenge} {ω : Party Γ → Γ.tw.W}

/-- The test of a trial. -/
def Keeps (C : Finset (Party Γ)) (A : Team Γ) (e : Party Γ → Option Early) (ω : Party Γ → Γ.tw.W) (c : Challenge) (K v : ℤ) : Prop :=
  Able C A e ω c ∧ (K < 0 ∧ Γ.row.v0 - roof C A e ω c ≤ v ∨ Γ.row.nE ≤ K ∧ v < Γ.row.v1 - ground C A e ω c)

theorem trial_apply (k : ℕ) (v : ℤ) : (2 ^ k + 1) * trial C A e c k (some (ω, v)) = unif _ ω * mean (honest C A) fun n =>
    Γ.row.coinLaw (v - n) + if -k ≤ (v - n) / 256 ∧ Keeps C A e ω c ((v - n) / 256) v then coinInf (v - n) else 0 := by
  rw [← mean_ind_eq, ← mean_ind_eq (unif _) ω, ← mean_mul_const, trial, mean_bind', ← mean_mul]
  refine mean_congr _ fun ω' _ => ?_
  rw [mean_bind', ← mean_mul, ← mean_mul]
  refine mean_congr _ fun n _ => ?_
  rw [mean_bind']
  simp only [mean_ite, mean_bind', mean_pure']
  have := choice (2 ^ k)
  push_cast at this
  rw [this, ← chain k (Keeps C A e ω c · v), mul_add, mul_left_comm, ← mean_mul halves (ind _), ← Coin.Proof.mean_shift _ n v,
    ← mean_mul _ (ind _)]
  congr 1
  · exact mean_congr _ fun E _ => by rw [← ind_and]; exact ind_congr (by simp [add_comm])
  · refine congrArg _ (mean_congr _ fun g _ => ?_)
    rw [← mean_mul]
    refine mean_congr _ fun j _ => ?_
    rw [← ind_and]
    refine ind_congr ⟨fun h => ?_, fun ⟨a, b, d⟩ => ?_⟩
    · split_ifs at h with t
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨rfl, t, by omega⟩
    · obtain rfl : v = 256 * ((g : ℤ) - k) + j + n := by omega
      subst a
      exact if_pos b

theorem covers_on (Γ : Family) (C : Finset (Party Γ)) (A : Team Γ) (e c) (k : ℕ) (ω v) (hr : Lasting.OnLine Γ.row) :
    let m := (2 ^ k + 1) * trial C A e c k (.some (ω, v))
    unif _ ω * Γ.row.upsilon (honest C A) v ≤ m ∧ m ≤ tilt C A e c (ω, v) ∧
    (#C ≤ Γ.row.f → Nearby Γ.tw → Deep Γ.row k → Safe C A e ω c v → unif _ ω * upsilonInf (honest C A) v ≤ (1 + 2⁻¹ ^ 90) * m) := by
  obtain ⟨-, able, ends⟩ := closedEnds_on Γ C A e ω c hr.tuned
  simp only [trial_apply]
  refine ⟨?_, mul_le_mul_right ?_ _, fun hC nb deep safe => ?_⟩
  · rw [Coin.Proof.upsilon_apply]
    exact mul_le_mul_right (mean_mono _ fun n _ => le_self_add) _
  · rw [mean_add, Coin.Proof.upsilon_apply]
    refine add_le_add_right ?_ _
    by_cases a : Able C A e ω c
    swap; · simp [Keeps, a]
    rw [lackAt, if_pos (able.1 a), ← (ends a).1, ← (ends a).2.1, Row.lack]
    have part (P : Prop) [Decidable P] (I) : (if P then upsilonPart I (honest C A) v else 0) =
        mean (honest C A) fun n => if P then coinPart I (v - n) else 0 := by split_ifs <;> simp [upsilonPart]
    rw [part, part, ← mean_add]
    refine mean_mono _ fun n _ => ?_
    by_cases t : -k ≤ (v - n) / 256 ∧ Keeps C A e ω c ((v - n) / 256) v
    swap; · rw [if_neg t]; exact zero_le
    rw [if_pos t, Coin.Proof.coinPart_eq, Coin.Proof.coinPart_eq]
    rcases t.2.2 with t | t
    · exact le_add_right (by rw [if_pos t.2, if_pos (Set.mem_Iio.2 t.1)])
    · exact le_add_left (by rw [if_pos t.2, if_pos (Set.mem_Ici.2 t.1)])
  · rw [mul_left_comm]
    refine mul_le_mul_right ?_ _
    have fa := hr.sizes.active.1
    have n : #(A.1 ∩ C) ≤ Γ.row.f := (card_le_card inter_subset_right).trans hC
    have s := card_sdiff_add_card_inter A.1 C
    rw [A.2] at s
    haveI : Nonempty ↥(A.1 \ C) := nonempty_coe_sort.2 (card_pos.1 (by omega))
    have B : 0 < dev Γ.row := by
      have : 0 < Γ.row.Bt := hr.elim fun b m _ => (by decide +kernel : ∀ r ∈ rows, 0 < r.Bt) b m
      have := Coin.Proof.delta_pos
      unfold dev varpi; positivity
    have d := deep _ n
    rw [show (Γ.row.active : ℝ) - #(A.1 ∩ C) = Fintype.card ↥(A.1 \ C) by
      rw [Fintype.card_coe, sub_eq_iff_eq_add]; exact_mod_cast s.symm] at d
    refine absorb (Coin.Proof.geometric_pos v) (le_upsilonInf _ _ v) (le_trans ?_
      (add_le_add_right (deep_le (k := k) _ B (by linarith [(ends safe.1).2.2 nb, safe.2.1]) d) _))
    refine le_trans (mean_mono _ fun n _ => ?_) (mean_add ..).le
    by_cases t : (v - n) / 256 < -k
    · rw [if_pos t]; exact le_add_self
    rw [if_neg t, add_zero]
    refine (Coin.Proof.coinInf_le Γ.row _).trans (add_le_add_right ?_ _)
    simp only [Coin.Proof.coinPart_eq, Set.mem_Iio, Set.mem_Ici, Keeps, safe.1, safe.2.1, safe.2.2, not_lt.1 t, true_and, and_true]
    split_ifs <;> first | omega | simp
theorem covers : Covers := fun Γ C A e c k ω v hr => covers_on Γ C A e c k ω v hr

/-- If a trial keeps with a chance of at least `1 - q`, the loop has the masses of a kept trial, up to the factor `1 - qⁿ`. -/
theorem capped_ge {β : Type} (p : PMF (Option β)) (last : PMF β) (x : β) (n : ℕ) :
    p (some x) ≤ (∑' y, p (some y)) * capped p last n x + p none ^ n * p (some x) := by
  have one : p none + ∑' y, p (some y) = 1 := by rw [← p.tsum_coe, tsum_option]
  induction n with
  | zero => simp
  | succ n ih =>
    have e : capped p last (n + 1) x = p none * capped p last n x + p (some x) := by
      rw [← mean_ind_eq, capped, mean_bind', mean, tsum_option, tsum_eq_single x fun y h => by simp [ind_neg h]]
      simp only [Option.elim, mean_ind_eq, show (pure x : PMF β) x = 1 from PMF.pure_apply_self x, mul_one]
    calc p (some x) = p none * p (some x) + (∑' y, p (some y)) * p (some x) := by rw [← add_mul, one, one_mul]
      _ ≤ _ := add_le_add_left (mul_le_mul_right ih _) _
      _ = _ := by rw [e]; ring
end Pingo.Game.Looped
