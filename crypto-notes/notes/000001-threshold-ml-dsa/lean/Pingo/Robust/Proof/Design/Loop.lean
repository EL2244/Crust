import Pingo.Robust.Statement.Design
import Pingo.Game.Looped

/-! # The closed forms and the loop, at a challenge for each cheater -/
noncomputable section
namespace Pingo.Robust.Proof.Design
open Classical Finset Real Common Coin Pingo.Relation
open Looped (upperEnd lowerEnd halves most Deep Nearby price capped ordinary Proves)
open Game.Looped (choice chain ends_at upperEnd_le absorb le_upsilonInf deep_le capped_covers one_le_price)
open Scores.Proof (provable_finite)
open scoped ENNReal

variable {Γ : Family} {C : Finset (Party Γ)} {A : Team Γ} {e : Party Γ → Option Early} {c : Party Γ → Challenge}
  {ω : Party Γ → Γ.tw.W}

/-- The ends of one cheater are its largest and least provable score. -/
theorem ends_eq (tu : Tuned Γ.row) (a : Able C A e ω c) {j : Party Γ} (hj : j ∈ A.1 ∩ C) : (provable e ω (c j) j).Nonempty ∧
    (e j).elim 0 (upperEnd Γ.row (c j) (Γ.tw.matrix (ω j)) (Γ.tw.shift (ω j))) = sSup (provable e ω (c j) j) ∧
    (e j).elim 0 (lowerEnd Γ.row (c j) (Γ.tw.matrix (ω j)) (Γ.tw.shift (ω j))) = sInf (provable e ω (c j) j) := by
  obtain ⟨v, x, hx, p⟩ := a j hj
  rw [provable, if_neg v, hx]; exact ends_at tu p

theorem ends_provable (tu : Tuned Γ.row) (a : Able C A e ω c) {j : Party Γ} (hj : j ∈ A.1 ∩ C) :
    (e j).elim 0 (upperEnd Γ.row (c j) (Γ.tw.matrix (ω j)) (Γ.tw.shift (ω j))) ∈ provable e ω (c j) j ∧
    (e j).elim 0 (lowerEnd Γ.row (c j) (Γ.tw.matrix (ω j)) (Γ.tw.shift (ω j))) ∈ provable e ω (c j) j := by
  obtain ⟨n, a, b⟩ := ends_eq tu a hj
  rw [a, b]; exact ⟨n.csSup_mem (provable_finite j), n.csInf_mem (provable_finite j)⟩

theorem ground_le_roof (tu : Tuned Γ.row) (a : Able C A e ω c) : ground C A e ω c ≤ roof C A e ω c := sum_le_sum fun j hj => by
  obtain ⟨n, a, b⟩ := ends_eq tu a hj
  rw [a, b]; exact csInf_le_csSup n (provable_finite j).bddBelow (provable_finite j).bddAbove

theorem between (tu : Tuned Γ.row) {n : Party Γ → ℤ} (h : ∀ j ∈ A.1 ∩ C, Proves e ω (c j) j (n j)) :
    Able C A e ω c ∧ ground C A e ω c ≤ ∑ j ∈ A.1 ∩ C, n j ∧ ∑ j ∈ A.1 ∩ C, n j ≤ roof C A e ω c := by
  have a : Able C A e ω c := fun j hj => ⟨(h j hj).1, (h j hj).2.imp fun _ p => ⟨p.1, p.2.1⟩⟩
  have m j (hj : j ∈ A.1 ∩ C) := ((Game.Looped.closedEnds_on Γ C A e ω (c j) tu).1 j _).1 (h j hj)
  exact ⟨a, sum_le_sum fun j hj => (ends_eq tu a hj).2.2 ▸ csInf_le (provable_finite j).bddBelow (m j hj),
    sum_le_sum fun j hj => (ends_eq tu a hj).2.1 ▸ le_csSup (provable_finite j).bddAbove (m j hj)⟩

theorem roof_le (tu : Tuned Γ.row) (a : Able C A e ω c) (nb : Nearby Γ.tw) : roof C A e ω c ≤ #(A.1 ∩ C) * most Γ.row := by
  rw [roof, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun j hj => ?_
  obtain ⟨v, x, hx, p⟩ := a j hj
  rw [hx]; exact upperEnd_le tu (nb _ v) p

/-- The test of a trial. -/
def Keeps (C : Finset (Party Γ)) (A : Team Γ) (e : Party Γ → Option Early) (ω : Party Γ → Γ.tw.W) (c : Party Γ → Challenge) (K v : ℤ) : Prop :=
  Able C A e ω c ∧ (K < 0 ∧ Γ.row.v0 - roof C A e ω c ≤ v ∨ Γ.row.nE ≤ K ∧ v < Γ.row.v1 - ground C A e ω c)

theorem trial_apply (k : ℕ) (v : ℤ) : (2 ^ k + 1) * trial C A e c k (some (ω, v)) = unif _ ω * mean (honest C A) fun n =>
    Γ.row.coinLaw (v - n) + if -k ≤ (v - n) / 256 ∧ Keeps C A e ω c ((v - n) / 256) v then coinInf (v - n) else 0 := by
  rw [← mean_ind_eq, ← mean_ind_eq (unif _) ω, ← mean_mul_const, trial, mean_bind', ← mean_mul]
  refine mean_congr _ fun ω' _ => ?_
  rw [mean_bind', ← mean_mul, ← mean_mul]
  refine mean_congr _ fun n _ => ?_
  rw [mean_bind']
  simp only [Game.Looped.mean_ite, mean_bind', mean_pure']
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

theorem trial_ge (k : ℕ) (ω v) : unif _ ω * Γ.row.upsilon (honest C A) v ≤ (2 ^ k + 1) * trial C A e c k (.some (ω, v)) := by
  rw [trial_apply, Coin.Proof.upsilon_apply]
  exact mul_le_mul_right (mean_mono _ fun n _ => le_self_add) _

theorem trial_le_tilt (k : ℕ) (ω v) : (2 ^ k + 1) * trial C A e c k (.some (ω, v)) ≤
    unif _ ω * (Γ.row.upsilon (honest C A) v + lackAt C A e ω c v) := by
  rw [trial_apply]
  refine mul_le_mul_right ?_ _
  rw [mean_add, Coin.Proof.upsilon_apply]
  refine add_le_add_right ?_ _
  by_cases a : Able C A e ω c
  swap; · simp [Keeps, a]
  rw [lackAt, if_pos a, Row.lack]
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

theorem trial_covers (hr : Γ.row ∈ Coin.rows) (hC : #C ≤ Γ.row.f) (nb : Nearby Γ.tw) {k : ℕ} (deep : Deep Γ.row k) {v : ℤ}
    (safe : Able C A e ω c ∧ Γ.row.v0 - roof C A e ω c ≤ v ∧ v < Γ.row.v1 - ground C A e ω c) :
    unif _ ω * upsilonInf (honest C A) v ≤ (1 + 2⁻¹ ^ 90) * ((2 ^ k + 1) * trial C A e c k (.some (ω, v))) := by
  rw [trial_apply, mul_left_comm]
  refine mul_le_mul_right ?_ _
  have fa := (Scores.Proof.row_facts _ hr).2.2.1
  have n : #(A.1 ∩ C) ≤ Γ.row.f := (card_le_card inter_subset_right).trans hC
  have s := card_sdiff_add_card_inter A.1 C
  rw [A.2] at s
  have : Nonempty ↥(A.1 \ C) := nonempty_coe_sort.2 (card_pos.1 (by omega))
  have B : 0 < dev Γ.row := by
    have : 0 < Γ.row.Bt := (by decide +kernel : ∀ r ∈ Coin.rows, 0 < r.Bt) _ hr
    have := Coin.Proof.delta_pos
    unfold dev varpi; positivity
  have d := deep _ n
  rw [show (Γ.row.active : ℝ) - #(A.1 ∩ C) = Fintype.card ↥(A.1 \ C) by
    rw [Fintype.card_coe, sub_eq_iff_eq_add]; exact_mod_cast s.symm] at d
  refine absorb (Coin.Proof.geometric_pos v) (le_upsilonInf _ _ v) (le_trans ?_
    (add_le_add_right (deep_le (k := k) _ B (by linarith [roof_le (Scores.Proof.tuned_of hr) safe.1 nb, safe.2.1]) d) _))
  refine le_trans (mean_mono _ fun n _ => ?_) (mean_add ..).le
  by_cases t : (v - n) / 256 < -k
  · rw [if_pos t]; exact le_add_self
  rw [if_neg t, add_zero]
  refine (Coin.Proof.coinInf_le Γ.row _).trans (add_le_add_right ?_ _)
  simp only [Coin.Proof.coinPart_eq, Set.mem_Iio, Set.mem_Ici, Keeps, safe.1, safe.2.1, safe.2.2, not_lt.1 t, true_and, and_true]
  split_ifs <;> first | omega | simp

/-- The loop covers a trial, at `Z` times the price. -/
theorem trial_le {Z : ℝ} (k : ℕ) {n : ℕ} (hZ : 1 ≤ Z) (hn : 0 < n)
    (lack : mean (unif (Party Γ → Γ.tw.W)) (fun ω => ∑' v, lackAt C A e ω c v) ≤ .ofReal (Z - 1)) (x) :
    (1 + 2⁻¹ ^ 90) * ((2 ^ k + 1) * trial C A e c k (.some x)) ≤
      .ofReal (Z * price k n) * capped (trial C A e c k) (ordinary C A) n x := by
  have M : ENNReal.ofReal (2 ^ k + 1) = 2 ^ k + 1 := by
    rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_one]
  have lo : 1 ≤ ENNReal.ofReal (2 ^ k + 1) * ∑' y, trial C A e c k (.some y) := by
    rw [M, ← ENNReal.tsum_mul_left]
    refine le_trans (le_of_eq ?_) (ENNReal.tsum_le_tsum fun y => trial_ge k y.1 y.2)
    simp only [ENNReal.tsum_prod', ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
  have hi : ENNReal.ofReal (2 ^ k + 1) * ∑' y, trial C A e c k (.some y) ≤ .ofReal Z := by
    rw [M, ← ENNReal.tsum_mul_left, show Z = 1 + (Z - 1) by ring, ENNReal.ofReal_add zero_le_one (sub_nonneg.2 hZ), ENNReal.ofReal_one]
    refine (ENNReal.tsum_le_tsum (g := fun y => unif _ y.1 * (Γ.row.upsilon (honest C A) y.2 + lackAt C A e y.1 c y.2))
      fun ⟨ω, v⟩ => trial_le_tilt k ω v).trans (le_trans (le_of_eq ?_) (add_le_add_right lack 1))
    rw [ENNReal.tsum_prod', ← mean_const (unif (Party Γ → Γ.tw.W)) 1, ← mean_add, mean]
    exact tsum_congr fun ω => by simp only [ENNReal.tsum_mul_left, ENNReal.tsum_add, PMF.tsum_coe]
  rw [← M, price, show ∀ a b : ℝ, Z * (a / b) = a * (Z / b) from fun a b => by ring, ENNReal.ofReal_mul (by positivity), mul_assoc,
    ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  exact mul_le_mul_right (capped_covers _ _ (by positivity) lo hi (sub_pos.1 (one_le_price k hn).1) x) _

end Pingo.Robust.Proof.Design
