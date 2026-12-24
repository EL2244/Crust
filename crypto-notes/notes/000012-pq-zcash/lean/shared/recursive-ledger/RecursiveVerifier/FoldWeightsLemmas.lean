import RecursiveVerifier.Fold
import RecursiveVerifier.ClosedTables
import RecursiveVerifier.WideFrontField
/-! Weights of the fold on sub-cubes, for any slot coefficients, and for the wide block claim. -/
open Finset Classical
set_option linter.deprecated false
namespace RecursiveVerifier
open TowerProofs TowerField
theorem ip_cut {g b s g' b' s'} (l : g' ≤ g ∧ b' ≤ b ∧ s' ≤ s) {A B D E : ℕ → FF} (a : ∀ x, 2 ^ g' ≤ x → A x = 0) (c : ∀ x, 2 ^ b' ≤ x → B x = 0) (e : ∀ x, 2 ^ s' ≤ x → E x = 0) (M) :
    ip (g + b + 8 + s) (t4 g b fun x y z u => A x * B y * D z * E u) (Mx g b M) = ip (g' + b' + 8 + s') (t4 g' b' fun x y z u => A x * B y * D z * E u) (Mx g' b' M) := by
  have k : ∀ {n m} (f : ℕ → FF), n ≤ m → (∀ x, 2 ^ n ≤ x → f x = 0) → ∑ i ∈ range (2 ^ m), f i = ∑ i ∈ range (2 ^ n), f i := fun f h z =>
    (sum_subset (range_mono (Nat.pow_le_pow_right two_pos h)) fun i _ m => z i (by simpa using m)).symm
  refine (t4_sum g b s fun x y z u => A x * B y * D z * E u * M u x (z + 256 * y)).trans (Eq.trans ?_ (t4_sum g' b' s' fun x y z u => A x * B y * D z * E u * M u x (z + 256 * y)).symm)
  rw [k _ l.2.2 fun u h => by simp [e u h]]; refine sum_congr rfl fun u _ => sum_congr rfl fun z _ => ?_
  rw [k _ l.2.1 fun y h => by simp [c y h]]; exact sum_congr rfl fun y _ => k _ l.1 fun x h => by simp [a x h]
theorem eq_hi {a : List FF} {n} (h : a.length ≤ n) (i) (l : 2 ^ n ≤ i) : eqT a i = 0 := eqT_hi a i ((Nat.pow_le_pow_right two_pos h).trans l)
theorem eq_app (a b : List FF) (i) : eqT (a ++ b) i = eqT a (i % 2 ^ a.length) * eqT b (i / 2 ^ a.length) := by
  have := eqT_cut (a ++ b) (k := a.length) (by simp) (Nat.mod_lt i (by positivity)) (i / 2 ^ a.length); rwa [Nat.mod_add_div, List.take_left, List.drop_left] at this
variable {g b s : ℕ} (M : ℕ → ℕ → ℕ → FF)
theorem w0_ip {p q r t : List FF} (l : p.length ≤ g ∧ q.length ≤ b ∧ t.length ≤ s) (e : r.length = 8) :
    ip (g + b + 8 + s) (t4 g b fun x y z u => eqT p x * eqT q y * eqT r z * eqT t u) (Mx g b M) = mle (p ++ q ++ r ++ t) (Mx p.length q.length M) := by
  rw [ip_cut l (eqT_hi _) (eqT_hi _) (eqT_hi _), mle_eq]; simp only [List.length_append, e]; congr 1; funext i
  simp only [t4, List.append_assoc, eq_app, e, mul_assoc]
theorem w2_ip {i} {t Q : List FF} (cf : ℕ → FF) (l : t.length ≤ g ∧ 8 ≤ Q.length ∧ Q.length ≤ b + 8) (u : i < 2 ^ s) : ip (g + b + 8 + (5 + s))
    (t4 g b fun x y z q => eqT t x * eqT (Q.drop 8) y * eqT (Q.take 8) z * if q / 32 = i then cf (q % 32) else 0) (Mx g b M) = mle Q fun y => ∑ q ∈ range 32, cf q * mle t (M (q + 32 * i) · y) := by
  refine (t4_sum g b _ fun x y z q => (eqT t x * eqT (Q.drop 8) y * eqT (Q.take 8) z * if q / 32 = i then cf (q % 32) else 0) * M q x (z + 256 * y)).trans ?_
  rw [pow_add, sum_split, sum_eq_single i (fun j _ n => sum_eq_zero fun q m => by rw [show 2 ^ 5 = 32 from rfl] at m ⊢; simp [(dm (mem_range.1 m) j).2, n]) (by simp [u]), mle_s]
  refine sum_congr rfl fun q m => ?_
  have := mle2 Q l.2.1 fun z y => mle t (M (q + 32 * i) · (z + 2 ^ 8 * y)); simp only [Nat.mod_add_div] at this
  rw [show 2 ^ 5 = 32 from rfl, (dm (mem_range.1 m) i).1, (dm (mem_range.1 m) i).2, if_pos rfl, this, sum_comm]
  simp only [← sum_eqT (List.length_take_le 8 Q), ← sum_eqT (show (Q.drop 8).length ≤ b by simp; omega), ← sum_eqT l.1, mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring_nf
theorem w1w_ip (h : 14 ≤ g ∧ 6 ≤ b ∧ 5 ≤ s) (N : Fr FF HiddenFolds.Cl) (e : ∀ q < 3, ∀ r < 16384, M (q + 3) (r % 64 * 256 + r / 64) = N.Mb q r) (a lt) {t w : List FF} (l : (t.drop (lt + 1)).length = 14) (lw : w.length = 8) (v : ℕ → FF) :
    ip (g + b + 8 + s) (t4 g b fun x y z q => eqT ((t.drop (lt + 1)).reverse.drop 6 ++ (t.drop (lt + 1)).reverse.take 6) x * trunc 64 v y * eqT w z * [0, 0, 0, a, a ^ 2, 1].getD q 0) (Mx g b M) =
    ∑ c ∈ range 64, mle w (fun j => (wf N lt).M a t (j + 256 * c)) * v c := by
  simp only [Wf.M, fun q y => mle_rev l (N.Mb q · y)]; rw [← List.length_reverse] at l; generalize (t.drop _).reverse = p at l
  have k : ∀ q ∈ range 3, ∀ y, mle p (N.Mb q · y) = ∑ x ∈ range (2 ^ 14), eqT (p.drop 6 ++ p.take 6) x * M (3 + q) x y := fun q m y => by
    rw [sum_eqT (by simp [l]), OracleLayers.mle_app, mle_sw, mle_cg (r := p) (g := fun r => M (3 + q) (r / 2 ^ 6 + 2 ^ 8 * (r % 2 ^ 6)) y) fun r u => by rw [← e q (mem_range.1 m) r (by rwa [l] at u), add_comm q, add_comm (_ * _), mul_comm]; rfl,
      mle2 p (by omega) fun a c => M (3 + q) (c + 2 ^ 8 * a) y, List.length_drop, l]
  rw [ip_cut (B := trunc 64 v) (E := ([0, 0, 0, a, a ^ 2, 1].getD · 0)) h (eq_hi (by simp [l])) (fun _ u => if_neg (by omega)) fun _ u => List.getD_eq_default _ _ (by simp; omega)]
  refine (t4_sum 14 6 5 fun x y z u => eqT (p.drop 6 ++ p.take 6) x * trunc 64 v y * eqT w z * [0, 0, 0, a, a ^ 2, 1].getD u 0 * M u x (z + 256 * y)).trans ?_
  rw [← sum_subset (range_mono (show 3 + 3 ≤ 2 ^ 5 by decide)) fun q _ m => by rw [List.getD_eq_default _ _ (by simpa using m)]; simp, sum_range_add, sum_eq_zero fun q m => by
    rw [show [0, 0, 0, a, a ^ 2, 1].getD q 0 = 0 by have := mem_range.1 m; interval_cases q <;> rfl]; simp, zero_add]
  simp only [← sum_eqT lw.le, sum_mul (range (2 ^ 8))]
  rw [sum_comm, sum_comm (s := range 64)]; refine sum_congr rfl fun z _ => sum_comm.trans (sum_congr rfl fun c u => ?_)
  rw [trunc, if_pos (mem_range.1 u), mul_sum, sum_mul]; refine sum_congr rfl fun q m => ?_
  rw [k q m, show [0, 0, 0, a, a ^ 2, 1].getD (3 + q) 0 = [a, a ^ 2, 1].getD q 0 by rw [add_comm]; rfl, mul_sum, mul_sum, sum_mul]; exact sum_congr rfl fun _ _ => by ring
#print axioms w1w_ip
end RecursiveVerifier
