import Glaze.Game.Quantum.Statement.Joined
import Glaze.Game.Quantum.Proof.Argument.Sizes
import Glaze.Game.Proof.Figures.Reading
import Glaze.Game.Quantum.Proof.Sessions.Lifts
/-! # The join with the engine: the terms of the layers in numbers -/
set_option exponentiation.threshold 6000
noncomputable section
namespace Glaze.Game.Quantum.Joining
open Common Real JointTest _root_.Quantum
open Argument.Numbers (root_le cast_le tiny)

theorem sqrt_add_le' {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : √(a + b) ≤ √a + √b := root_le (by positivity) (by
  rw [add_sq, sq_sqrt ha, sq_sqrt hb]; nlinarith [sqrt_nonneg a, sqrt_nonneg b])
theorem depth_le {q d : ℕ} {k : ℕ} (hq : q ≤ 2 ^ k) (hd : d ≤ 2 ^ 64) : (d : ℝ) * q ≤ 2 ^ 64 * 2 ^ k :=
  mul_le_mul (cast_le hd) (cast_le hq) (by positivity) (by positivity)

/-! ## The argument -/
section Argument
variable {q d h m cap : ℕ} (hq : q ≤ 2 ^ 96) (hd : d ≤ 2 ^ 64) (hh : h ≤ 2 ^ 96) (hm : m ≤ 2 ^ 78) (hc : cap ≤ 2 ^ 77)
theorem proofRoot_nonneg : 0 ≤ proofRoot q d h m cap := by unfold proofRoot; positivity
theorem proofPlain_nonneg : 0 ≤ proofPlain q d h m cap := by unfold proofPlain roundLoss; positivity
include hq hd hh hm hc
theorem round_le {ε a : ℝ} (hε : 0 ≤ ε) (ha : 1 / 2 ^ 23 ≤ a) (e : 2 ^ 160 * ε ≤ a ^ 2) : roundLoss q d h m cap ε ≤ (4.444 * a) ^ 2 := by
  have q' := cast_le hq
  have r : (digestReads h m cap : ℝ) ≤ 2 ^ 97 := cast_le (by unfold digestReads argumentCalls; omega)
  have c : (challengeReads h m : ℝ) ≤ 2 ^ 97 := cast_le (by unfold challengeReads; omega)
  have x : (extractions m : ℝ) ≤ 2 ^ 106 := cast_le (by unfold extractions; omega)
  have a0 : 0 ≤ a := le_trans (by positivity) ha
  have a₁ : √(d * q * ε) ≤ a := root_le a0 (le_trans (mul_le_mul_of_nonneg_right ((depth_le hq hd).trans (by norm_num)) hε) e)
  have a₂ : √(shifting q h m cap) ≤ 1 / 2 ^ 138 := root_le (by positivity) (by
    unfold shifting; rw [div_le_iff₀ (by positivity)]; linarith)
  have a₃ : √(5 * challengeReads h m * ε) ≤ a / 2 ^ 20 := root_le (by positivity) (by
    have : 5 * (challengeReads h m : ℝ) * ε ≤ 5 * 2 ^ 97 * ε := by gcongr
    rw [div_pow]; linarith)
  have a₄ : √2 ≤ 1.4143 := root_le (by norm_num) (by norm_num)
  have a₅ : 6 * ((q : ℝ) + digestReads h m cap) * √(shifting q h m cap) ≤ 6 * 2 ^ 98 * (1 / 2 ^ 138) := by
    gcongr; linarith
  have a₆ : π * √(d * q * ε) ≤ 3.1416 * a := by have := pi_lt_d4; gcongr
  unfold roundLoss
  refine pow_le_pow_left₀ (by positivity) ?_ 2
  calc _ ≤ 1.4143 * (3.1416 * a + 6 * 2 ^ 98 * (1 / 2 ^ 138)) + a / 2 ^ 20 := by gcongr
    _ ≤ _ := by norm_num at ha ⊢; linarith
theorem argument_le : proofRoot q d h m cap + √(proofPlain q d h m cap) ≤ 1.28 / 2 ^ 15 := by
  have q' := cast_le hq; have m' := cast_le hm
  have r : (digestReads h m cap : ℝ) ≤ 2 ^ 97 := cast_le (by unfold digestReads argumentCalls; omega)
  have c : (challengeReads h m : ℝ) ≤ 2 ^ 97 := cast_le (by unfold challengeReads; omega)
  have x : (extractions m : ℝ) ≤ 2 ^ 106 := cast_le (by unfold extractions; omega)
  have s : (q : ℝ) + digestReads h m cap ≤ 2 ^ 98 := by linarith
  have s' : (q : ℝ) + challengeReads h m ≤ 2 ^ 98 := by linarith
  have b₁ : ((q : ℝ) + digestReads h m cap) * m / 2 ^ 384 ≤ 2 ^ 98 * 2 ^ 78 / 2 ^ 384 := by gcongr
  have b₂ : ((q : ℝ) + challengeReads h m) * m / 2 ^ 6000 ≤ 2 ^ 98 * 2 ^ 78 / 2 ^ 256 := (tiny (by positivity)).trans (by gcongr)
  have a₁ : √((d : ℝ) * q / 2 ^ 192) ≤ 1 / 2 ^ 16 := root_le (by positivity)
    ((div_le_div_of_nonneg_right (depth_le hq hd) (by positivity)).trans (by norm_num))
  have a₂ := root_le (y := 1 / 2 ^ 40) (by positivity) (b₁.trans (by norm_num))
  have a₃ := root_le (y := 1 / 2 ^ 40) (by positivity) (b₂.trans (by norm_num))
  have a₄ : √((extractions m : ℝ) / 2 ^ 384) ≤ 1 / 2 ^ 139 := root_le (by positivity) (by
    rw [div_le_iff₀ (by positivity)]; linarith)
  have a₅ : 8 * ((q : ℝ) + digestReads h m cap) * √((extractions m : ℝ) / 2 ^ 384) ≤ 8 * 2 ^ 98 * (1 / 2 ^ 139) := by gcongr
  have root : proofRoot q d h m cap ≤ 2 * (1 / 2 ^ 16) + 17 * (1 / 2 ^ 40) + 1 / 2 ^ 40 + 8 * 2 ^ 98 * (1 / 2 ^ 139) := by
    unfold proofRoot; dsimp only; gcongr
  have r₁ := round_le hq hd hh hm hc (ε := 2⁻¹ ^ 206) (a := 1 / 2 ^ 23) (by positivity) le_rfl (by norm_num)
  have r₂ := round_le hq hd hh hm hc (ε := 2⁻¹ ^ 219) (a := 1 / 2 ^ 23) (by positivity) le_rfl (by norm_num)
  have r₃ := round_le hq hd hh hm hc (ε := 2⁻¹ ^ 217) (a := 1 / 2 ^ 23) (by positivity) le_rfl (by norm_num)
  have r₄ := round_le hq hd hh hm hc (ε := 2⁻¹ ^ 198) (a := 1 / 2 ^ 19) (by positivity) (by norm_num) (by norm_num)
  have b₃ : (digestReads h m cap : ℝ) / 2 ^ 192 ≤ 2 ^ 97 / 2 ^ 192 := by gcongr
  have b₄ : (18 * (m : ℝ)) ^ 2 / 2 ^ 512 ≤ (18 * 2 ^ 78) ^ 2 / 2 ^ 512 := by gcongr
  have plain : √(proofPlain q d h m cap) ≤ 4.471 / 2 ^ 19 := root_le (by positivity) (by
    unfold proofPlain; dsimp only
    exact le_trans (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add b₃
      (mul_le_mul_of_nonneg_left b₁ (by norm_num))) b₂) r₁) r₂) r₃) r₄) b₄) (by norm_num))
  exact (add_le_add root plain).trans (by norm_num)
end Argument

/-! ## The pool -/
section Pool
variable {q d h M N Qr : ℕ} (hq : q ≤ 2 ^ 128) (hd : d ≤ 2 ^ 64) (hh : h ≤ 2 ^ 97) (hM : M ≤ 2 ^ 78) (hN : N ≤ 20) (hr : Qr ≤ 2 ^ 64)
theorem poolRoot_nonneg : 0 ≤ poolRoot q d h M N Qr := by unfold poolRoot; positivity
include hh hM in
theorem reads_le : poolReads h M ≤ 2 ^ 104 := by unfold poolReads; omega
include hq hd hh hM hN hr in
theorem poolRoot_le : poolRoot q d h M N Qr ≤ 30.987 / 2 ^ 32 := by
  have q' := cast_le hq; have c := cast_le (reads_le hh hM); have r := cast_le hr; have M' := cast_le hM; have dq := depth_le hq hd
  have ch : (N.choose 2 : ℝ) ≤ 190 := by exact_mod_cast (Nat.choose_le_choose 2 hN).trans (by decide)
  have s : (q : ℝ) + poolReads h M ≤ 1.001 * 2 ^ 128 := by linarith
  have a₁ : √((d : ℝ) * q * N.choose 2 / 2 ^ 256) ≤ 13.785 / 2 ^ 32 := root_le (by positivity)
    (le_trans (b := 2 ^ 64 * 2 ^ 128 * 190 / 2 ^ 256) (by gcongr) (by norm_num))
  have a₂ : √((d : ℝ) * q / 2 ^ 256) ≤ 1 / 2 ^ 32 := root_le (by positivity)
    (le_trans (b := 2 ^ 64 * 2 ^ 128 / 2 ^ 256) (by gcongr) (by norm_num))
  have a₃ : √((2 : ℝ) ^ 6 * (M + 1) / 2 ^ 512) ≤ 1 / 2 ^ 213 := root_le (by positivity)
    (le_trans (b := 2 ^ 6 * (2 ^ 78 + 1) / 2 ^ 512) (by gcongr) (by norm_num))
  have a₄ : √(((q : ℝ) + poolReads h M) * (2 * Qr) / 2 ^ 256) ≤ 1.415 / 2 ^ 32 := root_le (by positivity)
    (le_trans (b := 1.001 * 2 ^ 128 * (2 * 2 ^ 64) / 2 ^ 256) (by gcongr) (by norm_num))
  have a₅ : √((d : ℝ) * q * (2 * Qr) / 2 ^ 512) ≤ 1 / 2 ^ 127 := root_le (by positivity)
    (le_trans (b := 2 ^ 64 * 2 ^ 128 * (2 * 2 ^ 64) / 2 ^ 512) (by gcongr) (by norm_num))
  refine le_trans (b := 2 * (13.785 / 2 ^ 32) + 2 * (1 / 2 ^ 32) + 8 * (1.001 * 2 ^ 128) * (1 / 2 ^ 213) + 1.415 / 2 ^ 32 + 2 * (1 / 2 ^ 127))
    ?_ (by norm_num)
  unfold poolRoot; dsimp only; gcongr
include hq hh hM hN hr in
theorem poolPlain_le : poolPlain q h M N Qr ≤ 1.002 / 2 ^ 63 := by
  have q' := cast_le hq; have c := cast_le (reads_le hh hM); have r := cast_le hr
  have N' : (N : ℝ) ≤ 20 := by exact_mod_cast hN
  have ch : (N.choose 2 : ℝ) ≤ 190 := by exact_mod_cast (Nat.choose_le_choose 2 hN).trans (by decide)
  have s : (q : ℝ) + poolReads h M ≤ 1.001 * 2 ^ 128 := by linarith
  refine le_trans (b := (2 ^ 104 * (190 + 2) + 20 ^ 4 + 1.001 * 2 ^ 128 * (2 * 2 ^ 64)) / 2 ^ 256 +
    (72 * (1.001 * 2 ^ 128) ^ 3 + (2 ^ 104 + 2 * 2 ^ 64) * (2 * 2 ^ 64)) / 2 ^ 512) ?_ (by norm_num)
  have s0 : (0 : ℝ) ≤ q + poolReads h M := add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have r2 : (2 * Qr : ℝ) ≤ 2 * 2 ^ 64 := by linarith
  exact add_le_add (div_le_div_of_nonneg_right (add_le_add (add_le_add (mul_le_mul c (add_le_add_left ch _) (by positivity) (by positivity))
    (pow_le_pow_left₀ N.cast_nonneg N' 4)) (mul_le_mul s r2 (by positivity) (by positivity))) (by positivity))
    (div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ s0 s 3) (by norm_num))
      (mul_le_mul (add_le_add c r2) r2 (by positivity) (by positivity))) (by positivity))
include hN hr in
theorem poolLoss_le {n : Numbers} (a : n.Qa ≤ 2 ^ 72) (b : n.q ≤ 2 ^ 104) (c : n.qM ≤ 2 ^ 78) : poolLoss n Qr N ≤ 0.077 / 2 ^ 63 := by
  have a := cast_le a; have b := cast_le b; have c := cast_le c; have r := cast_le hr
  have N' : (N : ℝ) ≤ 20 := by exact_mod_cast hN
  have ch : (N.choose 2 : ℝ) ≤ 190 := by exact_mod_cast (Nat.choose_le_choose 2 hN).trans (by decide)
  have Q : (n.q + 2 ^ 10 * (n.qM + 32) + n.Qa * N ^ 2 : ℝ) ≤ 2 ^ 105 :=
    le_trans (b := 2 ^ 104 + 2 ^ 10 * (2 ^ 78 + 32) + 2 ^ 72 * 20 ^ 2) (by gcongr) (by norm_num)
  refine le_trans (b := 12 * (2 ^ 105) ^ 2 / 2 ^ 513 + (3 * 20 + 2 * 190) * 2 ^ 105 / 2 ^ 256 + 2 * 2 ^ 64 / (prime : ℝ) ^ 3 +
    2 ^ 72 / (prime : ℝ) ^ 4) ?_ (by norm_num [prime])
  unfold poolLoss; dsimp only; gcongr
end Pool

/-! ## Sessions and the core -/
section Sessions
variable {n : Numbers} {q d H z m : ℕ} (hq : q ≤ 2 ^ 128) (hd : d ≤ 2 ^ 64) (hH : H ≤ 2 ^ 104) (hz : z ≤ 2 ^ 96) (hM : n.qM ≤ 2 ^ 79) (hm : m ≤ 7)
theorem meet {c δ r : ℝ} (c0 : 0 ≤ c) (r0 : 0 ≤ r) (hc : c ≤ 2 ^ 130) (hδ : 2 * δ * c ≤ (2 ^ 99) ^ 2) (hr : r ≤ 2 ^ 106) :
    collisionBound c δ r (1 / 2 ^ 512) ≤ 1 / 2 ^ 166 := by
  have := root_le (by positivity) hδ
  refine le_trans (b := (2 * 2 ^ 99 + 2 ^ 106) ^ 2 * ((2 ^ 130 + 2 ^ 106) * (1 / 2 ^ 512))) ?_ (by norm_num)
  unfold collisionBound; gcongr
theorem rootTerm_nonneg : 0 ≤ rootTerm n ((sharp q d H).under (max · 1) z) m := by
  simp only [rootTerm, Gains.under, sharp, Gains.quantum]; positivity
include hq hd hm in
theorem rootTerm_le : rootTerm n ((sharp q d H).under (max · 1) z) m ≤ 11.166 / 2 ^ 32 := by
  have dq := depth_le hq hd
  have c' : (m.choose 2 : ℝ) ≤ 21 := by exact_mod_cast (Nat.choose_le_choose 2 hm).trans (by decide)
  simp only [rootTerm, Gains.under, sharp, Gains.quantum, max_self, Nat.cast_one, one_mul]
  have r₁ := root_le (x := d * q * (m.choose 2 / 2 ^ 256)) (y := 4.583 / 2 ^ 32) (by positivity)
    ((mul_le_mul dq (div_le_div_of_nonneg_right c' (by positivity)) (by positivity) (by positivity)).trans (by norm_num))
  have r₂ := root_le (x := d * q * (1 / 2 ^ 256)) (y := 1 / 2 ^ 32) (by positivity)
    ((mul_le_mul_of_nonneg_right dq (by positivity)).trans (by norm_num))
  linarith
include hM in
theorem own_le : own n ≤ 2 ^ 98 := by unfold own; omega
include hq hd hH hz hM hm in
theorem plainTerm_le : plainTerm n ((sharp q d H).under (max · 1) z) m ≤ 1 / 2 ^ 120 := by
  have q' := cast_le hq; have H' := cast_le hH; have dq := depth_le hq hd; have w := own_le hM; have w' := cast_le w
  have u : ((own n + 1 * z : ℕ) : ℝ) ≤ 2 ^ 99 := cast_le (by omega)
  have c' : (m.choose 2 : ℝ) ≤ 21 := by exact_mod_cast (Nat.choose_le_choose 2 hm).trans (by decide)
  have col : ((sharp q d H).under (max · 1) z).collide 1 (own n) (1 / 2 ^ 512) ≤ 1 / 2 ^ 166 := by
    refine ((min_le_left ..).trans (min_le_right ..)).trans ?_
    simp only [max_self, Nat.cast_one, show max ((2 : ℝ) * 1 - 1) 0 = 1 by norm_num, one_mul] at u ⊢
    exact meet q.cast_nonneg (add_nonneg (Nat.cast_nonneg _) H.cast_nonneg) (by linarith only [q']) (by linarith only [dq])
      (by linarith only [u, H'])
  have pi : π ^ 2 ≤ 3.15 ^ 2 := pow_le_pow_left₀ pi_pos.le pi_lt_d2.le 2
  unfold plainTerm
  refine le_trans (add_le_add_left (add_le_add_right col _) _) ?_
  simp only [Gains.under, sharp, Gains.quantum, max_self]
  generalize own n + 1 * z = y at u ⊢
  simp only [Nat.cast_one, one_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  refine le_trans (b := (2 ^ 99 + 2 ^ 104) * (21 / 2 ^ 256) + 21 ^ 2 / 2 ^ 257 + (2 ^ 99 + 2 ^ 104) * (1 / 2 ^ 256) +
    3.15 ^ 2 * (2 * 2 ^ 128 + (2 ^ 99 + 2 ^ 104)) ^ 3 / (3 * 2 ^ 512) + 1 / 2 ^ 166 + 2 ^ 98 / 2 ^ 512) ?_ (by norm_num)
  gcongr
include hq hd hH hz hM in
theorem core_le (ha : n.Qa ≤ 2 ^ 72) (hL : n.L ≤ 2 ^ 16) : let v := atCore n ((sharp q d H).under (max · 1) z)
    JointTest.Quantum.clash v n.counts n.moves ≤ 2⁻¹ ^ 180 ∧ JointTest.Quantum.fresh v (n.figures m) n.counts n.moves ≤ 2⁻¹ ^ 219 := by
  have q' := cast_le hq; have H' := cast_le hH; have dq := depth_le hq hd; have w := own_le hM; have a' := cast_le ha
  have mv : n.moves ≤ 2 ^ 78 := by unfold Numbers.moves; omega
  have ow : JointTest.Quantum.own n.counts ≤ 2 ^ 23 := by simp only [JointTest.Quantum.own, Numbers.counts]; omega
  constructor
  · have c : ((n.moves * (4 * JointTest.Quantum.own n.counts) + 3 + 1 * own n + 2 * z : ℕ) : ℝ) ≤ 2 ^ 104 := by
      have := Nat.mul_le_mul mv (Nat.mul_le_mul_left 4 ow)
      exact cast_le (by omega)
    refine le_trans (add_le_add_left (max_le ((min_le_right ..).trans ?_) (by positivity)) _)
      (show (1 : ℝ) / 2 ^ 181 + 1 / 2 ^ 512 ≤ _ by norm_num)
    simp only [show max 1 2 = 2 from rfl, show max 2 1 = 2 from rfl, Nat.cast_ofNat, show max ((2 : ℝ) * 2 - 1) 0 = 3 by norm_num]
    generalize n.moves * (4 * JointTest.Quantum.own n.counts) + 3 + 1 * own n + 2 * z = y at c ⊢
    have cast : ((y + 2 * H : ℕ) : ℝ) = y + 2 * H := by push_cast; rfl
    have u : ((y + 2 * H : ℕ) : ℝ) ≤ 2 ^ 106 := by rw [cast]; linarith only [c, H']
    have r₁ := root_le (x := 2 * (3 * d) * (3 * q)) (y := 4.25 * 2 ^ 96) (by positivity) (by linarith only [dq])
    have r₂ := root_le (x := ((y + 2 * H : ℕ) : ℝ)) (y := 2 ^ 53) (by positivity) (u.trans (by norm_num))
    have b : Hybrid.factor (3 * q) (3 * d) (y + 2 * H : ℕ) ≤ 4 * (2 * (4.25 * 2 ^ 96) + 2 ^ 53) ^ 2 * (3 * 2 ^ 128 + 2 ^ 106) :=
      (Hybrid.shape _ _ _ (by positivity) (by positivity)).2.trans (by gcongr)
    rw [cast] at b
    exact (mul_le_mul_of_nonneg_right b (by positivity)).trans (by norm_num)
  · have c : (((66 * JointTest.Quantum.own n.counts + 7) * (n.moves + 2) + 1 * own n + 2 * z : ℕ) : ℝ) ≤ 2 ^ 111 := by
      have := Nat.mul_le_mul (show 66 * JointTest.Quantum.own n.counts + 7 ≤ 2 ^ 30 by omega) (show n.moves + 2 ≤ 2 ^ 79 by omega)
      exact cast_le (by omega)
    have k0 : 0 ≤ Numbers.es := zero_le_one.trans Qty.es_mem.1
    have k2 : Numbers.es ≤ 2 := Qty.es_mem.2.trans (by norm_num)
    simp only [JointTest.Quantum.fresh, atCore, Gains.under, sharp, Gains.quantum, show max 1 2 = 2 from rfl, show max 2 1 = 2 from rfl,
      Nat.cast_ofNat, Numbers.figures]
    generalize (66 * JointTest.Quantum.own n.counts + 7) * (n.moves + 2) + 1 * own n + 2 * z = y at c ⊢
    have e : (2 * q + ((y : ℝ) + 2 * H)) * n.counts.a * (Numbers.es / 2 ^ 6000) ≤ (1 / 2 ^ 2898) ^ 2 :=
      (mul_le_mul (mul_le_mul (show _ ≤ (2 : ℝ) ^ 130 by linarith only [q', c, H']) a' (by positivity) (by positivity))
        (div_le_div_of_nonneg_right k2 (by positivity)) (by positivity) (by positivity)).trans (by norm_num)
    have r := root_le (by positivity) e
    rw [abs_of_nonneg (sqrt_nonneg _), sq_sqrt (by positivity), max_eq_left (by positivity)]
    exact (add_le_add (add_le_add e (mul_le_mul_of_nonneg_left r zero_le_two)) e).trans (by norm_num)
include hq hd hH hz hM hm in
/-- The bound over the ideal check, at the caps. -/
theorem bound_le (h : n.AtCaps) {x : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ n.spill) : bound n ((sharp q d H).under (max · 1) z) m x ≤
    1 / 2 ^ 89 + 2 ^ (0.47 : ℝ) * n.R * max (2⁻¹ ^ 192) (x + n.Qa * n.spill + 2⁻¹ ^ 180) := by
  have f := Qty.factors_le h hm
  obtain ⟨⟨hZ, ht, hf, hl, hα⟩, ha, -, hL, hL', -, hR⟩ := h
  obtain ⟨cl, fr⟩ := core_le (m := m) hq hd hH hz hM ha hL'
  have cl0 : 0 ≤ JointTest.Quantum.clash (atCore n ((sharp q d H).under (max · 1) z)) n.counts n.moves :=
    add_nonneg (le_max_right ..) (by positivity)
  have w := cast_le (own_le hM); have a' := cast_le ha
  have m7 : (m : ℝ) ≤ 7 := by exact_mod_cast hm
  have ch : (m.choose 2 : ℝ) ≤ 21 := by exact_mod_cast (Nat.choose_le_choose 2 hm).trans (by decide)
  have e0 := zero_le_one.trans Qty.es_mem.1
  have e1 : Numbers.es ≤ 1.01 := Qty.es_mem.2.trans (by norm_num)
  have em : Numbers.es ^ m ≤ 1.01 ^ 7 := (pow_le_pow_right₀ Qty.es_mem.1 hm).trans (pow_le_pow_left₀ e0 e1 7)
  have l := one_le_pow₀ (n := n.Qa) (Qty.loop_mem hL hm).1
  have hx' : 0 ≤ x + n.Qa * n.spill := by positivity
  unfold bound; dsimp only
  generalize JointTest.Quantum.clash _ n.counts n.moves = c at cl cl0 ⊢
  generalize JointTest.Quantum.fresh _ (n.figures m) n.counts n.moves = u at fr ⊢
  generalize x + n.Qa * n.spill = x at hx' ⊢
  set F := loopFactor (n.figures m) n.L ^ n.Qa
  set y := max (2⁻¹ ^ 192 : ℝ) (x + 2⁻¹ ^ 180)
  have y0 : 0 < y := lt_max_of_lt_left (by positivity)
  have b : (F * n.R * (x + c)) ^ (1 - 1 / n.α) ≤ F * n.R * y ^ (1 - 1 / 5975 : ℝ) := by
    have k : 1 ≤ F * n.R := one_le_mul_of_one_le_of_one_le l hR
    rw [hα]
    refine (rpow_le_rpow (mul_nonneg (by positivity) (add_nonneg hx' cl0))
      (mul_le_mul_of_nonneg_left (le_max_of_le_right (add_le_add_right cl _) : x + c ≤ y) (by positivity)) (by norm_num)).trans ?_
    rw [mul_rpow (by positivity) y0.le]
    exact mul_le_mul_of_nonneg_right (rpow_le_self_of_one_le k (by norm_num)) (by positivity)
  have p := Proof.power_loss (x := y) (a := 1 / 5975) (L := 0.3033) (b := 0.47)
    (by rw [Proof.bits_lit, one_div, ← inv_pow]; exact le_max_left ..) (by norm_num) (by linarith [log_two_gt_d9])
  refine add_le_add ?_ ((mul_le_mul_of_nonneg_left b (by rw [hZ]; positivity)).trans ?_)
  · have s : (m + 1) * (2⁻¹ ^ 219 + u) ≤ (7 + 1) * (2⁻¹ ^ 219 + 2⁻¹ ^ 219 : ℝ) :=
      (mul_le_mul_of_nonneg_left (add_le_add_right fr _) (by positivity)).trans (by gcongr)
    rw [ht, hf, hl]
    refine le_trans (b := 3 * (2 ^ 98) ^ 2 / 2 ^ 513 + (7 + 1 + 21) * 2 ^ 98 / 2 ^ 256 + (7 + 1) * (2⁻¹ ^ 219 + 2⁻¹ ^ 219) +
      2 ^ 72 * (7 * (2⁻¹ ^ 185 + 1.01 ^ 2 * 2⁻¹ ^ 165) + 1.01 ^ 7 * 2⁻¹ ^ 212)) (add_le_add (add_le_add ?_ s) ?_) (by norm_num) <;> gcongr
  · rw [mul_assoc F, ← mul_assoc, mul_right_comm _ n.R y, mul_comm n.R, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right f (by positivity)).trans p) (by positivity)
end Sessions
end Glaze.Game.Quantum.Joining
