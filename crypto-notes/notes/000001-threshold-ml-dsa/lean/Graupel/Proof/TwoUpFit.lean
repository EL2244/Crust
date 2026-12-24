import Graupel.Proof.TwoFloodLock
import Graupel.Proof.TwoUpFitSum
import Graupel.Proof.UpFit
open Common Graupel.Lock Shared.FlRgSmGraupel
namespace Graupel.Proof.Two.Up
export Graupel (EqModOne Party ZQ)
export Graupel.Proof.Up (Keys aims_dot aims_nat modulus q6)
end Graupel.Proof.Two.Up
namespace Graupel.Proof.Two.Up.Sums
export Graupel.Proof.Up.Sums (armed one_value places_mono rows rows_sq)
end Graupel.Proof.Two.Up.Sums
noncomputable section
namespace Graupel.Proof.Two.Up.Sums
open Classical Finset Function
open Graupel.Proof.Two.Sign (Engine)
open Graupel.Proof.Flood (Lane)
open Graupel.Proof.Two.Flood (added)
variable {E : Engine} {S : Setup E} {P : Finset Party} {κ : Keys E} {ct : S.Ct} {r cap low : ℝ}

theorem Fit.of {k : SmudgeStep} {n : ℕ} {v : Party → Fin n → ZQ} {x : Fin n → ZQ} {r : Fin n → ℝ} {b : ℝ} (e : ∑ j ∈ P, v j = x)
    (h : Within x r cap) (c0 : 0 ≤ cap) (c : modulus k * cap ≤ b) (m : b ^ 2 ≤ (SmudgeStep.cap S.n k)) : Fit S P k v r := by
  obtain ⟨y, hy, a⟩ := h
  refine ⟨y, ?_, fun i => by rw [← Finset.sum_apply, e]; exact a i⟩
  simp only [mul_pow, ← mul_sum]
  exact ((mul_le_mul_of_nonneg_left hy (sq_nonneg _)).trans_eq (mul_pow ..).symm).trans
    ((pow_le_pow_left₀ (by positivity) c 2).trans m)
theorem room : 0 ≤ (2 : ℝ) ^ (-101.49 : ℝ) - 1 / realQ :=
  Proof.Up.Sums.room.trans (sub_le_sub_right (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)) _)
theorem within_add {n : ℕ} {x y : Fin n → ZQ} {u v : Fin n → ℝ} {a b : ℝ} (h : Within x u a) (h' : Within y v b)
    (a0 : 0 ≤ a) (b0 : 0 ≤ b) : Within (x + y) (u + v) (a + b) := by
  obtain ⟨e, he, ae⟩ := h
  obtain ⟨f, hf, af⟩ := h'
  refine ⟨e + f, ?_, fun i => ((ae i).add (af i)).shift 0 (by simp only [Pi.add_apply]; push_cast; ring)⟩
  have c : ∑ i, e i * f i ≤ a * b := le_of_sq_le_sq ((sum_mul_sq_le_sq_mul_sq _ e f).trans
    ((mul_le_mul he hf (by positivity) (by positivity)).trans_eq (mul_pow ..).symm)) (by positivity)
  simp only [Pi.add_apply, add_sq, sum_add_distrib, mul_assoc, ← mul_sum]; linarith
theorem within_columns {x : Vec 60 ZQ} (h : Within x 0 cap) : Within (lockColumns x) 0 cap := by
  obtain ⟨e, he, a⟩ := h
  refine ⟨lockColumns e, le_trans ?_ he, fun i => ?_⟩
  · obtain ⟨g, g0, g1⟩ : ∃ g : Fin (4 * 256) → Fin (60 * 256), (∀ i, lockColumns e i ^ 2 = if i.val % 256 < 240 then e (g i) ^ 2 else 0) ∧
        ∀ i j, i.val % 256 < 240 → j.val % 256 < 240 → g i = g j → i = j := ⟨lockColumns id, fun i => by
      simp only [lockColumns]; split_ifs <;> simp, fun i j hi hj e => by
      simp only [lockColumns, dif_pos hi, dif_pos hj, id, lockPosition, Fin.ext_iff] at e; exact Fin.ext (by omega)⟩
    rw [sum_congr rfl fun i _ => g0 i, ← sum_filter, ← sum_image (f := fun j => e j ^ 2) fun i hi j hj =>
      g1 i j (mem_filter.1 (mem_coe.1 hi)).2 (mem_filter.1 (mem_coe.1 hj)).2]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  · unfold lockColumns; split_ifs
    · exact a _
    · simp [EqModOne]
theorem const_gap {l : ℝ} (h : S.Const κ ct (l / P4) (cap - 1 / realQ) low) (c : 0 ≤ cap - 1 / realQ) (l' : Fin P4) :
    S.Const κ (S.ctD ct l') ((l - l'.val) / P4) cap low := by
  obtain ⟨v, J, N, e, j, a, b⟩ := h
  obtain ⟨y, hy, a⟩ := one_value a c
  set u : ℕ := (P4 - l') % P4 with hu
  set w : ℕ := (2 * Q * u + P4) / (2 * P4) with hw
  have t0 : (0 : ℝ) < P4 := by norm_num
  have Q0 : 0 < realQ := by norm_num [realQ]
  have near : |w / realQ - u / P4| ≤ 1 / realQ := by
    have h1 : (2 * P4 * w : ℝ) ≤ 2 * realQ * u + P4 := by rw [q6]; exact_mod_cast Nat.mul_div_le _ _
    have h2 : (2 * realQ * u + P4 : ℝ) < 2 * P4 * (w + 1) := by
      rw [q6]; exact_mod_cast Nat.lt_mul_div_succ _ (by norm_num)
    rw [show w / realQ - u / P4 = (w - realQ * u / P4) / realQ by field_simp, abs_div, abs_of_pos Q0]
    refine div_le_div_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) Q0.le
    · have : realQ * u / P4 ≤ w + 1 := by rw [div_le_iff₀ t0]; nlinarith
      linarith
    · have : w - 1 ≤ realQ * u / P4 := by rw [le_div_iff₀ t0]; nlinarith
      linarith
  have mod : ∃ z : ℤ, (u : ℝ) = -l'.val + P4 * z := by
    refine ⟨1 - ((P4 - l'.val) / P4 : ℕ), ?_⟩
    have := congrArg (Nat.cast : ℕ → ℝ) (Nat.mod_add_div (P4 - l') P4)
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub l'.2.le] at this
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_one, hu]; linarith
  obtain ⟨z, hz⟩ := mod
  refine ⟨v + w, J, N, ?_, j, ⟨fun _ => y + (w / realQ - u / P4), ?_, fun _ => (a.add (aims_nat w)).shift (-z) ?_⟩, b⟩
  · rw [map_add, map_natCast, add_right_comm _ _ J, add_right_comm _ _ N, ← e]; exact add_right_comm ..
  · have := (abs_add_le _ _).trans (add_le_add hy near)
    simpa using sq_le_sq' (by linarith [abs_le.1 this]) (by linarith [abs_le.1 this])
  · rw [hz]; push_cast; field_simp; ring
theorem const_lanes (x : S.Exact κ) (h : S.Const κ ct r cap low) (c : 0 ≤ cap) (l : 0 ≤ low ∧ low ≤ 2 ^ (-122.55 : ℝ))
    (out : Fin 5 → S.Ct) (near : ∀ k, Within (S.coef (S.phase κ (out k) - S.phase κ (S.switch κ.table k ct))) 0 (2 ^ (-107 : ℝ))) :
    ∃ (e : ℝ) (n : Fin 5 → Lane ℝ), |e| ≤ cap ∧ (∀ k, (n k).sq ≤ added ^ 2) ∧ ∀ (a : LockMatrix) k (π : LockPlace),
      EqModOne (S.laneSum a (S.phase κ (out k)) π) (r * product a (κ.k.D k) π +
        (Lane.real fun c i => (a π.divNat c i).valMinAbs).dot (e • (rows (κ.k.D k)).real + n k) π.modNat) := by
  obtain ⟨v, J, N, e, j, a, -, b⟩ := h
  obtain ⟨y, hy, a⟩ := one_value a c
  have both (k) : Within (S.coef (S.phase κ (out k) - S.inRows (κ.k.D k) * S.phase κ ct)) 0 (2 ^ (-107 : ℝ) + 2 ^ (-110.09 : ℝ)) := by
    have := within_add (near k) (x.switch k ct) (by positivity) (by positivity)
    rwa [← map_add, sub_add_sub_cancel, add_zero] at this
  choose n hn an using fun k => within_add (b k) (within_columns (both k)) (mul_nonneg (by norm_num) l.1) (by positivity)
  refine ⟨y, fun k => rows (n k), hy, fun k => (rows_sq _).trans_le ((hn k).trans (pow_le_pow_left₀
    (by have := l.1; positivity) (by unfold added; linarith [l.2]) 2)), fun m k x' => ?_⟩
  have one (i) : EqModOne (lockColumns (S.coef (S.phase κ (out k))) i) (κ.k.D k i * (r + y) + n k i) := by
    have := (a.times (κ.k.D k i)).add (an k i)
    rw [← Setup.columns_inRows (S := S) (x.lanes k).2.2, add_zero, Pi.zero_apply, zero_add, mul_comm _ v] at this
    have s : S.phase κ (out k) = v • S.inRows (κ.k.D k) + S.inRows (κ.k.D k) * J + (S.inRows (κ.k.D k) * N +
        (S.phase κ (out k) - S.inRows (κ.k.D k) * S.phase κ ct)) := by rw [e, Algebra.smul_def]; ring
    rw [s]; simp only [map_add, map_smul, columns_add, columns_smul, j.2, add_zero]; exact this
  refine (aims_dot (fun c i => (m x'.divNat c i).valMinAbs) one x'.modNat).shift 0 ?_
  rw [Int.cast_zero, add_zero]
  simp only [product, lockDot, ringMul, Lane.dot, Finset.sum_apply, Gadget.Fresh.rmul, Gadget.Fresh.nega,
    Matrix.mulVec, dotProduct, Lane.real, rows, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul,
    Int.cast_ite, Int.cast_neg, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
variable (h : S.Fits) (x : S.Exact κ) (t : S.Takes P) (a : Fin (S.t - 1) → S.Share)
include h t
theorem fit_l (cl : S.Const κ ct r (2 ^ (-101.49 : ℝ) - 1 / realQ) (2 ^ (-122.55 : ℝ))) :
    Fit S P .value (S.ofL P (S.share (S.whole κ) a) ct) fun _ => r := by
  obtain ⟨v, J, N, e, j, a1, a2, -⟩ := cl
  obtain ⟨y, hy, a1⟩ := one_value a1 room
  obtain ⟨y', hy', a2⟩ := one_value (r := 0) a2 (by positivity)
  have Q0 : 0 ≤ 1 / realQ := by norm_num [realQ]
  refine .of (x := fun _ => v + S.coef N 0) (cap := 2 ^ (-101.49 : ℝ) + 2 ^ (-122.55 : ℝ)) (funext fun i => ?_)
    ⟨fun _ => y + y', ?_, fun _ => ?_⟩ (by positivity) (Flood.noises.2.2.1.trans_eq' (by norm_num [modulus])) le_rfl
  · simp only [Finset.sum_apply, Setup.ofL]
    rw [← Finset.sum_apply, ← map_sum, h.phase t, e, map_add, map_add, Algebra.algebraMap_eq_smul_one, map_smul]
    simp [h.unit, j.1]
  · have := (abs_add_le _ _).trans (add_le_add hy hy')
    simpa using sq_le_sq' (by linarith [abs_le.1 this]) (by linarith [abs_le.1 this])
  · simpa only [zero_add, add_assoc] using a1.add a2
include x in
theorem fit_lock {d b : S.Ct} {u w : ℤ} (cd : S.Const κ d (u / P4) (2 ^ (-101.49 : ℝ)) (2 ^ (-122.55 : ℝ)))
    (cb : S.Const κ b (w / Graupel.P) (24 * 2 ^ (-123 : ℝ)) (2 ^ (-127.9 : ℝ))) (m : Fin 5 → LockMatrix) (j : Party)
    (near : ∀ k, let ct := if k = 4 then b else d
      Within (S.coef (S.phase κ (S.mul j κ.table k ct) - S.phase κ (S.switch κ.table k ct))) 0 (2 ^ (-107 : ℝ))) :
    Fit S P .lock (S.ofLock P (S.share (S.whole κ) a) m (S.switched j κ.table d b)) fun π => Lock.mask m κ.k.D u w (.ofNat _ π) := by
  have same (x : S.R) : Within (S.coef (x - x)) 0 (2 ^ (-107 : ℝ)) :=
    ⟨0, by simpa using sq_nonneg _, fun i => by simp [EqModOne]⟩
  obtain ⟨el, n, e1, s1, a1⟩ := const_lanes x cd (by positivity) ⟨by positivity, le_rfl⟩
    (fun k => if k = 4 then S.switch κ.table k d else S.mul j κ.table k d) fun k => by
      by_cases e : k = 4
      · rw [if_pos e]; exact same _
      · have := near k; rw [if_neg e] at this ⊢; exact this
  obtain ⟨eb, n', e2, s2, a2⟩ := const_lanes x cb (by positivity)
    ⟨by positivity, Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)⟩
    (fun k => if k = 4 then S.mul j κ.table k b else S.switch κ.table k b) fun k => by
      by_cases e : k = 4
      · have := near k; rw [if_pos e] at this ⊢; exact this
      · rw [if_neg e]; exact same _
  let x' (π : Fin (lockPlaces #P)) : LockPlace := .ofNat _ π
  let u (π) (k : Fin 5) : Lane ℤ := fun c i => (m k (x' π).divNat c i).valMinAbs
  let D (k) := rows (κ.k.D k)
  let n₀ (k : Fin 5) := if k = 4 then n' k else n k
  refine ⟨fun π => Flood.noise (u π) D el eb n₀ (x' π).modNat, ?_, fun π => ?_⟩
  · refine (sum_le_card_nsmul _ _ ((2 ^ (-43.63 : ℝ)) ^ 2) fun π _ => ?_).trans ?_
    · have := Flood.lockShift (u π) D el eb n₀ ⟨fun k c i => by
          rw [Int.abs_eq_natAbs]; exact_mod_cast (m k (x' π).divNat c i).natAbs_valMinAbs_le, fun k c i => (x.lanes k).1 _,
        fun k => (rows_sq fun i => (κ.k.D k i : ℝ)).trans_le (by exact_mod_cast (x.lanes k).2.1), e1, e2,
        fun k => by unfold n₀; split_ifs; exacts [s2 k, s1 k]⟩ (x' π).modNat
      rw [show ((modulus .lock : ℕ) : ℝ) = 2 ^ 11 by norm_num [modulus]]
      exact sq_le_sq' (abs_le.1 this).1 (abs_le.1 this).2
    · rw [card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast places_mono t.card_le) (sq_nonneg _)
  · have ne (k : Fin 4) : k.castSucc ≠ 4 := (Fin.castSucc_lt_last k).ne
    simp only [Setup.ofLock, sum_add_distrib]
    rw [sum_comm]
    simp only [← mul_sum, Setup.laneSum_sum, h.phase t, Setup.switched, ne, if_false, if_true]
    have := (EqModOne.sum univ fun (k : Fin 4) _ => (a1 (m k.castSucc) k.castSucc (x' π)).times (Graupel.P ^ k.val)).add (a2 (m 4) 4 (x' π))
    simp only [Int.cast_pow, Int.cast_natCast, ne, if_false, if_true] at this
    refine this.shift 0 ?_
    have turn (k : Fin 4) (t d : ℝ) : (Graupel.P : ℝ) ^ k.val * t * d / P4 = Graupel.P ^ k.val * (d / P4 * t) := by ring
    unfold Lock.mask
    simp only [turn]
    simp only [Flood.noise, n₀, ne, if_false, if_true, mul_add, sum_add_distrib, x', u, D, Nat.cast_ofNat]
    ring
omit h t
theorem fitted : Fitted := fun E S κ a P h x t => by
  obtain ⟨-, n1, -, n3, -⟩ := Flood.noises
  have ph := h.phase t κ a
  refine ⟨fun α k ok => ⟨.of ?_ (x.cert α k ok) (by positivity) n1 le_rfl, fun c hc j => ?_⟩,
    fun c hc => .of ?_ (x.row c hc) (by unfold realQ; positivity) (n3.trans_eq' ?_) le_rfl⟩
  · unfold Setup.ofX; rw [← map_sum]; exact congrArg _ (funext fun g => (Finset.sum_apply ..).trans (ph _))
  · obtain ⟨cl, cb⟩ := x.const α k c j ok hc
    refine ⟨fit_l h t a cl, fun m l' => fit_lock h x t a ?_ ?_ m j fun i => x.near α k c l' j i ok hc⟩
    · simpa only [Picked.delta, armed, Int.cast_sub, Int.cast_natCast] using const_gap cl room l'
    · have := cb (rangeOf l')
      unfold Picked.rejected; split_ifs at this ⊢ with e e' e' <;> first | simpa using this | contradiction
  · funext i; simp only [Finset.sum_apply, Setup.ofZ]; rw [← Finset.sum_apply, ← map_sum, ph]
  · simp only [modulus]; push_cast; ring
end Graupel.Proof.Two.Up.Sums
