import Graupel.Proof.NoiseJoinLabel
open Common
noncomputable section
namespace Graupel.Proof.Noise
open Classical Finset Real Graupel.Proof.Rows Mldsa.LawG.VG
open Graupel.Proof.Two.Actual (engine Host)
set_option maxRecDepth 100000

theorem fails_sq : ∀ k g, ∑ i, fails k g i ^ 2 ≤ 11 := by decide +kernel
theorem hot_dot (k k' : Fin 7) (g : Fin 32) {t : ℕ} (ht : t < 32) (a : ℤ) :
    ∑ i, fails k g i * turned (32 * k') (fun i => if i.val = t then a else 0) i =
      if k' = k ∧ ¬ window (128 * t) g then a else 0 := by
  rw [sum_eq_single (⟨32 * k' + t, by omega⟩ : Fin 256) (fun i _ hi => ?_) (by simp)]
  · have e : (32 * k'.val + t) / 32 = k' ∧ (32 * k'.val + t) % 32 = t := by omega
    rw [turned, if_pos (by simp), if_pos (by simp only [Fin.val_ofNat]; omega), fails]
    simp only [e.1, e.2, Fin.val_inj, one_mul, ite_mul, zero_mul]
  · rw [turned, if_neg (c := _ = t) fun e => hi (Fin.ext (by simp only [Fin.val_ofNat] at e ⊢; omega)), mul_zero, mul_zero]
theorem index_lt (b : PlainBlock) (k : Fin 7) : maskBits b k / 128 < 32 := by
  have sign (s) : |signs b 3 s| = 1 := by
    rw [signs, abs_prod]
    refine prod_eq_one fun z _ => ?_
    rw [if_neg (by decide)]
    rcases Int.emod_two_eq_zero_or_one (entry b z s _) with e | e <;> rw [e] <;> rfl
  have : maskBits b k ≤ ∑ i : Fin 12, 1 * 2 ^ (11 - i.val) := sum_le_sum fun i _ => Nat.mul_le_mul_right _ (by
    have := neg_abs_le (signs b 3 (maskSpot k i false) * signs b 3 (maskSpot k i true))
    rw [abs_mul, sign, sign] at this
    omega)
  have := this.trans_eq (show _ = 4095 by decide)
  omega
theorem lifted_eq (b : PlainBlock) (k : Fin 7) :
    (fun i => Fin.append (scaledNonce (nonce b k)).1 (scaledNonce (nonce b k)).2 i / q) =
      fun i : Fin (5 * 256 + 6 * 256) => (((32876 * if (⟨i / 256, by omega⟩ : Fin 11).val < 5 then 6 else 1) *
        nonceCoefficient b k ⟨i / 256, by omega⟩ ⟨i % 256, by omega⟩ : ℤ) : ℝ) / P4 := funext fun i => by
  have q0 : (q : ℝ) ≠ 0 := by norm_num
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · have := i.2
    rw [Fin.append_left, if_pos (by simp only [Fin.val_castAdd]; omega), Int.cast_mul]
    refine Eq.trans ?_ (show _ = (197256 : ℝ) * nonceCoefficient b k (i.divNat.castAdd 6) i.modNat / P4 by norm_num; rfl).symm
    simp only [scaledNonce, nonce]; field_simp
  · rw [Fin.append_right, if_neg (by simp only [Fin.val_natAdd]; omega), Int.cast_mul]
    have e : nonceCoefficient b k ⟨(i.natAdd (5 * 256)).val / 256, by omega⟩ ⟨(i.natAdd (5 * 256)).val % 256, by omega⟩ =
        nonceCoefficient b k (i.divNat.natAdd 5) i.modNat := by
      congr 1 <;> exact Fin.ext (by simp only [Fin.val_natAdd, Fin.divNat, Fin.modNat]; omega)
    rw [e]
    simp only [scaledNonce, nonce]; push_cast; field_simp
theorem gate_eq (b : PlainBlock) (k : Fin 7) (c s γ) : (rejectionTest b k c s γ).1 = modP4 (exponentialNoise b k +
    mask (maskBits b k) - ∑ i, c i * (40 * correlation 1 6 (nonce b k) s i) - ∑ i, autocorrelation c i * γ i + 7661000000) :=
  congrArg modP4 (by simp only [logRatio, mul_left_comm _ (40 : ℤ), ← mul_sum]; ring)
theorem window_eq (l : ℕ) (g : Fin 32) : window (128 * (l / 128)) g = window l g := by
  simp only [window, Nat.mul_div_cancel_left _ (show 0 < 128 by decide)]
variable {G : Ground} {h : Hidden} {P : Program} {ws : ℕ → Wire} {vs : ℕ → RingSk}
  {O : Outputs} {A sw bits}
theorem bit_of (hr : Read) (hc : Const) (made : Made P O A G ws sw bits) (pass : ∀ k, (bits k).Pass)
    (bd : Bounded G h) {x'} (sub : h.S2 = RingOk.element x')
    (good : ∀ i < P.length, (ws i).Good h (vs i)) (k : Fin 7) (g : Fin 32) (top : Fin 7 → ℕ) (small : ∀ k, top k < 32)
    (shows : ∀ k, Shows (hotWeights k) Q (vs O.holder) .univ fun i => if i.val = top k then 769 ^ 3 else 0) :
    HoldsConstant ((A.b k g).1 + (A.b k g).2 * ringElement x') ((if window (128 * top k) g then 0 else 1) / Graupel.P)
      (24 * 2 ^ (-123 : ℝ)) (2 ^ (-123.9 : ℝ)) := by
  obtain ⟨y, hy⟩ := elt_surjective (h.phase false (ws O.holder).c)
  have has : Cong (primes 6 0) (h.phase false (ws O.holder).c) (RingSk.element y) := fun p _ => by rw [hy, sub_self]; exact dvd_zero _
  obtain ⟨J, close⟩ := (hc G h sw k bd made.rounds).2 (ws O.holder).c y g has
  choose n norm _ aims using fun k => shown hr bd good made.final.2.2 has (shows k)
  let back (k : Fin 7) (i : Fin 256) : Fin 256 := .ofNat 256 (i + 256 - 32 * k)
  let a (k' : Fin 7) (i : Fin 256) : ℤ := fails k g i * if 32 * k'.val ≤ i then 1 else -1
  rw [made.bit]
  refine gives sub close (e := ∑ k', ∑ i, a k' i * (n k' (back k' i) / Q)) ?_ ?_
  · have all := EqModOne.sum univ fun k' _ => EqModOne.sum univ fun i _ => (aims k' (back k' i) trivial).times (a k' i)
    refine aims_congr (all.shift 0 ?_) ?_
    · have plain (k' : Fin 7) : ∑ i, (a k' i : ℝ) * ((if (back k' i).val = top k' then 769 ^ 3 else 0 : ℤ) / P4) =
          (if k' = k ∧ ¬ window (128 * top k') g then 769 ^ 3 else 0 : ℤ) / P4 := by
        rw [← hot_dot k k' g (small k'), Int.cast_sum, sum_div]
        exact sum_congr rfl fun i _ => by rw [← mul_div_assoc, ← Int.cast_mul, turned, mul_assoc]
      simp only [mul_add, sum_add_distrib, plain, Int.cast_zero, add_zero]
      congr 1
      rw [sum_eq_single k (fun k' _ hk => by rw [if_neg fun e => hk e.1, Int.cast_zero, zero_div]) (by simp)]
      cases window (128 * top k) g <;> norm_num
    · simp only [Int.cast_sum, a, back, turned, Int.cast_mul, mul_assoc]
  · refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ (3.32 * 2 ^ (-123 : ℝ)) fun k' _ => ?_).trans (by simp; nlinarith [rpow_pos_of_pos two_pos (-123 : ℝ)]))
    refine (dot_le (s := 3.32) (by norm_num) (float_nonneg _) ?_ (le_trans (le_of_eq ?_) (scaled_le (norm k') (made.above k').2.2.1))).trans
      (mul_le_mul_of_nonneg_left (verdict _ (pass k')).2.2.1 (by norm_num))
    · have : ∑ i, a k' i ^ 2 ≤ 11 := le_trans (le_of_eq (sum_congr rfl fun i _ => by
        simp only [a]; split_ifs <;> ring)) (fails_sq k g)
      exact le_trans (b := 11) (by exact_mod_cast this) (by norm_num)
    · refine (Finite.injective_iff_bijective.1 fun i j e => Fin.ext ?_).sum_comp fun j => (n k' j / Q) ^ 2
      have := congrArg Fin.val e
      simp only [back, Fin.val_ofNat] at this
      omega
theorem keeps (hr : Read) (hs : Carried) (ht : Twice) (hc : Const) : Keeps := by
  intro P O A G ws sw bits S y w s γ b dealt tilt made pass yields k
  obtain ⟨rows, bd⟩ := ht G _ dealt made.derives made.turned
  obtain ⟨vs, clear, good⟩ := hs G _ _ ws bd made.runs
  have c0 := yields vs k clear
  refine ⟨?_, fun c ok => ⟨?_, fun g => ?_⟩⟩
  · exact Eq.mp (congrArg (Within _ · _) (lifted_eq b k).symm) (cert_of hr made pass bd rfl good k _ c0.1)
  · exact Eq.mp (congrArg (fun l : Fin P4 => HoldsConstant _ (l.val / P4) _ _) (gate_eq b k c s γ).symm)
      (label_of hr hc made pass bd rfl good k ok _ _ (tilt c ok) c0.2.1 c0.2.2.1)
  · have := bit_of hr hc made pass bd rfl good k g _ (fun k => index_lt b k) fun k => (yields vs k clear).2.2.2
    rw [window_eq] at this
    exact this
theorem promised (hk : Keeps) : Promised := fun _ _ _ _ _ _ _ κ d follows computes fine spare =>
  have all (α) (ok) := let ⟨G, ws, sw, lifts, made⟩ := follows.2 _ α ok
    hk _ _ _ G ws sw _ _ _ _ _ _ _ (fine.2 d G spare lifts) fine.1 made ((follows.1 _).1 ok) (computes α κ.x κ.k.s)
  ⟨fun α k ok => (all α ok k).1, fun α k c ok cok => (all α ok k).2 c cok⟩
end Graupel.Proof.Noise
