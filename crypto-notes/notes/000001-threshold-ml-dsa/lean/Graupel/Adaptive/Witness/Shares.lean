import Graupel.Adaptive.Main
import Common.Tools.Ring
/-! # Openings are the values of the parties' code, the caps can be reached, and the bound on corruptions is needed -/
noncomputable section
namespace Graupel.Adaptive
open Classical Finset Function Common Common.Gauss
open scoped ENNReal

/-! ## The four values -/
/-- The request for a linear map L on the phases of the ciphertexts ct. -/
def reading {ι : Type} (S : Finset Party) (L : (ι → RQ) →ₗ[ZQ] ZQ) (ct : ι → Ciphertext) (d : Noise) (m : ℕ) (t : ℝ) : Opening :=
  ⟨d, m, S, L ∘ₗ .pi fun k => .mulLeft ZQ (ct k).2, L fun k => (ct k).1, t, 0⟩
/-- The map v of phase shares is the part of a request for the signers S, and its phase is v on the phases. -/
def Reads {ι : Type} (S : Finset Party) (ct : ι → Ciphertext) (v : (ι → RQ) → ZQ) : Prop := ∀ d m t, ∃ x : Opening,
  (x.d, x.m, x.S, x.t) = (d, m, S, t) ∧ (∀ p : Secrets, v (fun k => phaseShare p S (ct k)) = x.part p.id p.share) ∧
  ∀ ok, v (fun k => phase ok (ct k)) = x.phase (ringElement ok)
theorem no_offsets {M : Type} [AddCommGroup M] [Module ZQ M] (S : Finset Party) (key : M) :
    key + ∑ j ∈ S, lagrange S j • (0 : Party → M) j = key := by simp
theorem reads {ι : Type} (S : Finset Party) (ct : ι → Ciphertext) (L : (ι → RQ) →ₗ[ZQ] ZQ) : Reads S ct L := fun d m t => by
  refine ⟨reading S L ct d m t, rfl, fun p => ?_, fun ok => ?_⟩
  · have z : p.share + (reading S L ct d m t).offset p.id = p.share := add_zero _
    rw [Opening.part, z]
    by_cases h : IsLeast (S : Set Party) p.id
    · simp only [phaseShare, if_pos h]
      exact (L.map_add _ _).trans (congrArg (_ + ·) (if_pos h).symm)
    · simp only [phaseShare, if_neg h, add_zero]
      exact (add_zero _).symm.trans (congrArg (_ + ·) (if_neg h).symm)
  · have z : ringElement ok + ∑ j ∈ S, lagrange S j • (0 : Party → RQ) j = ringElement ok :=
      no_offsets S (ringElement ok)
    exact (L.map_add _ _).trans ((add_comm ..).trans (congrArg (fun y => (reading S L ct d m t).ℓ y + _) z.symm))
theorem reads_of {ι : Type} (S : Finset Party) (ct : ι → Ciphertext) {v : (ι → RQ) → ZQ} (h : IsLinearMap ZQ v) :
    Reads S ct v := reads S ct (h.mk' v)
/-- The map that `lockValues` applies to the phase shares. -/
def lockMap (B : Fin 5 → LockMatrix) (π : LockPlace) (y : Fin 5 → RQ) : ZQ :=
  let term (k : Fin 5) : ZQ := lockProduct (B k) (lockColumns (coefficients (y k))) π
  ∑ k : Fin 4, P ^ k.val * term k.castSucc + term 4
theorem lockMap_linear (B : Fin 5 → LockMatrix) (π : LockPlace) : IsLinearMap ZQ (lockMap B π) := by
  have a (u v : Vec 60 ZQ) : lockColumns (u + v) = lockColumns u + lockColumns v := funext fun i => by
    simp only [lockColumns, Pi.add_apply]; split_ifs <;> simp
  have s (c : ZQ) (v : Vec 60 ZQ) : lockColumns (c • v) = c • lockColumns v := funext fun i => by
    simp only [lockColumns, Pi.smul_apply]; split_ifs <;> simp
  have a' (u v : RQ) : coefficients (u + v) = coefficients u + coefficients v := coefficients.map_add u v
  have s' (c : ZQ) (v : RQ) : coefficients (c • v) = c • coefficients v := coefficients.map_smul c v
  refine ⟨fun u v => ?_, fun c v => ?_⟩
  · simp only [lockMap, lockProduct, lockDot, Pi.add_apply, a', a, ringMul_add, sum_add_distrib, mul_add]; ring
  · simp only [lockMap, lockProduct, lockDot, Pi.smul_apply, s', s, ringMul_smul, smul_eq_mul, ← mul_sum, mul_left_comm _ c,
      mul_add]
/-- The values that a party scales in the steps B4 (the nonce), W2 and W3 (v and z), and W3 (the lock) are parts of
requests. -/
theorem four_values (S : Finset Party) : (∀ k ct i, Reads S ct fun y => readNonce k y i) ∧
    (∀ (ct : Ciphertext) i, Reads S (fun _ : Unit => ct) fun y => coefficients (y ()) i) ∧
    ∀ B ct π, Reads S ct (lockMap B π) ∧ ∀ p, lockValues p S B ct π = lockMap B π fun k => phaseShare p S (ct k) :=
  ⟨fun k ct i => reads_of S ct ⟨fun u v => congrFun ((readNonce k).map_add u v) i,
      fun c v => congrFun ((readNonce k).map_smul c v) i⟩,
    fun _ i => reads_of S _ ⟨fun u v => congrFun (coefficients.map_add (u ()) (v ())) i,
      fun c v => congrFun (coefficients.map_smul c (v ())) i⟩,
    fun B ct π => ⟨reads_of S ct (lockMap_linear B π), fun _ => by rw [lockValues, lockMap]⟩⟩

/-! ## A run at the caps -/
/-- Ask n times for the value x, and then corrupt party i. -/
def often (x : Opening) (i : Party) : ℕ → Prog (Step 128 Opening Unit) Opened Unit
  | 0 => .ask (.corrupt i ()) fun _ => .ret ()
  | n + 1 => .ask (.close x) fun _ => often x i n
theorem often_adds (x : Opening) (i : Party) {w : Step 128 Opening Unit → ℝ} (h : w (.corrupt i ()) = 0) :
    ∀ (n : ℕ) (W : ℝ), n * w (.close x) ≤ W → Adds w (often x i n) W
  | 0, _, l => fun _ => by simpa [Adds, h] using l
  | n + 1, _, l => fun _ => often_adds x i h n _ (by push_cast at l; linarith)
theorem often_calls (x : Opening) (i : Party) : ∀ n, (often x i n).Calls falling 1
  | 0 => ⟨le_rfl, fun _ => trivial⟩
  | n + 1 => ⟨zero_le_one, fun _ => often_calls x i n⟩
/-- For each kind of noise, a run with all the values that the caps allow, each with the largest error e that they allow,
meets the premises of `Unshared` at each threshold from 2 to 128. -/
theorem caps_reached (d : Noise) (m : ℕ) (e : ℝ) (h : sums (kind d) * e ^ 2 ≤ squares (kind d)) (key : RQ) (i : Party) :
    let x : Opening := ⟨d, m, univ, 0, 0, e, 0⟩; let p := often x i (2 ^ 60 * sums (kind d))
    x.S.card = 128 ∧ p.Calls falling 1 ∧ Capped (· = x) (·.d) (·.error key) p := by
  intro x p
  have a : x.error key ^ 2 ≤ e ^ 2 := by
    have := nearest m e 0
    rw [sq_le_sq, Opening.error, abs_abs]
    simpa [x, Opening.phase] using this
  refine ⟨by simp [x], often_calls .., fun k => ⟨often_adds x i rfl _ _ ?_, often_adds x i rfl _ _ ?_⟩⟩ <;>
    simp only [true_and] <;> split_ifs with q
  · obtain rfl : d = k := q
    norm_num
  · rw [mul_zero]; positivity
  · obtain rfl : d = k := q
    rw [Nat.cast_mul, mul_assoc, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left a (Nat.cast_nonneg _)).trans h) (by positivity)
  · rw [mul_zero]
    cases k <;> simp only [kind, squares, SmudgeStep.cap] <;> positivity

/-- Control: at the threshold 1 one corruption is too many. The real share is the key, and the simulator's is uniform. -/
theorem one_too_many (E : Evaluator) (key : RQ) :
    let p := call (R := Opened) (.corrupt 0 ()); let fin := fun r : RQ × List (Option NoiseBytes) => ind (r.1 = key)
    (.ofReal 1.02 * mean (explained 8 (Prod.fst <$> p.serve (drawShares E fun _ => False) (fun _ => none, []))) fin) ^
      (1 - 1 / 2 : ℝ) < mean (unif _) fun c => mean (lawWith (shareBox E (fun _ => False) (shares 1 key c)) p (∅, []))
        fun r => fin r.1 := by
  intro p fin
  have a : mean (unif _) (fun c => mean (lawWith (shareBox E (fun _ => False) (shares 1 key c)) p (∅, [])) fun r => fin r.1) = 1 := by
    simp only [p, lawWith_call, shareBox, mean_pure, fin]
    rw [← mean_const (unif (Fin (1 - 1) → RQ)) 1]
    exact congrArg _ (funext fun c => ind_pos (add_zero key))
  have b : mean (explained 8 (Prod.fst <$> p.serve (drawShares E fun _ => False) (fun _ => none, []))) fin = unif RQ key := by
    rw [← mean_ind_eq, explained, mean_map]
    show mean (PMF.bind (unif RQ) fun v => PMF.bind (.pure _) fun _ => PMF.bind (.pure []) fun _ => .pure _) _ = _
    simp only [mean_bind, mean_pure]; rfl
  have c : unif RQ key ≤ 2⁻¹ := by
    have : Nontrivial RQ := coefficientEquiv.symm.nontrivial
    rw [unif_apply]
    exact ENNReal.inv_le_inv.2 (by exact_mod_cast Fintype.one_lt_card)
  rw [a, b]
  refine ENNReal.rpow_lt_one ((mul_le_mul_right c _).trans_lt ?_) (by norm_num)
  rw [← div_eq_mul_inv, ENNReal.div_lt_iff (by simp) (by simp), one_mul, ← ENNReal.ofReal_ofNat]
  exact (ENNReal.ofReal_lt_ofReal_iff two_pos).2 (by norm_num)

/-! ## A hidden part of the nonce's noise -/
/-- An integer Gaussian of width 7,884 can be hidden in the wide noise of the nonce, at a ratio within 2^-250 of 1. -/
theorem smooth_nonce {N : ℕ} (c : Fin N → ℝ) (H : Finset (Fin N)) (e : ℝ) :
    Value.Smooth (1 + 1 / 2 ^ 250) ⟨NoiseDraw.wide.deviation, c, H, e, 7884, (gauss 7884).map Int.cast, q⟩ := by
  have s2 : 62214614 ≤ NoiseDraw.wide.deviation ^ 2 := least_le (d := .wide) nofun
  have s0 := deviation_nonneg .wide
  generalize NoiseDraw.wide.deviation = σ at *
  have h1 : 7884 < σ := by nlinarith
  refine ⟨by norm_num, h1, link_ge (by norm_num) h1 zero_le_one le_rfl (by push_cast; nlinarith), fun m u hm => ?_⟩
  have pa := left_pos (by norm_num) h1 hm
  have pc := left_pos (σ := σ) le_rfl (by linarith) hm
  have qa := left_sq (by norm_num) h1 hm
  have qc := left_sq (σ := σ) le_rfl (by linarith) hm
  have e : (((gauss 7884).map Int.cast).bind fun V => gauss (left σ 7884 m) (u + V)) =
      conv (gauss (left σ 7884 m) u) (gauss 7884 0) := ext_mean fun g => by
    simp only [conv, mean_bind, mean_map, mean_bind', mean_pure', ← gauss_map_add pa.ne']
    exact mean_comm ..
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have := conv_gauss (α := 3) pa (by norm_num : (0 : ℝ) < 7884) pc (by rw [qa, qc]; ring) (by norm_num) (by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, mul_pow, qa, qc]
    nlinarith) u 0
  have k := ENNReal.ofReal_le_ofReal ((factor_le (delta_wide le_rfl) (by norm_num)).trans (show _ ≤ 1 + 1 / 2 ^ 250 by norm_num))
  simp only [add_zero] at this
  exact e ▸ ⟨this.1.mono k, this.2.mono k⟩

end Graupel.Adaptive
