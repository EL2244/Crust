import Refine.GraupelFhe.Proof.WeightsShort
import Refine.GraupelFhe.Proof.Slices
/-! # The weights of the read-outs, and their dual values -/
noncomputable section
namespace Refine.GraupelFhe
open Aeneas Aeneas.Std Aeneas.Std.WP Finset Graupel graupel_fhe Rust Result ControlFlow

/-- The values W on the 240 rows of slots are dual to the weights w on the 240 rows of coefficients. -/
def Dual (i : ℕ) (W : ℕ → ZMod (prime i)) (w : ℕ → ℤ) : Prop := ∀ r < 240,
  ∑ s ∈ range 240, W s * ((root i ^ 39424) ^ 2 ^ (s / 60 + r / 60) * (root i ^ 28160) ^ 3 ^ (s / 10 % 6 + r / 10 % 6) *
    (root i ^ 17920) ^ 2 ^ (s % 10 + r % 10)) = w r
/-- The model's weight on row r for polynomial number n of a block. -/
def weightAt (n r : ℕ) : ℤ := readWeights (Fin.ofNat 7 (n / 11)) (Fin.ofNat 11 n) (r % 60) (Fin.ofNat 4 (r / 60))
/-- What the read-outs hold. -/
def ReaderInv (n : nonce.NonceReader) : Prop :=
  IsPublicRing n.limbs.val ∧ n.weights.val.length = 6 * 77 * 240 ∧
    ∀ i < 6, ∀ m < 77, Dual i (fun s => (n.weights.val[(i * 77 + m) * 240 + s]!.val : ℕ)) (weightAt m)

/-! ## The integer weights -/
/-- The factor on all weights of a polynomial. -/
def weightFactor (scale c : ℕ) : ZMod P4 := -(Q * (scale : ZMod P4)) * (keyRowCofactor * keyRowFactor * pairDelta ^ c)⁻¹
theorem factor_val (c : ℕ) (h : c < 2) (scale : ℕ) : (weightFactor scale c).val =
    (349707832321 - 72985238275) * scale % 349707832321 *
      ((1335847 * 117630092161 % 349707832321 * (if c = 0 then 1 else 340837298064) % 349707832321) ^
        (768 * 769 * 769 * 769 - 1) % 349707832321) % 349707832321 := by
  have h1 : ((349707832321 - 72985238275 : ℕ) : ZMod P4) = -(Q : ZMod P4) := by decide +kernel
  have h2 : (1335847 * 117630092161 % 349707832321 * (if c = 0 then 1 else 340837298064) % 349707832321) ^
      (768 * 769 * 769 * 769 - 1) % 349707832321 = if c = 0 then 59973516873 else 238260624809 := by
    have (x : ℕ) : x ^ (768 * 769 * 769 * 769 - 1) % 349707832321 = (pairPow 40 (x, 0) (768 * 769 * 769 * 769 - 1)).1 % 349707832321 := by
      have e := congrArg QuadraticAlgebra.re (toPair_pow 40 (x, 0) (768 * 769 * 769 * 769 - 1) (by norm_num))
      have : toPair (x, 0) = algebraMap (ZMod P4) PairRing x := by ext <;> simp [toPair]
      rw [this, ← map_pow] at e
      rw [← val_cast, ← val_cast, Nat.cast_pow]
      exact congrArg ZMod.val e.symm
    rw [this]
    interval_cases c <;> decide +kernel
  rw [h2, weightFactor, over_inverse c h, ← neg_mul, ← h1, ← Nat.cast_mul, ← cast_mod, ← Nat.cast_mul, val_cast]

theorem weights_spec (roots : Slice (Array U64 2#usize)) (places : Slice Usize) (q c : Usize) (scale : U64) (hr : IsRoots roots.val)
    (hp : places.val = [q]) (hq : q.val < 20) (hc : c.val < 2) :
    weights.weights roots 0#usize places c scale weights.NONCE_FACTOR ⦃ w => ∀ r < 240, w.val[r]!.val = shortAt (fun r =>
      (((if c.val = 0 then (pairRoot (basisExponent q.val r)).re else (pairRoot (basisExponent q.val r)).im) *
        weightFactor scale.val c.val).val : ℕ)) r ⦄ := by
  unfold weights.weights
  have l0 : weights.weights_loop0 { start := 0#usize, «end» := opening.LIMBS } 1#u64 ⦃ x => x.val = 72985238275 ⦄ := by
    unfold weights.weights_loop0 opening.LIMBS
    refine index_loop _ (fun k x => x.val = (∏ i ∈ range k, prime i) % 349707832321) _ _ _ _ (by simp) (by simp)
      (fun k it it' x hk en hx => ?_) (fun it it' x en hx => ?_)
    · have hk' : k.val < 6 := by simpa using hk
      simp only [weights.weights_loop0.body, en, bind_tc_ok]
      step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      step as ⟨y, hy⟩
      refine ⟨y, rfl, ?_⟩
      rw [hy, hx, e2, prod_range_succ, ← primes_val _ hk', e1, Nat.mod_mul_mod]
      simp [hk']
    · simp only [weights.weights_loop0.body, en, bind_tc_ok]
      exact ⟨x, rfl, hx.trans (by decide +kernel)⟩
  step with l0 as ⟨q0, hq0⟩
  have hu : (if c = 0#usize then ok 1#u64 else ok weights.DELTA_OVER_THETA : Result U64)
      ⦃ u => u.val = if c.val = 0 then 1 else 340837298064 ⦄ := by
    unfold weights.DELTA_OVER_THETA
    split_ifs <;> first | rfl | scalar_tac | simp
  step with hu as ⟨u, hu⟩
  step as ⟨i, e⟩
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  step as ⟨ov, eo⟩
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  step as ⟨i5, e5⟩
  step as ⟨i6, e6⟩
  have hi : weights.inverse ov ⦃ x => x.val = ov.val ^ (768 * 769 * 769 * 769 - 1) % 349707832321 ⦄ := by
    unfold weights.inverse plaintext.P
    step*
    simp_all
  step with hi as ⟨i7, e7⟩
  step as ⟨i8, e8⟩
  step as ⟨k, ek⟩
  have hk : k.val = (weightFactor scale.val c.val).val := by
    rw [factor_val _ hc, ek, e8, e7, e6, e5, e4, e3, hq0, eo, e2, hu, e1, e]
    unfold weights.COFACTOR_VALUE weights.NONCE_FACTOR
    rfl
  set W : ℕ → ℤ := fun r => (((if c.val = 0 then (pairRoot (basisExponent q.val r)).re else (pairRoot (basisExponent q.val r)).im) *
    weightFactor scale.val c.val).val : ℕ)
  have l1 : weights.weights_loop1 { start := 0#usize, «end» := plaintext.ROWS } roots 0#usize places c k
      (Array.repeat 240#usize 0#i64) ⦃ w => ∀ r < 240, w.val[r]!.val = W r ⦄ := by
    unfold weights.weights_loop1 plaintext.ROWS
    refine spec_mono (fill_loop _ (fun r (v : I64) => v.val = W r) _ _ _ (by simp) (by simp)
      (fun r it it' w _ hr' en _ _ => ?_) (fun it it' w en => by simp [weights.weights_loop1.body, en])) fun w h r hr => h.1 r (by simp) hr
    have : r.val < 240 := by simpa using hr'
    simp only [weights.weights_loop1.body, en, bind_tc_ok]
    step with basis_sum_spec roots places q c r hr hp hq hc this as ⟨x, hx⟩
    step as ⟨m, hm⟩
    step as ⟨y, hy⟩
    have : y.val < 349707832321 := by rw [hy, hm]; exact Nat.mod_lt _ (by norm_num)
    step with UScalar.hcast_inBounds_spec as ⟨v, hv⟩
    step as ⟨w', hw⟩
    refine ⟨v, ?_, by rw [hw]⟩
    rw [hv, hy, hx, hk, hm, ← P4_eq, ← ZMod.val_mul]
  step with l1 as ⟨w, hw⟩
  exact shorten_spec w W fun r hr => ⟨hw r hr, Int.natCast_nonneg _, by
    have := (ZMod.val_lt ((if c.val = 0 then (pairRoot (basisExponent q.val r)).re else (pairRoot (basisExponent q.val r)).im) *
      weightFactor scale.val c.val)).trans_eq P4_eq
    simp only [W]; omega⟩

/-- The place among the 20 of a ciphertext. -/
def placeOf (k : ℕ) (j : Fin 11) : ℕ := if k < 6 then 6 * (k % 3) + j.val / 2 else (lastAttemptSource j).2.1
theorem place_facts : ∀ k < 7, ∀ j : Fin 11, placeOf k j < 20 ∧ (nonceSource k j).1 < 2 ∧ (nonceSource k j).2.2 < 2 ∧
    (nonceSource k j).2.1 = 60 + 120 * (placeOf k j / 10) + placeOf k j % 10 := by decide +kernel

theorem nonce_place_spec (k j : Usize) (hk : k.val < 7) (hj : j.val < 11) : generator.nonce_place k j ⦃ x =>
    x.ciphertext.val = (nonceSource k.val ⟨j.val, hj⟩).1 ∧ x.place.val = placeOf k.val ⟨j.val, hj⟩ ∧
      x.coordinate.val = (nonceSource k.val ⟨j.val, hj⟩).2.2 ⦄ := by
  unfold generator.nonce_place
  split
  · have h : k.val < 6 := by scalar_tac
    step*
    simp_all [nonceSource, placeOf]
  · have h : ¬ k.val < 6 := by scalar_tac
    have l : ∀ j : Fin 11, let x := generator.nonce_place.LAST.val[j.val]!
        x.1.val = (lastAttemptSource j).1 ∧ x.2.1.val = (lastAttemptSource j).2.1 ∧ x.2.2.val = (lastAttemptSource j).2.2 := by
      unfold generator.nonce_place.LAST
      decide +kernel
    step as ⟨a, b, c, e⟩
    have := l ⟨j.val, hj⟩
    simp only [nonceSource, placeOf, h, if_false]
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (show j.val < generator.nonce_place.LAST.val.length by simpa using hj),
      Option.getD_some, ← e] at this
    exact this

theorem exponent_eq (q r : ℕ) (hq : q < 20) :
    (rootExponents r (60 + 120 * (q / 10) + q % 10)).sum % 385 = basisExponent q r := by
  rw [rootExponents, basisExponent, show (60 + 120 * (q / 10) + q % 10) / 60 = 1 + 2 * (q / 10) by omega,
    show (60 + 120 * (q / 10) + q % 10) / 10 % 6 = 0 by omega, show (60 + 120 * (q / 10) + q % 10) % 10 = q % 10 by omega,
    Nat.add_comm (r / 60), Nat.add_zero, Nat.add_comm (r % 10)]
  simp only [List.sum_cons, List.sum_nil]
  omega

@[step] theorem nonce_weights_spec (roots : Slice (Array U64 2#usize)) (k j : Usize) (hr : IsRoots roots.val) (hk : k.val < 7)
    (hj : j.val < 11) : weights.nonce_weights roots k j ⦃ w => ∀ r < 240, w.val[r]!.val = weightAt (11 * k.val + j.val) r ⦄ := by
  unfold weights.nonce_weights
  obtain ⟨f1, f2, f3, f4⟩ := place_facts k.val hk ⟨j.val, hj⟩
  step with nonce_place_spec k j hk hj as ⟨x, x1, x2, x3⟩
  have hs : generator.NONCE_SCALE ⦃ a => a.val[0]!.val = 32876 * 6 ∧ a.val[1]!.val = 32876 * 1 ⦄ := by
    unfold generator.NONCE_SCALE generator.RATIO
    step with IScalar.hcast_inBounds_spec as ⟨i, e⟩
    step as ⟨i1, e1⟩
    exact ⟨by simp; scalar_tac, rfl⟩
  step with hs as ⟨a, a0, a1⟩
  have hi : (if j < 5#usize then ok 0#usize else ok 1#usize : Result Usize) ⦃ i => i.val = if j.val < 5 then 0 else 1 ⦄ := by
    split_ifs <;> first | rfl | scalar_tac | simp
  step with hi as ⟨i, hi⟩
  have : i.val < 2 := by split_ifs at hi <;> omega
  step as ⟨s, es⟩
  have es' : s.val = 32876 * if j.val < 5 then 6 else 1 := by
    split_ifs at hi ⊢ <;> simp_all
  step as ⟨pl, ep⟩
  refine spec_mono (weights_spec roots pl x.place x.coordinate s hr (by simp [ep]) (by omega) (by omega)) fun w hw r h => ?_
  rw [hw r h, weightAt, shortAt, show Fin.ofNat 7 ((11 * k.val + j.val) / 11) = ⟨k.val, hk⟩ from Fin.ext (by simp; omega),
    show Fin.ofNat 11 (11 * k.val + j.val) = ⟨j.val, hj⟩ from Fin.ext (by simp; omega), x2, x3, es']
  simp only [readWeights, f4, exponent_eq _ _ f1]
  unfold shortOf weightFactor
  push_cast
  rfl

theorem weightAt_bound (n r : ℕ) : -2 ^ 21 ≤ weightAt n r ∧ weightAt n r ≤ 2 ^ 21 := shortOf_bound _ _

/-! ## The dual values -/
/-- The words v are the n residues f. -/
def Res64 {p : ℕ} (v : List U64) (n : ℕ) (f : ℕ → ZMod p) : Prop := Filled v n fun k x => x.val = (f k).val

theorem weights_inverse_matrix_spec {p : ℕ} (r : Usize) (w q : U64) (hq : q.val = p) (hr : 1 < r.val) (hr' : r.val ≤ 11) (hp : p.Prime)
    (hp' : 2 < p) (hp2 : p < 2 ^ 30) : weights.inverse_matrix r w q ⦃ m => Res64 m.val ((r.val - 1) * (r.val - 1)) fun k =>
      inverseAxis r.val (w.val : ZMod p) (k / (r.val - 1)) (k % (r.val - 1)) ⦄ := by
  subst hq
  have hb : (r.val - 1) * (r.val - 1) ≤ 100 := Nat.mul_le_mul (m₂ := 10) (n₂ := 10) (by omega) (by omega)
  unfold weights.inverse_matrix weights.inverse_matrix_loop
  step as ⟨d, hd⟩
  step as ⟨x11, h11⟩
  step as ⟨x12, h12⟩
  rw [← hd] at hb ⊢
  step as ⟨n, hn⟩
  rw [← hn]
  refine push_loop _ (fun k (x : U64) => x.val = (inverseAxis r.val (w.val : ZMod q.val) (k / d.val) (k % d.val)).val)
    n _ rfl (fun k it it' v hk e hv => ?_) (fun it it' v e => by simp [weights.inverse_matrix_loop.body, e])
  simp only [weights.inverse_matrix_loop.body, e, bind_tc_ok]
  have := Nat.div_le_self k.val d.val
  have := Nat.mod_le k.val d.val
  step as ⟨b, hb'⟩
  step as ⟨c, hc⟩
  step as ⟨s, hs⟩
  step as ⟨g, hg⟩
  have := Nat.mod_lt (generator r.val ^ s.val) (show 0 < r.val by omega)
  step as ⟨x5, h5⟩
  step as ⟨x6, h6⟩
  step as ⟨x7, h7⟩
  have := Nat.mod_lt (w.val ^ x6.val) (show 0 < q.val by omega)
  step as ⟨x8, h8⟩
  step as ⟨x9, h9⟩
  step as ⟨x13, h13⟩
  step as ⟨v', hv'⟩
  refine ⟨_, _, ?_, rfl, hv'⟩
  have : NeZero q.val := ⟨by omega⟩
  rw [h13, ← ZMod.val_natCast]
  congr 1
  have e9 : (x9.val : ZMod q.val) = (w.val : ZMod q.val) ^ x6.val - 1 := by
    have : x9.val + 1 = x7.val + q.val := by omega
    have e : ((x9.val + 1 : ℕ) : ZMod q.val) = ((x7.val + q.val : ℕ) : ZMod q.val) := by rw [this]
    push_cast at e
    rw [ZMod.natCast_self, h7, ZMod.natCast_mod, Nat.cast_pow] at e
    linear_combination e
  rw [Nat.cast_mul, e9, h12, ZMod.natCast_zmod_val, h11, cast64, h6, cast64, h5, hg, hs, hb', hc, inverseAxis]

theorem prime_bounds : ∀ i < 8, 2 ^ 22 < prime i ∧ prime i < 2 ^ 30 := by decide +kernel

/-- The three matrices of the inverse transform of the odd part. -/
def IsInverses (i : ℕ) (m : Array (alloc.vec.Vec U64) 3#usize) : Prop :=
  Res64 (m.val[0]'(by simp)).val (4 * 4) (fun k => inverseAxis 5 (root i ^ 39424) (k / 4) (k % 4)) ∧
  Res64 (m.val[1]'(by simp)).val (6 * 6) (fun k => inverseAxis 7 (root i ^ 28160) (k / 6) (k % 6)) ∧
  Res64 (m.val[2]'(by simp)).val (10 * 10) fun k => inverseAxis 11 (root i ^ 17920) (k / 10) (k % 10)

theorem inverse_matrices_spec (i : ℕ) (hi : i < 8) (q : U64) (hq : q.val = prime i) :
    weights.inverse_matrices q ⦃ m => IsInverses i m ⦄ := by
  have hb := prime_bounds i hi
  have : NeZero (prime i) := ⟨by omega⟩
  unfold weights.inverse_matrices
  step as ⟨s, es⟩
  step with Tables.main_spec i hi q hq s (by simp [es]) as ⟨t, ht⟩
  obtain ⟨l, h⟩ := ht.omega
  have l : t.omega.val.length = 3 := l
  have g (f : ℕ) (hf : f < 3) : ((t.omega.val[f]'(by omega)).val : ZMod (prime i)) = root i ^ (197120 / [5, 7, 11][f]!) := by
    have := h f hf
    rw [← ZMod.natCast_zmod_val (root i ^ _), ← this]
    simp [l, hf]
  step as ⟨w0, e0⟩
  step with weights_inverse_matrix_spec 5#usize w0 q hq (by simp) (by simp) (prime_prime i hi) (by omega) hb.2 as ⟨v0, h0⟩
  step as ⟨w1, e1⟩
  step with weights_inverse_matrix_spec 7#usize w1 q hq (by simp) (by simp) (prime_prime i hi) (by omega) hb.2 as ⟨v1, h1⟩
  step as ⟨w2, e2⟩
  step with weights_inverse_matrix_spec 11#usize w2 q hq (by simp) (by simp) (prime_prime i hi) (by omega) hb.2 as ⟨v2, h2⟩
  rw [show (w0.val : ZMod (prime i)) = root i ^ 39424 from e0 ▸ g 0 (by omega)] at h0
  rw [show (w1.val : ZMod (prime i)) = root i ^ 28160 from e1 ▸ g 1 (by omega)] at h1
  rw [show (w2.val : ZMod (prime i)) = root i ^ 17920 from e2 ▸ g 2 (by omega)] at h2
  exact ⟨h0, h1, h2⟩

theorem Res64.at {p n : ℕ} {v : List U64} {f : ℕ → ZMod p} (h : Res64 v n f) {k : ℕ} (hk : k < v.length) : v[k].val = (f k).val := by
  have := h.2 k (h.1 ▸ hk)
  simpa [hk] using this

theorem axis_spec {p : ℕ} (x matrix : Slice U64) (d stride : Usize) (q : U64) (f : ℕ → ZMod p) (M : ℕ → ℕ → ZMod p) (hq : q.val = p)
    (hp : 0 < p) (hp2 : p < 2 ^ 30) (hd : 0 < d.val) (hs : 0 < stride.val) (hx : Res64 x.val 240 f)
    (hm : Res64 matrix.val (d.val * d.val) fun k => M (k / d.val) (k % d.val))
    (hi : ∀ i < 240, i / stride.val % d.val * stride.val ≤ i ∧
      ∀ k < d.val, i - i / stride.val % d.val * stride.val + k * stride.val < 240) :
    weights.axis x matrix d stride q ⦃ r => Res64 r.val 240 (alongAxis M d.val stride.val f) ⦄ := by
  have : NeZero p := ⟨by omega⟩
  have entry (i : Usize) (h : i.val < 240) :
      weights.axis_entry x matrix d stride i q ⦃ r => r.val = (alongAxis M d.val stride.val f i.val).val ⦄ := by
    obtain ⟨h1, h2⟩ := hi i.val h
    unfold weights.axis_entry
    step as ⟨i1, e1⟩
    step as ⟨row, er⟩
    rw [← e1, ← er] at h1 h2
    have hrow : row.val < d.val := er ▸ Nat.mod_lt _ hd
    unfold weights.axis_entry_loop
    refine index_loop _ (fun k s => s.val = (∑ j ∈ range k, M row.val j * f (i.val - row.val * stride.val + j * stride.val)).val)
      _ _ _ _ (by simp) (by simp) (fun k it it' s hk en hs => ?_) (fun it it' s en hs => ?_)
    · simp only [weights.axis_entry_loop.body, en, bind_tc_ok]
      have b1 : row.val * d.val + k.val < matrix.val.length := by rw [hm.1]; nlinarith
      have b2 := h2 k.val hk
      have b3 := hx.1
      step as ⟨j1, f1⟩
      step as ⟨j2, f2⟩
      step as ⟨j3, f3⟩
      step as ⟨j4, f4⟩
      step as ⟨j5, f5⟩
      step as ⟨j6, f6⟩
      step as ⟨j7, f7⟩
      step as ⟨j8, f8⟩
      step as ⟨j9, f9⟩
      have := ZMod.val_lt (∑ j ∈ range k.val, M row.val j * f (i.val - row.val * stride.val + j * stride.val))
      have := Nat.mod_lt (j3.val * j8.val) (show 0 < q.val by omega)
      step as ⟨j10, f10⟩
      step as ⟨s1, f11⟩
      refine ⟨s1, rfl, ?_⟩
      rw [f11, f10, f9, hs, f3, f8, hm.at, hx.at, hq, ← ZMod.val_mul, ← ZMod.val_add, sum_range_succ, f7, f5, f6, f4, f2, f1,
        Nat.add_comm (row.val * d.val), Nat.add_mul_div_right _ _ hd, Nat.add_mul_mod_self_right, Nat.div_eq_of_lt hk,
        Nat.mod_eq_of_lt hk, Nat.zero_add]
    · simp only [weights.axis_entry_loop.body, en, bind_tc_ok]
      exact ⟨s, rfl, by rw [hs, alongAxis, ← e1, ← er]⟩
  unfold weights.axis weights.axis_loop plaintext.ROWS
  refine push_loop _ (fun k (x : U64) => x.val = (alongAxis M d.val stride.val f k).val) 240#usize _ rfl
    (fun k it it' v hk e hv => ?_) (fun it it' v e => by simp [weights.axis_loop.body, e])
  simp only [weights.axis_loop.body, e, bind_tc_ok]
  have hk' : k.val < 240 := by simpa using hk
  step with entry k hk' as ⟨y, hy⟩
  step as ⟨v', hv'⟩
  exact ⟨y, v', hy, rfl, hv'⟩

theorem dual_values_spec (i : ℕ) (hi : i < 8) (q : U64) (hq : q.val = prime i) (m : Array (alloc.vec.Vec U64) 3#usize)
    (w : Array I64 240#usize) (W : ℕ → ℤ) (hm : IsInverses i m) (hw : ∀ r < 240, w.val[r]!.val = W r ∧ -2 ^ 21 ≤ W r ∧ W r ≤ 2 ^ 21) :
    weights.dual_values m w q ⦃ v => v.val.length = 240 ∧ Dual i (fun s => (v.val[s]!.val : ℕ)) W ⦄ := by
  have hb := prime_bounds i hi
  have : Fact (prime i).Prime := ⟨prime_prime i hi⟩
  unfold weights.dual_values
  have l : weights.dual_values_loop { start := 0#usize, «end» := plaintext.ROWS } w q (alloc.vec.Vec.with_capacity U64 plaintext.ROWS)
      ⦃ x => Res64 (p := prime i) x.val 240 fun r => W r ⦄ := by
    unfold weights.dual_values_loop plaintext.ROWS
    refine push_loop _ (fun k (x : U64) => x.val = (W k : ZMod (prime i)).val) 240#usize _ rfl
      (fun k it it' v hk e hv => ?_) (fun it it' v e => by simp [weights.dual_values_loop.body, e])
    simp only [weights.dual_values_loop.body, e, bind_tc_ok]
    have hk' : k.val < 240 := by simpa using hk
    obtain ⟨h1, h2, h3⟩ := hw _ hk'
    step as ⟨a, ha⟩
    have : a.val = W k.val := by rw [← h1, ha]; simp [hk']
    step with UScalar.hcast_inBounds_spec as ⟨b, hb'⟩
    step as ⟨c, hc⟩
    step with IScalar.hcast_inBounds_spec as ⟨d, hd⟩
    step as ⟨y, hy⟩
    step as ⟨v', hv'⟩
    refine ⟨y, v', ?_, rfl, hv'⟩
    rw [hy, hq, ← ZMod.val_natCast]
    congr 1
    rw [← Int.cast_natCast, hd, hc, hb', this, hq]
    simp
  step with l as ⟨x, hx⟩
  step as ⟨m0, e0⟩
  step with axis_spec x.deref m0.deref 4#usize 60#usize q _ (inverseAxis 5 (root i ^ 39424)) hq (by omega) hb.2 (by simp) (by simp) (deref_val x ▸ hx)
    (by rw [deref_val, e0]; exact hm.1) (by decide +kernel) as ⟨x1, h1⟩
  step as ⟨m1, e1⟩
  step with axis_spec x1.deref m1.deref 6#usize 10#usize q _ (inverseAxis 7 (root i ^ 28160)) hq (by omega) hb.2 (by simp) (by simp) (deref_val x1 ▸ h1)
    (by rw [deref_val, e1]; exact hm.2.1) (by decide +kernel) as ⟨x2, h2⟩
  step as ⟨m2, e2⟩
  refine spec_mono (axis_spec x2.deref m2.deref 10#usize 1#usize q _ (inverseAxis 11 (root i ^ 17920)) hq (by omega) hb.2 (by simp) (by simp) (deref_val x2 ▸ h2)
    (by rw [deref_val, e2]; exact hm.2.2) (by decide +kernel)) fun v hv => ⟨hv.1, fun r hr => ?_⟩
  rw [← three_axes (by omega) ((root_primitive i hi).pow (by norm_num) (show 197120 = 39424 * 5 by norm_num)) (common_roots hi).2.1
    (common_roots hi).2.2 (fun r => W r) r hr]
  refine sum_congr rfl fun s hs => ?_
  dsimp only
  rw [hv.2 s (mem_range.1 hs), ZMod.natCast_zmod_val]
  rfl

/-- The first n blocks of 240 words are dual to the weights of their prime and polynomial. -/
def Duals (v : List U64) (n : ℕ) : Prop :=
  v.length = n * 240 ∧ ∀ b < n, Dual (b / 77) (fun s => (v[b * 240 + s]!.val : ℕ)) (weightAt (b % 77))
theorem Dual.congr {i : ℕ} {V W : ℕ → ZMod (prime i)} {w : ℕ → ℤ} (h : Dual i V w) (e : ∀ s < 240, W s = V s) : Dual i W w :=
  fun r hr => (sum_congr rfl fun s hs => by rw [e s (mem_range.1 hs)]).trans (h r hr)
theorem Duals.push {v x : List U64} {n : ℕ} (h : Duals v n) (l : x.length = 240)
    (hx : Dual (n / 77) (fun s => (x[s]!.val : ℕ)) (weightAt (n % 77))) : Duals (v ++ x) (n + 1) := by
  refine ⟨by rw [List.length_append, h.1, l]; ring, fun b hb => ?_⟩
  by_cases c : b < n
  · refine (h.2 b c).congr fun s hs => ?_
    have : b * 240 + s < v.length := by rw [h.1]; omega
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_left this, ← List.getElem!_eq_getElem?_getD]
  · obtain rfl : b = n := by omega
    refine hx.congr fun s hs => ?_
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by rw [h.1]; omega), h.1, Nat.add_sub_cancel_left,
      ← List.getElem!_eq_getElem?_getD]

/-- The weights of the 77 polynomials of a block. -/
def AllWeights (l : List (Array I64 240#usize)) : Prop := Filled l 77 fun m w => ∀ r < 240, w.val[r]!.val = weightAt m r

theorem append_duals_spec (i : ℕ) (hi : i < 6) (q : U64) (hq : q.val = prime i) (out : alloc.vec.Vec U64)
    (all : Slice (Array I64 240#usize)) (ha : AllWeights all.val) (ho : Duals out.val (77 * i)) :
    nonce.append_duals out all q ⦃ r => Duals r.val (77 * (i + 1)) ⦄ := by
  unfold nonce.append_duals
  step with inverse_matrices_spec i (by omega) q hq as ⟨m, hm⟩
  unfold nonce.append_duals_loop
  have l := ha.1
  refine index_loop _ (fun k v => Duals v.val (77 * i + k)) _ _ _ _ (by simp) ho (fun k it it' v hk en hv => ?_) (fun it it' v en hv => ?_)
  · have hk' : k.val < 77 := by simpa [l] using hk
    simp only [nonce.append_duals_loop.body, en, bind_tc_ok]
    step as ⟨w, hw⟩
    have := ha.2 _ hk'
    rw [show all.val[k.val]! = w by simp [hw, l, hk']] at this
    step with dual_values_spec i (by omega) q hq m w _ hm (fun r hr => ⟨this r hr, weightAt_bound _ _⟩) as ⟨x, x1, x2⟩
    have := hv.1
    have := @usize_big
    step with extend_spec' core.clone.CloneU64 (fun _ => rfl) v (alloc.vec.Vec.deref x) (by
      rw [deref_val]; omega) as ⟨v', hv'⟩
    rw [deref_val] at hv'
    refine ⟨v', rfl, hv' ▸ hv.push x1 ?_⟩
    rw [show (77 * i + k.val) % 77 = k.val by omega]
    have e : (77 * i + k.val) / 77 = i := by omega
    generalize (77 * i + k.val) / 77 = j at e
    subst e
    exact x2
  · simp only [nonce.append_duals_loop.body, en, bind_tc_ok]
    exact ⟨v, rfl, by simpa [l, Nat.mul_add] using hv⟩

@[step] theorem count_spec : nonce.COUNT ⦃ r => r.val = 77 ⦄ := by
  unfold nonce.COUNT generator.ATTEMPTS generator.POLYS
  step*

theorem NonceReader.new_spec : nonce.NonceReader.new ⦃ n => ReaderInv n ⦄ := by
  unfold nonce.NonceReader.new
  step as ⟨roots, hr⟩
  step as ⟨c, hc⟩
  step as ⟨c1, hc1⟩
  have l0 : nonce.NonceReader.new_loop0 { start := 0#usize, «end» := c1 } roots
      (alloc.vec.Vec.with_capacity (Array I64 240#usize) c) ⦃ all => AllWeights all.val ⦄ := by
    unfold nonce.NonceReader.new_loop0
    refine spec_mono (push_loop _ (fun m (w : Array I64 240#usize) => ∀ r < 240, w.val[r]!.val = weightAt m r) c1 _ rfl
      (fun k it it' v hk e hv => ?_) (fun it it' v e => by simp [nonce.NonceReader.new_loop0.body, e])) fun r h => by
        rw [hc1] at h; exact h
    simp only [nonce.NonceReader.new_loop0.body, e, bind_tc_ok]
    unfold generator.POLYS
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step with nonce_weights_spec (alloc.vec.Vec.deref roots) a b (deref_val roots ▸ hr) (by omega) (by omega) as ⟨w, hw⟩
    step as ⟨v', hv'⟩
    exact ⟨w, v', by rwa [show 11 * a.val + b.val = k.val by omega] at hw, rfl, hv'⟩
  step with l0 as ⟨all, ha⟩
  have l1 : nonce.NonceReader.new_loop1 { start := 0#usize, «end» := opening.LIMBS } all (alloc.vec.Vec.new U64)
      ⦃ v => Duals v.val (77 * 6) ⦄ := by
    unfold nonce.NonceReader.new_loop1 opening.LIMBS
    refine index_loop _ (fun k v => Duals v.val (77 * k)) _ _ _ _ (by simp) ⟨by simp, by simp⟩
      (fun k it it' v hk en hv => ?_) (fun it it' v en hv => ?_)
    · have hk' : k.val < 6 := by simpa using hk
      simp only [nonce.NonceReader.new_loop1.body, en, bind_tc_ok]
      step as ⟨q, hq⟩
      step with append_duals_spec k.val hk' q (by rw [← primes_val _ hk', hq]; simp [hk']) v (alloc.vec.Vec.deref all) (deref_val all ▸ ha) hv as ⟨v', hv'⟩
      exact ⟨v', rfl, hv'⟩
    · simp only [nonce.NonceReader.new_loop1.body, en, bind_tc_ok]
      exact ⟨v, rfl, hv⟩
  step with l1 as ⟨v, hv⟩
  step as ⟨pr, hp⟩
  refine ⟨hp, hv.1, fun i hi m hm => ?_⟩
  have := hv.2 (i * 77 + m) (by omega)
  rw [show (i * 77 + m) % 77 = m by omega] at this
  have e : (i * 77 + m) / 77 = i := by omega
  generalize (i * 77 + m) / 77 = j at e this
  subst e
  exact this

end Refine.GraupelFhe
