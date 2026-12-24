import Sylvanite.Proof.Math.Protocol.KeyUnique
/-!
Why the server must check the client's proof. Chosen ciphertexts, with a monomial in one row of `u`
and a constant in each column of `v`, make the reply a comparison on one coefficient of `t S`.
Counting the non-zero replies gives a column of `t S`, which decrypts the PRF key from the public
key. Every step is an explicit formula.
-/
open Matrix
namespace Sylvanite.Witness
open _root_.Sylvanite.Neg Params
variable {P : Params}

/-- The integer that `Decompress_D` returns. -/
def dec (q D y : ℕ) : ℕ := (2 * q * y + 2 ^ D) / 2 ^ (D + 1)

/-- `u = C X^r` in row `a`, and `v = V` in every column. -/
def probeCt (a : Fin P.n) (r : Fin P.N) (yc : Fin (2 ^ P.du)) (yv : Fin (2 ^ P.dv)) : P.Ct where
  cu _ a' i := if a' = a ∧ i = r then yc else ⟨0, Nat.two_pow_pos _⟩
  cv _ _ i := if i = 0 then yv else ⟨0, Nat.two_pow_pos _⟩

/-- The constants of the attack. `M` bounds the coefficients of `t S`; probe `i` compares with
`i - M`. -/
structure Probe (P : Params) where
  (M : ℕ) (t₀ τ : ℤ)
  yc : Fin (2 ^ P.du)
  yv : Fin (2 * M) → Fin (2 ^ P.dv)
  ht₀ : coeff P.tz 0 = t₀
  hτ : ∀ k, k ≠ 0 → |coeff P.tz k| ≤ τ
  hM : P.CL < P.L * (M + 1)
  hCL : 2 * P.CL < P.q
  ok : ∀ i : Fin (2 * M),
    let V : ℤ := dec P.q P.dv (yv i); let C : ℤ := dec P.q P.du yc
    P.q < 2 * (V * t₀ - C * (i - M)) ∧ 2 * (V * t₀ + C * M) < 3 * P.q ∧
    2 * (V * t₀ - C * (i - M + 1)) < P.q ∧ -P.q < 2 * (V * t₀ - C * M) ∧
    2 * (V * τ + C * M) < P.q

theorem decompressR_single (D : ℕ) (r : Fin P.N) (y : Fin (2 ^ D)) :
    P.decompressR D (fun i => if i = r then y else ⟨0, Nat.two_pow_pos _⟩)
      = P.red ((dec P.q D y : ℤ) • x ℤ P.N ^ (r : ℕ)) := by
  ext k
  have h0 : 2 ^ D / 2 ^ (D + 1) = 0 := Nat.div_eq_of_lt (Nat.pow_lt_pow_succ (by norm_num))
  simp only [decompressR, coeff_ofCoeff, coeff_map, map_smul, Pi.smul_apply, coeff_x_pow]
  split_ifs
  · rw [smul_eq_mul, mul_one, map_natCast]; rfl
  · simp [decompress, h0]

theorem decompressR_zero (D : ℕ) : P.decompressR D (fun _ => ⟨0, Nat.two_pow_pos _⟩) = 0 := by
  ext k
  have h0 : 2 ^ D / 2 ^ (D + 1) = 0 := Nat.div_eq_of_lt (Nat.pow_lt_pow_succ (by norm_num))
  simp [decompressR, decompress, h0]

theorem probe_phase (S : Matrix (Fin P.n) (Fin P.m) P.Rz) (a r yc yv γ c) :
    (P.tq • ((probeCt a r yc yv).v γ - (S.map P.red)ᵀ *ᵥ (probeCt a r yc yv).u γ)) c =
      P.red (P.tz * ((dec P.q P.dv yv : ℤ) • 1
        - (dec P.q P.du yc : ℤ) • (x ℤ P.N ^ (r : ℕ) * S a c))) := by
  have hv : (probeCt a r yc yv).v γ c = P.red ((dec P.q P.dv yv : ℤ) • 1) := by
    have := decompressR_single (P := P) _ 0 yv
    rwa [Fin.val_zero, pow_zero] at this
  have hu : ∀ a', (probeCt a r yc yv).u γ a' =
      if a' = a then P.red ((dec P.q P.du yc : ℤ) • x ℤ P.N ^ (r : ℕ)) else 0 := fun a' => by
    split_ifs with h
    · rw [← decompressR_single]; simp [Ct.u, probeCt, h]
    · rw [← decompressR_zero P.du]; simp [Ct.u, probeCt, h]
  simp only [Pi.smul_apply, Pi.sub_apply, hv, mulVec, dotProduct, hu, transpose_apply, map_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, smul_eq_mul, tq, map_mul,
    map_sub, map_zsmul]
  simp only [zsmul_eq_mul]; ring

theorem piSlot_one (i : Fin P.s) (hi : (i : ℕ) = 0) : piSlot i (1 : P.Rz) = 1 := by
  rw [← map_one P.incl]
  change P.pi (slot P.hN (Neg.incl P.hN 1) i) = 1
  rw [slot_incl, if_pos hi, map_one]

theorem q_ne_zero : (P.q : P.F) ≠ 0 := fun h =>
  P.hqp ((Nat.prime_dvd_prime_iff_eq P.primep.out P.primeq.out).1
    ((ZMod.natCast_eq_zero_iff _ _).1 h)).symm

theorem tS_le (A : Probe P) {c : P.KeyCoins} (hK : c.K2) (a i k) :
    |coeff (P.tz * c.S a i) k| ≤ A.M := by
  have h1 := (sq_coeff_le_nsq _ k).trans (nsq_le_nsqV (fun a => P.tz * c.S a i) a)
  have h2 := hK i
  have h3 := nsqV_nonneg (c.G' i)
  have h4 := nsqV_nonneg fun a => P.tz * c.E a i
  have h5 : (P.CL : ℤ) < P.L * (A.M + 1) := by exact_mod_cast A.hM
  by_contra h
  have h6 : (A.M : ℤ) + 1 ≤ |coeff (P.tz * c.S a i) k| := by omega
  have h7 : ((A.M : ℤ) + 1) ^ 2 ≤ coeff (P.tz * c.S a i) k ^ 2 := by
    rw [← sq_abs (coeff _ _)]; gcongr
  have h8 : (P.CL : ℤ) ^ 2 < (P.L * (A.M + 1)) ^ 2 := by gcongr
  nlinarith [sq_nonneg (P.L : ℤ)]

/-- **The reply is a comparison.** Slot `j`, the first slot of its column, decrypts to a non-zero
value exactly when the constant coefficient of `X^r t S` is at most `i - M`. -/
theorem probe_decrypt (A : Probe P) {c : P.KeyCoins} (hK : c.K2) (j : P.Slot)
    (hj : ((P.slotPos j).2 : ℕ) = 0) (a r) (i : Fin (2 * A.M)) :
    decrypt c.S (probeCt a r A.yc (A.yv i)) j ≠ 0 ↔
      coeff (x ℤ P.N ^ (r : ℕ) * (P.tz * c.S a (P.slotPos j).1.2)) 0 ≤ i - A.M := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := A.ok i
  rw [decrypt, slots_eq, probe_phase]
  set V := (Nat.cast (dec P.q P.dv (A.yv i)) : ℤ)
  set C := (Nat.cast (dec P.q P.du A.yc) : ℤ)
  have V0 : 0 ≤ V := Int.natCast_nonneg _
  have C0 : 0 ≤ C := Int.natCast_nonneg _
  set s := c.S a (P.slotPos j).1.2
  set D := x ℤ P.N ^ (r : ℕ) * (P.tz * s)
  have hD : ∀ k, |coeff D k| ≤ A.M := fun k => by
    have : |sgn ℤ r (k - r)| = 1 := by unfold sgn; split <;> simp
    rw [coeff_x_pow_mul, abs_mul, this, one_mul]; exact tS_le A hK ..
  set X := P.tz * (V • 1 - C • (x ℤ P.N ^ (r : ℕ) * s))
  have hX : ∀ k, coeff X k = V * coeff P.tz k - C * coeff D k := fun k => by
    have : X = V • P.tz - C • D := by simp only [X, D, zsmul_eq_mul]; ring
    rw [this]; simp [coeff_intCast_mul]
  have rest : ∀ k, k ≠ 0 → 2 * |coeff X k| < P.q := fun k hk => by
    have a1 := abs_le.1 (A.hτ k hk); have a2 := abs_le.1 (hD k)
    have : |coeff X k| ≤ V * A.τ + C * A.M := by rw [hX, abs_le]; constructor <;> nlinarith
    omega
  have d0 := abs_le.1 (hD 0)
  have x0 : piSlot (P.slotPos j).2 X = 0 := piSlot_tz_mul ..
  have hq : (P.q : P.Rq) = 0 := by
    rw [← map_natCast (algebraMap (ZMod P.q) P.Rq), ZMod.natCast_self, map_zero]
  by_cases h : coeff D 0 ≤ i - A.M
  · have e : lift (P.red X) = X - (P.q : ℤ) • 1 := lift_eq (by simp [hq]) fun k => by
      have one : coeff (1 : P.Rz) k = if k = 0 then 1 else 0 := by
        simpa using coeff_x_pow (A := ℤ) (0 : Fin P.N) k
      simp only [map_sub, map_zsmul, Pi.sub_apply, Pi.smul_apply, one, smul_eq_mul]
      split_ifs with hk
      · have : |coeff X k - P.q * 1| * 2 < P.q := by
          rw [hX, hk, A.ht₀, ← abs_two, ← abs_mul, abs_lt]; constructor <;> nlinarith
        omega
      · simpa using rest k hk
    rw [e, map_sub, x0, map_zsmul, piSlot_one _ hj]
    simpa [h] using q_ne_zero
  · have e : lift (P.red X) = X := lift_eq rfl fun k => by
      by_cases hk : k = 0
      · have : |coeff X k| * 2 < P.q := by
          rw [hX, hk, A.ht₀, ← abs_two, ← abs_mul, abs_lt]; constructor <;> nlinarith
        omega
      · exact rest k hk
    rw [e, x0]; simpa using h

/-- `t S` in row `a`, from the comparisons `bit a r i`. -/
noncomputable def readTS (M : ℕ) (bit : Fin P.n → Fin P.N → Fin (2 * M) → Bool) (a : Fin P.n) :
    P.Rz :=
  ofCoeff fun k => sgn ℤ (-k) k * (M - (Finset.univ.filter fun i => bit a (-k) i).card)

theorem card_le {M : ℕ} {d : ℤ} (h : |d| ≤ M) :
    ((Finset.univ.filter fun i : Fin (2 * M) => d ≤ i - M).card : ℤ) = M - d := by
  have := abs_le.1 h
  have e : (Finset.univ.filter fun i : Fin (2 * M) => d ≤ i - M).card
      = (Finset.Ico (d + M).toNat (2 * M)).card :=
    Finset.card_bij (fun i _ => i.val) (fun i hi => by have := i.2; simp at hi ⊢; omega)
      (fun _ _ _ _ => Fin.ext) fun b hb => by
        simp at hb; exact ⟨⟨b, hb.2⟩, by simp; omega, rfl⟩
  rw [e, Nat.card_Ico]; omega

theorem readTS_eq (A : Probe P) {c : P.KeyCoins} (hK : c.K2) (j : P.Slot)
    (hj : ((P.slotPos j).2 : ℕ) = 0) (a) :
    readTS A.M (fun a r i => decide (decrypt c.S (probeCt a r A.yc (A.yv i)) j ≠ 0)) a
      = P.tz * c.S a (P.slotPos j).1.2 := by
  ext k
  have hs : |sgn ℤ (-k) k| = 1 := by unfold sgn; split <;> simp
  have e := coeff_x_pow_mul (-k) 0 (P.tz * c.S a (P.slotPos j).1.2)
  rw [zero_sub, neg_neg] at e
  simp only [readTS, coeff_ofCoeff, decide_eq_true_eq, probe_decrypt A hK j hj, e]
  rw [card_le (by rw [abs_mul, hs, one_mul]; exact tS_le A hK ..), sub_sub_cancel, ← mul_assoc,
    ← sq, sgn_sq, one_mul]

/-- The PRF key, from the public matrices and column `i` of `t S`. -/
noncomputable def openKey (K : P.PubMat) (i : Fin P.m) (s : Fin P.s) (ts : Fin P.n → P.Rz)
    (b : P.Blk) : P.F :=
  piSlot s (lift (P.tq * K.V i (b, i) - ∑ a, P.red (ts a) * K.U a (b, i)))

theorem openKey_eq (hq : 2 * P.CL < P.q) {c : P.KeyCoins} (hK : c.K2) (A : P.MatA) (i)
    (s : Fin P.s) (hs : (s : ℕ) = 0) :
    openKey (c.pub A) i s (fun a => P.tz * c.S a i) = c.k := by
  funext b
  have e := red_keyPhase (c := c) (A := A) (w := c.wit) ⟨rfl, rfl⟩ i (b, i)
  have e' : P.red (keyPhase c c.wit i (b, i)) = P.tq * (c.pub A).V i (b, i)
      - ∑ a, P.red (P.tz * c.S a i) * (c.pub A).U a (b, i) := by
    rw [e]; simp [mul_apply, mul_sub, Finset.mul_sum, tq, mul_assoc]
  have hb : nsq (keyPhase c c.wit i (b, i)) ≤ (P.CL : ℤ) ^ 2 := by
    have h1 := nsq_le_nsqV (c.G' i) (b, i)
    have h2 := hK i
    have h4 := nsqV_nonneg fun a => P.tz * c.E a i
    have h5 := nsqV_nonneg fun a => P.tz * c.S a i
    rw [keyPhase_wit]; nlinarith [sq_nonneg (P.L : ℤ)]
  rw [openKey, lift_eq e' fun k => by have := abs_coeff_le hb k; omega, keyPhase, map_add,
    piSlot_tz_mul, zero_add]
  have : c.wit.diag i (b, i) = P.incl (c.wit.kt b) * 1 := by simp [PkWit.diag]
  rw [this, piSlot_incl_mul, piSlot_one _ hs, mul_one]
  exact congrFun (wit_key c) b

/-- **Key recovery from a server that does not check proofs**: whether the symbols of
`n N 2M` fixed ciphertexts are zero determines the PRF key by this formula. -/
theorem recover_key (A : Probe P) {c : P.KeyCoins} (hK : c.K2) (Am : P.MatA) (j : P.Slot)
    (hj : ((P.slotPos j).2 : ℕ) = 0) :
    openKey (c.pub Am) (P.slotPos j).1.2 (P.slotPos j).2 (readTS A.M fun a r i =>
      decide (P.chi (decrypt c.S (probeCt a r A.yc (A.yv i)) j) ≠ 0)) = c.k := by
  simp only [ne_eq, chi_eq_zero_iff]
  rw [funext (readTS_eq A hK j hj)]
  exact openKey_eq A.hCL hK Am _ _ hj

end Sylvanite.Witness
