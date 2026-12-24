import NistP.Inversion.SymbolBlocks

/-!
# The Jacobi symbol's sums on 64-bit words, and other choices of packed starts
-/
namespace NistP.Inversion

theorem getLsbD_xorWords (t : Nat → BitVec 64) (n j : Nat) :
    (xorWords t n).getLsbD j = xorSum (fun i => (t i).getLsbD j) n := by
  induction n with
  | zero => simp [xorWords, xorSum]
  | succ n ih => simp [xorWords, xorSum, ih]

theorem getLsbD_ofInt (x : Int) {j : Nat} (hj : j < 64) :
    (BitVec.ofInt 64 x).getLsbD j = bitOf x j := by
  have hp : (0 : Int) < 2 ^ 64 := by norm_num
  rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, bitOf, Bool.eq_iff_iff, decide_eq_true_eq,
    beq_iff_eq, BitVec.toNat_ofInt]
  have e : x / 2 ^ j = x % 2 ^ 64 / 2 ^ j + 2 * (2 ^ (63 - j) * (x / 2 ^ 64)) := by
    have : (2 : Int) ^ 64 = 2 ^ j * (2 * 2 ^ (63 - j)) := by
      rw [← pow_succ', ← pow_add]; congr 1; omega
    conv_lhs => rw [← Int.emod_add_mul_ediv x (2 ^ 64)]
    rw [← Int.add_mul_ediv_left _ _ (by positivity : (2 : Int) ^ j ≠ 0)]
    congr 2; rw [this]; ring
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg x hp.ne')
  rw [e, Int.add_mul_emod_self_left, show ((2 ^ 64 : Nat) : Int) = 2 ^ 64 by norm_num, hm,
    Int.toNat_natCast]
  norm_cast

theorem encF_bit (t j : Nat) (f : Int) (h : t + j < 64) :
    (encF t f).getLsbD (t + j) = bitOf f (j + 1) := by
  rw [encF, getLsbD_ofInt _ h, bitOf, bitOf, Int.ediv_ediv_of_nonneg (by norm_num),
    show (2 : Int) * 2 ^ (t + j) = 2 ^ t * 2 ^ (j + 1) by ring,
    Int.mul_ediv_mul_of_pos _ _ (by positivity)]

theorem encF_sign (t : Nat) (f : Int) (h : |2 ^ t * f| < 2 ^ 64) :
    (encF t f).getLsbD 63 = isNeg f := by
  have hp : (0 : Int) < 2 ^ t := by positivity
  have : (2 ^ t * f < 0) ↔ f < 0 := by simp [mul_neg_iff, hp, hp.not_gt]
  rw [encF, getLsbD_ofInt _ (by norm_num), bitOf, isNeg, Bool.eq_iff_iff, beq_iff_eq,
    decide_eq_true_eq, ← this]
  rw [abs_lt] at h
  generalize 2 ^ t * f = x at *
  omega

theorem mendLow_low (hi lo : BitVec 64) {j : Nat} (hj : j < 32) :
    (mendLow hi lo).getLsbD j = lo.getLsbD j := by
  simp only [mendLow, BitVec.getLsbD_or, BitVec.getLsbD_and]
  have : ∀ j < 32, (0xffffffff00000000#64).getLsbD j = false ∧
    (0x00000000ffffffff#64).getLsbD j = true := by decide
  simp [this j hj]

theorem mendLow_sign (hi lo : BitVec 64) : (mendLow hi lo).getLsbD 63 = hi.getLsbD 63 := by
  simp only [mendLow, BitVec.getLsbD_or, BitVec.getLsbD_and]
  simp

/-- STATUS: Two accumulators over a group's 64-bit words, the last two mended in their low 32 bits,
give the group's sum in four bits, provided that the packed `f` is odd and the packed numbers, of
size at most `B`, fit the word (`2^t B < 2^64`). -/
theorem wordsSum_groupWords (t : Nat) (ht : t + 1 < 32) (r : Rule) (N : Nat) (w nx : State)
    (ho : w.f % 2 = 1) {B : Int} (hf : |w.f| ≤ B) (hg : |w.g| ≤ B) (hB : 2 ^ t * B < 2 ^ 64) :
    wordsSum t (groupWords t r N w nx) N = groupSum r N w nx := by
  have low : ∀ i j, j ≤ 1 →
      (groupWords t r N w nx i).getLsbD (t + j) = bitOf (mended r N w nx i) (j + 1) := by
    intro i j hj
    unfold groupWords
    split_ifs with c
    · rw [mendLow_low _ _ (by omega), encF_bit _ _ _ (by omega)]
    · rw [encF_bit _ _ _ (by omega), mended, ite_eq_right (by omega), ite_eq_right (by omega)]
  have low0 := fun i => low i 0 (by omega)
  have low1 := fun i => low i 1 (by omega)
  simp only [Nat.add_zero] at low0
  have sg : ∀ i, (groupWords t r N w nx i).getLsbD 63 = isNeg (run r w i).f := by
    intro i
    have hp : (0 : Int) < 2 ^ t := by positivity
    have : |2 ^ t * (run r w i).f| < 2 ^ 64 := by
      rw [abs_mul, abs_of_pos hp]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (run_abs_le r w ho hf hg i).1 hp.le) hB
    unfold groupWords
    split_ifs
    · rw [mendLow_sign, encF_sign _ _ this]
    · exact encF_sign _ _ this
  simp only [wordsSum, getLsbD_xorWords, BitVec.getLsbD_and, BitVec.getLsbD_not, low0, low1, sg,
    groupSum, riseSum, lowTerm, phi, rise, xorSum_xor]
  simp [show t < 64 by omega]

/-- Another packed start: the mark minus the low bits of `-g`.  Code that keeps `f` negated and
packs `g mod 2^N - 2^a` holds, up to the sign of its second word, this start for the negated pair. -/
theorem packedStart_low_neg {N a : Nat} (hN : 1 ≤ N) (ha : 2 * N ≤ a) (s : State)
    (h : s.f % 2 = 1) : PackedStart N s ⟨s.y, s.f % 2 ^ N, 2 ^ a - -s.g % 2 ^ N⟩ := by
  have hp : (0 : Int) < 2 ^ N := by positivity
  have P := packedStart_low hN ha s h
  have f1 := Int.emod_lt_of_pos s.f hp
  have g0 := Int.emod_nonneg (-s.g) hp.ne'
  have g1 := Int.emod_lt_of_pos (-s.g) hp
  refine ⟨⟨rfl, P.cong.2.1, ?_⟩, P.pos, 2 ^ a, 2 ^ N - 1, ?_, ?_, ?_⟩
  · have : s.g - (2 ^ a - -s.g % 2 ^ N) = -(-s.g - -s.g % 2 ^ N) - 2 ^ a := by ring
    simp only [this]
    exact dvd_sub (Int.dvd_self_sub_emod).neg_right (pow_dvd_pow 2 (by omega))
  · simp only; omega
  · simp only [abs_le]; omega
  · have : (2 : Int) ^ N * 2 ^ N ≤ 2 ^ a := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith

/-- Blocks with any choice of packed starts. -/
theorem xorSum_blockSum {r : Rule} {m n : Nat} (hr : r.Subtracts) (hm : 3 ≤ m) (hn : 3 ≤ n)
    (s : State) (h : s.f % 2 = 1) (K : Nat) (wA wB nx : Nat → State)
    (hA : ∀ k < K, PackedStart m (run r s (k * (m + n))) (wA k))
    (hB : ∀ k < K, PackedStart n (run r s (k * (m + n) + m)) (wB k))
    (hx : ∀ k < K, State.Cong 3 (run r s ((k + 1) * (m + n))) (nx k)) :
    xorSum (fun k => blockSum (r.drop (k * (m + n))) m n (wA k) (wB k) (nx k)
      (isNeg (run r s (k * (m + n))).f) (isNeg (run r s ((k + 1) * (m + n))).f)) K =
    symbolSum r s (K * (m + n)) := by
  rw [symbolSum_mul]
  refine xorSum_congr fun k hk => ?_
  have e : run r s ((k + 1) * (m + n)) =
      run (r.drop (k * (m + n))) (run r s (k * (m + n))) (m + n) := by rw [Nat.succ_mul, run_add]
  have x := hx k hk
  have b := hB k hk
  rw [e] at x ⊢
  rw [run_add] at b
  exact blockSum_eq (hr.drop _) (hA k hk) b hm hn (run_odd r s h _) x

/-- STATUS: For a rule that subtracts on an exchange (half-delta, original; not period three)
and a prime `p = 3 mod 4`, steps from `(-p, -x)`, where those from `(p, x)` end with
`f = ±1`: `x` is a square modulo `p` exactly when the sum `T` is odd. -/
theorem isSquare_iff_symbolSum_neg {r : Rule} (hr : r.Subtracts) (p : Nat) [Fact p.Prime]
    (hp : p % 4 = 3) (x : Int) (n : Nat)
    (hu : (run r (start p x) n).f = 1 ∨ (run r (start p x) n).f = -1) :
    IsSquare (x : ZMod p) ↔ symbolSum r (start (-p) (-x)) n = true := by
  have ho : (start p x).f % 2 = 1 := by simp only [start]; omega
  have e := (run_mat_neg r (start p x) ho n).1
  have j := jacobi_of_unit hr (start (-p) (-x)) (by simp only [start]; omega) n (by
    simp only [start] at e hu ⊢; rw [e]; simp only; omega)
  have n1 := jacobi_neg (f := p) (by omega) x
  rw [psi_eq (by omega), decide_eq_true (by simpa using hp)] at n1
  simp only [start, Int.natAbs_neg, Int.natAbs_natCast] at j n1
  have : jacobiSym x p = pm (!symbolSum r (start (-p) (-x)) n) := by
    simp only [start]; rw [n1] at j
    revert j; cases symbolSum r _ n
    all_goals simp only [pm_true, pm_false, Bool.not_true, Bool.not_false]; omega
  simpa using isSquare_iff_of_pm this

/-! ## The multipliers of the variable-time algorithm

It clears several low bits of `g` at once by adding `w f`. -/

/-- `g + w f = 0 mod 64` for `w = f g (f^2 - 2)`, `f` odd. -/
theorem pos_multiplier_six (f g : BitVec 6) (h : f.getLsbD 0 = true) :
    g + f * (f * g * (f * f - 2)) = 0 := by
  revert f g; decide +kernel

/-- `g + w f = 0 mod 16` for `w = -(f + (((f + 1) & 4) << 1)) g`, `f` odd. -/
theorem pos_multiplier_four (f g : BitVec 4) (h : f.getLsbD 0 = true) :
    g + f * (-(f + (((f + 1) &&& 4) <<< 1)) * g) = 0 := by
  revert f g; decide +kernel

/-- STATUS: A batch of positive divsteps can be run on low words: from starts that agree
modulo `2^(S + 2 + k)`, `S` the number of bits shifted out, the same operations are allowed, the
sign changes alike, and the results agree modulo `2^(2 + k)` (62 shifts need 64 bits). -/
theorem posRun_low (l : List PosOp) (k : Nat) (s s' t : PosState) (hj : s.jac = s'.jac)
    (hf : s.f ≡ s'.f [MOD 2 ^ (posShifts l + 2 + k)])
    (hg : s.g ≡ s'.g [MOD 2 ^ (posShifts l + 2 + k)]) (h : posRun l s = some t) :
    ∃ t', posRun l s' = some t' ∧ t.jac = t'.jac ∧
      t.f ≡ t'.f [MOD 2 ^ (2 + k)] ∧ t.g ≡ t'.g [MOD 2 ^ (2 + k)] := by
  have tb : ∀ {a b n j : Nat}, a ≡ b [MOD 2 ^ n] → j < n → a.testBit j = b.testBit j := by
    intro a b n j e hjn
    have := congrArg (fun x => x.testBit j) e
    simpa [Nat.testBit_mod_two_pow, hjn] using this
  induction l generalizing s s' with
  | nil => cases h; exact ⟨s', rfl, hj, by simpa [posShifts] using hf, by simpa [posShifts] using hg⟩
  | cons o l ih =>
    unfold posRun at h ⊢
    split_ifs at h with ok
    rcases o with z | _ | w <;> simp only [posShifts] at hf hg
    · have e : z + posShifts l + 2 + k = z + (posShifts l + 2 + k) := by ring
      have m := hg.of_dvd (pow_dvd_pow 2 (show z ≤ _ by omega))
      have z0 : s.g % 2 ^ z = 0 := by simpa [PosOp.ok] using ok
      have z1 : s'.g % 2 ^ z = 0 := m ▸ z0
      rw [ite_eq_left (by simpa [PosOp.ok] using z1)]
      refine ih ((PosOp.shift z).apply s) _ ?_ (hf.of_dvd (pow_dvd_pow 2 (by omega))) ?_ h
      · simp only [PosOp.apply, hj]
        cases z with
        | zero => simp
        | succ z => rw [tb hf (j := 1) (by omega), tb hf (j := 2) (by omega)]
      · rw [e, pow_add, ← Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero z0),
          ← Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero z1)] at hg
        exact Nat.ModEq.mul_left_cancel' (c := 2 ^ z) (by positivity) hg
    · have m : s.g % 2 ^ 1 = s'.g % 2 ^ 1 := hg.of_dvd (pow_dvd_pow 2 (by omega))
      rw [ite_eq_left (by simp only [PosOp.ok, beq_iff_eq] at ok ⊢; omega)]
      refine ih (PosOp.swap.apply s) _ ?_ hg hf h
      simp only [PosOp.apply, hj]
      rw [tb hf (j := 1) (by omega), tb hg (j := 1) (by omega)]
    · rw [ite_eq_left (by rfl)]
      exact ih ((PosOp.add w).apply s) _ hj hf (hg.add (hf.mul_left w)) h

-- A group of 26 steps with `64 f` in the word.
example : let s := start (2 ^ 127 - 1) 123456789123456789
    let w := (s.low 26).mark 55; let nx := (run halfDelta s 26).low 26
    wordsSum 7 (groupWords 7 halfDelta 26 w nx) 26 = groupSum halfDelta 26 w nx := by
  decide +kernel

end NistP.Inversion
