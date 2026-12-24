import NistP.Inversion.SymbolSigns

/-!
# The Jacobi symbol from packed inner batches of divsteps

An inversion that runs groups of `N` steps on packed words `(f mod 2^N, g mod 2^N + 2^a)` has all
that the symbol needs: the sign of the packed `f` is the reference's sign, its bits 1 and 2 are those
of the true `f` except for the last two words of a group, which are mended from the start of the
next group, and the sign of the whole `f` is read once per update of the long numbers.
A "subtracting rule" is one that subtracts on every exchange (`Rule.Subtracts`): the half-delta rule
and the original one, not the rule of period three.
-/
namespace NistP.Inversion

open scoped NumberTheorySymbols

/-- `w` is a packed start for `N` steps from `s`: it agrees with `s` modulo `2^N`, its `f` is
positive and small, and its `g` is a small number beside a large mark `H`. -/
structure PackedStart (N : Nat) (s w : State) : Prop where
  cong : State.Cong N s w
  pos : 0 < w.f
  big : ∃ H B : Int, w.f ≤ B ∧ |w.g - H| ≤ B ∧ 2 ^ N * B < H

/-- The low `N` bits with a mark `2^a`, `2 N ≤ a`, are a packed start. -/
theorem packedStart_low {N a : Nat} (hN : 1 ≤ N) (ha : 2 * N ≤ a) (s : State) (h : s.f % 2 = 1) :
    PackedStart N s ((s.low N).mark a) := by
  have hp : (0 : Int) < 2 ^ N := by positivity
  have c := s.cong_low N
  have f0 := Int.emod_nonneg s.f hp.ne'
  have f1 := Int.emod_lt_of_pos s.f hp
  have g0 := Int.emod_nonneg s.g hp.ne'
  have g1 := Int.emod_lt_of_pos s.g hp
  refine ⟨⟨rfl, c.2.1, ?_⟩, ?_, 2 ^ a, 2 ^ N - 1, ?_, ?_, ?_⟩
  · have : s.g - ((s.low N).mark a).g = (s.g - (s.low N).g) - 2 ^ a := by
      simp only [State.mark]; ring
    rw [this]; exact dvd_sub c.2.2 (pow_dvd_pow 2 (by omega))
  · have := (c.mono hN).parity.1
    simp only [State.mark, State.low] at this ⊢; omega
  · simp only [State.mark, State.low]; omega
  · simp only [State.mark, State.low, add_sub_cancel_right, abs_le]; omega
  · have : (2 : Int) ^ N * 2 ^ N ≤ 2 ^ a := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith

variable {r : Rule} {N : Nat} {s w nx : State}

theorem PackedStart.mat_eq (P : PackedStart N s w) (h : s.f % 2 = 1) {i : Nat} (hi : i ≤ N) :
    mat r s i = mat r w i :=
  (run_cong r i 0 (P.cong.mono hi) h).2

/-- STATUS: For odd `f`, throughout a group of `N ≥ 1` steps the sign of the packed `f` is the sign of
the reference. -/
theorem PackedStart.isNeg_eq (P : PackedStart N s w) (hN : 1 ≤ N) (h : s.f % 2 = 1) {i : Nat}
    (hi : i ≤ N) : isNeg (run r w i).f = (mat r s i).refNeg := by
  obtain ⟨H, B, a, b, c⟩ := P.big
  have hw : w.f % 2 = 1 := (P.cong.mono hN).parity.1 ▸ h
  have hB : 0 ≤ B := (abs_nonneg _).trans b
  have := (refNeg_eq r w i P.pos a b (H := H) (lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi) hB) c)).2
  rw [sub_add_cancel, (isNeg_fst_run r w hw i).2] at this
  rw [this, P.mat_eq h hi]

/-- STATUS: For a subtracting rule, odd `f` and a group of `N ≥ 3` steps, the mended words agree with
the true `f` modulo 8 at every place of the group. -/
theorem mended_cong (hr : r.Subtracts) (hc : State.Cong N s w) (hN : 3 ≤ N) (h : s.f % 2 = 1)
    (hn : State.Cong 3 (run r s N) nx) {i : Nat} (hi : i ≤ N) :
    (8 : Int) ∣ (run r s i).f - mended r N w nx i := by
  obtain ⟨-, n1, n2⟩ := hn
  norm_num at n1 n2
  unfold mended
  split_ifs with e1 e2 e3
  · rw [e1]; exact n1
  all_goals try
    subst e2
    have c := (run_cong r i 1 hc h).1
    have p := c.parity.2
    have q := c.1
    have st := step_cases (r i) (run r s i) (run_odd r s h i)
    rw [← run_succ, hr i] at st
    simp only [State.swaps, sign, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq,
      Bool.false_eq_true, ite_false] at e3 st
    omega
  · cases i with
    | zero => simpa using (hc.mono hN).2.1
    | succ j => simpa using run_cong_f r j 2 (hc.mono (by omega)) h

theorem lowTerm_congr {f f' x x' : Int} (h : (8 : Int) ∣ f - x) (h' : (8 : Int) ∣ f' - x') :
    lowTerm f f' = lowTerm x x' := by
  unfold lowTerm phi
  simp only [bitOf_one, bitOf_two]
  rw [show f % 4 = x % 4 by omega, show f' % 4 = x' % 4 by omega, show f' % 8 = x' % 8 by omega]

/-- The low terms of the true run. -/
def lowSum (r : Rule) (s : State) (n : Nat) : Bool :=
  xorSum (fun i => lowTerm (run r s i).f (run r s (i + 1)).f) n

theorem symbolSum_eq (r : Rule) (s : State) (n : Nat) :
    symbolSum r s n = (lowSum r s n ^^ riseSum (fun i => isNeg (run r s i).f) n) :=
  xorSum_xor _ _ n

theorem lowSum_add (r : Rule) (s : State) (m n : Nat) :
    lowSum r s (m + n) = (lowSum r s m ^^ lowSum (r.drop m) (run r s m) n) := by
  unfold lowSum; rw [xorSum_add]; simp only [← run_add, Nat.add_assoc]

theorem symbolSum_add (r : Rule) (s : State) (m n : Nat) :
    symbolSum r s (m + n) = (symbolSum r s m ^^ symbolSum (r.drop m) (run r s m) n) := by
  unfold symbolSum; rw [xorSum_add]; simp only [← run_add, Nat.add_assoc]

/-- A group's sum is the true low terms plus the reference's sign terms. -/
theorem groupSum_eq (hr : r.Subtracts) (P : PackedStart N s w) (hN : 3 ≤ N) (h : s.f % 2 = 1)
    (hn : State.Cong 3 (run r s N) nx) :
    groupSum r N w nx = (lowSum r s N ^^ refSum r s N) := by
  unfold groupSum lowSum refSum
  rw [riseSum_congr fun i hi => P.isNeg_eq (by omega) h hi]
  congr 1
  exact xorSum_congr fun i hi => (lowTerm_congr (mended_cong hr P.cong hN h hn (by omega))
    (mended_cong hr P.cong hN h hn (by omega))).symm

/-- STATUS: For a subtracting rule and odd `f`,
the exponent of a pass of one group (`N ≥ 3` steps) is computed from the packed words,
three low bits of the next start, and the signs of the whole `f` before and after. -/
theorem passSum_eq (hr : r.Subtracts) (P : PackedStart N s w) (hN : 3 ≤ N) (h : s.f % 2 = 1)
    (hn : State.Cong 3 (run r s N) nx) :
    passSum r N w nx (isNeg s.f) (isNeg (run r s N).f) = symbolSum r s N := by
  rw [passSum, groupSum_eq hr P hN h hn, P.isNeg_eq (by omega) h le_rfl, symbolSum_eq,
    riseSum_run hr s h, Bool.xor_assoc]

/-- STATUS: For a subtracting rule and odd `f`, with groups of at least 3 steps,
the exponent of a block of two groups is computed from the packed words of both, the
entry `v` of the block's matrix, three low bits of the next start, and the signs of the whole `f`
before and after the block (not between the groups). -/
theorem blockSum_eq {m n : Nat} {wA wB : State} (hr : r.Subtracts) (PA : PackedStart m s wA)
    (PB : PackedStart n (run r s m) wB) (hm : 3 ≤ m) (hn : 3 ≤ n) (h : s.f % 2 = 1)
    (hx : State.Cong 3 (run r s (m + n)) nx) :
    blockSum r m n wA wB nx (isNeg s.f) (isNeg (run r s (m + n)).f) = symbolSum r s (m + n) := by
  have h' := run_odd r s h m
  simp only [blockSum]
  rw [groupSum_eq hr PA hm h (PB.cong.mono hn),
    groupSum_eq (hr.drop m) PB hn h' (by rwa [← run_add]),
    PA.isNeg_eq (by omega) h le_rfl, PB.isNeg_eq (by omega) h' le_rfl,
    ← PA.mat_eq h le_rfl, ← PB.mat_eq h' le_rfl, ← mat_add, ← refNeg_eq_isNeg_v r s h,
    symbolSum_eq, riseSum_run hr s h, refSum_add hr, lowSum_add]
  generalize lowSum r s m = a; generalize lowSum _ _ n = b
  generalize refSum r s m = c; generalize refSum _ _ n = d
  generalize turn (mat r s m).refNeg _ _ = e; generalize turn _ _ _ = f
  revert a b c d e f; decide

theorem symbolSum_mul (r : Rule) (s : State) (L K : Nat) :
    symbolSum r s (K * L) =
      xorSum (fun k => symbolSum (r.drop (k * L)) (run r s (k * L)) L) K := by
  induction K with
  | zero => simp [symbolSum, xorSum]
  | succ K ih => rw [Nat.succ_mul, symbolSum_add, ih]; rfl

/-- `K` passes of one group each. -/
theorem passesSum_eq {a : Nat} (hr : r.Subtracts) (hN : 3 ≤ N) (ha : 2 * N ≤ a)
    (h : s.f % 2 = 1) (K : Nat) : passesSum r N a s K = symbolSum r s (K * N) := by
  rw [symbolSum_mul]
  refine xorSum_congr fun k _ => ?_
  have hk := run_odd r s h (k * N)
  simp only [Nat.succ_mul, run_add]
  exact passSum_eq (hr.drop _) (packedStart_low (by omega) ha _ hk) hN hk
    ((State.cong_low N _).mono hN)

/-- `K` blocks of two groups each. -/
theorem blocksSum_eq {m n a : Nat} (hr : r.Subtracts) (hm : 3 ≤ m) (hn : 3 ≤ n)
    (ham : 2 * m ≤ a) (han : 2 * n ≤ a) (h : s.f % 2 = 1) (K : Nat) :
    blocksSum r m n a s K = symbolSum r s (K * (m + n)) := by
  rw [symbolSum_mul]
  refine xorSum_congr fun k _ => ?_
  have hk := run_odd r s h (k * (m + n))
  simp only [Nat.succ_mul, blockAt]
  rw [run_add r s (k * (m + n)) (m + n)]
  exact blockSum_eq (hr.drop _) (packedStart_low (by omega) ham _ hk)
    (packedStart_low (by omega) han _ (run_odd _ _ hk m)) hm hn hk
    ((State.cong_low m _).mono hm)

/-- STATUS: For a subtracting rule, an odd prime `p`, `N ≥ 3` and the mark `2^a` with `a ≥ 2 N`, and
`K` passes of `N` packed steps from `(p, x)` that end with
`f = ±1`: `x` is a square modulo `p` exactly when the sum over the passes is even.  The low bits at the ends of
a pass and the signs of `f` are those of the long numbers. -/
theorem isSquare_iff_passesSum {a : Nat} (hr : r.Subtracts) (hN : 3 ≤ N) (ha : 2 * N ≤ a)
    (p : Nat) [Fact p.Prime] (hp : p % 2 = 1) (x : Int) (K : Nat)
    (hu : (run r (start p x) (K * N)).f = 1 ∨ (run r (start p x) (K * N)).f = -1) :
    IsSquare (x : ZMod p) ↔ passesSum r N a (start p x) K = false := by
  rw [passesSum_eq hr hN ha (by simp only [start]; omega)]
  exact isSquare_iff_symbolSum hr p hp x _ hu

/-- STATUS: For a subtracting rule, an odd prime `p`, groups of `m, n ≥ 3` steps and the mark `2^a`
with `a ≥ 2 m, 2 n`, and `K` blocks of two packed groups from `(p, x)` that end with
`f = ±1`: `x` is a square modulo `p` exactly when the sum over the blocks is even.  The low bits at the start of
each group and the signs of `f` between blocks are those of the long numbers. -/
theorem isSquare_iff_blocksSum {m n a : Nat} (hr : r.Subtracts) (hm : 3 ≤ m) (hn : 3 ≤ n)
    (ham : 2 * m ≤ a) (han : 2 * n ≤ a) (p : Nat) [Fact p.Prime] (hp : p % 2 = 1) (x : Int)
    (K : Nat)
    (hu : (run r (start p x) (K * (m + n))).f = 1 ∨ (run r (start p x) (K * (m + n))).f = -1) :
    IsSquare (x : ZMod p) ↔ blocksSum r m n a (start p x) K = false := by
  rw [blocksSum_eq hr hm hn ham han (by simp only [start]; omega)]
  exact isSquare_iff_symbolSum hr p hp x _ hu

/-! ## Blocks whose result is negated -/

theorem negRun_odd (r : Rule) (L : Nat) (h : s.f % 2 = 1) (k : Nat) :
    (negRun r L s k).f % 2 = 1 := by
  induction k with
  | zero => exact h
  | succ k ih =>
    have := run_odd (r.drop (k * L)) _ ih L
    simp only [negRun, State.neg]; omega

/-- The negating run is the plain run up to the sign `(-1)^k`. -/
theorem negRun_eq (r : Rule) (L : Nat) (h : s.f % 2 = 1) (k : Nat) :
    negRun r L s k = if k % 2 = 0 then run r s (k * L) else (run r s (k * L)).neg := by
  induction k with
  | zero => simp [negRun]
  | succ k ih =>
    rw [negRun, ih, Nat.succ_mul, run_add]
    rcases Nat.mod_two_eq_zero_or_one k with e | e
    · simp [e, show (k + 1) % 2 = 1 by omega]
    · have := (run_mat_neg (r.drop (k * L)) _ (run_odd r s h (k * L)) L).1
      simp [e, show (k + 1) % 2 = 0 by omega, State.neg, this]

/-- STATUS: For a subtracting rule, odd `f`, groups of `m, n ≥ 3` steps and `a ≥ 2 m, 2 n`:
when every block's result is negated, the symbol of the start is `(-1)^T` times the
symbol of the last state, `T` the sum of the blocks and of the sign and bit 1 of `f` at each later
start. -/
theorem jacobi_negBlocks {m n a : Nat} (hr : r.Subtracts) (hm : 3 ≤ m) (hn : 3 ≤ n)
    (ham : 2 * m ≤ a) (han : 2 * n ≤ a) (h : s.f % 2 = 1) (K : Nat) :
    J(s.g | s.f.natAbs) = pm (negBlocksSum r m n a s K) *
      J((negRun r (m + n) s K).g | (negRun r (m + n) s K).f.natAbs) := by
  induction K with
  | zero => simp [negBlocksSum, xorSum, negRun]
  | succ K ih =>
    have hk := negRun_odd r (m + n) h K
    have hk' := negRun_odd r (m + n) h (K + 1)
    set r' := r.drop (K * (m + n))
    set W := negRun r (m + n) s K
    set W' := negRun r (m + n) s (K + 1)
    have eW : run r' W (m + n) = W'.neg := by
      show _ = (run r' W (m + n)).neg.neg
      simp [State.neg]
    have hx : State.Cong 3 (run r' W (m + n)) (W'.low m).neg := by
      obtain ⟨c1, c2, c3⟩ := (W'.cong_low m).mono hm
      rw [eW]
      refine ⟨c1, ?_, ?_⟩ <;> simp only [State.neg] <;> omega
    have b := blockSum_eq (hr.drop (K * (m + n))) (packedStart_low (by omega) ham W hk)
      (packedStart_low (a := a) (by omega) han _ (run_odd r' W hk m)) hm hn hk hx
    have sg : isNeg (run r' W (m + n)).f = !isNeg W'.f := by
      rw [eW, Bool.eq_iff_iff]; simp [State.neg, isNeg]; omega
    rw [sg] at b
    rw [ih, jacobi_run (hr.drop (K * (m + n))) W hk (m + n), ← b, eW]
    simp only [State.neg, Int.natAbs_neg]
    rw [jacobi_neg hk', ← mul_assoc, ← mul_assoc, ← pm_xor, ← pm_xor, Bool.xor_assoc]
    rfl

/-- STATUS: For a subtracting rule, groups of `m, n ≥ 3` steps, `a ≥ 2 m, 2 n`, and
a prime `p = 3 mod 4`, negating blocks from `(-p, -x)`, where the plain steps from
`(p, x)` end with `f = ±1`: `x` is a square modulo `p` exactly when the sum is odd. -/
theorem isSquare_iff_negBlocksSum {m n a : Nat} (hr : r.Subtracts) (hm : 3 ≤ m) (hn : 3 ≤ n)
    (ham : 2 * m ≤ a) (han : 2 * n ≤ a) (p : Nat) [Fact p.Prime] (hp : p % 4 = 3) (x : Int)
    (K : Nat)
    (hu : (run r (start p x) (K * (m + n))).f = 1 ∨ (run r (start p x) (K * (m + n))).f = -1) :
    IsSquare (x : ZMod p) ↔ negBlocksSum r m n a (start (-p) (-x)) K = true := by
  have ho : (start p x).f % 2 = 1 := by simp only [start]; omega
  have ho' : (start (-p) (-x)).f % 2 = 1 := by simp only [start]; omega
  have j := jacobi_negBlocks hr hm hn ham han ho' K
  have e : run r (start (-p) (-x)) (K * (m + n)) = (run r (start p x) (K * (m + n))).neg :=
    (run_mat_neg r (start p x) ho _).1
  have u : (negRun r (m + n) (start (-p) (-x)) K).f.natAbs = 1 := by
    rw [negRun_eq r _ ho', e]; split_ifs <;> simp only [State.neg] <;> omega
  rw [u, jacobiSym.one_right, mul_one] at j
  have n1 := jacobi_neg (f := p) (by omega) x
  rw [psi_eq (by omega), decide_eq_true (by simpa using hp)] at n1
  simp only [start, Int.natAbs_neg, Int.natAbs_natCast] at j n1
  have : J(x | p) = pm (!negBlocksSum r m n a (start (-p) (-x)) K) := by
    simp only [start]; rw [n1] at j
    revert j; cases negBlocksSum r m n a _ K
    all_goals simp only [pm_true, pm_false, Bool.not_true, Bool.not_false]; omega
  simpa using isSquare_iff_of_pm this

-- Modulo the prime 1019 (3 mod 4), in groups of 4 and 3 steps: 4 is a square, 2 is not.
example : (run halfDelta (start 1019 4) 28).f.natAbs = 1 ∧ (run halfDelta (start 1019 2) 28).f.natAbs = 1 ∧
    passesSum halfDelta 4 8 (start 1019 4) 7 = false ∧ passesSum halfDelta 4 8 (start 1019 2) 7 = true ∧
    blocksSum halfDelta 4 3 8 (start 1019 4) 4 = false ∧ blocksSum halfDelta 4 3 8 (start 1019 2) 4 = true ∧
    negBlocksSum halfDelta 4 3 8 (start (-1019) (-4)) 4 = true ∧
    negBlocksSum halfDelta 4 3 8 (start (-1019) (-2)) 4 = false := by decide +kernel

end NistP.Inversion
