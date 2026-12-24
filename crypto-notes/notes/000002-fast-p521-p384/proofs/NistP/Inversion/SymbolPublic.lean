import NistP.Inversion.SymbolBlocks
import NistP.Inversion.CountThree
import NistP.Spec.P384
import NistP.Spec.P521

/-!
# The Jacobi symbol under any rule, in particular the rule of period three

An exchange that adds, `(f, g) ↦ (g, (g + f)/2)`, has negative determinant.  It changes the exponent of a
step by bit 1 and the sign of the new `f`, and it reverses the orientation of a pair of vectors.  With these
exchanges counted modulo 2, the formula of `Symbol.lean` and the lemmas of `SymbolSigns.lean` and `SymbolBlocks.lean` hold for
every rule.
-/
namespace NistP.Inversion

open scoped NumberTheorySymbols

/-- Is step `i` an exchange that adds? -/
def plusAt (r : Rule) (s : State) (i : Nat) : Bool := (run r s i).swaps && (r i).swapAdd

/-- The parity of the number of such exchanges among the first `n` steps. -/
def plusSum (r : Rule) (s : State) (n : Nat) : Bool := xorSum (plusAt r s) n

/-- The parity of the number of steps at which the bit `a` goes from 0 to 1, plus the number of
exchanges that add and leave it at 1. -/
def signSum (r : Rule) (s : State) (a : Nat → Bool) (n : Nat) : Bool :=
  xorSum (fun i => rise (a i) (a (i + 1)) ^^ (plusAt r s i && a (i + 1))) n

/-- The part of the exponent for `n` steps that is read from low bits. -/
def lowSumAny (r : Rule) (s : State) (n : Nat) : Bool :=
  xorSum (fun i => lowTerm (run r s i).f (run r s (i + 1)).f ^^
    (plusAt r s i && bitOf (run r s (i + 1)).f 1)) n

/-- STATUS: One divstep of any kind (`f` odd) changes the Jacobi symbol by the sign of `jacobi_step`, and an
exchange that adds changes it further by `(-1 / |f'|)`. -/
theorem jacobi_step_any (k : Kind) (s : State) (h : s.f % 2 = 1) :
    J(s.g | s.f.natAbs) =
      pm (stepTerm s.f (step k s).f ^^ ((s.swaps && k.swapAdd) && psi (step k s).f)) *
        J((step k s).g | (step k s).f.natAbs) := by
  cases hk : k.swapAdd
  · simpa using jacobi_step k hk s h
  · let k' : Kind := { k with swapAdd := false }
    by_cases hs : s.swaps = true
    · have a : s.g % 2 = 1 ∧ 0 ≤ s.y := by
        simp only [State.swaps, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hs; omega
      have b : (step k s).f = s.g := by simp [step, a.1, a.2]
      have c : 2 * (step k s).g = s.g + s.f := by simp [step, a.1, a.2, hk, sign]; omega
      have b' : (step k' s).f = s.g := by simp [step, a.1, a.2]
      have c' : 2 * (step k' s).g = s.g - s.f := by simp [step, a.1, a.2, k', sign]; omega
      have e : J((step k' s).g | s.g.natAbs) = J(-(step k s).g | s.g.natAbs) := by
        apply jacobiSym.mod_left'
        exact Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd (by
          rw [show (step k' s).g - -(step k s).g = s.g by omega]; exact Int.natAbs_dvd.2 dvd_rfl))
      rw [jacobi_step k' rfl s h, b, b', e, jacobi_neg a.1, hs, pm_xor, mul_assoc]; simp
    · have e : step k' s = step k s := by
        simp only [State.swaps, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hs
        unfold step; split_ifs with p q
        · rfl
        · exact absurd ⟨p, q⟩ hs
        · rfl
      rw [jacobi_step k' rfl s h, e]; simp [hs]

/-- STATUS: For every rule and odd `f`: if `f = ±1` after `n` steps, the Jacobi symbol `(g / |f|)` of the
inputs is `-1` to the power of the low terms plus the sign terms of `f`. -/
theorem jacobi_of_unit_any (r : Rule) (s : State) (h : s.f % 2 = 1) (n : Nat)
    (hu : (run r s n).f = 1 ∨ (run r s n).f = -1) :
    J(s.g | s.f.natAbs) = pm (lowSumAny r s n ^^ signSum r s (fun i => isNeg (run r s i).f) n) := by
  have key : ∀ n, J(s.g | s.f.natAbs) =
      pm (lowSumAny r s n ^^ signSum r s (fun i => isNeg (run r s i).f) n) *
        J((run r s n).g | (run r s n).f.natAbs) := by
    intro n
    induction n with
    | zero => simp [lowSumAny, signSum, xorSum, run]
    | succ n ih =>
      rw [ih, jacobi_step_any (r n) _ (run_odd r s h n), ← mul_assoc, ← pm_xor]
      congr 2
      simp only [lowSumAny, signSum, xorSum, stepTerm, psi, plusAt, run]
      generalize xorSum _ n = a; generalize xorSum _ n = b
      generalize lowTerm _ _ = c; generalize rise _ _ = d
      generalize ((run r s n).swaps && (r n).swapAdd) = p
      generalize bitOf _ 1 = e; generalize isNeg _ = f
      revert a b c d p e f; decide
  rw [key n, show (run r s n).f.natAbs = 1 by omega, jacobiSym.one_right, mul_one]

/-- The determinant is `±2^n`, negative when the number of exchanges that add is odd. -/
theorem mat_det_any (r : Rule) (s : State) (n : Nat) :
    (mat r s n).det = pm (plusSum r s n) * 2 ^ n := by
  induction n with
  | zero => simp [Mat.det, Mat.one, plusSum, xorSum, mat]
  | succ n ih =>
    rw [mat_succ, Mat.det_mul, ih, pow_succ']
    simp only [plusSum, xorSum, pm_xor, plusAt, State.swaps]
    rcases stepMat_cases (r n) (run r s n) with ⟨a, e⟩ | ⟨a, b, e⟩ | ⟨a, b, e⟩
    · simp [e, Mat.det, a]; ring
    · cases hk : (r n).swapAdd <;> simp [e, Mat.det, a, b, hk, sign] <;> ring
    · simp [e, Mat.det, a, b.not_ge]; ring

private theorem quarter_turn {x y x' y' : Int} (hx : x ≠ 0) (hy : y ≠ 0) (hx' : x' ≠ 0)
    (hy' : y' ≠ 0) (hd : x' * y - x * y' ≠ 0) (p : Bool) :
    ((rise (isNeg x) (isNeg y) ^^ (p && isNeg y)) ^^ (rise (isNeg x') (isNeg y') ^^ (p && isNeg y'))) =
      (turn (decide (0 < x' * y - x * y')) (isNeg x) (isNeg x') ^^
        turn (decide (0 < x' * y - x * y') ^^ p) (isNeg y) (isNeg y')) := by
  unfold isNeg
  generalize hD : x' * y - x * y' = D at hd ⊢
  rcases lt_or_gt_of_ne hx with a | a <;> rcases lt_or_gt_of_ne hy with b | b <;>
    rcases lt_or_gt_of_ne hx' with c | c <;> rcases lt_or_gt_of_ne hy' with d | d <;>
    rcases lt_or_gt_of_ne hd with e | e <;>
    first
    | (cases p <;>
        simp [rise, turn, a, b, c, d, e, a.not_gt, b.not_gt, c.not_gt, d.not_gt, e.not_gt]; done)
    | (exfalso; nlinarith)

private theorem isNeg_two_mul (x : Int) : isNeg (2 * x) = isNeg x := by
  unfold isNeg; rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]; omega

private theorem pos_pm (p : Bool) (n : Nat) {D : Int} (hD : D ≠ 0) :
    pm p * 2 ^ n * D ≠ 0 ∧ decide (0 < pm p * 2 ^ n * D) = (decide (0 < D) ^^ p) := by
  have hp : (0 : Int) < 2 ^ n := by positivity
  generalize (2 : Int) ^ n = P at hp
  rcases lt_or_gt_of_ne hD with c | c <;> cases p
  · have : P * D < 0 := by nlinarith
    simp [this.ne, this.not_gt, c.not_gt, hp.ne', hD]
  · have : P * D < 0 := by nlinarith
    simp [this, c.not_gt, hp.ne', hD]
  · have : 0 < P * D := by nlinarith
    simp [this, c, hp.ne', hD]
  · have : 0 < P * D := by nlinarith
    simp [this.le, this.not_gt, c, hp.ne', hD]

/-- STATUS: Two independent vectors whose first components never vanish go through the same `n` steps of
any rule; their sign terms differ by terms that depend only on the signs at the two ends, on the
orientation of the pair and on the parity of the exchanges that add. -/
theorem signSum_two_vectors (r : Rule) (s : State) (n : Nat) (x y x' y' : Int)
    (hd : x' * y - x * y' ≠ 0)
    (h : ∀ i ≤ n, (mat r s i).fst x y ≠ 0) (h' : ∀ i ≤ n, (mat r s i).fst x' y' ≠ 0) :
    (signSum r s (fun i => isNeg ((mat r s i).fst x y)) n ^^
      signSum r s (fun i => isNeg ((mat r s i).fst x' y')) n) =
    (turn (decide (0 < x' * y - x * y')) (isNeg x) (isNeg x') ^^
      turn (decide (0 < x' * y - x * y') ^^ plusSum r s n)
        (isNeg ((mat r s n).fst x y)) (isNeg ((mat r s n).fst x' y'))) := by
  induction n with
  | zero => simp [signSum, plusSum, xorSum, Mat.fst, Mat.one, mat]
  | succ n ih =>
    have ih := ih (fun i hi => h i (by omega)) (fun i hi => h' i (by omega))
    have key : ((rise (isNeg ((mat r s n).fst x y)) (isNeg ((mat r s (n + 1)).fst x y)) ^^
          (plusAt r s n && isNeg ((mat r s (n + 1)).fst x y))) ^^
        (rise (isNeg ((mat r s n).fst x' y')) (isNeg ((mat r s (n + 1)).fst x' y')) ^^
          (plusAt r s n && isNeg ((mat r s (n + 1)).fst x' y')))) =
        (turn (decide (0 < x' * y - x * y') ^^ plusSum r s n)
          (isNeg ((mat r s n).fst x y)) (isNeg ((mat r s n).fst x' y')) ^^
        turn ((decide (0 < x' * y - x * y') ^^ plusSum r s n) ^^ plusAt r s n)
          (isNeg ((mat r s (n + 1)).fst x y)) (isNeg ((mat r s (n + 1)).fst x' y'))) := by
      have a := h (n + 1) le_rfl
      have a' := h' (n + 1) le_rfl
      rw [mat_succ, Mat.fst_mul] at a a' ⊢
      rw [Mat.fst_mul]
      have dd : (mat r s n).fst x' y' * (mat r s n).snd x y -
          (mat r s n).fst x y * (mat r s n).snd x' y' =
          pm (plusSum r s n) * 2 ^ n * (x' * y - x * y') := by
        rw [← mat_det_any r s n]; simp only [Mat.fst, Mat.snd, Mat.det]; ring
      have b := h n (by omega)
      have b' := h' n (by omega)
      obtain ⟨o1, o2⟩ := pos_pm (plusSum r s n) n hd
      rw [← o2, ← dd]; rw [← dd] at o1
      generalize (mat r s n).fst x y = X at *
      generalize (mat r s n).snd x y = Y at *
      generalize (mat r s n).fst x' y' = X' at *
      generalize (mat r s n).snd x' y' = Y' at *
      rcases stepMat_cases (r n) (run r s n) with ⟨c, e⟩ | ⟨-, -, e⟩ | ⟨-, c, e⟩ <;>
        simp only [e, Mat.fst, zero_mul, add_zero, zero_add, isNeg_two_mul] at a a' ⊢
      · simp [rise, plusAt, State.swaps, c]
      · exact quarter_turn b (y := Y) (by omega) b' (y' := Y') (by omega) o1 _
      · simp [rise, plusAt, State.swaps, c.not_ge]
    have e : plusSum r s (n + 1) = (plusSum r s n ^^ plusAt r s n) := rfl
    rw [e, ← Bool.xor_assoc]
    simp only [signSum, xorSum] at ih ⊢
    revert ih key
    generalize xorSum _ n = p; generalize xorSum _ n = q
    generalize (rise _ _ ^^ _) = p'; generalize (rise _ _ ^^ _) = q'
    generalize turn _ (isNeg x) _ = t0
    generalize turn _ (isNeg ((mat r s n).fst x y)) _ = t1
    generalize turn _ _ _ = t2
    revert p q p' q' t0 t1 t2; decide

/-- The sign terms of the reference `(h, 1)` over `n` steps. -/
def refSignSum (r : Rule) (s : State) (n : Nat) : Bool := signSum r s (fun i => (mat r s i).refNeg) n

private theorem signSum_congr (r : Rule) (s : State) {a a' : Nat → Bool} {n : Nat}
    (h : ∀ i ≤ n, a i = a' i) : signSum r s a n = signSum r s a' n :=
  xorSum_congr fun i hi => by rw [h i (by omega), h (i + 1) (by omega)]

/-- Any vector whose first component never vanishes, against the reference. -/
theorem signSum_vector (r : Rule) (s : State) (n : Nat) (x y : Int)
    (h : ∀ i ≤ n, (mat r s i).fst x y ≠ 0) :
    signSum r s (fun i => isNeg ((mat r s i).fst x y)) n =
      (refSignSum r s n ^^
        turn (isNeg x ^^ plusSum r s n) (isNeg ((mat r s n).fst x y)) (mat r s n).refNeg) := by
  have hx : x ≠ 0 := by simpa [Mat.fst, Mat.one, mat] using h 0 (by omega)
  set H : Int := 2 ^ n + |y| + 1 with hH
  have hy := abs_nonneg y
  have ref : ∀ i ≤ n, (mat r s i).fst 1 (0 + H) ≠ 0 ∧
      isNeg ((mat r s i).fst 1 (0 + H)) = (mat r s i).refNeg := fun i hi =>
    refNeg_eq r s i (B := 1) one_pos le_rfl (by simp) (by
      have : (2 : Int) ^ i ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hi
      omega)
  have hp : (0 : Int) < 2 ^ n := by positivity
  have y1 := le_abs_self y
  have y2 := neg_abs_le y
  have hd : (1 * y - x * (0 + H) ≠ 0) ∧ decide (0 < 1 * y - x * (0 + H)) = isNeg x := by
    rcases lt_or_gt_of_ne hx with c | c
    · have : 0 < 1 * y - x * (0 + H) := by nlinarith
      exact ⟨this.ne', by simp only [this, isNeg, c]⟩
    · have : 1 * y - x * (0 + H) < 0 := by nlinarith
      exact ⟨this.ne, by simp only [this.not_gt, isNeg, c.not_gt]⟩
  have := signSum_two_vectors r s n x y 1 (0 + H) hd.1 h (fun i hi => (ref i hi).1)
  rw [hd.2, signSum_congr r s (a' := fun i => (mat r s i).refNeg) (fun i hi => (ref i hi).2),
    (ref n le_rfl).2] at this
  unfold refSignSum
  revert this
  generalize signSum r s (fun i => isNeg ((mat r s i).fst x y)) n = p
  generalize signSum r s _ n = q
  generalize turn (isNeg x ^^ plusSum r s n) (isNeg ((mat r s n).fst x y)) _ = t
  have : turn (isNeg x) (isNeg x) (isNeg 1) = false := by simp [turn]
  rw [this]
  revert p q t; decide

/-- STATUS: For every rule and odd `f`, the sign terms of `f` over `n` steps are those of the reference
plus `(b + c)(b + a + m)`, where `a`, `b` are the signs of `f` before and after, `c` is the reference's sign
after the steps and `m` is the number of exchanges that add. -/
theorem signSum_run (r : Rule) (s : State) (h : s.f % 2 = 1) (n : Nat) :
    signSum r s (fun i => isNeg (run r s i).f) n =
      (refSignSum r s n ^^
        turn (isNeg s.f ^^ plusSum r s n) (isNeg (run r s n).f) (mat r s n).refNeg) := by
  rw [← (isNeg_fst_run r s h n).2, ← signSum_vector r s n s.f s.g
    (fun i _ => (isNeg_fst_run r s h i).1)]
  exact signSum_congr r s fun i _ => (isNeg_fst_run r s h i).2.symm

/-- STATUS: For every rule, the reference's sign terms over two consecutive groups are those of the two
groups, each with the reference started afresh, plus `(c + c_B)(c + c_A + m_B)`. -/
theorem refSignSum_add (r : Rule) (s : State) (m n : Nat) :
    refSignSum r s (m + n) = (refSignSum r s m ^^ refSignSum (r.drop m) (run r s m) n ^^
      turn ((mat r s m).refNeg ^^ plusSum (r.drop m) (run r s m) n) (mat r s (m + n)).refNeg
        (mat (r.drop m) (run r s m) n).refNeg) := by
  set H : Int := 2 ^ (m + n) + 1 with hH
  have ref : ∀ i ≤ m + n, (mat r s i).fst 1 (0 + H) ≠ 0 ∧
      isNeg ((mat r s i).fst 1 (0 + H)) = (mat r s i).refNeg := fun i hi =>
    refNeg_eq r s i (B := 1) one_pos le_rfl (by simp) (by
      have : (2 : Int) ^ i ≤ 2 ^ (m + n) := pow_le_pow_right₀ (by norm_num) hi
      omega)
  have e : ∀ i, (mat (r.drop m) (run r s m) i).fst ((mat r s m).fst 1 (0 + H))
      ((mat r s m).snd 1 (0 + H)) = (mat r s (m + i)).fst 1 (0 + H) := fun i => by
    rw [mat_add, Mat.fst_mul]
  have := signSum_vector (r.drop m) (run r s m) n ((mat r s m).fst 1 (0 + H))
    ((mat r s m).snd 1 (0 + H)) (fun i hi => by rw [e]; exact (ref _ (by omega)).1)
  simp only [e] at this
  rw [(ref m (by omega)).2, (ref (m + n) le_rfl).2,
    signSum_congr _ _ (a' := fun i => (mat r s (m + i)).refNeg)
      (fun i hi => (ref _ (by omega)).2)] at this
  have p : ∀ i, plusAt (r.drop m) (run r s m) i = plusAt r s (m + i) := fun i => by
    simp only [plusAt, run_add, Rule.drop]
  conv_lhs => unfold refSignSum signSum
  rw [xorSum_add, Bool.xor_assoc, ← this]
  simp only [signSum, refSignSum, p]; rfl

/-! ## Blocks of two packed groups -/

/-- As `mended`, with the sign of the last exchange: `f = ±(2 g' - f')`. -/
def mendedAny (r : Rule) (N : Nat) (w nx : State) (i : Nat) : Int :=
  if i = N then nx.f
  else if i + 1 = N then
    (if (run r w i).swaps then sign (r i).swapAdd * (2 * nx.g - nx.f) else nx.f)
  else (run r w i).f

/-- A group's sum, from the packed run `w` and the next start `nx` alone. -/
def groupSumAny (r : Rule) (N : Nat) (w nx : State) : Bool :=
  xorSum (fun i => lowTerm (mendedAny r N w nx i) (mendedAny r N w nx (i + 1)) ^^
      (plusAt r w i && bitOf (mendedAny r N w nx (i + 1)) 1)) N
    ^^ signSum r w (fun i => isNeg (run r w i).f) N

/-- As `blockSum`, with the parities of the exchanges that add in the two groups. -/
def blockSumAny (r : Rule) (m n : Nat) (wA wB nx : State) (a b : Bool) : Bool :=
  let c := isNeg ((mat (r.drop m) wB n).mul (mat r wA m)).v
  let pA := plusSum r wA m
  let pB := plusSum (r.drop m) wB n
  groupSumAny r m wA wB ^^ groupSumAny (r.drop m) n wB nx
    ^^ turn (isNeg (run r wA m).f ^^ pB) c (isNeg (run (r.drop m) wB n).f) ^^ turn (a ^^ (pA ^^ pB)) b c

/-- The sum over `K` blocks of `m + n` steps, each from low bits and the signs of `f` at its two ends. -/
def blocksSumAny (r : Rule) (m n a : Nat) (s : State) (K : Nat) : Bool :=
  xorSum (fun k =>
    let r' := r.drop (k * (m + n))
    let W := run r s (k * (m + n))
    let W' := run r s ((k + 1) * (m + n))
    blockSumAny r' m n ((W.low m).mark a) (((run r' W m).low n).mark a) (W'.low m)
      (isNeg W.f) (isNeg W'.f)) K

/-- The exponent for `n` steps of the true run. -/
def symbolSumAny (r : Rule) (s : State) (n : Nat) : Bool :=
  lowSumAny r s n ^^ signSum r s (fun i => isNeg (run r s i).f) n

variable {r : Rule} {N : Nat} {s w nx : State}

private theorem plusAt_drop (r : Rule) (s : State) (m i : Nat) :
    plusAt (r.drop m) (run r s m) i = plusAt r s (m + i) := by
  simp only [plusAt, run_add, Rule.drop]

private theorem plusAt_cong (hc : State.Cong N s w) (h : s.f % 2 = 1) {i : Nat} (hi : i < N) :
    plusAt r w i = plusAt r s i := by
  have c := (run_cong r i 1 (hc.mono (by omega)) h).1
  simp only [plusAt, State.swaps, c.parity.2, c.1]

theorem mendedAny_cong (hc : State.Cong N s w) (hN : 3 ≤ N) (h : s.f % 2 = 1)
    (hn : State.Cong 3 (run r s N) nx) {i : Nat} (hi : i ≤ N) :
    (8 : Int) ∣ (run r s i).f - mendedAny r N w nx i := by
  obtain ⟨-, n1, n2⟩ := hn
  norm_num at n1 n2
  unfold mendedAny
  split_ifs with e1 e2 e3
  · rw [e1]; exact n1
  all_goals try
    subst e2
    have c := (run_cong r i 1 hc h).1
    have p := c.parity.2
    have q := c.1
    have st := step_cases (r i) (run r s i) (run_odd r s h i)
    rw [← run_succ] at st
    simp only [State.swaps, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at e3
    rcases sign_cases (r i).swapAdd with e | e <;> rcases sign_cases (r i).keepAdd with e' | e' <;>
      rw [e, e'] at st <;> (try rw [e]) <;> omega
  · cases i with
    | zero => simpa using (hc.mono hN).2.1
    | succ j => simpa using run_cong_f r j 2 (hc.mono (by omega)) h

theorem groupSumAny_eq (P : PackedStart N s w) (hN : 3 ≤ N) (h : s.f % 2 = 1)
    (hn : State.Cong 3 (run r s N) nx) :
    groupSumAny r N w nx = (lowSumAny r s N ^^ refSignSum r s N) := by
  unfold groupSumAny lowSumAny refSignSum signSum
  congr 1
  · refine xorSum_congr fun i hi => ?_
    have a := mendedAny_cong P.cong hN h hn (i := i) (by omega)
    have b := mendedAny_cong P.cong hN h hn (i := i + 1) (by omega)
    rw [← lowTerm_congr a b, plusAt_cong P.cong h hi, bitOf_one, bitOf_one,
      show mendedAny r N w nx (i + 1) % 4 = (run r s (i + 1)).f % 4 by omega]
  · refine xorSum_congr fun i hi => ?_
    simp only [plusAt_cong P.cong h hi, P.isNeg_eq (by omega) h hi.le, P.isNeg_eq (by omega) h hi]

theorem blockSumAny_eq {m n : Nat} {wA wB : State} (PA : PackedStart m s wA)
    (PB : PackedStart n (run r s m) wB) (hm : 3 ≤ m) (hn : 3 ≤ n) (h : s.f % 2 = 1)
    (hx : State.Cong 3 (run r s (m + n)) nx) :
    blockSumAny r m n wA wB nx (isNeg s.f) (isNeg (run r s (m + n)).f) = symbolSumAny r s (m + n) := by
  have h' := run_odd r s h m
  have pA : plusSum r wA m = plusSum r s m := xorSum_congr fun i hi => plusAt_cong PA.cong h hi
  have pB : plusSum (r.drop m) wB n = plusSum (r.drop m) (run r s m) n :=
    xorSum_congr fun i hi => plusAt_cong PB.cong h' hi
  have pp : plusSum r s (m + n) = (plusSum r s m ^^ plusSum (r.drop m) (run r s m) n) := by
    unfold plusSum; rw [xorSum_add]; simp only [← plusAt_drop]
  have ll : lowSumAny r s (m + n) = (lowSumAny r s m ^^ lowSumAny (r.drop m) (run r s m) n) := by
    unfold lowSumAny; rw [xorSum_add]; simp only [plusAt_drop, ← run_add, Nat.add_assoc]
  simp only [blockSumAny]
  rw [groupSumAny_eq PA hm h (PB.cong.mono hn), groupSumAny_eq PB hn h' (by rwa [← run_add]),
    PA.isNeg_eq (by omega) h le_rfl, PB.isNeg_eq (by omega) h' le_rfl,
    ← PA.mat_eq h le_rfl, ← PB.mat_eq h' le_rfl, ← mat_add, ← refNeg_eq_isNeg_v r s h, pA, pB,
    symbolSumAny, signSum_run r s h, refSignSum_add, ll, pp]
  generalize lowSumAny r s m = a; generalize lowSumAny _ _ n = b
  generalize refSignSum r s m = c; generalize refSignSum _ _ n = d
  generalize turn ((mat r s m).refNeg ^^ _) _ _ = e; generalize turn _ _ _ = f
  revert a b c d e f; decide

theorem blocksSumAny_eq {m n a : Nat} (hm : 3 ≤ m) (hn : 3 ≤ n) (ham : 2 * m ≤ a) (han : 2 * n ≤ a)
    (h : s.f % 2 = 1) (K : Nat) : blocksSumAny r m n a s K = symbolSumAny r s (K * (m + n)) := by
  have add : ∀ i j, symbolSumAny r s (i + j) =
      (symbolSumAny r s i ^^ symbolSumAny (r.drop i) (run r s i) j) := fun i j => by
    unfold symbolSumAny lowSumAny signSum
    rw [← xorSum_xor, ← xorSum_xor, ← xorSum_xor, xorSum_add]
    simp only [plusAt_drop, ← run_add, Nat.add_assoc]
  induction K with
  | zero => simp [blocksSumAny, symbolSumAny, lowSumAny, signSum, xorSum]
  | succ K ih =>
    have hk := run_odd r s h (K * (m + n))
    rw [Nat.succ_mul, add, ← ih]
    conv_lhs => unfold blocksSumAny xorSum
    congr 1
    simp only [Nat.succ_mul]
    rw [run_add r s (K * (m + n)) (m + n)]
    exact blockSumAny_eq (packedStart_low (by omega) ham _ hk)
      (packedStart_low (by omega) han _ (run_odd _ _ hk m)) hm hn hk ((State.cong_low m _).mono hm)

/-- STATUS: For every rule, an odd prime `p`, groups of `m, n ≥ 3` steps and the mark `2^a` with
`a ≥ 2 m, 2 n`, and `K` blocks of two packed groups from `(p, x)` that end with `f = ±1`: `x` is a square
modulo `p` exactly when the sum over the blocks is even. The low bits at the start of each group and the signs of `f` between
blocks are those of the long numbers. -/
theorem isSquare_iff_blocksSumAny {m n a : Nat} (r : Rule) (hm : 3 ≤ m) (hn : 3 ≤ n)
    (ham : 2 * m ≤ a) (han : 2 * n ≤ a) (p : Nat) [Fact p.Prime] (hp : p % 2 = 1) (x : Int) (K : Nat)
    (hu : (run r (start p x) (K * (m + n))).f = 1 ∨ (run r (start p x) (K * (m + n))).f = -1) :
    IsSquare (x : ZMod p) ↔ blocksSumAny r m n a (start p x) K = false := by
  have ho : (start p x).f % 2 = 1 := by simp only [start]; omega
  rw [blocksSumAny_eq hm hn ham han ho]
  exact isSquare_iff_of_pm (by simpa [start, symbolSumAny] using jacobi_of_unit_any r (start p x) ho _ hu)

set_option exponentiation.threshold 600

private theorem gcd_one (p : Nat) [hp : Fact p.Prime] {x : Nat} (h0 : 0 < x) (hx : x < p) :
    Int.gcd (p : Int) x = 1 := by
  simpa using (Nat.coprime_of_lt_prime h0.ne' hx hp.out)

/-- STATUS: P-384, `0 < x < p`, rule of period three: with `K (m + n) ≥ 1014` (for example 20 blocks of
26 + 25), groups of `m, n ≥ 3` steps and the mark `2^a` with `a ≥ 2 m, 2 n`, `x` is a square modulo `p` exactly when the sum
over the blocks is even. The low bits at the start of each group and the signs of `f` between blocks are those of the long numbers. -/
theorem isSquare_384_three {m n a K : Nat} (hm : 3 ≤ m) (hn : 3 ≤ n) (ham : 2 * m ≤ a)
    (han : 2 * n ≤ a) (hK : 1014 ≤ K * (m + n)) {x : Nat} (h0 : 0 < x) (hx : x < P384.p) :
    IsSquare (x : P384.F) ↔ blocksSumAny periodThree m n a (start P384.p x) K = false := by
  have ho : P384.p % 2 = 1 := by have := P384.p_mod_four; omega
  simpa using isSquare_iff_blocksSumAny periodThree hm hn ham han P384.p ho x K
    (periodThree_384_unit (.of_le (by omega) (by omega) (by omega)
      (by exact_mod_cast P384.p_upper.le)) (gcd_one _ h0 hx) hK)

/-- STATUS: P-521, `0 < x < p`, rule of period three: the same with `K (m + n) ≥ 1377` (for example 27
blocks of 26 + 25). -/
theorem isSquare_521_three {m n a K : Nat} (hm : 3 ≤ m) (hn : 3 ≤ n) (ham : 2 * m ≤ a)
    (han : 2 * n ≤ a) (hK : 1377 ≤ K * (m + n)) {x : Nat} (h0 : 0 < x) (hx : x < P521.p) :
    IsSquare (x : P521.F) ↔ blocksSumAny periodThree m n a (start P521.p x) K = false := by
  have ho : P521.p % 2 = 1 := by have := P521.p_mod_four; omega
  simpa using isSquare_iff_blocksSumAny periodThree hm hn ham han P521.p ho x K
    (periodThree_521_unit (.of_le (by omega) (by omega) (by omega)
      (by exact_mod_cast P521.p_upper.le)) (gcd_one _ h0 hx) hK)

end NistP.Inversion
