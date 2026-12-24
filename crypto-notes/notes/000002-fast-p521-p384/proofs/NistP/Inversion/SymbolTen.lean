import NistP.Inversion.SymbolInstances
import NistP.Inversion.PackedSteps

/-!
# The quadratic symbol from the registers of the ten-instruction step

The words that `tenStep` leaves in its register `A` are saved and combined by exclusive or.
-/
namespace NistP.Inversion

/-- The register `A` after `i` ten-instruction steps from the packed start `w`. -/
def tenWord (w : State) (i : Nat) : Word :=
  (Nat.repeat tenStep i ⟨word (64 * w.f), word (128 * w.g), word w.y⟩).a

/-- The saved words of a group, the last two mended in their low halves. -/
def tenWords (N : Nat) (w nx : State) (i : Nat) : Word :=
  if N ≤ i + 1 then mendLow (tenWord w i) (encF 7 (mended halfDelta N w nx i)) else tenWord w i

/-- The sum of a block from the saved words, the sign `c` of the entry `v` of its matrix and the signs of `f`. -/
def tenBlock (m n : Nat) (wA wB nx : State) (a b : Bool) : Bool :=
  let c := isNeg ((mat halfDelta wB n).mul (mat halfDelta wA m)).v
  wordsSum 7 (tenWords m wA wB) m ^^ wordsSum 7 (tenWords n wB nx) n
    ^^ turn (tenWord wA m).msb c (tenWord wB n).msb ^^ turn a b c

/-- The sum over `K` blocks.  The starts of the groups and the signs of `f` between blocks are those of the long numbers. -/
def tenBlocks (m n : Nat) (s : State) (K : Nat) : Bool :=
  xorSum (fun k =>
    let W := run halfDelta s (k * (m + n))
    let W' := run halfDelta s ((k + 1) * (m + n))
    tenBlock m n ((W.low m).mark 55) (((run halfDelta W m).low n).mark 55) (W'.low m) (isNeg W.f) (isNeg W'.f)) K

theorem tenWord_eq {w : State} (hs : w.Fits (2 ^ 56)) {i : Nat} (hy : |w.y| + i ≤ 2 ^ 62) :
    tenWord w i = encF 7 (run halfDelta w i).f := by
  have := (ten_run (w := ⟨word (64 * w.f), word (128 * w.g), word w.y⟩) ⟨⟨rfl, .inl rfl⟩, rfl⟩ hs i hy).1.1
  rw [tenWord, this, encF, word]; congr 1; omega

theorem marked_small {s : State} (ho : s.f % 2 = 1) {N : Nat} (h0 : 1 ≤ N) (hN : N ≤ 26) :
    let w := (s.low N).mark 55
    w.f % 2 = 1 ∧ |w.f| ≤ 2 ^ 56 - 1 ∧ |w.g| ≤ 2 ^ 56 - 1 := by
  have p : (0 : Int) < 2 ^ N := by positivity
  have q : (2 : Int) ^ N ≤ 2 ^ 26 := pow_le_pow_right₀ (by norm_num) hN
  have a := Int.emod_nonneg s.f p.ne'; have b := Int.emod_lt_of_pos s.f p
  have c := Int.emod_nonneg s.g p.ne'; have d := Int.emod_lt_of_pos s.g p
  have e : s.f % 2 ^ N % 2 = s.f % 2 := Int.emod_emod_of_dvd _ (dvd_pow_self 2 (by omega))
  simp only [State.mark, State.low, abs_le]
  omega

theorem tenGroup {w nx : State} {N : Nat} (h : w.f % 2 = 1 ∧ |w.f| ≤ 2 ^ 56 - 1 ∧ |w.g| ≤ 2 ^ 56 - 1)
    (hy : |w.y| + N ≤ 2 ^ 62) :
    wordsSum 7 (tenWords N w nx) N = groupSum halfDelta N w nx ∧ (tenWord w N).msb = isNeg (run halfDelta w N).f := by
  have hs : w.Fits (2 ^ 56) := by
    obtain ⟨a, b, c⟩ := h; rw [abs_le] at b c; exact ⟨a, by omega, by omega, by omega, by omega⟩
  have e : ∀ i ≤ N, tenWords N w nx i = groupWords 7 halfDelta N w nx i := fun i hi => by
    simp only [tenWords, groupWords, tenWord_eq hs (i := i) (by omega)]
  constructor
  · rw [← wordsSum_groupWords 7 (by norm_num) halfDelta N w nx h.1 h.2.1 h.2.2 (by norm_num)]
    have x : ∀ (t u : Nat → Word) (k : Nat), (∀ i < k, t i = u i) → xorWords t k = xorWords u k := by
      intro t u k hk
      induction k with
      | zero => rfl
      | succ k ih => rw [xorWords, xorWords, ih fun i hi => hk i (by omega), hk k (by omega)]
    simp only [wordsSum]
    rw [x (fun i => tenWords N w nx (i + 1)) (fun i => groupWords 7 halfDelta N w nx (i + 1)) N fun i hi => e _ hi,
      x (fun i => tenWords N w nx (i + 1) &&& ~~~tenWords N w nx i)
        (fun i => groupWords 7 halfDelta N w nx (i + 1) &&& ~~~groupWords 7 halfDelta N w nx i) N
        fun i hi => by rw [e _ hi, e _ hi.le]]
  · have b := (run_abs_le halfDelta w h.1 h.2.1 h.2.2 N).1
    rw [abs_le] at b
    rw [tenWord_eq hs hy, encF, show BitVec.ofInt 64 (2 ^ 7 * (run halfDelta w N).f / 2) = word (64 * (run halfDelta w N).f) by
      rw [word]; congr 1; omega, msb_word, isNeg]
    simp only [decide_eq_decide]; omega

theorem tenBlocks_eq {m n K : Nat} (hm : 1 ≤ m ∧ m ≤ 26) (hn : 1 ≤ n ∧ n ≤ 26) (hK : K ≤ 2 ^ 40) {f g : Int} (ho : f % 2 = 1) :
    tenBlocks m n (start f g) K = blocksSum halfDelta m n 55 (start f g) K := by
  refine xorSum_congr fun k hk => ?_
  have y1 := run_y_abs_le halfDelta (start f g) (k * (m + n))
  have o1 := run_odd halfDelta (start f g) ho (k * (m + n))
  have y2 := run_y_abs_le halfDelta (run halfDelta (start f g) (k * (m + n))) m
  have o2 := run_odd halfDelta _ o1 m
  have kb : k * (m + n) ≤ 2 ^ 40 * 52 := Nat.mul_le_mul (by omega) (by omega)
  have y0 : |(start f g).y| = 0 := rfl
  obtain ⟨a1, a2⟩ := tenGroup (N := m) (nx := ((run halfDelta (run halfDelta (start f g) (k * (m + n))) m).low n).mark 55)
    (marked_small o1 hm.1 hm.2) (by show |(run halfDelta (start f g) (k * (m + n))).y| + _ ≤ _; omega)
  obtain ⟨b1, b2⟩ := tenGroup (N := n) (nx := (run halfDelta (start f g) ((k + 1) * (m + n))).low m)
    (marked_small o2 hn.1 hn.2) (by show |(run halfDelta (run halfDelta (start f g) (k * (m + n))) m).y| + _ ≤ _; omega)
  simp only [tenBlock, a1, a2, b1, b2]
  rfl

/-- STATUS: P-384, `0 < x < p`: `x` is a square exactly when the sum from the words saved in 17 blocks of 26 + 26
ten-instruction steps is even; the starts of the groups and the signs of `f` between blocks are those of the long numbers.
The mended low halves of the last words and the sign of an entry of each block's matrix are not read from the registers:
they are computed over the integers from the starts of the groups. -/
theorem isSquare_384_words {x : Nat} (h0 : 0 < x) (hx : x < P384.p) :
    IsSquare (x : P384.F) ↔ tenBlocks 26 26 (start P384.p x) 17 = false := by
  rw [tenBlocks_eq (by norm_num) (by norm_num) (by norm_num) (by have := P384.p_mod_four; omega)]
  exact isSquare_384 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h0 hx

/-- STATUS: P-521: the same with 24 blocks of 25 + 25 steps. -/
theorem isSquare_521_words {x : Nat} (h0 : 0 < x) (hx : x < P521.p) :
    IsSquare (x : P521.F) ↔ tenBlocks 25 25 (start P521.p x) 24 = false := by
  rw [tenBlocks_eq (by norm_num) (by norm_num) (by norm_num) (by have := P521.p_mod_four; omega)]
  exact isSquare_521 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h0 hx

end NistP.Inversion
