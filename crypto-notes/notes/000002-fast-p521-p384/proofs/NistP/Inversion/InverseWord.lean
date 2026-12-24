import NistP.Inversion.InverseLag
import NistP.Inversion.InverseWordDefs
import NistP.Inversion.PackedSteps

/-!
# A packed group with `f` negated, on 64-bit words

`halvedGroup` computes the matrix of `N ≤ 30` half-delta steps, the counter, and the low bits of
the next group.  Two such groups make a pass of the portable inversion.
-/
namespace NistP.Inversion

theorem word_congr_dvd {a b : Int} (h : (2 : Int) ^ 64 ∣ a - b) : word a = word b :=
  word_congr (Int.emod_eq_zero_of_dvd h)

theorem word_dvd (a : Int) : (2 : Int) ^ 64 ∣ (word a).toNat - a := by
  rw [word_toNat]; exact Int.dvd_emod_sub_self

theorem dvd_word {a c : Int} {k : Nat} (hk : k ≤ 64) (h : (2 : Int) ^ k ∣ a - c) :
    (2 : Int) ^ k ∣ (word a).toNat - c := by
  convert ((pow_dvd_pow 2 hk).trans (word_dvd a)).add h using 1; ring

theorem word_shl (a : Int) (n : Nat) : word a <<< n = word (a * 2 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [BitVec.shiftLeft_add, ih, word_shl_one]; congr 1; ring

theorem word_two : (2 : Word) = word 2 := rfl
theorem word_three : (3 : Word) = word 3 := rfl

theorem word_and_low (a : Int) {n : Nat} (hn : n ≤ 64) :
    word a &&& word (2 ^ n - 1) = word (a % 2 ^ n) := by
  apply BitVec.eq_of_toNat_eq
  have hp : (0 : Int) < 2 ^ n := by positivity
  have hle : (2 : Int) ^ n ≤ 2 ^ 64 := pow_le_pow_right₀ (by norm_num) hn
  have e1 : (word (2 ^ n - 1)).toNat = 2 ^ n - 1 := by
    have := word_toNat (2 ^ n - 1)
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at this
    have h : ((2 ^ n : Nat) : Int) = 2 ^ n := by push_cast; rfl
    omega
  rw [BitVec.toNat_and, e1, Nat.and_two_pow_sub_one_eq_mod]
  zify
  rw [word_toNat, word_toNat, Int.emod_emod_of_dvd _ (pow_dvd_pow 2 hn),
    Int.emod_eq_of_lt (a := a % 2 ^ n) (Int.emod_nonneg _ hp.ne')
      (lt_of_lt_of_le (Int.emod_lt_of_pos _ hp) hle)]

/-- Sign extension finds the number of 32 signed bits in the residue class. -/
theorem sx32_word {a x : Int} (h : (2 : Int) ^ 32 ∣ a - x) (h1 : -2 ^ 31 ≤ x) (h2 : x < 2 ^ 31) :
    sx32 (word a) = word x := by
  rw [sx32, word_shl, word_congr (b := x * 2 ^ 32) (by omega), sar_word (by omega) (by omega)]
  congr 1; omega

/-- A logical shift of a word that is right modulo `2^(n+k)` is right modulo `2^k`. -/
theorem shr_dvd {w : Word} {a : Int} {n k : Nat} (h : (2 : Int) ^ (n + k) ∣ w.toNat - a) :
    (2 : Int) ^ k ∣ ((w >>> n).toNat : Int) - a / 2 ^ n := by
  obtain ⟨c, hc⟩ := h
  have hp : (2 : Int) ^ n ≠ 0 := by positivity
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  push_cast
  rw [show (w.toNat : Int) = a + 2 ^ n * (2 ^ k * c) by linear_combination hc,
    Int.add_mul_ediv_left _ _ hp]
  simp

theorem newton_inv {f w : Int} {k : Nat} (h : (2 : Int) ^ k ∣ w * f - 1) :
    (2 : Int) ^ (2 * k) ∣ w * (2 - f * w) * f - 1 := by
  rw [show w * (2 - f * w) * f - 1 = -((w * f - 1) * (w * f - 1)) by ring, two_mul, pow_add]
  exact (mul_dvd_mul h h).neg_right

theorem inv5 {a : Int} (ha : a % 2 = 1) :
    (2 : Int) ^ 5 ∣ ((3 * word a ^^^ 2).toNat : Int) * a - 1 := by
  have h1 : (3 * word a ^^^ 2).toNat % 2 ^ 5 = (3 * word a).toNat % 2 ^ 5 ^^^ 2 := by
    rw [BitVec.toNat_xor, Nat.xor_mod_two_pow]; rfl
  have h2 := word_toNat (3 * a)
  rw [word_three, word_mul] at *
  generalize (word (3 * a) ^^^ 2).toNat = i at *
  generalize (word (3 * a)).toNat = t at *
  have key : ∀ b < 32, b % 2 = 1 → ((3 * b) % 2 ^ 5 ^^^ 2) * b % 32 = 1 := by decide
  obtain ⟨b, hb⟩ : ∃ b : Nat, a % 32 = b := ⟨(a % 32).toNat, by omega⟩
  have := key b (by omega) (by omega)
  rw [show 3 * b % 2 ^ 5 = t % 2 ^ 5 by omega, ← h1] at this
  have h3 : ((i : Int) % 32 * (a % 32)) % 32 = 1 := by rw [hb]; exact_mod_cast this
  rw [← Int.mul_emod] at h3
  omega

/-- STATUS: For an odd word `f`, `inv40 f` is the inverse of `f` modulo `2^40`. -/
theorem inv40_word {a : Int} (ha : a % 2 = 1) :
    ∃ w : Int, inv40 (word a) = word w ∧ (2 : Int) ^ 40 ∣ w * a - 1 := by
  refine ⟨_, ?_, newton_inv (newton_inv (newton_inv (inv5 ha)))⟩
  unfold inv40
  generalize 3 * word a ^^^ 2 = i
  simp only [← word_mul, ← word_sub, word_of_toNat, ← word_two]

theorem Mat.RowsLe.conj {T : Mat} {B : Int} (h : T.RowsLe B) : T.conj.RowsLe B := by
  simpa [Mat.RowsLe, Mat.conj] using h

theorem Mat.conj_mul (A B : Mat) : (A.mul B).conj = A.conj.mul B.conj := by
  simp only [Mat.mul, Mat.conj, Mat.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- What the words at a group's end hold, for the state `t` after the group and its matrix `T`:
the matrix for `(-f, g)`, the low `N` bits, and the numbers modulo `2^k`. -/
structure GroupEnd.Holds (o : GroupEnd) (N k : Nat) (T : Mat) (t : State) : Prop where
  u : o.u = word T.conj.u
  v : o.v = word T.conj.v
  q : o.q = word T.conj.q
  r : o.r = word T.conj.r
  f0 : o.f0 = word (-t.f % 2 ^ N)
  g0 : o.g0 = word (t.g % 2 ^ N)
  f : (2 : Int) ^ k ∣ o.f.toNat - -t.f
  g : (2 : Int) ^ k ∣ o.g.toNat - t.g

/-- The state whose registers start the group: the low bits of `(-f, g)`, with the mark. -/
def State.halvedPacked (N : Nat) (s : State) : State :=
  ⟨s.y, -(-s.f % 2 ^ N), s.g % 2 ^ N + 2 ^ (N + 1) * 2 ^ N⟩

theorem emod_eq_of_dvd_sub {a b n : Int} (h : n ∣ a - b) : a % n = b % n :=
  (Int.emod_eq_emod_iff_emod_sub_eq_zero).2 (Int.emod_eq_zero_of_dvd h)

theorem low_facts {N : Nat} (h1 : 1 ≤ N) (a : Int) :
    0 ≤ a % 2 ^ N ∧ a % 2 ^ N < 2 ^ N ∧ a % 2 ^ N % 2 = a % 2 := by
  have hp : (0 : Int) < 2 ^ N := by positivity
  exact ⟨Int.emod_nonneg _ hp.ne', Int.emod_lt_of_pos _ hp,
    Int.emod_emod_of_dvd _ (dvd_pow_self 2 (by omega))⟩

theorem halvedInit_eq {N : Nat} (h1 : 1 ≤ N) (h30 : N ≤ 30) (s : State) (ho : s.f % 2 = 1) :
    halvedInit N (word (-s.f % 2 ^ N)) (word (s.g % 2 ^ N)) (word (-(s.y + 1))) =
      halvedRegs (s.halvedPacked N) ∧ (s.halvedPacked N).Fits (2 ^ 63) := by
  obtain ⟨a0, a1, ao⟩ := low_facts h1 (-s.f)
  obtain ⟨b0, b1, -⟩ := low_facts h1 s.g
  have p1 : (2 : Int) ^ N ≤ 2 ^ 30 := pow_le_pow_right₀ (by norm_num) h30
  have p2 : (2 : Int) ^ (N + 1) * 2 ^ N ≤ 2 ^ 61 := by
    rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have p3 : (0 : Int) < 2 ^ (N + 1) * 2 ^ N := by positivity
  refine ⟨?_, by simp only [State.Fits, State.halvedPacked]; omega⟩
  simp only [halvedInit, halvedRegs, State.halvedPacked, word_shr_one, word_add, Regs.mk.injEq,
    and_true]
  exact ⟨by congr 1; omega, by congr 2; ring⟩

/-- The end of a group, from the registers of the packed state after `N` steps of any rule. -/
theorem halvedFinish_holds (r : Rule) {N k : Nat} (h1 : 1 ≤ N) (h30 : N ≤ 30) (hk : N ≤ k)
    (hk' : k ≤ 64) (s : State) (ho : s.f % 2 = 1) {fh gh : Word}
    (hf : (2 : Int) ^ k ∣ fh.toNat - -s.f / 2 ^ N) (hg : (2 : Int) ^ k ∣ gh.toNat - s.g / 2 ^ N) :
    (halvedFinish N (halvedRegs (run r (s.halvedPacked N) N)).a
      (halvedRegs (run r (s.halvedPacked N) N)).g (inv40 (word (-s.f % 2 ^ N)))
      (word (s.g % 2 ^ N) * inv40 (word (-s.f % 2 ^ N))) fh gh).Holds N k (mat r s N)
      (run r s N) ∧ (run r (s.halvedPacked N) N).y = (run r s N).y := by
  obtain ⟨a0, a1, ao⟩ := low_facts h1 (-s.f)
  obtain ⟨b0, b1, -⟩ := low_facts h1 s.g
  have ea := Int.mul_ediv_add_emod (-s.f) (2 ^ N)
  have eb := Int.mul_ediv_add_emod s.g (2 ^ N)
  set a := -s.f % 2 ^ N
  set b := s.g % 2 ^ N
  set F := -s.f / 2 ^ N
  set G := s.g / 2 ^ N
  -- the run on the low bits alone
  set s0 : State := ⟨s.y, -a, b⟩ with hs0
  have o0 : s0.f % 2 = 1 := by simp only [hs0]; omega
  have es : s = ⟨s0.y, s0.f + -F * 2 ^ N, s0.g + G * 2 ^ N⟩ := by
    cases s; simp only [hs0, State.mk.injEq, true_and] at *; constructor <;> linarith
  have em : mat r s N = mat r s0 N := by
    rw [es]; simpa using (run_add_high r s0 o0 N 0 (-F) G).2
  have er := run_split r s0 o0 N (-F) G
  rw [← es] at er
  have ep : run r (s.halvedPacked N) N = _ := run_packed r s0 o0 N (2 ^ (N + 1))
  obtain ⟨w, hw, hw'⟩ := inv40_word (a := a) (by omega)
  have hw0 : (2 : Int) ^ 40 ∣ w * s0.f + 1 := by
    have := hw'.neg_right; convert this using 1; simp only [hs0]; ring
  obtain ⟨c1, c2⟩ := first_column_dvd r s0 o0 N 32 ((pow_dvd_pow 2 (by norm_num)).trans hw0)
  have hj := joint r s0 o0 (le_refl N) (-F) G (w := w) (γ := gh.toNat - b * w * fh.toNat)
    ((pow_dvd_pow 2 (by omega)).trans hw0) (by
      refine (pow_dvd_pow 2 hk).trans ?_
      convert hg.sub (hf.mul_left (b * w)) using 1; simp only [hs0]; ring)
  rw [← es] at hj
  obtain ⟨z1, z2⟩ := run_abs_le r s0 o0 (B := 2 ^ N - 1) (by rw [abs_le]; simp only [hs0]; omega)
    (by rw [abs_le]; simp only [hs0]; omega) N
  have z3 := run_odd r s0 o0 N
  obtain ⟨n1, n2⟩ := mat_rowsLe r s0 N
  refine ⟨?_, by rw [ep, er]⟩
  rw [ep, em, hw, ← word_of_toNat fh, ← word_of_toNat gh]
  generalize mat r s0 N = T at *
  generalize run r s0 N = t at *
  generalize (fh.toNat : Int) = x at *
  generalize (gh.toNat : Int) = y at *
  obtain ⟨H, hH⟩ : ∃ H : Int, H = 2 ^ (N - 1) := ⟨_, rfl⟩
  have pH : (2 : Int) ^ N = 2 * H := by rw [hH, ← pow_succ']; congr 1; omega
  have pH' : (2 : Int) ^ (N + 1) = 4 * H := by rw [pow_succ, pH]; ring
  have p1 : (2 : Int) ^ N ≤ 2 ^ 30 := pow_le_pow_right₀ (by norm_num) h30
  have u1 := abs_le.1 (le_refl |T.u|); have q1 := abs_le.1 (le_refl |T.q|)
  have v0 := abs_nonneg T.v; have r0 := abs_nonneg T.r
  have u0 := abs_nonneg T.u; have q0 := abs_nonneg T.q
  have H0 : 0 < H := by rw [hH]; positivity
  have v1 : |H * T.v| ≤ 2 ^ 59 := by rw [abs_mul, abs_of_pos H0]; nlinarith
  have r1 : |H * T.r| ≤ 2 ^ 59 := by rw [abs_mul, abs_of_pos H0]; nlinarith
  rw [abs_le] at z1 z2 v1 r1
  have ex : (-(t.f + 2 ^ (N + 1) * T.v) - 1) / 2 = (-t.f - 1) / 2 + 2 ^ N * -T.v := by
    rw [pH', pH, show 4 * H * T.v = 4 * (H * T.v) by ring, show 2 * H * -T.v = -2 * (H * T.v) by ring]
    omega
  have ev : sar (word ((-t.f - 1) / 2 + 2 ^ N * -T.v) + word (2 ^ (N - 1))) N = word (-T.v) := by
    have e : (2 : Int) ^ N * -T.v = -2 * (H * T.v) := by rw [pH]; ring
    rw [word_add, sar_word (by omega) (by omega), field_high (by omega) (by omega)]
  have er' : sar (word (t.g + 2 ^ (N + 1) * T.r) + word (2 ^ N)) (N + 1) = word T.r := by
    have e : (2 : Int) ^ (N + 1) * T.r = 4 * (H * T.r) := by rw [pH']; ring
    rw [word_add, sar_word (by omega) (by omega), field_high (by omega) (by omega)]
  have ef : 2 * word ((-t.f - 1) / 2 + 2 ^ N * -T.v) + 1 - word (-T.v) <<< (N + 1) = word (-t.f) := by
    rw [word_two, word_mul, word_add_one, word_shl, word_sub]; congr 1
    have : 2 * ((-t.f - 1) / 2) = -t.f - 1 := by omega
    linear_combination this
  have eg : word (t.g + 2 ^ (N + 1) * T.r) - word T.r <<< (N + 1) = word t.g := by
    rw [word_shl, word_sub]; congr 1; ring
  have eu : sx32 (word (-t.f) * word w <<< N - word (-T.v) * (word b * word w)) = word T.u := by
    simp only [word_shl, word_mul, word_sub]
    exact sx32_word (by convert c1 using 1; simp only [hs0]; ring) (by omega) (by omega)
  have eq : sx32 (word t.g * word w <<< N - word T.r * (word b * word w)) = word (-T.q) := by
    simp only [word_shl, word_mul, word_sub]
    exact sx32_word (by convert c2.neg_right using 1; simp only [hs0]; ring) (by omega) (by omega)
  simp only [halvedFinish, halvedRegs, ex, ev, er', ef, eg, eu, eq]
  simp only [word_mul, word_sub, word_add, word_and_low _ (show N ≤ 64 by omega)]
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · refine congrArg word (emod_eq_of_dvd_sub ?_); convert hj.2.1 using 1; ring
  · refine congrArg word (emod_eq_of_dvd_sub ?_); convert hj.2.2.neg_right using 1; ring
  · apply dvd_word hk'
    convert (hf.mul_left T.u).add (hg.mul_left (-T.v)) using 1
    rw [er]; ring
  · apply dvd_word hk'
    convert (hf.mul_left (-T.q)).add (hg.mul_left T.r) using 1
    rw [er]; ring

/-- STATUS: Given odd `f`, the low `N` bits of `-f` and `g`, and their higher bits modulo `2^k`
(`N ≤ k ≤ 64`), a packed group of `1 ≤ N ≤ 30` half-delta steps on 64-bit words returns the counter,
the matrix that acts on `(-f, g)`, the low `N` bits of the next `-f` and `g`, and these numbers
modulo `2^k`. -/
theorem halvedGroup_holds {N k : Nat} (h1 : 1 ≤ N) (h30 : N ≤ 30) (hk : N ≤ k) (hk' : k ≤ 64)
    (s : State) (ho : s.f % 2 = 1) (hy : |s.y| + N ≤ 2 ^ 62) {fh gh : Word}
    (hf : (2 : Int) ^ k ∣ fh.toNat - -s.f / 2 ^ N) (hg : (2 : Int) ^ k ∣ gh.toNat - s.g / 2 ^ N) :
    (halvedGroup N (word (-s.f % 2 ^ N)) (word (s.g % 2 ^ N)) (word (-(s.y + 1))) fh gh).1 =
      word (-((run halfDelta s N).y + 1)) ∧
    (halvedGroup N (word (-s.f % 2 ^ N)) (word (s.g % 2 ^ N)) (word (-(s.y + 1))) fh gh).2.Holds
      N k (mat halfDelta s N) (run halfDelta s N) := by
  obtain ⟨e, hfit⟩ := halvedInit_eq h1 h30 s ho
  obtain ⟨a, b⟩ := halvedFinish_holds halfDelta h1 h30 hk hk' s ho hf hg
  simp only [halvedGroup, e, halved_run hfit N hy]
  exact ⟨by rw [← b]; rfl, a⟩

theorem GroupEnd.Holds.mat_eq {o : GroupEnd} {N k : Nat} {T : Mat} {t : State}
    (h : o.Holds N k T t) (hT : T.RowsLe (2 ^ 62)) : o.mat = T.conj := by
  obtain ⟨h1, h2⟩ := hT.conj
  have := abs_nonneg T.conj.u; have := abs_nonneg T.conj.v
  have := abs_nonneg T.conj.q; have := abs_nonneg T.conj.r
  have := abs_le.1 (le_refl |T.conj.u|); have := abs_le.1 (le_refl |T.conj.v|)
  have := abs_le.1 (le_refl |T.conj.q|); have := abs_le.1 (le_refl |T.conj.r|)
  rw [GroupEnd.mat, h.u, h.v, h.q, h.r, word_toInt (by omega) (by omega),
    word_toInt (by omega) (by omega), word_toInt (by omega) (by omega),
    word_toInt (by omega) (by omega)]

theorem Mat.RowsLe.mono {T : Mat} {A B : Int} (h : T.RowsLe A) (hAB : A ≤ B) : T.RowsLe B :=
  ⟨h.1.trans hAB, h.2.trans hAB⟩

/-! ## Passes of two groups, the matrix applied one pass late -/

/-- The state at the head of pass number `i`: the words describe the true state after `2 N i` steps;
the stored long numbers are one pass behind, and `P` is the matrix that waits. -/
structure PassInv (M x : Int) (N i : Nat) (f g d e : Int) (P : Mat) (z f0 g0 : Word) : Prop where
  lag : Lag M x (2 * N) (1 + i * M) (-(run halfDelta (start M x) (2 * N * i)).f)
    (run halfDelta (start M x) (2 * N * i)).g f g d e P
  z : z = word (-((run halfDelta (start M x) (2 * N * i)).y + 1))
  f0 : f0 = word (-(run halfDelta (start M x) (2 * N * i)).f % 2 ^ N)
  g0 : g0 = word ((run halfDelta (start M x) (2 * N * i)).g % 2 ^ N)
  size_f : |f| ≤ M
  size_g : |g| ≤ M

theorem PassInv.start {M x : Int} (N : Nat) (h0 : 0 ≤ x) (hx : x ≤ M) :
    PassInv M x N 0 (-M) x 0 1 ⟨2 ^ (2 * N), 0, 0, 2 ^ (2 * N)⟩ (word (-1)) (word (-M % 2 ^ N))
      (word (x % 2 ^ N)) where
  lag := by simpa [Inversion.start] using Lag.start M x (2 * N) (.inr rfl)
  z := rfl
  f0 := rfl
  g0 := rfl
  size_f := by rw [abs_le]; omega
  size_g := by rw [abs_le]; omega

/-- The update of `f, g` in a pass gives the true numbers: any remainder is zero. -/
theorem PassInv.update {M x : Int} {N i : Nat} {f g d e : Int} {P : Mat} {z f0 g0 : Word}
    (h : PassInv M x N i f g d e P z f0 g0) {f' g' lf lg : Int}
    (hf : 2 ^ (2 * N) * f' + lf = P.u * f + P.v * g) (hg : 2 ^ (2 * N) * g' + lg = P.q * f + P.r * g)
    (lf0 : 0 ≤ lf ∧ lf < 2 ^ (2 * N)) (lg0 : 0 ≤ lg ∧ lg < 2 ^ (2 * N)) :
    f' = -(run halfDelta (Inversion.start M x) (2 * N * i)).f ∧
    g' = (run halfDelta (Inversion.start M x) (2 * N * i)).g :=
  ⟨(eq_of_quotient h.lag.row_f hf lf0.1 lf0.2).1, (eq_of_quotient h.lag.row_g hg lg0.1 lg0.2).1⟩

/-- STATUS: One pass of the model with a lagged update (no code runs it): if the long numbers are updated by the waiting matrix
(assumed here as equations between integers) and `fh, gh` hold their bits from `N` on, then two
packed groups of `1 ≤ N ≤ 30` steps on words keep the invariant, with the product of their matrices waiting
next (odd `M`, `0 ≤ x ≤ M`, multiples `t` of `M` at most `2^(2N)`). -/
theorem PassInv.pass {M x : Int} {N i : Nat} {f g d e : Int} {P : Mat} {z f0 g0 : Word}
    (h : PassInv M x N i f g d e P z f0 g0) (h1 : 1 ≤ N) (h30 : N ≤ 30) (hi : i < 2 ^ 32)
    (hM : M % 2 = 1) (h0 : 0 ≤ x) (hx : x ≤ M) {f' g' lf lg d' e' t t' : Int} {fh gh : Word}
    (hf : 2 ^ (2 * N) * f' + lf = P.u * f + P.v * g) (hg : 2 ^ (2 * N) * g' + lg = P.q * f + P.r * g)
    (lf0 : 0 ≤ lf ∧ lf < 2 ^ (2 * N)) (lg0 : 0 ≤ lg ∧ lg < 2 ^ (2 * N))
    (hd : 2 ^ (2 * N) * d' = P.u * d + P.v * e + t * M)
    (he : 2 ^ (2 * N) * e' = P.q * d + P.r * e + t' * M)
    (ht : |t| ≤ 2 ^ (2 * N)) (ht' : |t'| ≤ 2 ^ (2 * N))
    (hfh : (2 : Int) ^ 64 ∣ fh.toNat - f' / 2 ^ N) (hgh : (2 : Int) ^ 64 ∣ gh.toNat - g' / 2 ^ N) :
    let A := halvedGroup N f0 g0 z fh gh
    let B := halvedGroup N A.2.f0 A.2.g0 A.1 (A.2.f >>> N) (A.2.g >>> N)
    A.2.mat.RowsLe (2 ^ N) ∧ B.2.mat.RowsLe (2 ^ N) ∧
    PassInv M x N (i + 1) f' g' d' e' (B.2.mat.mul A.2.mat) B.1 B.2.f0 B.2.g0 := by
  obtain ⟨rfl, rfl⟩ := h.update hf hg lf0 lg0
  obtain ⟨lag, rfl, rfl, rfl, -, -⟩ := h
  have ho := run_odd halfDelta (Inversion.start M x) hM (2 * N * i)
  have hy := run_y_abs_le halfDelta (Inversion.start M x) (2 * N * i)
  have hb := run_abs_le halfDelta (Inversion.start M x) hM (B := M)
    (by simp only [Inversion.start]; rw [abs_le]; omega)
    (by simp only [Inversion.start]; rw [abs_le]; omega) (2 * N * i)
  have hz : x = 0 → (run halfDelta (Inversion.start M x) (2 * N * i)).g = 0 := fun h =>
    (run_of_g_zero halfDelta (Inversion.start M x) (Nat.zero_le _) h).1
  have es : run halfDelta (Inversion.start M x) (2 * N * (i + 1)) =
      run halfDelta (run halfDelta (Inversion.start M x) (2 * N * i)) (N + N) := by
    rw [show 2 * N * (i + 1) = 2 * N * i + (N + N) by ring, run_add, halfDelta_drop]
  have hy' : |(run halfDelta (Inversion.start M x) (2 * N * i)).y| ≤ 2 ^ 40 := by
    have : 2 * N * i ≤ 2 * 30 * 2 ^ 32 := by gcongr
    simp only [Inversion.start, abs_zero, zero_add] at hy ⊢; omega
  generalize run halfDelta (Inversion.start M x) (2 * N * i) = s at *
  have p : (2 : Int) ^ N ≤ 2 ^ 62 := pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨a1, a2⟩ := halvedGroup_holds h1 h30 (by omega) (le_refl 64) s ho (by omega) hfh hgh
  intro A B
  have hy2 := run_y_abs_le halfDelta s N
  obtain ⟨b1, b2⟩ := halvedGroup_holds h1 h30 (le_refl N) (by omega) (run halfDelta s N)
    (run_odd _ _ ho N) (by omega) (fh := A.2.f >>> N) (gh := A.2.g >>> N)
    (shr_dvd ((pow_dvd_pow 2 (by omega)).trans a2.f)) (shr_dvd ((pow_dvd_pow 2 (by omega)).trans a2.g))
  rw [← a1, ← a2.f0, ← a2.g0] at b1 b2
  have ma : A.2.mat = _ := a2.mat_eq ((mat_rowsLe _ _ _).mono p)
  have mb : B.2.mat = _ := b2.mat_eq ((mat_rowsLe _ _ _).mono p)
  have er : run halfDelta (run halfDelta s N) N = run halfDelta s (N + N) := by
    rw [run_add, halfDelta_drop]
  have em : B.2.mat.mul A.2.mat = (mat halfDelta s (N + N)).conj := by
    rw [ma, mb, mat_add, Mat.conj_mul, halfDelta_drop]
  rw [er] at b1 b2
  obtain ⟨m1, m2⟩ := mat_spec halfDelta s ho (N + N)
  refine ⟨ma ▸ (mat_rowsLe _ _ _).conj, mb ▸ (mat_rowsLe _ _ _).conj, ?_, es ▸ b1, es ▸ b2.f0,
    es ▸ b2.g0, by simpa using hb.1, hb.2⟩
  rw [es, em, show 1 + ((i + 1 : Nat) : Int) * M = 1 + i * M + M by push_cast; ring]
  refine lag.pass hM (by omega) ht ht' hd he ?_ ?_ ?_ ?_
  · simp only [Mat.conj, two_mul]; linear_combination -m1
  · simp only [Mat.conj, two_mul]; linear_combination m2
  · rw [two_mul]; exact (mat_rowsLe _ _ _).conj
  · intro h; rw [mat_of_g_zero _ _ (hz h)]; rfl

/-- STATUS: The end of that model: with the sign read from bit 1 of the low word, the first
row of the last matrix gives the inverse of `x` up to a multiple of `M` if the steps have reached
`f = ±1`, and a multiple of `M` if `x = 0`; its size is at most `1 + (i + 1) M` (the multiple `t` of `M`
added is at most `2^(2N)`). -/
theorem PassInv.tail {M x : Int} {N i : Nat} {f g d e : Int} {P : Mat} {z f0 g0 : Word}
    (h : PassInv M x N i f g d e P z f0 g0) (h2 : 2 ≤ N) (h30 : N ≤ 30) (hM : M % 2 = 1)
    (h0 : 0 ≤ M) {d' t : Int} (ht : |t| ≤ 2 ^ (2 * N))
    (hd : 2 ^ (2 * N) * d' = (if f0.getLsbD 1 then -1 else 1) * P.u * d +
      (if f0.getLsbD 1 then -1 else 1) * P.v * e + t * M) :
    ((run halfDelta (Inversion.start M x) (2 * N * i)).f = 1 ∨
      (run halfDelta (Inversion.start M x) (2 * N * i)).f = -1 → M ∣ d' * x - 1) ∧
    (x = 0 → M ∣ d') ∧ |d'| ≤ 1 + (i + 1) * M := by
  obtain ⟨a1, a2, a3⟩ := h.lag.tail hM h0 (by split_ifs <;> simp) ht hd
  refine ⟨fun hf => a1 ?_, a2, by linarith⟩
  rw [h.f0]
  rcases hf with hf | hf <;> rw [hf] <;> interval_cases N <;> decide +kernel

theorem Portable.passes_inv {M w x : Int} {N : Nat} (h1 : 1 ≤ N) (h30 : N ≤ 30) (hM : M % 2 = 1)
    (hw : (2 : Int) ^ (2 * N) ∣ w * M + 1) (h0 : 0 ≤ x) (hx : x ≤ M) (i : Nat) (hi : i ≤ 2 ^ 32) :
    let s := Nat.repeat (Portable.pass M w N) i (Portable.start M x N)
    PassInv M x N i s.f s.g s.d s.e s.P s.z s.f0 s.g0 := by
  induction i with
  | zero => exact PassInv.start N h0 hx
  | succ i ih =>
    have hp : (0 : Int) < 2 ^ (2 * N) := by positivity
    have ht : ∀ a : Int, |a % 2 ^ (2 * N)| ≤ 2 ^ (2 * N) := fun a => by
      rw [abs_of_nonneg (Int.emod_nonneg _ hp.ne')]; exact (Int.emod_lt_of_pos _ hp).le
    exact ((ih (by omega)).pass h1 h30 (by omega) hM h0 hx (Int.mul_ediv_add_emod _ _)
      (Int.mul_ediv_add_emod _ _) ⟨Int.emod_nonneg _ hp.ne', Int.emod_lt_of_pos _ hp⟩
      ⟨Int.emod_nonneg _ hp.ne', Int.emod_lt_of_pos _ hp⟩ (montDiv_exact hw _) (montDiv_exact hw _)
      (ht _) (ht _) (word_dvd _) (word_dvd _)).2.2

/-- STATUS: The model with a lagged update (no code runs it; steps on words, long numbers as integers) of `0 ≤ x ≤ M` modulo
an odd `M = 2^n - δ` with `0 < 65 δ < 2^n`, by at most 30 passes of two groups of `2 ≤ N ≤ 30` steps
and with `w = -1/M` modulo `2^(2N)`: the result is in `[0, M)`, it is 0 for `x = 0`, and its product with
`x` is 1 modulo `M` if the number of steps suffices for `f = ±1`. -/
theorem portableInverse_spec {n N passes : Nat} {δ w x : Int} (h2 : 2 ≤ N) (h30 : N ≤ 30)
    (hp : passes ≤ 30) (hδ : 0 < δ) (hδ' : 65 * δ < 2 ^ n) (hM : (2 ^ n - δ) % 2 = 1)
    (hw : (2 : Int) ^ (2 * N) ∣ w * (2 ^ n - δ) + 1) (h0 : 0 ≤ x) (hx : x ≤ 2 ^ n - δ) :
    0 ≤ portableInverse n δ w N passes x ∧ portableInverse n δ w N passes x < 2 ^ n - δ ∧
    (x = 0 → portableInverse n δ w N passes x = 0) ∧
    ((run halfDelta (start (2 ^ n - δ) x) (2 * N * passes)).f = 1 ∨
      (run halfDelta (start (2 ^ n - δ) x) (2 * N * passes)).f = -1 →
      (2 ^ n - δ) ∣ portableInverse n δ w N passes x * x - 1) := by
  have hp' : (0 : Int) < 2 ^ (2 * N) := by positivity
  have hM0 : (0 : Int) < 2 ^ n - δ := by omega
  obtain ⟨a1, a2, a3⟩ := (Portable.passes_inv (by omega) h30 hM hw h0 hx passes (by omega)).tail
    h2 h30 hM hM0.le (by
      rw [abs_of_nonneg (Int.emod_nonneg _ hp'.ne')]; exact (Int.emod_lt_of_pos _ hp').le)
    (montDiv_exact hw _)
  have hq : (passes : Int) ≤ 30 := by exact_mod_cast hp
  unfold portableInverse
  simp only []
  rw [foldFinish_spec hδ (by omega) (a3.trans (by nlinarith)) (by norm_num)]
  refine ⟨Int.emod_nonneg _ hM0.ne', Int.emod_lt_of_pos _ hM0,
    fun h => Int.emod_eq_zero_of_dvd (a2 h), fun h => ?_⟩
  convert (a1 h).add (Int.dvd_emod_sub_self.mul_right x) using 1
  ring

end NistP.Inversion
