import NistP.Inversion.InverseWord
import NistP.Inversion.InverseAsmDefs
import NistP.Inversion.PackedMore

/-!
# A packed inner batch of the ten-instruction step computes the scaled matrix and the next low bits

The steps, the hand-overs and the product of the two matrices of a batch are modelled on words.  The start,
the limb arithmetic of the long numbers and the final reduction are not modelled in this file: the
updates appear as equations between integers.
-/
namespace NistP.Inversion

theorem lo32_word (a : Int) : lo32 (word a) = word (a % 2 ^ 32) := word_and_low a (n := 32) (by norm_num)

theorem word_shr (a : Int) (n : Nat) : word a >>> n = word (a % 2 ^ 64 / 2 ^ n) := by
  rw [← word_of_toNat (word a >>> n), BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ← word_toNat]
  push_cast; rfl

theorem lo32_shr_six {a : Int} (h0 : 0 ≤ a) (h1 : a < 2 ^ 26) : lo32 (word (64 * a)) >>> 6 = word a := by
  rw [lo32_word, word_shr]; congr 1; omega

theorem asmNewton_word {x i : Int} {k : Nat} (h : (2 : Int) ^ k ∣ i * x + 1) :
    ∃ j : Int, asmNewton (word x) (word i) = word j ∧ (2 : Int) ^ min (2 * k) 32 ∣ j * x + 1 := by
  refine ⟨_, by simp only [asmNewton, word_two, word_mul, word_add, lo32_word]; rfl, ?_⟩
  have a := (pow_dvd_pow 2 (min_le_left (2 * k) 32)).trans (newton_neg_inv h)
  have m : ∀ z : Int, (2 : Int) ^ min (2 * k) 32 ∣ z % 2 ^ 32 - z := fun z =>
    (pow_dvd_pow 2 (min_le_right _ _)).trans Int.dvd_emod_sub_self
  have := (a.add ((m (i * ((i * x % 2 ^ 32 + 2) % 2 ^ 32))).mul_left x)).add
    (((m (i * x % 2 ^ 32 + 2)).add (m (i * x))).mul_left (i * x))
  convert this using 1; ring

theorem asm_start_five {a : Int} (ha : a % 2 = 1) :
    (2 : Int) ^ 5 ∣ ((lo32 (lo32 (lo32 (3 * word a) ^^^ 0xfffffffd) + 1)).toNat : Int) * a + 1 := by
  have h1 : (lo32 (3 * word a) ^^^ 0xfffffffd).toNat % 2 ^ 5 =
      (lo32 (3 * word a)).toNat % 2 ^ 5 ^^^ 29 := by
    rw [BitVec.toNat_xor, Nat.xor_mod_two_pow]; rfl
  rw [word_three, word_mul, lo32_word] at *
  have h2 := word_toNat (3 * a % 2 ^ 32)
  generalize word (3 * a % 2 ^ 32) ^^^ 0xfffffffd = i at *
  generalize (word (3 * a % 2 ^ 32)).toNat = t at *
  rw [← word_of_toNat i, lo32_word, word_add_one, lo32_word, word_toNat]
  generalize i.toNat = n at *
  have key : ∀ b < 32, b % 2 = 1 → (((3 * b) % 2 ^ 5 ^^^ 29) + 1) % 32 * b % 32 = 31 := by decide
  obtain ⟨b, hb⟩ : ∃ b : Nat, a % 32 = b := ⟨(a % 32).toNat, by omega⟩
  have := key b (by omega) (by omega)
  rw [show 3 * b % 2 ^ 5 = t % 2 ^ 5 by omega, ← h1] at this
  generalize hz : ((n : Int) % 2 ^ 32 + 1) % 2 ^ 32 % 2 ^ 64 = z
  have h3 : (z % 32 * (a % 32)) % 32 = 31 := by
    rw [hb, show z % 32 = ((n % 2 ^ 5 + 1) % 32 : Nat) by omega]; exact_mod_cast this
  rw [← Int.mul_emod] at h3
  omega

/-- STATUS: From `64 f0` and `64 g0` with `f0` odd (both below `2^26`), `asmInverse` returns `g0 i` and
`2^22 i` modulo `2^32` for `i = -1/f0` modulo `2^32`. -/
theorem asmInverse_word {a b : Int} (ha : a % 2 = 1) (a0 : 0 ≤ a) (a1 : a < 2 ^ 26) (b0 : 0 ≤ b)
    (b1 : b < 2 ^ 26) :
    ∃ i : Int, (2 : Int) ^ 32 ∣ i * a + 1 ∧
      asmInverse (word (64 * a)) (word (64 * b)) = (word (b * i % 2 ^ 32), word (i * 2 ^ 22 % 2 ^ 32)) := by
  obtain ⟨i1, e1, h1⟩ := asmNewton_word (asm_start_five ha)
  obtain ⟨i2, e2, h2⟩ := asmNewton_word h1
  obtain ⟨i3, e3, h3⟩ := asmNewton_word h2
  rw [word_of_toNat] at e1
  refine ⟨i3, h3, ?_⟩
  simp only [asmInverse, lo32_shr_six a0 a1, lo32_shr_six b0 b1, e1, e2, e3]
  simp only [word_mul, word_shl, lo32_word]

/-- The registers after the steps represent the run on the low bits with the mark `2^55`. -/
theorem asmSteps_rep {N : Nat} (h1 : 1 ≤ N) {c : Chain} {s : State} (hc : c.Starts s)
    (ho : s.f % 2 = 1) (hy : |s.y| + N ≤ 2 ^ 62) :
    TenRep (asmSteps N c) (run halfDelta ⟨s.y, s.f % 2 ^ 26, s.g % 2 ^ 26 + 2 ^ 55⟩ N) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = 1 + n := ⟨N - 1, by omega⟩
  obtain ⟨ea, eh, eg, ey⟩ := hc
  have fit : State.Fits (2 ^ 56) ⟨s.y, s.f % 2 ^ 26, s.g % 2 ^ 26 + 2 ^ 55⟩ := by
    simp only [State.Fits]; omega
  push_cast at hy
  have := tenSplit_step (i := c.g.toNat) (by simp only; omega) fit (by simp only; omega)
  have hy1 := step_y_abs_le halfKind ⟨s.y, s.f % 2 ^ 26, s.g % 2 ^ 26 + 2 ^ 55⟩
  rw [run_add, halfDelta_drop, asmSteps, Nat.add_sub_cancel_left, ea, eh, ey, word_add,
    show 64 * (s.g % 2 ^ 26) + 2 ^ 61 = 64 * (s.g % 2 ^ 26 + 2 ^ 55) by ring]
  rw [word_of_toNat] at this
  exact ten_run this (fit.step (by norm_num) _) n (by
    show |(step halfKind _).y| + _ ≤ _
    simp only at hy1; omega)

/-- What a group delivers for the state `t` after it and its matrix `T`, already scaled. -/
structure AsmHolds (o : Joint × Word × Word) (T : Mat) (s t : State) : Prop where
  next : o.1.next.Starts t
  u : o.2.1 = word T.u
  v : o.1.sv = word T.v
  q : o.2.2 = word T.q
  r : o.1.sr = word T.r
  high : ∀ fh gh : Word, (2 : Int) ^ 60 ∣ fh.toNat - 16 * (s.f / 2 ^ 26) →
    (2 : Int) ^ 60 ∣ gh.toNat - (16 * (s.g / 2 ^ 26) - 2 ^ 33) →
    (2 : Int) ^ 28 ∣ (asmHigh o.2.1 o.1.sa o.1.sv fh gh).toNat - t.f / 2 ^ 26 ∧
    (2 : Int) ^ 28 ∣ (asmHigh o.2.2 o.1.sh o.1.sr fh gh).toNat - t.g / 2 ^ 26

theorem lo32_eq {a x : Int} (h : (2 : Int) ^ 32 ∣ a - 64 * x) :
    lo32 (word a) = word (64 * (x % 2 ^ 26)) := by
  rw [lo32_word]; congr 1; omega

theorem high_dvd {a x : Int} (h : (2 : Int) ^ 60 ∣ a - 64 * x) :
    (2 : Int) ^ 28 ∣ ((word a >>> 32).toNat : Int) - x / 2 ^ 26 := by
  have := shr_dvd (w := word a) (n := 32) (k := 28) (dvd_word (by norm_num) h)
  rwa [show 64 * x / 2 ^ 32 = x / 2 ^ 26 by omega] at this

/-- STATUS: A packed group of `1 ≤ N ≤ 26` ten-instruction steps, started from the low 26 bits of
odd `f` and of `g`, with `w = 16 (g / 2^26 + nb (f / 2^26))` modulo `2^32` for `nb = -g0/f0` and
`|y| + N ≤ 2^62`, returns the matrix of the `N` steps times `2^(28-N)` and the registers for the next
group; `asmHigh` then gives bits 26 to 53 of the new `f` and `g` if `fh = 16 (f / 2^26)` and
`gh = 16 (g / 2^26) - 2^33` are right modulo `2^60`. -/
theorem asmGroup_holds {N : Nat} (h1 : 1 ≤ N) (h26 : N ≤ 26) {c : Chain} {s : State}
    (hc : c.Starts s) (ho : s.f % 2 = 1) (hy : |s.y| + N ≤ 2 ^ 62) {w : Word}
    (hw : (2 : Int) ^ 32 ∣ w.toNat -
      16 * (s.g / 2 ^ 26 + (asmInverse c.a c.h).1.toNat * (s.f / 2 ^ 26))) :
    AsmHolds (asmGroup N c w) ((mat halfDelta s N).scale (2 ^ (28 - N))) s (run halfDelta s N) := by
  have rep := asmSteps_rep h1 hc ho hy
  obtain ⟨ca, ch, -, -⟩ := hc
  obtain ⟨j, hj⟩ : ∃ j, N + j = 26 := ⟨26 - N, by omega⟩
  obtain ⟨a0, a1, ao⟩ := low_facts (N := 26) (by norm_num) s.f
  obtain ⟨b0, b1, -⟩ := low_facts (N := 26) (by norm_num) s.g
  have ea := Int.mul_ediv_add_emod s.f (2 ^ 26)
  have eb := Int.mul_ediv_add_emod s.g (2 ^ 26)
  obtain ⟨i, hi, ei⟩ := asmInverse_word (ao.trans ho) a0 a1 b0 b1
  generalize s.f % 2 ^ 26 = a at *
  generalize s.g % 2 ^ 26 = b at *
  obtain ⟨F, hF⟩ : ∃ F, F = s.f / 2 ^ 26 := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = s.g / 2 ^ 26 := ⟨_, rfl⟩
  rw [← hF] at ea hw; rw [← hG] at eb hw
  obtain ⟨s0, hs0⟩ : ∃ s0 : State, s0 = ⟨s.y, a, b⟩ := ⟨_, rfl⟩
  have sy : s0.y = s.y := by rw [hs0]
  have sf : s0.f = a := by rw [hs0]
  have sg : s0.g = b := by rw [hs0]
  have o0 : s0.f % 2 = 1 := by omega
  have es : (⟨s0.y, s0.f + F * 2 ^ (N + j), s0.g + G * 2 ^ (N + j)⟩ : State) = s := by
    rw [hj, sy, sf, sg]; cases s; simp only [State.mk.injEq, true_and] at *; constructor <;> linarith
  obtain ⟨er, em⟩ := run_add_high halfDelta s0 o0 N j F G
  rw [es] at er em
  have hJ : (2 : Int) ^ j * 2 ^ N = 2 ^ 26 := by rw [← pow_add, add_comm, hj]
  have ep := run_packed halfDelta s0 o0 N (2 ^ 29 * 2 ^ j)
  rw [mul_assoc, hJ, sy, sf, sg, show (2 : Int) ^ 29 * 2 ^ 26 = 2 ^ 55 by norm_num] at ep
  rw [ep] at rep
  obtain ⟨c1, c2⟩ := first_column_dvd halfDelta s0 o0 N 32 (w := i) (sf ▸ hi)
  obtain ⟨z1, z2⟩ := run_abs_le halfDelta s0 o0 (B := 2 ^ 26 - 1) (by rw [abs_le]; omega)
    (by rw [abs_le]; omega) N
  obtain ⟨n1, n2⟩ := mat_rowsLe halfDelta s0 N
  have e4 : (2 : Int) ^ (28 - N) = 4 * 2 ^ j := by
    rw [show 28 - N = 2 + j by omega, pow_add]; norm_num
  rw [ca, ch, ei] at hw
  rw [em, er, e4, sg] at *
  generalize mat halfDelta s0 N = T at *
  generalize run halfDelta s0 N = t at *
  have J0 : (0 : Int) < 2 ^ j := by positivity
  generalize (2 : Int) ^ j = J at *
  have sz : ∀ x : Int, |x| ≤ 2 ^ N → -2 ^ 28 ≤ 4 * J * x ∧ 4 * J * x ≤ 2 ^ 28 := by
    intro x hx; rw [abs_le] at hx; constructor <;> nlinarith
  have := abs_nonneg T.u; have := abs_nonneg T.v; have := abs_nonneg T.q; have := abs_nonneg T.r
  have zu := sz T.u (by omega); have zv := sz T.v (by omega)
  have zq := sz T.q (by omega); have zr := sz T.r (by omega)
  have d1 : (2 : Int) ^ 32 ∣ 4 * J * T.v * b * i - 2 ^ 28 * t.f * i - 4 * J * T.u := by
    convert c1.mul_left (4 * J) using 1; linear_combination (4 * i * t.f) * hJ
  have d2 : (2 : Int) ^ 32 ∣ 4 * J * T.r * b * i - 2 ^ 28 * t.g * i - 4 * J * T.q := by
    convert c2.mul_left (4 * J) using 1; linear_combination (4 * i * t.g) * hJ
  have f' : 64 * (t.f + J * (T.u * F + T.v * G)) =
    64 * t.f + 16 * (4 * J * T.u * F + 4 * J * T.v * G) := by ring
  have g' : 64 * (t.g + J * (T.q * F + T.r * G)) =
    64 * t.g + 16 * (4 * J * T.q * F + 4 * J * T.r * G) := by ring
  obtain ⟨⟨pa, pg⟩, pc⟩ := rep
  simp only at pa pg pc
  rw [show 64 * (t.f + 2 ^ 29 * J * T.v) = 64 * t.f + 2 ^ 33 * (4 * J * T.v) by ring] at pa
  obtain ⟨e, e0, e1, pg⟩ : ∃ e : Int, 0 ≤ e ∧ e ≤ 1 ∧
      (asmSteps N c).g = word (128 * t.g + e + 2 ^ 34 * (4 * J * T.r)) := by
    rcases pg with h | h
    · exact ⟨0, le_rfl, by norm_num, by rw [h]; congr 1; ring⟩
    · exact ⟨1, by norm_num, le_rfl, by rw [h]; congr 1; ring⟩
  simp only [Mat.scale]
  generalize t.f + J * (T.u * F + T.v * G) = f2 at *
  generalize t.g + J * (T.q * F + T.r * G) = g2 at *
  generalize 4 * J * T.u = U at *
  generalize 4 * J * T.v = V at *
  generalize 4 * J * T.q = Q at *
  generalize 4 * J * T.r = R at *
  rw [abs_le] at z1 z2
  have ev : sar (word (64 * t.f + 2 ^ 33 * V) + word (2 ^ 32)) 33 = word V := by
    rw [word_add, sar_word (by omega) (by omega), field_high (by omega) (by omega)]
  have er' : sar (word (128 * t.g + e + 2 ^ 34 * R) + word (2 ^ 33)) 34 = word R := by
    rw [word_add, sar_word (by omega) (by omega), field_high (by omega) (by omega)]
  have eh : sar (word (128 * t.g + e + 2 ^ 34 * R)) 1 = word (64 * t.g + 2 ^ 33 * R) := by
    rw [sar_one (by omega) (by omega)]; congr 1; omega
  have m : ∀ z : Int, (2 : Int) ^ 32 ∣ z % 2 ^ 32 - z := fun z => Int.dvd_emod_sub_self
  have p32 : ∀ z : Int, (2 : Int) ^ 32 ∣ 2 ^ 32 * z := fun z => Dvd.intro _ rfl
  have col : ∀ x V U : Int, (2 : Int) ^ 32 ∣ V * b * i - 2 ^ 28 * x * i - U → -2 ^ 28 ≤ U ∧ U ≤ 2 ^ 28 →
      asmColumn (word (64 * x + 2 ^ 33 * V)) (word V) (word (i * 2 ^ 22 % 2 ^ 32))
        (word (b * i % 2 ^ 32)) = word U := by
    intro x V U d z
    simp only [asmColumn, word_mul, lo32_word, word_sub]
    refine sx32_word ?_ (by omega) (by omega)
    convert ((((d.add (m (V * (b * i % 2 ^ 32)))).add ((m (b * i)).mul_left V)).sub
      (m ((64 * x + 2 ^ 33 * V) * (i * 2 ^ 22 % 2 ^ 32)))).sub
      ((m (i * 2 ^ 22)).mul_left (64 * x + 2 ^ 33 * V))).sub (p32 (2 ^ 23 * V * i)) using 1
    ring
  have hw' : (2 : Int) ^ 32 ∣ w.toNat - 16 * (G + b * i * F) := by
    have k := (pow_dvd_pow 2 (by norm_num : 32 ≤ 64)).trans (word_dvd (b * i % 2 ^ 32))
    convert hw.add ((k.add (m (b * i))).mul_left (16 * F)) using 1; ring
  have jt : ∀ x V U y : Int, (2 : Int) ^ 32 ∣ V * b * i - 2 ^ 28 * x * i - U →
      64 * y = 64 * x + 16 * (U * F + V * G) → (2 : Int) ^ 32 ∣ 64 * x + w.toNat * V - 64 * y := by
    intro x V U y d h
    convert ((hw'.mul_left V).add (d.mul_left (16 * F))).add (p32 (F * x * i)) using 1
    linear_combination -h
  have j1 := jt _ _ _ _ d1 f'
  have j2 := jt _ _ _ _ d2 g'
  rw [← word_of_toNat w]
  generalize (w.toNat : Int) = W at *
  simp only [asmGroup, asmJoint, ca, ch, ei, pa, pg, pc, ev, er', eh, col _ _ _ d1 zu, col _ _ _ d2 zq]
  refine ⟨⟨?_, ?_, ?_, rfl⟩, rfl, rfl, rfl, rfl, fun fh gh hf hg => ?_⟩
  · simp only [word_mul, word_add]; apply lo32_eq; omega
  · simp only [word_mul, word_add]; apply lo32_eq; omega
  · simp only [word_two, word_mul, word_add, word_toNat]; omega
  · rw [← hF] at hf; rw [← hG] at hg
    rw [← word_of_toNat fh, ← word_of_toNat gh]
    simp only [asmHigh, word_mul, word_add]
    constructor <;> apply high_dvd
    · convert (hf.mul_left U).add (hg.mul_left V) using 1; linear_combination -f'
    · convert (hf.mul_left Q).add (hg.mul_left R) using 1; linear_combination -g'

theorem Mat.scale_mul (a b : Int) (B A : Mat) : (B.scale b).mul (A.scale a) = (B.mul A).scale (b * a) := by
  simp only [Mat.mul, Mat.scale, Mat.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem Mat.RowsLe.scale {T : Mat} {B k : Int} (h : T.RowsLe B) (hk : 0 ≤ k) :
    (T.scale k).RowsLe (k * B) := by
  simp only [Mat.RowsLe, Mat.scale, abs_mul, abs_of_nonneg hk, ← mul_add]
  exact ⟨mul_le_mul_of_nonneg_left h.1 hk, mul_le_mul_of_nonneg_left h.2 hk⟩

/-- STATUS: A pass of two such groups returns the registers for the state after `2 N` steps and the
matrix of these steps times `2^(56-2N)`, given `fh` and `gh` as above modulo `2^60`. -/
theorem asmPass_holds {N : Nat} (h1 : 1 ≤ N) (h26 : N ≤ 26) {c : Chain} {s : State}
    (hc : c.Starts s) (ho : s.f % 2 = 1) (hy : |s.y| + 2 * N ≤ 2 ^ 62) {fh gh : Word}
    (hf : (2 : Int) ^ 60 ∣ fh.toNat - 16 * (s.f / 2 ^ 26))
    (hg : (2 : Int) ^ 60 ∣ gh.toNat - (16 * (s.g / 2 ^ 26) - 2 ^ 33)) :
    let o := asmPass N c fh gh
    let P := (mat halfDelta s (2 * N)).scale (2 ^ (56 - 2 * N))
    o.next.Starts (run halfDelta s (2 * N)) ∧
      o.u = word P.u ∧ o.v = word P.v ∧ o.q = word P.q ∧ o.r = word P.r := by
  have A := asmGroup_holds h1 h26 hc ho (by omega) (w := fh * (asmInverse c.a c.h).1 + gh) (by
    generalize (asmInverse c.a c.h).1 = nb
    rw [← word_of_toNat fh, ← word_of_toNat gh, ← word_of_toNat nb, word_mul, word_add, word_of_toNat nb]
    apply dvd_word (by norm_num)
    have k : (2 : Int) ^ 32 ∣ 2 ^ 60 := by norm_num
    convert (((k.trans hf).mul_left nb.toNat).add (k.trans hg)).sub
      (by norm_num : (2 : Int) ^ 32 ∣ 2 ^ 33) using 1
    ring)
  obtain ⟨hfb, hgb⟩ := A.high fh gh hf hg
  have hy2 := run_y_abs_le halfDelta s N
  simp only [asmPass]
  generalize asmGroup N c (fh * (asmInverse c.a c.h).1 + gh) = a at *
  generalize asmHigh a.2.1 a.1.sa a.1.sv fh gh = fb at *
  generalize asmHigh a.2.2 a.1.sh a.1.sr fh gh = gb at *
  have B := asmGroup_holds h1 h26 A.next (run_odd _ _ ho N) (by omega)
    (w := (fb * (asmInverse a.1.next.a a.1.next.h).1 + gb) <<< 4) (by
    generalize (asmInverse a.1.next.a a.1.next.h).1 = nb
    rw [← word_of_toNat fb, ← word_of_toNat gb, ← word_of_toNat nb, word_mul, word_add, word_shl,
      word_of_toNat nb]
    apply dvd_word (by norm_num)
    have := mul_dvd_mul_left 16 ((hfb.mul_left nb.toNat).add hgb)
    convert this using 1 <;> ring)
  have ep : (2 : Int) ^ (56 - 2 * N) = 2 ^ (28 - N) * 2 ^ (28 - N) := by rw [← pow_add]; congr 1; omega
  rw [ep, two_mul, run_add, mat_add, halfDelta_drop, ← Mat.scale_mul]
  refine ⟨B.next, ?_⟩
  simp only [A.u, A.v, A.q, A.r, B.u, B.v, B.q, B.r, word_mul, word_add, Mat.mul, and_self]

/-- The scaled matrix of a pass takes `(f, g)` to `2^56` times the pair after the pass, has rows of
1-norm at most `2^56`, and its entries are multiples of 16. -/
theorem scaled_pass {N : Nat} (h26 : N ≤ 26) (s : State) (ho : s.f % 2 = 1) :
    let P := (mat halfDelta s (2 * N)).scale (2 ^ (56 - 2 * N))
    let t := run halfDelta s (2 * N)
    2 ^ 56 * t.f = P.u * s.f + P.v * s.g ∧ 2 ^ 56 * t.g = P.q * s.f + P.r * s.g ∧ P.RowsLe (2 ^ 56) ∧
      (16 ∣ P.u ∧ 16 ∣ P.v ∧ 16 ∣ P.q ∧ 16 ∣ P.r) ∧ (s.g = 0 → P.v = 0) := by
  obtain ⟨m1, m2⟩ := mat_spec halfDelta s ho (2 * N)
  have e : (2 : Int) ^ 56 = 2 ^ (56 - 2 * N) * 2 ^ (2 * N) := by rw [← pow_add]; congr 1; omega
  have d : (16 : Int) ∣ 2 ^ (56 - 2 * N) := pow_dvd_pow (2 : Int) (show 4 ≤ 56 - 2 * N by omega)
  refine ⟨?_, ?_, e ▸ (mat_rowsLe _ _ _).scale (by positivity),
    ⟨d.mul_right _, d.mul_right _, d.mul_right _, d.mul_right _⟩, fun h => ?_⟩
  · rw [e]; simp only [Mat.scale]; linear_combination (2 ^ (56 - 2 * N)) * m1
  · rw [e]; simp only [Mat.scale]; linear_combination (2 ^ (56 - 2 * N)) * m2
  · rw [mat_of_g_zero _ _ h]; simp [Mat.scale]

/-- The state at the head of pass number `i`: the registers describe the true state after `2 N i`
steps; the long numbers are one pass behind, and `P` is the matrix that waits. -/
structure AsmInv (M x : Int) (N i : Nat) (f g d e : Int) (P : Mat) (c : Chain) : Prop where
  lag : Lag M x 56 (1 + i * M) (run halfDelta (start M x) (2 * N * i)).f
    (run halfDelta (start M x) (2 * N * i)).g f g d e P
  regs : c.Starts (run halfDelta (start M x) (2 * N * i))
  even : 16 ∣ P.u ∧ 16 ∣ P.v ∧ 16 ∣ P.q ∧ 16 ∣ P.r
  size_f : |f| ≤ M
  size_g : |g| ≤ M

theorem AsmInv.start {M x : Int} (N : Nat) (h0 : 0 ≤ x) (hx : x ≤ M) {c : Chain}
    (hc : c.Starts (Inversion.start M x)) : AsmInv M x N 0 M x 0 1 ⟨2 ^ 56, 0, 0, 2 ^ 56⟩ c where
  lag := by simpa [Inversion.start] using Lag.start M x 56 (.inl rfl)
  regs := hc
  even := by norm_num
  size_f := by rw [abs_le]; omega
  size_g := by rw [abs_le]; omega

/-- STATUS: One pass of a model with groups of 26 steps (no code runs it): if the long numbers are updated by the waiting matrix
(assumed here as equations between integers, with any remainder below `2^56`) and `fh = 16 (f'/2^26)`,
`gh = 16 (g'/2^26) - 2^33` modulo `2^60`, then two packed groups of `1 ≤ N ≤ 26` steps keep the
invariant, with a next matrix `P'` whose entries are the four words modulo `2^64` (odd `M`, `0 ≤ x ≤ M`,
multiples `t` of `M` at most `2^56`). -/
theorem AsmInv.pass {M x : Int} {N i : Nat} {f g d e : Int} {P : Mat} {c : Chain}
    (h : AsmInv M x N i f g d e P c) (h1 : 1 ≤ N) (h26 : N ≤ 26) (hi : i < 2 ^ 32)
    (hM : M % 2 = 1) (h0 : 0 ≤ x) (hx : x ≤ M) {f' g' lf lg d' e' t t' : Int} {fh gh : Word}
    (hf : 2 ^ 56 * f' + lf = P.u * f + P.v * g) (hg : 2 ^ 56 * g' + lg = P.q * f + P.r * g)
    (lf0 : 0 ≤ lf ∧ lf < 2 ^ 56) (lg0 : 0 ≤ lg ∧ lg < 2 ^ 56)
    (hd : 2 ^ 56 * d' = P.u * d + P.v * e + t * M) (he : 2 ^ 56 * e' = P.q * d + P.r * e + t' * M)
    (ht : |t| ≤ 2 ^ 56) (ht' : |t'| ≤ 2 ^ 56)
    (hfh : (2 : Int) ^ 60 ∣ fh.toNat - 16 * (f' / 2 ^ 26))
    (hgh : (2 : Int) ^ 60 ∣ gh.toNat - (16 * (g' / 2 ^ 26) - 2 ^ 33)) :
    let o := asmPass N c fh gh
    ∃ P' : Mat, o.u = word P'.u ∧ o.v = word P'.v ∧ o.q = word P'.q ∧ o.r = word P'.r ∧
      AsmInv M x N (i + 1) f' g' d' e' P' o.next := by
  obtain ⟨lag, regs, -, -, -⟩ := h
  obtain rfl := (eq_of_quotient lag.row_f hf lf0.1 lf0.2).1
  obtain rfl := (eq_of_quotient lag.row_g hg lg0.1 lg0.2).1
  have ho := run_odd halfDelta (Inversion.start M x) hM (2 * N * i)
  have hy := run_y_abs_le halfDelta (Inversion.start M x) (2 * N * i)
  have hb := run_abs_le halfDelta (Inversion.start M x) hM (B := M)
    (by simp only [Inversion.start]; rw [abs_le]; omega)
    (by simp only [Inversion.start]; rw [abs_le]; omega) (2 * N * i)
  have hz : x = 0 → (run halfDelta (Inversion.start M x) (2 * N * i)).g = 0 := fun h =>
    (run_of_g_zero halfDelta (Inversion.start M x) (Nat.zero_le _) h).1
  have es : run halfDelta (Inversion.start M x) (2 * N * (i + 1)) =
      run halfDelta (run halfDelta (Inversion.start M x) (2 * N * i)) (2 * N) := by
    rw [Nat.mul_succ, run_add, halfDelta_drop]
  have hy' : |(run halfDelta (Inversion.start M x) (2 * N * i)).y| ≤ 2 ^ 40 := by
    have : 2 * N * i ≤ 2 * 26 * 2 ^ 32 := by gcongr
    simp only [Inversion.start, abs_zero, zero_add] at hy ⊢; omega
  generalize run halfDelta (Inversion.start M x) (2 * N * i) = s at *
  obtain ⟨a, b⟩ := asmPass_holds h1 h26 regs ho (by omega) hfh hgh
  obtain ⟨m1, m2, m3, m4, m5⟩ := scaled_pass h26 s ho
  refine ⟨_, b.1, b.2.1, b.2.2.1, b.2.2.2, ?_, es ▸ a, m4, hb.1, hb.2⟩
  rw [es, show 1 + ((i + 1 : Nat) : Int) * M = 1 + i * M + M by push_cast; ring]
  exact lag.pass hM (by omega) ht ht' hd he m1 m2 m3 fun h => m5 (hz h)

/-- STATUS: The end: with the sign read from bit 7 of the register `64 f`, the first row of the last
matrix gives the inverse of `x` up to a multiple of `M` if the steps have reached `f = ±1`, and a
multiple of `M` if `x = 0`; its size is at most `1 + (i + 1) M` (the multiple `t` of `M` added is at
most `2^56`). -/
theorem AsmInv.tail {M x : Int} {N i : Nat} {f g d e : Int} {P : Mat} {c : Chain}
    (h : AsmInv M x N i f g d e P c) (hM : M % 2 = 1) (h0 : 0 ≤ M) {d' t : Int} (ht : |t| ≤ 2 ^ 56)
    (hd : 2 ^ 56 * d' = (if c.a.getLsbD 7 then -1 else 1) * P.u * d +
      (if c.a.getLsbD 7 then -1 else 1) * P.v * e + t * M) :
    ((run halfDelta (Inversion.start M x) (2 * N * i)).f = 1 ∨
      (run halfDelta (Inversion.start M x) (2 * N * i)).f = -1 → M ∣ d' * x - 1) ∧
    (x = 0 → M ∣ d') ∧ |d'| ≤ 1 + (i + 1) * M := by
  obtain ⟨a1, a2, a3⟩ := h.lag.tail hM h0 (by split_ifs <;> simp) ht hd
  refine ⟨fun hf => a1 ?_, a2, by linarith⟩
  rw [h.regs.1]
  rcases hf with hf | hf <;> rw [hf] <;> decide +kernel

end NistP.Inversion
