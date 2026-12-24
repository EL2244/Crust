import NistP.Inversion.InverseWord
import NistP.Inversion.InverseLanesDefs

/-!
# A packed group in two vector lanes

The steps and the joints are modelled on 64-bit lanes.  The product of the two matrices of a pass and
the update of the long numbers appear as equations between integers; their limb arithmetic is not
modelled in this file.
-/
namespace NistP.Inversion

theorem lane_step {s : State} (hs : s.Fits (2 ^ 63)) (hy : |s.y| < 2 ^ 62) :
    laneStep (halvedRegs s) = halvedRegs (step halfKind s) := by
  have e := halved_step hs hy
  obtain ⟨h0, h1, h2, h3, h4⟩ := hs
  rw [abs_lt] at hy
  rw [← e]
  simp only [laneStep, halvedStep, Regs.mk.injEq, true_and]
  refine ⟨?_, by rw [BitVec.sub_eq_add_neg]; rfl⟩
  have n0 : ~~~word 0 = word (-1) := rfl
  have n1 : ~~~word (-1) = word 0 := rfl
  simp only [halvedRegs, word_and_one, word_neg, sar_one h3 h4]
  rcases Int.emod_two_eq_zero_or_one s.g with hg | hg <;> rcases lt_or_ge s.y 0 with hy' | hy' <;>
    first
      | rw [sar_63_nonneg (a := -(s.y + 1)) (by omega) (by omega)]
      | rw [sar_63_neg (a := -(s.y + 1)) (by omega) (by omega)]
  all_goals simp only [hg, neg_zero, and_word_zero, and_word_ones,
    n0, n1, xor_word_ones, word_not, word_sub]
  all_goals simp only [word_zero, BitVec.zero_or, BitVec.or_zero, BitVec.ofNat_eq_ofNat]
  all_goals apply word_congr; omega

/-- STATUS: The step for vector lanes performs half-delta division steps on `((-f - 1)/2, g)`,
for odd `|f| ≤ 2^63`, `-2^63 ≤ g < 2^63` and `|y| + n ≤ 2^62`. -/
theorem lane_run {s : State} (hs : s.Fits (2 ^ 63)) (n : Nat) (hy : |s.y| + n ≤ 2 ^ 62) :
    Nat.repeat laneStep n (halvedRegs s) = halvedRegs (run halfDelta s n) :=
  repeat_rep (R := fun _ w s => w = halvedRegs s) (by norm_num)
    (fun _ _ _ h hs hy => h ▸ lane_step hs hy) rfl hs n hy

theorem word_or_pow {a : Int} {m : Nat} (h0 : 0 ≤ a) (h1 : a < 2 ^ m) (hm : m < 64) :
    word a ||| word (2 ^ m) = word (a + 2 ^ m) := by
  lift a to Nat using h0
  have hp : 2 ^ m ≤ 2 ^ 63 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h1' : a < 2 ^ m := by exact_mod_cast h1
  have e : ∀ n : Nat, n < 2 ^ 64 → (word n).toNat = n := fun n hn => by
    have := word_toNat n; omega
  apply BitVec.eq_of_toNat_eq
  rw [show ((2 : Int) ^ m) = ((2 ^ m : Nat) : Int) by push_cast; rfl, ← Nat.cast_add,
    BitVec.toNat_or, e _ (by omega), e _ (by omega), e _ (by omega), Nat.or_comm, add_comm]
  simpa using (Nat.two_pow_add_eq_or_of_lt h1' 1).symm

theorem madd52lo_word (c a b : Int) :
    ∃ m : Int, madd52lo (word c) (word a) (word b) = word (c + m) ∧ (2 : Int) ^ 52 ∣ m - a * b := by
  refine ⟨_, by simp only [madd52lo, word_and_low _ (show 52 ≤ 64 by norm_num), word_mul, word_add]; rfl, ?_⟩
  rw [← Int.mul_emod]; exact Int.dvd_emod_sub_self

/-- What the words at the end hold, for the state `t` after the group and its matrix `T`. -/
structure LanesEnd.Holds (o : LanesEnd) (k : Nat) (T : Mat) (t : State) : Prop where
  u : o.u = word T.conj.u
  v : o.v = word T.conj.v
  q : o.q = word T.conj.q
  r : o.r = word T.conj.r
  X : (2 : Int) ^ k ∣ o.X.toNat - (-t.f - 1)
  Y : (2 : Int) ^ k ∣ o.Y.toNat - t.g

theorem lanesInit_eq {N : Nat} (h1 : 1 ≤ N) (h30 : N ≤ 30) (s : State) (ho : s.f % 2 = 1)
    {X Y : Word} (hX : (2 : Int) ^ N ∣ X.toNat - (-s.f - 1)) (hY : (2 : Int) ^ N ∣ Y.toNat - s.g) :
    lanesInit N X Y (word (-(s.y + 1))) =
      (halvedRegs ⟨s.y, -(-s.f % 2 ^ N) + -2 ^ 32 * 2 ^ N, s.g % 2 ^ N + 0 * 2 ^ N⟩,
       halvedRegs ⟨s.y, -(-s.f % 2 ^ N) + 0 * 2 ^ N, s.g % 2 ^ N + 2 ^ 32 * 2 ^ N⟩) := by
  obtain ⟨a0, a1, ao⟩ := low_facts h1 (-s.f)
  obtain ⟨b0, b1, -⟩ := low_facts h1 s.g
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have p1 : (2 : Int) ^ n ≤ 2 ^ 29 := pow_le_pow_right₀ (by norm_num) (by omega)
  have p0 : (0 : Int) < 2 ^ n := by positivity
  have ex : (X >>> 1) &&& word (2 ^ n - 1) = word ((-s.f % 2 ^ (n + 1) - 1) / 2) := by
    rw [← word_of_toNat (X >>> 1), word_and_low _ (by omega)]
    congr 1
    have h := shr_dvd (n := 1) (k := n) (w := X) (a := -s.f % 2 ^ (n + 1) - 1) (by
      rw [add_comm]
      convert hX.sub (Int.dvd_emod_sub_self (x := -s.f) (m := 2 ^ (n + 1))) using 1; ring)
    rw [emod_eq_of_dvd_sub h, pow_one]
    rw [pow_succ] at a0 a1 ao ⊢
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have ey : Y &&& word (2 ^ (n + 1) - 1) = word (s.g % 2 ^ (n + 1)) := by
    rw [← word_of_toNat Y, word_and_low _ (by omega), emod_eq_of_dvd_sub hY]
  have e1 : (2 : Int) ^ (31 + (n + 1)) = 2 ^ 32 * 2 ^ n := by ring
  have e2 : (2 : Int) ^ (32 + (n + 1)) = 2 ^ 33 * 2 ^ n := by ring
  have e3 : (2 : Int) ^ (n + 1) = 2 * 2 ^ n := by ring
  simp only [lanesInit, Nat.add_sub_cancel, ex, ey, halvedRegs]
  rw [word_or_pow (by omega) (by omega) (by omega), word_or_pow b0 (by omega) (by omega)]
  generalize -s.f % 2 ^ (n + 1) = a at *
  generalize s.g % 2 ^ (n + 1) = b at *
  rw [e1, e2, e3]
  simp only [Prod.mk.injEq, Regs.mk.injEq, and_true]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> congr 1 <;> omega

/-- STATUS: A group of `1 ≤ N ≤ 30` half-delta steps in two 64-bit lanes returns, for odd `f`, the
counter, the four entries of the matrix that acts on `(-f, g)` without any division, and the next
`-f - 1` and `g` modulo `2^k` (`k ≤ 52`) if the higher bits were given modulo `2^k` (those of `-f` less
`2^32`). -/
theorem lanesGroup_holds {N k : Nat} (h1 : 1 ≤ N) (h30 : N ≤ 30) (hk : k ≤ 52) (s : State)
    (ho : s.f % 2 = 1) (hy : |s.y| + N ≤ 2 ^ 62) {X Y h0 h1' : Word}
    (hX : (2 : Int) ^ N ∣ X.toNat - (-s.f - 1)) (hY : (2 : Int) ^ N ∣ Y.toNat - s.g)
    (hf : (2 : Int) ^ k ∣ h0.toNat - (-s.f / 2 ^ N - 2 ^ 32))
    (hg : (2 : Int) ^ k ∣ h1'.toNat - s.g / 2 ^ N) :
    (lanesGroup N X Y (word (-(s.y + 1))) h0 h1').1 = word (-((run halfDelta s N).y + 1)) ∧
    (lanesGroup N X Y (word (-(s.y + 1))) h0 h1').2.Holds k (mat halfDelta s N)
      (run halfDelta s N) := by
  have ei := lanesInit_eq h1 h30 s ho hX hY
  obtain ⟨a0, a1, ao⟩ := low_facts h1 (-s.f)
  obtain ⟨b0, b1, -⟩ := low_facts h1 s.g
  have ea := Int.mul_ediv_add_emod (-s.f) (2 ^ N)
  have eb := Int.mul_ediv_add_emod s.g (2 ^ N)
  set a := -s.f % 2 ^ N
  set b := s.g % 2 ^ N
  set F := -s.f / 2 ^ N
  set G := s.g / 2 ^ N
  set s0 : State := ⟨s.y, -a, b⟩ with hs0
  have o0 : s0.f % 2 = 1 := by simp only [hs0]; omega
  have es : s = ⟨s0.y, s0.f + -F * 2 ^ N, s0.g + G * 2 ^ N⟩ := by
    cases s; simp only [hs0, State.mk.injEq, true_and] at *; constructor <;> linarith
  have em : mat halfDelta s N = mat halfDelta s0 N := by
    rw [es]; simpa using (run_add_high halfDelta s0 o0 N 0 (-F) G).2
  have er := run_split halfDelta s0 o0 N (-F) G
  rw [← es] at er
  have p1 : (2 : Int) ^ N ≤ 2 ^ 30 := pow_le_pow_right₀ (by norm_num) h30
  have pe : (2 : Int) ^ N % 2 = 0 := Int.emod_eq_zero_of_dvd (dvd_pow_self 2 (by omega))
  have l0 := lane_run (s := ⟨s.y, -a + -2 ^ 32 * 2 ^ N, b + 0 * 2 ^ N⟩)
    (by simp only [State.Fits]; omega) N hy
  have l1 := lane_run (s := ⟨s.y, -a + 0 * 2 ^ N, b + 2 ^ 32 * 2 ^ N⟩)
    (by simp only [State.Fits]; omega) N hy
  rw [run_split halfDelta s0 o0 N] at l0 l1
  obtain ⟨z1, z2⟩ := run_abs_le halfDelta s0 o0 (B := 2 ^ N - 1)
    (by rw [abs_le]; simp only [hs0]; omega) (by rw [abs_le]; simp only [hs0]; omega) N
  have z3 := run_odd halfDelta s0 o0 N
  obtain ⟨n1, n2⟩ := mat_rowsLe halfDelta s0 N
  simp only [lanesGroup, ei, l0, l1]
  rw [em, er, ← word_of_toNat h0, ← word_of_toNat h1']
  refine ⟨rfl, ?_⟩
  generalize mat halfDelta s0 N = T at *
  generalize run halfDelta s0 N = t at *
  generalize (h0.toNat : Int) = x at *
  generalize (h1'.toNat : Int) = y at *
  simp only [Int.abs_eq_natAbs] at n1 n2 z1 z2
  have eu : sar (word ((-(t.f + (T.u * -2 ^ 32 + T.v * 0)) - 1) / 2) + word (2 ^ 30)) 31 = word T.u := by
    rw [word_add, sar_word (by omega) (by omega)]; congr 1; omega
  have ev : sar (word ((-(t.f + (T.u * 0 + T.v * 2 ^ 32)) - 1) / 2) + word (2 ^ 30)) 31 = word (-T.v) := by
    rw [word_add, sar_word (by omega) (by omega)]; congr 1; omega
  have eq : sar (word (t.g + (T.q * -2 ^ 32 + T.r * 0)) + word (2 ^ 31)) 32 = word (-T.q) := by
    rw [word_add, sar_word (by omega) (by omega)]; congr 1; omega
  have er' : sar (word (t.g + (T.q * 0 + T.r * 2 ^ 32)) + word (2 ^ 31)) 32 = word T.r := by
    rw [word_add, sar_word (by omega) (by omega)]; congr 1; omega
  simp only [lanesFinish, halvedRegs, eu, ev, eq, er', ← word_zero]
  rw [word_add ((-(t.f + (T.u * -2 ^ 32 + T.v * 0)) - 1) / 2),
    show (-(t.f + (T.u * -2 ^ 32 + T.v * 0)) - 1) / 2 + (-(t.f + (T.u * -2 ^ 32 + T.v * 0)) - 1) / 2 =
      -t.f - 1 + T.u * 2 ^ 32 by omega]
  obtain ⟨m1, e1, d1⟩ := madd52lo_word 0 y (-T.v)
  obtain ⟨m2, e2, d2⟩ := madd52lo_word (-t.f - 1 + T.u * 2 ^ 32) x T.u
  obtain ⟨m3, e3, d3⟩ := madd52lo_word 0 y T.r
  obtain ⟨m4, e4, d4⟩ := madd52lo_word (t.g + (T.q * -2 ^ 32 + T.r * 0)) x (-T.q)
  have p52 : (2 : Int) ^ k ∣ 2 ^ 52 := pow_dvd_pow 2 hk
  rw [e1, e2, e3, e4, word_add, word_add]
  refine ⟨rfl, rfl, rfl, rfl, dvd_word (by omega) ?_, dvd_word (by omega) ?_⟩
  · convert ((p52.trans (d1.add d2)).add (hf.mul_left T.u)).add (hg.mul_left (-T.v)) using 1; ring
  · convert ((p52.trans (d3.add d4)).add (hf.mul_left (-T.q))).add (hg.mul_left T.r) using 1; ring

/-! ## Passes of two groups, the matrix applied one pass late -/

/-- The state at the head of pass number `i`.  Stored are `-f`, `g` and their cofactors, one pass
behind, and the waiting matrix `P`; `X, Y` hold the low `N` bits of `-f - 1` and `g` after `2 N i`
steps, and the lanes hold `lanesInit N X Y z`. -/
structure LanesInv (M x : Int) (N i : Nat) (f g d e : Int) (P : Mat) (X Y z : Word) : Prop where
  lag : Lag M x (2 * N) (1 + i * M) (-(run halfDelta (start M x) (2 * N * i)).f)
    (run halfDelta (start M x) (2 * N * i)).g f g d e P
  z : z = word (-((run halfDelta (start M x) (2 * N * i)).y + 1))
  X : (2 : Int) ^ N ∣ X.toNat - (-(run halfDelta (start M x) (2 * N * i)).f - 1)
  Y : (2 : Int) ^ N ∣ Y.toNat - (run halfDelta (start M x) (2 * N * i)).g
  size_f : |f| ≤ M
  size_g : |g| ≤ M

theorem LanesInv.start {M x : Int} (N : Nat) (h0 : 0 ≤ x) (hx : x ≤ M) {X Y : Word}
    (hX : (2 : Int) ^ N ∣ X.toNat - (-M - 1)) (hY : (2 : Int) ^ N ∣ Y.toNat - x) :
    LanesInv M x N 0 (-M) x 0 1 ⟨2 ^ (2 * N), 0, 0, 2 ^ (2 * N)⟩ X Y (word (-1)) where
  lag := by simpa [Inversion.start] using Lag.start M x (2 * N) (.inr rfl)
  z := rfl
  X := hX
  Y := hY
  size_f := by rw [abs_le]; omega
  size_g := by rw [abs_le]; omega

/-- The matrix in the words of a group's end, read as signed numbers. -/
def LanesEnd.mat (o : LanesEnd) : Mat := ⟨o.u.toInt, o.v.toInt, o.q.toInt, o.r.toInt⟩

theorem LanesEnd.Holds.mat_eq {o : LanesEnd} {k : Nat} {T : Mat} {t : State}
    (h : o.Holds k T t) (hT : T.RowsLe (2 ^ 62)) : o.mat = T.conj := by
  obtain ⟨h1, h2⟩ := hT.conj
  simp only [Int.abs_eq_natAbs] at h1 h2
  rw [LanesEnd.mat, h.u, h.v, h.q, h.r, word_toInt (by omega) (by omega),
    word_toInt (by omega) (by omega), word_toInt (by omega) (by omega),
    word_toInt (by omega) (by omega)]

theorem pred_ediv_pow {a : Int} (ha : a % 2 = 1) {N : Nat} (h1 : 1 ≤ N) :
    (a - 1) / 2 ^ N = a / 2 ^ N := by
  obtain ⟨a0, a1, ao⟩ := low_facts h1 a
  have e := Int.mul_ediv_add_emod a (2 ^ N)
  rw [show a - 1 = (a % 2 ^ N - 1) + 2 ^ N * (a / 2 ^ N) by linarith,
    Int.add_mul_ediv_left _ _ (by positivity), Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]

/-- STATUS: One pass of a model in vector lanes (no code runs it): if the long numbers are updated by the waiting
matrix (assumed here as equations between integers) and `fh = f'/2^N - 2^32`, `gh = g'/2^N` modulo
`2^(2N)`, then two groups of `1 ≤ N ≤ 26` steps keep the invariant, with the integer product of their matrices
waiting next (odd `M`, `0 ≤ x ≤ M`, multiples `t` of `M` at most `2^(2N)`). -/
theorem LanesInv.pass {M x : Int} {N i : Nat} {f g d e : Int} {P : Mat} {X Y z : Word}
    (h : LanesInv M x N i f g d e P X Y z) (h1 : 1 ≤ N) (h26 : N ≤ 26) (hi : i < 2 ^ 32)
    (hM : M % 2 = 1) (h0 : 0 ≤ x) (hx : x ≤ M) {f' g' lf lg d' e' t t' : Int} {fh gh : Word}
    (hf : 2 ^ (2 * N) * f' + lf = P.u * f + P.v * g) (hg : 2 ^ (2 * N) * g' + lg = P.q * f + P.r * g)
    (lf0 : 0 ≤ lf ∧ lf < 2 ^ (2 * N)) (lg0 : 0 ≤ lg ∧ lg < 2 ^ (2 * N))
    (hd : 2 ^ (2 * N) * d' = P.u * d + P.v * e + t * M)
    (he : 2 ^ (2 * N) * e' = P.q * d + P.r * e + t' * M)
    (ht : |t| ≤ 2 ^ (2 * N)) (ht' : |t'| ≤ 2 ^ (2 * N))
    (hfh : (2 : Int) ^ (2 * N) ∣ fh.toNat - (f' / 2 ^ N - 2 ^ 32))
    (hgh : (2 : Int) ^ (2 * N) ∣ gh.toNat - g' / 2 ^ N) :
    let A := lanesGroup N X Y z fh gh
    let B := lanesGroup N A.2.X A.2.Y A.1 (A.2.X >>> N) (A.2.Y >>> N)
    A.2.mat.RowsLe (2 ^ N) ∧ B.2.mat.RowsLe (2 ^ N) ∧
    LanesInv M x N (i + 1) f' g' d' e' (B.2.mat.mul A.2.mat) B.2.X B.2.Y B.1 := by
  obtain ⟨lag, rfl, hX, hY, -, -⟩ := h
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
      run halfDelta (run halfDelta (Inversion.start M x) (2 * N * i)) (N + N) := by
    rw [show 2 * N * (i + 1) = 2 * N * i + (N + N) by ring, run_add, halfDelta_drop]
  have hy' : |(run halfDelta (Inversion.start M x) (2 * N * i)).y| ≤ 2 ^ 40 := by
    have : 2 * N * i ≤ 2 * 26 * 2 ^ 32 := by gcongr
    simp only [Inversion.start, abs_zero, zero_add] at hy ⊢; omega
  generalize run halfDelta (Inversion.start M x) (2 * N * i) = s at *
  have p : (2 : Int) ^ N ≤ 2 ^ 62 := pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨a1, a2⟩ := lanesGroup_holds h1 (by omega) (by omega) s ho (by omega) hX hY hfh hgh
  intro A B
  have hy2 := run_y_abs_le halfDelta s N
  have ho2 := run_odd halfDelta s ho N
  have aX := a2.X
  have aY := a2.Y
  rw [two_mul] at aX aY
  have pN : (2 : Int) ^ N ∣ 2 ^ (N + N) := pow_dvd_pow 2 (by omega)
  obtain ⟨b1, b2⟩ := lanesGroup_holds (k := N) h1 (by omega) (by omega) (run halfDelta s N) ho2
    (by omega) (X := A.2.X) (Y := A.2.Y) (h0 := A.2.X >>> N) (h1' := A.2.Y >>> N)
    (pN.trans aX) (pN.trans aY) (by
      have := shr_dvd aX
      rw [pred_ediv_pow (by omega) h1] at this
      convert this.add (pow_dvd_pow (2 : Int) (show N ≤ 32 by omega)) using 1; ring) (shr_dvd aY)
  rw [← a1] at b1 b2
  have ma : A.2.mat = _ := a2.mat_eq ((mat_rowsLe _ _ _).mono p)
  have mb : B.2.mat = _ := b2.mat_eq ((mat_rowsLe _ _ _).mono p)
  have er : run halfDelta (run halfDelta s N) N = run halfDelta s (N + N) := by
    rw [run_add, halfDelta_drop]
  have em : B.2.mat.mul A.2.mat = (mat halfDelta s (N + N)).conj := by
    rw [ma, mb, mat_add, Mat.conj_mul, halfDelta_drop]
  rw [er] at b1 b2
  obtain ⟨m1, m2⟩ := mat_spec halfDelta s ho (N + N)
  refine ⟨ma ▸ (mat_rowsLe _ _ _).conj, mb ▸ (mat_rowsLe _ _ _).conj, ?_, es ▸ b1, es ▸ b2.X,
    es ▸ b2.Y, by simpa using hb.1, hb.2⟩
  rw [es, em, show 1 + ((i + 1 : Nat) : Int) * M = 1 + i * M + M by push_cast; ring]
  refine lag.pass hM (by omega) ht ht' hd he ?_ ?_ ?_ ?_
  · simp only [Mat.conj, two_mul]; linear_combination -m1
  · simp only [Mat.conj, two_mul]; linear_combination m2
  · rw [two_mul]; exact (mat_rowsLe _ _ _).conj
  · intro h; rw [mat_of_g_zero _ _ (hz h)]; rfl

/-- STATUS: The end of that model: after the last update, `d` negated by bit 0 of
lane 0's register is the inverse up to a multiple of `M` if the steps have reached `f = ±1`; it is a
multiple of `M` for `x = 0`; its size is at most `1 + (i + 1) M` (the multiple `t` of `M` added is at
most `2^(2N)`). -/
theorem LanesInv.tail {M x : Int} {N i : Nat} {f g d e : Int} {P : Mat} {X Y z : Word}
    (h : LanesInv M x N i f g d e P X Y z) (h2 : 2 ≤ N) (h30 : N ≤ 30) (hM : M % 2 = 1)
    (h0 : 0 ≤ M) {d' t : Int} (ht : |t| ≤ 2 ^ (2 * N))
    (hd : 2 ^ (2 * N) * d' = P.u * d + P.v * e + t * M) :
    ((run halfDelta (Inversion.start M x) (2 * N * i)).f = 1 ∨
      (run halfDelta (Inversion.start M x) (2 * N * i)).f = -1 →
      M ∣ (if (lanesInit N X Y z).1.a.getLsbD 0 then -d' else d') * x - 1) ∧
    (x = 0 → M ∣ d') ∧ |d'| ≤ 1 + (i + 1) * M := by
  obtain ⟨a1, a2, a3⟩ := h.lag.row hM h0 (s := 1) (.inl rfl) ht (by simpa using hd)
  refine ⟨fun hf => ?_, a3, by linarith⟩
  have ho := run_odd halfDelta (Inversion.start M x) hM (2 * N * i)
  have := a1.final (by simp) (by omega)
  have e : (lanesInit N X Y z).1.a = word ((-(-(-(run halfDelta (Inversion.start M x) (2 * N * i)).f
      % 2 ^ N) + -2 ^ 32 * 2 ^ N) - 1) / 2) := by
    rw [h.z, lanesInit_eq (by omega) h30 _ ho h.X h.Y]; rfl
  have k : ∀ N ≤ 30, 2 ≤ N →
      (word ((-(-(-1 % 2 ^ N) + -2 ^ 32 * 2 ^ N) - 1) / 2)).getLsbD 0 = true ∧
      (word ((-(-(- -1 % 2 ^ N) + -2 ^ 32 * 2 ^ N) - 1) / 2)).getLsbD 0 = false := by decide +kernel
  rw [e]
  rcases hf with hf | hf <;> rw [hf] at this ⊢
  · rw [(k N h30 h2).1]; simpa using this
  · rw [(k N h30 h2).2]; simpa using this

-- A group of 25 steps from `(f, g) = (11, 7)`.
example : (lanesGroup 25 (word (-12)) (word 7) (word (-1)) (word (-1 - 2 ^ 32)) 0).2.mat =
    (mat halfDelta (start 11 7) 25).conj := by decide +kernel

end NistP.Inversion
