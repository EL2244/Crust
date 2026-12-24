import NistP.Cert.Inv.FrontDefs
import NistP.Inversion.InverseAsm
import NistP.Inversion.PackedPublic
/-!
# The steps and joints that the x86-64 inversions share

What happens between groups (the inverse of `f0`, the first column, the high parts, the product of the
matrices) enters only through congruences between integers, so that any code for it will do.
-/
namespace NistP.Inversion

variable {enc : Int → Word} {r : Rule} {s : State} {N sc : Nat}

/-! ## Steps -/

theorem marked_fits (h : N + sc ≤ 28) (ho : s.f % 2 = 1) : (s.marked N sc).Fits (2 ^ 56) := by
  have : (2 : Int) ^ (27 + N + sc) ≤ 2 ^ 55 := pow_le_pow_right₀ (by norm_num) (by omega)
  have : (0 : Int) < 2 ^ (27 + N + sc) := by positivity
  simp only [State.Fits, State.marked]
  generalize (2 : Int) ^ (27 + N + sc) = P at *
  omega

theorem Starts.marked {c : Chain} (hc : Starts enc c s) (N sc : Nat) :
    c.a = word (64 * (s.marked N sc).f) ∧ c.h + word (2 ^ (33 + N + sc)) = word (64 * (s.marked N sc).g) ∧
    ((c.g.toNat : Int) % 256 = 128 * (s.marked N sc).g % 256 ∨
      (c.g.toNat : Int) % 256 = 128 * (s.marked N sc).g % 256 + 1) ∧ c.y = enc (s.marked N sc).y := by
  obtain ⟨ea, eh, eg, ey⟩ := hc
  have e : (2 : Int) ^ (27 + N + sc) = 2 * 2 ^ (26 + N + sc) := by rw [← pow_succ', show 26 + N + sc + 1 = 27 + N + sc by omega]
  refine ⟨ea, ?_, ?_, ey⟩
  · rw [eh, word_add]; apply congrArg word
    simp only [State.marked]
    rw [show 33 + N + sc = 6 + (27 + N + sc) by omega, pow_add]; ring
  · simp only [State.marked, e]
    generalize (2 : Int) ^ (26 + N + sc) = P
    omega

/-- The first ten-instruction step of a group. -/
theorem ten_first {c : Chain} (hc : Starts word c s) (h : N + sc ≤ 28) (ho : s.f % 2 = 1) (hy : |s.y| < 2 ^ 62) :
    Rep word (tenStepSplit c.a c.g (c.h + word (2 ^ (33 + N + sc))) c.y) (run halfDelta (s.marked N sc) 1) := by
  obtain ⟨ea, eh, eg, ey⟩ := hc.marked N sc
  have := tenSplit_step eg (marked_fits h ho) hy
  rw [word_of_toNat] at this
  rw [ea, eh, ey]; exact this

/-- A further ten-instruction step. -/
theorem ten_next (h : N + sc ≤ 28) (ho : s.f % 2 = 1) {i : Nat} (hy : |s.y| + i < 2 ^ 62) {w : Regs Word}
    (hw : Rep word w (run halfDelta (s.marked N sc) i)) :
    Rep word (tenStep w) (run halfDelta (s.marked N sc) (i + 1)) :=
  ten_step hw ((marked_fits h ho).run (by norm_num) _ _)
    (lt_of_le_of_lt (run_y_abs_le halfDelta (s.marked N sc) i) hy)

/-- A step with public sign and increment, the index word and the halved word apart. -/
def splitStep (add inc : Bool) (n a i h c : Word) : Regs Word :=
  ⟨cmov (bzhi (c.setWidth 32) i).msb h a, if add then h + bzhi a i else h - bzhi a i,
    cmov (bzhi (c.setWidth 32) i).msb n (if inc then c + word (1 - 2 ^ 32) else c)⟩

theorem publicStepWith_split (add inc : Bool) (n a g c : Word) :
    publicStepWith paired64 add inc n ⟨a, g, c⟩ = splitStep add inc n a g (sar g 1) c := rfl

theorem threeStep_cases (k : Nat) (a i h c n : Word) :
    (k % 3 = 0 ∧ periodThree k = publicKind false false ∧
      threeStep k a i h c n = (splitStep false false (c.rotateRight 32) a i h c, c.rotateRight 32)) ∨
    (k % 3 = 1 ∧ periodThree k = publicKind false true ∧ threeStep k a i h c n = (splitStep false true n a i h c, n)) ∨
    (k % 3 = 2 ∧ periodThree k = publicKind true true ∧
      threeStep k a i h c n = (splitStep true true (c.rotateRight 32) a i h c, c.rotateRight 32)) := by
  have h3 : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases h3 with e | e | e
  · exact .inl ⟨e, by simp [periodThree, e], by simp [threeStep, splitStep, e]⟩
  · exact .inr (.inl ⟨e, by simp [periodThree, e], by simp [threeStep, splitStep, e]⟩)
  · exact .inr (.inr ⟨e, by simp [periodThree, e], by simp [threeStep, splitStep, e]⟩)

theorem three_split {k : Nat} {t : State} {i n : Word} (hs : t.Fits (2 ^ 56)) (hy : |t.y| < 2 ^ 31)
    (hi : (i.toNat : Int) % 256 = 128 * t.g % 256 ∨ (i.toNat : Int) % 256 = 128 * t.g % 256 + 1)
    (hn : k % 3 = 1 → 0 ≤ t.y → n = paired64.enc (-t.y)) :
    let o := threeStep k (word (64 * t.f)) i (word (64 * t.g)) (paired64.enc t.y) n
    ThreeRep (k + 1) o.1 o.2 (step (periodThree k) t) := by
  have hC := paired64_works
  have hy' : |t.y| ≤ 2 ^ 31 - 1 := by omega
  have neg := (hC t.y (abs_le.1 hy').1 (abs_le.1 hy').2).1
  obtain ⟨h0, -, -, h3, h4⟩ := id hs
  have hh := (scaled_facts (G := word (128 * t.g)) (.inl rfl) h3 h4).1
  have b1 : bzhi (word (64 * t.f)) i = bzhi (word (64 * t.f)) (word (128 * t.g)) := by
    rw [← word_of_toNat i]
    rcases Int.emod_two_eq_zero_or_one t.g with hg | hg
    · rw [bzhi_word_zero _ (i := 128 * t.g) (by omega)]
      rcases hi with hi | hi
      · exact bzhi_word_zero _ (by omega)
      · rw [bzhi_word_one _ (by omega), show 64 * t.f % 2 = 0 by omega]
    · rw [bzhi_high le_rfl _ (by omega), bzhi_high le_rfl _ (by omega)]
  have b2 : ∀ x : BitVec 32, (bzhi x i).msb = (bzhi x (word (128 * t.g))).msb := fun x => by
    rw [← word_of_toNat i]
    rcases Int.emod_two_eq_zero_or_one t.g with hg | hg
    · rw [bzhi_zero (by norm_num) _ (i := 128 * t.g) (by omega)]
      rcases hi with hi | hi
      · rw [bzhi_zero (by norm_num) _ (by omega)]
      · have := index_word (i.toNat : Int)
        have e : (word (i.toNat : Int)).toNat % 256 = 1 := by omega
        unfold bzhi
        rw [e, ite_eq_left (by norm_num), BitVec.msb_and, show (BitVec.ofNat 32 (2 ^ 1 - 1)).msb = false by decide, Bool.and_false]
        rfl
    · rw [bzhi_high (by norm_num) _ (by omega), bzhi_high (by norm_num) _ (by omega)]
  have key := fun add inc n hn => publicStepWith_eq hC add inc hs hy' (n := n) hn
  have key' : ∀ add inc n, (0 ≤ t.y → n = paired64.enc (-t.y)) →
      splitStep add inc n (word (64 * t.f)) i (word (64 * t.g)) (paired64.enc t.y) =
        publicRegs paired64 (step (publicKind add inc) t) := fun add inc n hn => by
    rw [← key add inc n hn, publicRegs, publicStepWith_split, hh, splitStep, splitStep, b1, b2]
  have neg' : (paired64.enc t.y).rotateRight 32 = paired64.enc (-t.y) := neg
  rcases threeStep_cases k (word (64 * t.f)) i (word (64 * t.g)) (paired64.enc t.y) n with
    ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ <;> rw [e1, e2]
  · refine ⟨key' _ _ _ fun _ => neg', fun _ hp => ?_⟩
    rw [← neg_serves_next false t hp]; exact neg'
  · exact ⟨key' _ _ _ (hn h), fun _ => by omega⟩
  · exact ⟨key' _ _ _ fun _ => neg', fun _ => by omega⟩

/-- The first step of a group that starts at step number `k` of the rule of period three. -/
theorem three_first {c : Chain} {k : Nat} {n : Word} (hc : Starts paired64.enc c s) (h : N + sc ≤ 28)
    (ho : s.f % 2 = 1) (hy : |s.y| < 2 ^ 31) (hn : k % 3 = 1 → 0 ≤ s.y → n = paired64.enc (-s.y)) :
    let o := threeStep k c.a c.g (c.h + word (2 ^ (33 + N + sc))) c.y n
    ThreeRep (k + 1) o.1 o.2 (run (periodThree.drop k) (s.marked N sc) 1) := by
  obtain ⟨ea, eh, eg, ey⟩ := hc.marked N sc
  rw [ea, eh, ey]
  exact three_split (marked_fits h ho) hy eg hn

/-- A further step. -/
theorem three_next {k i : Nat} (h : N + sc ≤ 28) (ho : s.f % 2 = 1) (hy : |s.y| + i < 2 ^ 31) {w : Regs Word} {n : Word}
    (hw : ThreeRep (k + i) w n (run (periodThree.drop k) (s.marked N sc) i)) :
    let o := threeStep (k + i) w.a w.g (sar w.g 1) w.c n
    ThreeRep (k + (i + 1)) o.1 o.2 (run (periodThree.drop k) (s.marked N sc) (i + 1)) := by
  have fit := (marked_fits h ho).run (by norm_num) (periodThree.drop k) i
  have hy' := lt_of_le_of_lt (run_y_abs_le (periodThree.drop k) (s.marked N sc) i) hy
  obtain ⟨rfl, hn⟩ := hw
  obtain ⟨-, -, -, h3, h4⟩ := id fit
  simp only [publicRegs, (scaled_facts (.inl rfl) h3 h4).1]
  exact three_split fit hy' (.inl (by rw [word_toNat]; omega)) hn

theorem ThreeRep.rep {k : Nat} {w : Regs Word} {n : Word} (h : ThreeRep k w n s) : Rep paired64.enc w s := by
  obtain ⟨rfl, -⟩ := h
  exact ⟨⟨rfl, .inl rfl⟩, rfl⟩

/-! ## A group in integers -/

theorem odd_cancel {a b : Int} {k : Nat} (ha : a % 2 = 1) (h : (2 : Int) ^ k ∣ b * a) : (2 : Int) ^ k ∣ b := by
  have : IsCoprime (2 : Int) a := ⟨-(a / 2), 1, by omega⟩
  exact (this.pow_left (m := k)).dvd_of_dvd_mul_right h

/-- The run on the low 26 bits, on the marked state, and on the whole numbers. -/
theorem group_ints (r : Rule) (s : State) (ho : s.f % 2 = 1) (h26 : N ≤ 26) (sc : Nat) :
    let t := run r (s.low 26) N
    let T := mat r s N
    2 ^ N * t.f = T.u * (s.f % 2 ^ 26) + T.v * (s.g % 2 ^ 26) ∧
    2 ^ N * t.g = T.q * (s.f % 2 ^ 26) + T.r * (s.g % 2 ^ 26) ∧
    |t.f| < 2 ^ 26 ∧ |t.g| < 2 ^ 26 ∧
    run r s N = ⟨t.y, t.f + 2 ^ (26 - N) * (T.u * (s.f / 2 ^ 26) + T.v * (s.g / 2 ^ 26)),
      t.g + 2 ^ (26 - N) * (T.q * (s.f / 2 ^ 26) + T.r * (s.g / 2 ^ 26))⟩ ∧
    run r (s.marked N sc) N = ⟨t.y, t.f + 2 ^ (27 + sc) * T.v, t.g + 2 ^ (27 + sc) * T.r⟩ := by
  have o0 := s.low_odd ho (by norm_num : 0 < 26)
  obtain ⟨er, em⟩ := run_add_high r (s.low 26) o0 N (26 - N) (s.f / 2 ^ 26) (s.g / 2 ^ 26)
  have es : (⟨(s.low 26).y, (s.low 26).f + s.f / 2 ^ 26 * 2 ^ (N + (26 - N)),
      (s.low 26).g + s.g / 2 ^ 26 * 2 ^ (N + (26 - N))⟩ : State) = s := by
    rw [show N + (26 - N) = 26 by omega]
    cases s; simp only [State.low, State.mk.injEq, true_and]; constructor <;> omega
  rw [es] at er em
  have ep := run_packed r (s.low 26) o0 N (2 ^ (27 + sc))
  rw [← pow_add, show 27 + sc + N = 27 + N + sc by omega] at ep
  obtain ⟨m1, m2⟩ := mat_spec r (s.low 26) o0 N
  obtain ⟨z1, z2⟩ := run_low_abs_lt r s ho (by norm_num : 0 < 26) N
  rw [← em] at er ep m1 m2
  exact ⟨m1, m2, z1, z2, er, ep⟩

theorem groupMat_rows (r : Rule) (s : State) (N sc : Nat) : (groupMat r s N sc).RowsLe (2 ^ (N + sc)) := by
  have := (mat_rowsLe r s N).scale (k := 2 ^ sc) (by positivity)
  rwa [← pow_add, add_comm] at this

theorem kept_abs (r : Rule) (ho : s.f % 2 = 1) (h26 : N ≤ 26) (h : N + sc ≤ 28) :
    |keptF r s N sc| < 2 ^ 62 ∧ |keptG r s N sc| < 2 ^ 62 ∧
    64 ∣ keptF r s N sc ∧ 64 ∣ keptG r s N sc := by
  obtain ⟨-, -, z1, z2, -⟩ := group_ints r s ho h26 sc
  obtain ⟨n1, n2⟩ := groupMat_rows r s N sc
  have p : (2 : Int) ^ (N + sc) ≤ 2 ^ 28 := pow_le_pow_right₀ (by norm_num) h
  have := abs_nonneg (groupMat r s N sc).u; have := abs_nonneg (groupMat r s N sc).q
  have := abs_le.1 (le_refl |(groupMat r s N sc).v|); have := abs_le.1 (le_refl |(groupMat r s N sc).r|)
  rw [abs_lt] at z1 z2
  rw [abs_lt, abs_lt]
  unfold keptF keptG; omega

/-- The new numbers from the kept words, the scaled matrix and the high parts, exactly. -/
theorem high_exact (r : Rule) (ho : s.f % 2 = 1) (h26 : N ≤ 26) (h : N + sc ≤ 32) :
    64 * (run r s N).f = keptF r s N sc + 2 ^ (32 - N - sc) * (s.f / 2 ^ 26) * (groupMat r s N sc).u +
      (2 ^ (32 - N - sc) * (s.g / 2 ^ 26) - 2 ^ 33) * (groupMat r s N sc).v ∧
    64 * (run r s N).g = keptG r s N sc + 2 ^ (32 - N - sc) * (s.f / 2 ^ 26) * (groupMat r s N sc).q +
      (2 ^ (32 - N - sc) * (s.g / 2 ^ 26) - 2 ^ 33) * (groupMat r s N sc).r := by
  obtain ⟨-, -, -, -, e, -⟩ := group_ints r s ho h26 sc
  have p : (2 : Int) ^ (32 - N - sc) * 2 ^ sc = 64 * 2 ^ (26 - N) := by
    rw [← pow_add, show 32 - N - sc + sc = 6 + (26 - N) by omega, pow_add]; norm_num
  rw [e]
  simp only [keptF, keptG, groupMat, Mat.scale]
  constructor
  · linear_combination (-((mat r s N).u * (s.f / 2 ^ 26) + (mat r s N).v * (s.g / 2 ^ 26))) * p
  · linear_combination (-((mat r s N).q * (s.f / 2 ^ 26) + (mat r s N).r * (s.g / 2 ^ 26))) * p

/-- The first column modulo `2^K`, for `nb = -g0/f0` and `na = 2^(N+sc-6)/f0` modulo `2^K`. -/
theorem column_dvd (r : Rule) (ho : s.f % 2 = 1) (h26 : N ≤ 26) (h6 : 6 ≤ N + sc) {K : Nat} (hK : K ≤ 27 + N + sc)
    {na nb : Int} (hb : (2 : Int) ^ K ∣ nb * (s.f % 2 ^ 26) + s.g % 2 ^ 26)
    (ha : (2 : Int) ^ K ∣ na * (s.f % 2 ^ 26) - 2 ^ (N + sc - 6)) :
    (2 : Int) ^ K ∣ (groupMat r s N sc).v * nb + keptF r s N sc * na - (groupMat r s N sc).u ∧
    (2 : Int) ^ K ∣ (groupMat r s N sc).r * nb + keptG r s N sc * na - (groupMat r s N sc).q := by
  obtain ⟨m1, m2, -⟩ := group_ints r s ho h26 sc
  have p : (64 : Int) * 2 ^ (N + sc - 6) = 2 ^ sc * 2 ^ N := by
    rw [← pow_add, show sc + N = 6 + (N + sc - 6) by omega, pow_add 2 6]; norm_num
  have q : (2 : Int) ^ K ∣ 2 ^ 33 * 2 ^ (N + sc - 6) := by
    rw [← pow_add]; exact pow_dvd_pow 2 (by omega)
  have ao : s.f % 2 ^ 26 % 2 = 1 := by omega
  simp only [keptF, keptG, groupMat, Mat.scale] at *
  constructor <;> apply odd_cancel ao
  · convert ((hb.mul_left (2 ^ sc * (mat r s N).v)).add
      (ha.mul_left (64 * (run r (s.low 26) N).f + 2 ^ 33 * (2 ^ sc * (mat r s N).v)))).add
      (q.mul_left (2 ^ sc * (mat r s N).v)) using 1
    linear_combination (2 ^ sc) * m1 + (run r (s.low 26) N).f * p
  · convert ((hb.mul_left (2 ^ sc * (mat r s N).r)).add
      (ha.mul_left (64 * (run r (s.low 26) N).g + 2 ^ 33 * (2 ^ sc * (mat r s N).r)))).add
      (q.mul_left (2 ^ sc * (mat r s N).r)) using 1
    linear_combination (2 ^ sc) * m2 + (run r (s.low 26) N).g * p

/-! ## The joint -/

/-- What the joint leaves after a group from the state `s`. -/
structure JointHolds (enc : Int → Word) (r : Rule) (s : State) (N sc : Nat) (j : Joint) : Prop where
  next : Starts enc j.next (run r s N)
  sa : j.sa = word (keptF r s N sc)
  sh : j.sh = word (keptG r s N sc)
  sv : j.sv = word (groupMat r s N sc).v
  sr : j.sr = word (groupMat r s N sc).r

/-- STATUS: after `N ≤ 26` steps of any rule on the marked low bits, the joint of the x86-64 inversions returns the registers for the next group, the second column of the scaled matrix and the two kept words, for any word `w = 2^(32-N-sc) (g / 2^26 + nb (f / 2^26))` modulo `2^32` with `nb = -g0/f0` modulo `2^26`.
It is stated for odd `f` and `N + sc ≤ 28`. -/
theorem joint_holds (ho : s.f % 2 = 1) (h26 : N ≤ 26) (h : N + sc ≤ 28) {p : Regs Word}
    (rep : Rep enc p (run r (s.marked N sc) N)) {w : Word} {nb : Int}
    (hb : (2 : Int) ^ 26 ∣ nb * (s.f % 2 ^ 26) + s.g % 2 ^ 26)
    (hw : (2 : Int) ^ 32 ∣ w.toNat - 2 ^ (32 - N - sc) * (s.g / 2 ^ 26 + nb * (s.f / 2 ^ 26))) :
    JointHolds enc r s N sc (asmJoint p w) := by
  obtain ⟨m1, m2, z1, z2, er, ep⟩ := group_ints r s ho h26 sc
  obtain ⟨x1, x2⟩ := high_exact (sc := sc) r ho h26 (by omega)
  obtain ⟨n1, n2⟩ := groupMat_rows r s N sc
  have ey : (run r s N).y = (run r (s.low 26) N).y := by rw [er]
  have p28 : (2 : Int) ^ (N + sc) ≤ 2 ^ 28 := pow_le_pow_right₀ (by norm_num) h
  have ao : s.f % 2 ^ 26 % 2 = 1 := by omega
  have hb' := (pow_dvd_pow 2 h26).trans hb
  have pj : (2 : Int) ^ 32 = 2 ^ N * (2 ^ (32 - N - sc) * 2 ^ sc) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have col : ∀ u v x : Int, 2 ^ N * x = u * (s.f % 2 ^ 26) + v * (s.g % 2 ^ 26) →
      (2 : Int) ^ 32 ∣ 2 ^ (32 - N - sc) * ((2 ^ sc * v) * nb - 2 ^ sc * u) := fun u v x hx => by
    have : (2 : Int) ^ N ∣ v * nb - u := by
      apply odd_cancel ao
      convert (hb'.mul_left v).sub (Dvd.intro x rfl) using 1
      linear_combination hx
    rw [pj]
    convert mul_dvd_mul_right this (2 ^ (32 - N - sc) * 2 ^ sc) using 1; ring
  have d1 := col _ _ _ m1
  have d2 := col _ _ _ m2
  rw [ep] at rep
  obtain ⟨⟨pa, pg⟩, pc⟩ := rep
  have e27 : (2 : Int) ^ (27 + sc) = 2 ^ 27 * 2 ^ sc := pow_add _ _ _
  simp only [e27] at pa pg pc
  refine (?_ : ∀ j, j = asmJoint p w → JointHolds enc r s N sc j) _ rfl
  intro j hj
  suffices Starts enc j.next (run r s N) ∧ j.sa = word (keptF r s N sc) ∧ j.sh = word (keptG r s N sc) ∧
      j.sv = word (groupMat r s N sc).v ∧ j.sr = word (groupMat r s N sc).r from
    ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2⟩
  subst hj
  simp only [keptF, keptG, groupMat, Mat.scale, Starts, ey] at *
  generalize run r (s.low 26) N = t at *
  rw [show 64 * (t.f + 2 ^ 27 * 2 ^ sc * (mat r s N).v) = 64 * t.f + 2 ^ 33 * (2 ^ sc * (mat r s N).v) by ring] at pa
  obtain ⟨e, e0, e1, pg⟩ : ∃ e : Int, 0 ≤ e ∧ e ≤ 1 ∧ p.g = word (128 * t.g + e + 2 ^ 34 * (2 ^ sc * (mat r s N).r)) := by
    rcases pg with h | h
    · exact ⟨0, le_rfl, by norm_num, by rw [h]; congr 1; ring⟩
    · exact ⟨1, by norm_num, le_rfl, by rw [h]; congr 1; ring⟩
  generalize 2 ^ sc * (mat r s N).u = U at *
  generalize 2 ^ sc * (mat r s N).v = V at *
  generalize 2 ^ sc * (mat r s N).q = Q at *
  generalize 2 ^ sc * (mat r s N).r = R at *
  generalize (run r s N).f = f2 at *
  generalize (run r s N).g = g2 at *
  generalize (2 : Int) ^ (32 - N - sc) = J at *
  have := abs_nonneg U; have := abs_nonneg Q
  have := abs_le.1 (le_refl |V|); have := abs_le.1 (le_refl |R|)
  rw [abs_lt] at z1 z2
  have ev : sar (word (64 * t.f + 2 ^ 33 * V) + word (2 ^ 32)) 33 = word V := by
    rw [word_add, sar_word (by omega) (by omega), field_high (by omega) (by omega)]
  have er' : sar (word (128 * t.g + e + 2 ^ 34 * R) + word (2 ^ 33)) 34 = word R := by
    rw [word_add, sar_word (by omega) (by omega), field_high (by omega) (by omega)]
  have eh : sar (word (128 * t.g + e + 2 ^ 34 * R)) 1 = word (64 * t.g + 2 ^ 33 * R) := by
    rw [sar_one (by omega) (by omega)]; congr 1; omega
  have jt : ∀ x V U y : Int, (2 : Int) ^ 32 ∣ J * (V * nb - U) →
      64 * y = 64 * x + 2 ^ 33 * V + J * (s.f / 2 ^ 26) * U + (J * (s.g / 2 ^ 26) - 2 ^ 33) * V →
      (2 : Int) ^ 32 ∣ 64 * x + w.toNat * V - 64 * y := by
    intro x V U y d h
    convert (hw.mul_left V).add (d.mul_left (s.f / 2 ^ 26)) using 1
    linear_combination -h
  have j1 := jt _ _ _ _ d1 x1
  have j2 := jt _ _ _ _ d2 x2
  rw [← word_of_toNat w]
  generalize (w.toNat : Int) = W at *
  simp only [asmJoint, pa, pg, pc, ev, er', eh]
  refine ⟨⟨?_, ?_, ?_, trivial⟩, trivial, trivial, trivial, trivial⟩
  · simp only [word_mul, word_add]; apply lo32_eq; omega
  · simp only [word_mul, word_add]; apply lo32_eq; omega
  · simp only [word_two, word_mul, word_add, word_toNat]; omega

/-! ## The inverse of the low bits -/

theorem xor_low5 {a : Int} (x k : Word) (hx : (x.toNat : Int) % 32 = 3 * a % 32) (ha : a % 2 = 1) (c : Nat)
    (key : ∀ b < 32, b % 2 = 1 → (3 * b % 2 ^ 5 ^^^ k.toNat % 2 ^ 5) * b % 32 = c) :
    (((x ^^^ k).toNat : Int) * a) % 32 = c := by
  have h1 : (x ^^^ k).toNat % 2 ^ 5 = x.toNat % 2 ^ 5 ^^^ k.toNat % 2 ^ 5 := by
    rw [BitVec.toNat_xor, Nat.xor_mod_two_pow]
  generalize (x ^^^ k).toNat = i at *
  obtain ⟨b, hb⟩ : ∃ b : Nat, a % 32 = b := ⟨(a % 32).toNat, by omega⟩
  have := key b (by omega) (by omega)
  rw [show 3 * b % 2 ^ 5 = x.toNat % 2 ^ 5 by omega, ← h1] at this
  have h3 : ((i : Int) % 32 * (a % 32)) % 32 = c := by rw [hb]; exact_mod_cast this
  rwa [← Int.mul_emod] at h3

/-- `3 a xor 2` is `1/a` modulo 32. -/
theorem start_pos {a : Int} (ha : a % 2 = 1) {x : Word} (hx : (32 : Int) ∣ x.toNat - 3 * a) :
    (2 : Int) ^ 5 ∣ ((x ^^^ 2#64).toNat : Int) * a - 1 := by
  have := xor_low5 x 2#64 (by omega) ha 1 (by decide)
  omega

/-- `3 a xor -4` is `-1/a` modulo 32. -/
theorem start_neg {a : Int} (ha : a % 2 = 1) {x : Word} (hx : (32 : Int) ∣ x.toNat - 3 * a) :
    (2 : Int) ^ 5 ∣ ((x ^^^ 0xfffffffffffffffc#64).toNat : Int) * a + 1 := by
  have := xor_low5 x 0xfffffffffffffffc#64 (by omega) ha 31 (by decide)
  omega

/-- With `e = 1 + a i`: four factors take five bits to eighty. -/
theorem newton_product {a i : Int} (h : (2 : Int) ^ 5 ∣ i * a + 1) :
    (2 : Int) ^ 80 ∣ i * (1 + (1 + a * i)) * (1 + (1 + a * i) ^ 2) * (1 + (1 + a * i) ^ 4) * (1 + (1 + a * i) ^ 8) * a + 1 := by
  have := pow_dvd_pow_of_dvd h 16
  rw [← pow_mul] at this
  convert this using 1; ring

/-- With `e = a i - 1`: `-1/a = i (e - 1) (1 + e^2) (1 + e^4)` to forty bits. -/
theorem newton_product_neg {a i : Int} (h : (2 : Int) ^ 5 ∣ i * a - 1) :
    (2 : Int) ^ 40 ∣ i * ((a * i - 1) - 1) * (1 + (a * i - 1) ^ 2) * (1 + (a * i - 1) ^ 4) * a + 1 := by
  have := pow_dvd_pow_of_dvd h 8
  rw [← pow_mul] at this
  convert this using 1; ring

/-- Three Newton steps `i ↦ i (2 - a i)`. -/
theorem newton_three {a i : Int} (h : (2 : Int) ^ 5 ∣ i * a - 1) :
    let i1 := i * (2 - a * i); let i2 := i1 * (2 - a * i1); let i3 := i2 * (2 - a * i2)
    (2 : Int) ^ 40 ∣ i3 * a - 1 := newton_inv (newton_inv (newton_inv h))

/-- `nb = b i` and `na = -2^j i` for `i = -1/a`. -/
theorem ratio_dvd {a b i na nb : Int} {K j : Nat} (h : (2 : Int) ^ K ∣ i * a + 1) (hb : (2 : Int) ^ K ∣ nb - b * i)
    (ha : (2 : Int) ^ K ∣ na + 2 ^ j * i) : (2 : Int) ^ K ∣ nb * a + b ∧ (2 : Int) ^ K ∣ na * a - 2 ^ j := by
  constructor
  · convert (hb.mul_left a).add (h.mul_left b) using 1; ring
  · convert (ha.mul_left a).sub (h.mul_left (2 ^ j)) using 1; ring

/-! ## Passes -/

/-- The true state after `n` steps. -/
def stateAt (r : Rule) (M x : Int) (n : Nat) : State := run r (start M x) n

theorem stateAt_add (r : Rule) (M x : Int) (n k : Nat) :
    run (r.drop n) (stateAt r M x n) k = stateAt r M x (n + k) := (run_add r _ n k).symm

theorem stateAt_odd (r : Rule) {M : Int} (hM : M % 2 = 1) (x : Int) (n : Nat) : (stateAt r M x n).f % 2 = 1 :=
  run_odd r _ hM n

theorem stateAt_y (r : Rule) (M x : Int) (n : Nat) : |(stateAt r M x n).y| ≤ n := by
  simpa [start, stateAt] using run_y_abs_le r (start M x) n

/-- After `n` steps: the registers describe the true state, the long numbers are one pass behind, and the
matrix `P`, scaled to `2^K`, waits. -/
structure FrontInv (enc : Int → Word) (r : Rule) (M x : Int) (K n : Nat) (B f g d e : Int) (P : Mat) (c : Chain) : Prop where
  lag : Lag M x K B (stateAt r M x n).f (stateAt r M x n).g f g d e P
  regs : Starts enc c (stateAt r M x n)
  above : -2 ^ K < P.u ∧ -2 ^ K < P.v ∧ -2 ^ K < P.q ∧ -2 ^ K < P.r
  size_f : |f| ≤ M
  size_g : |g| ≤ M

variable {M x B f g d e : Int} {K n : Nat} {P : Mat} {c : Chain}

theorem FrontInv.start (K : Nat) (h0 : 0 ≤ x) (hx : x ≤ M) (hc : Starts enc c (start M x)) :
    FrontInv enc r M x K 0 1 M x 0 1 ⟨2 ^ K, 0, 0, 2 ^ K⟩ c where
  lag := Lag.start M x K (.inl rfl)
  regs := hc
  above := by have : (0 : Int) < 2 ^ K := by positivity
              simp only; omega
  size_f := by rw [abs_le]; omega
  size_g := by rw [abs_le]; omega

/-- The update of `f` and `g` gives the true numbers: any remainder is zero. -/
theorem FrontInv.update (h : FrontInv enc r M x K n B f g d e P c) {f' g' lf lg : Int}
    (hf : 2 ^ K * f' + lf = P.u * f + P.v * g) (hg : 2 ^ K * g' + lg = P.q * f + P.r * g)
    (lf0 : 0 ≤ lf ∧ lf < 2 ^ K) (lg0 : 0 ≤ lg ∧ lg < 2 ^ K) :
    f' = (stateAt r M x n).f ∧ g' = (stateAt r M x n).g :=
  ⟨(eq_of_quotient h.lag.row_f hf lf0.1 lf0.2).1, (eq_of_quotient h.lag.row_g hg lg0.1 lg0.2).1⟩

/-- The matrix of a pass: the second group's times the first's, times `2^k`. -/
def passMat (r : Rule) (M x : Int) (n N0 s0 N1 s1 k : Nat) : Mat :=
  ((groupMat (r.drop (n + N0)) (stateAt r M x (n + N0)) N1 s1).mul
    (groupMat (r.drop n) (stateAt r M x n) N0 s0)).scale (2 ^ k)

theorem passMat_eq (r : Rule) (M x : Int) (n N0 s0 N1 s1 k : Nat) :
    passMat r M x n N0 s0 N1 s1 k = (mat (r.drop n) (stateAt r M x n) (N0 + N1)).scale (2 ^ (k + s1 + s0)) := by
  have e : (r.drop n).drop N0 = r.drop (n + N0) := by funext i; simp [Rule.drop, Nat.add_assoc]
  rw [mat_add, stateAt_add, e]
  simp only [passMat, groupMat, Mat.scale, Mat.mul, Mat.mk.injEq, pow_add]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- STATUS: one pass of an x86-64 inversion, for any rule, group lengths and scales: after the update of the cofactors by the waiting matrix, the true numbers are stored and the product of the two groups' matrices waits.
It is stated for lengths and scales whose sum is at most `K`, odd `M`, 0 ≤ x ≤ M and registers that describe the state after the two groups. -/
theorem FrontInv.pass (h : FrontInv enc r M x K n B f g d e P c) (hM : M % 2 = 1) (h0 : 0 ≤ x) (hx : x ≤ M)
    {N0 s0 N1 s1 k : Nat} (hK : K = k + s1 + s0 + (N0 + N1)) {d' e' t t' : Int}
    (hd : 2 ^ K * d' = P.u * d + P.v * e + t * M) (he : 2 ^ K * e' = P.q * d + P.r * e + t' * M)
    (ht : |t| ≤ 2 ^ K) (ht' : |t'| ≤ 2 ^ K) {c' : Chain} (hc : Starts enc c' (stateAt r M x (n + N0 + N1))) :
    FrontInv enc r M x K (n + N0 + N1) (B + M) (stateAt r M x n).f (stateAt r M x n).g d' e'
      (passMat r M x n N0 s0 N1 s1 k) c' := by
  have ho := stateAt_odd r hM x n
  obtain ⟨m1, m2⟩ := mat_spec (r.drop n) _ ho (N0 + N1)
  rw [stateAt_add, ← Nat.add_assoc] at m1 m2
  have hb := run_abs_le r (Inversion.start M x) hM (B := M)
    (by simp only [Inversion.start]; rw [abs_le]; omega) (by simp only [Inversion.start]; rw [abs_le]; omega) n
  obtain ⟨a1, a2, a3, a4⟩ := mat_entries_gt (r.drop n) (stateAt r M x n) (N0 + N1)
  have rows := (mat_rowsLe (r.drop n) (stateAt r M x n) (N0 + N1)).scale (k := 2 ^ (k + s1 + s0)) (by positivity)
  have pK : (2 : Int) ^ K = 2 ^ (k + s1 + s0) * 2 ^ (N0 + N1) := by rw [hK, pow_add]
  have pp : (0 : Int) < 2 ^ (k + s1 + s0) := by positivity
  rw [passMat_eq]
  refine ⟨h.lag.pass hM (by omega) ht ht' hd he ?_ ?_ (pK ▸ rows) fun hz => ?_, hc, ?_, hb.1, hb.2⟩
  · rw [pK]; simp only [Mat.scale]; linear_combination (2 ^ (k + s1 + s0)) * m1
  · rw [pK]; simp only [Mat.scale]; linear_combination (2 ^ (k + s1 + s0)) * m2
  · rw [mat_of_g_zero _ (stateAt r M x n) (run_of_g_zero r (Inversion.start M x) (Nat.zero_le n) hz).1]; simp [Mat.scale]
  · rw [pK]; simp only [Mat.scale]
    rw [← mul_neg]
    exact ⟨mul_lt_mul_of_pos_left a1 pp, mul_lt_mul_of_pos_left a2 pp, mul_lt_mul_of_pos_left a3 pp,
      mul_lt_mul_of_pos_left a4 pp⟩

/-- The sign of `f = ±1`, from bit 7 of the register `64 f`. -/
def Chain.sign (c : Chain) : Int := if c.a.getLsbD 7 then -1 else 1

/-- STATUS: the end of an x86-64 inversion: the first row of the last matrix, with the sign of `f` applied to the row, gives the inverse up to a multiple of `M` if `f = ±1`, and a multiple of `M` for `x = 0`.
It is stated from `FrontInv`, for odd `M`. -/
theorem FrontInv.tail (h : FrontInv enc r M x K n B f g d e P c) (hM : M % 2 = 1) (h0 : 0 ≤ M) {d' t : Int}
    (ht : |t| ≤ 2 ^ K) (hd : 2 ^ K * d' = c.sign * P.u * d + c.sign * P.v * e + t * M) :
    ((stateAt r M x n).f = 1 ∨ (stateAt r M x n).f = -1 → M ∣ d' * x - 1) ∧ (x = 0 → M ∣ d') ∧ |d'| ≤ B + M := by
  obtain ⟨a1, a2, a3⟩ := h.lag.tail hM h0 (s := c.sign) (by unfold Chain.sign; split_ifs <;> simp) ht hd
  refine ⟨fun hf => a1 ?_, a2, a3⟩
  unfold Chain.sign
  rw [h.regs.1]
  rcases hf with hf | hf <;> rw [hf] <;> decide +kernel

/-- The same with the sign applied to the result. -/
theorem FrontInv.tail_after (h : FrontInv enc r M x K n B f g d e P c) (hM : M % 2 = 1) (h0 : 0 ≤ M) {d' t : Int}
    (ht : |t| ≤ 2 ^ K) (hd : 2 ^ K * d' = P.u * d + P.v * e + t * M) :
    ((stateAt r M x n).f = 1 ∨ (stateAt r M x n).f = -1 → M ∣ c.sign * d' * x - 1) ∧ (x = 0 → M ∣ c.sign * d') ∧
      |c.sign * d'| ≤ B + M :=
  h.tail hM h0 (t := c.sign * t) (by unfold Chain.sign; split_ifs <;> simpa using ht)
    (by linear_combination c.sign * hd)

end NistP.Inversion
