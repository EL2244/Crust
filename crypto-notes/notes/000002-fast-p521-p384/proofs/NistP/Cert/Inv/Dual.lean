import NistP.Cert.Inv.DualDefs
import NistP.Cert.Inv.Front
/-!
# Divsteps in 32-bit vector lanes
-/
namespace NistP.Inversion

theorem lane_toNat (a : Int) : ((lane a).toNat : Int) = a % 2 ^ 32 := ofInt32_toNat a
theorem lane_congr {a b : Int} (h : (a - b) % 2 ^ 32 = 0) : lane a = lane b := ofInt32_congr h
theorem lane_of_toNat (x : Lane) : lane x.toNat = x := by
  apply BitVec.eq_of_toNat_eq
  have := lane_toNat x.toNat; have := x.isLt; omega
theorem lane_add (a b : Int) : lane a + lane b = lane (a + b) := (BitVec.ofInt_add a b).symm
theorem lane_neg (a : Int) : -lane a = lane (-a) := BitVec.ofInt_neg.symm
theorem lane_toInt {a : Int} (h1 : -2 ^ 31 ≤ a) (h2 : a < 2 ^ 31) : (lane a).toInt = a := by
  have := lane_toNat a
  rw [BitVec.toInt_eq_toNat_cond]; split_ifs <;> omega
theorem lane_half_toInt (x : Lane) : x.sshiftRight 1 = lane (x.toInt / 2) := by
  rw [← BitVec.ofInt_toInt (x := x.sshiftRight 1), BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]; rfl
theorem lane_half {a : Int} (h1 : -2 ^ 31 ≤ a) (h2 : a < 2 ^ 31) : (lane a).sshiftRight 1 = lane (a / 2) := by
  rw [lane_half_toInt, lane_toInt h1 h2]

theorem loL_toNat (x : Word) : (loL x).toNat = x.toNat % 2 ^ 32 := BitVec.toNat_setWidth _ _
theorem hiL_toNat (x : Word) : (hiL x).toNat = x.toNat / 2 ^ 32 := by
  have := x.isLt
  rw [hiL, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
theorem pack_toNat (a b : Lane) : (pack a b).toNat = a.toNat + 2 ^ 32 * b.toNat := by
  have := a.isLt; have := b.isLt
  rw [pack, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (a := b.toNat) (by omega), Nat.mod_eq_of_lt (by omega), Nat.or_comm,
    Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt (by omega), Nat.add_comm]
theorem loL_pack (a b : Lane) : loL (pack a b) = a := by
  apply BitVec.eq_of_toNat_eq; have := a.isLt; rw [loL_toNat, pack_toNat]; omega
theorem hiL_pack (a b : Lane) : hiL (pack a b) = b := by
  apply BitVec.eq_of_toNat_eq; have := a.isLt; rw [hiL_toNat, pack_toNat]; omega

theorem topByte_toNat (g : Word) : (topByte g).toNat = (loL g).toNat % 256 * 2 ^ 24 := by
  rw [topByte, BitVec.toNat_shiftLeft, BitVec.toNat_and, show (0xff : Lane).toNat = 2 ^ 8 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq]; omega

theorem msb_lane (x : Lane) : x.msb = decide (2 ^ 31 ≤ x.toNat) := BitVec.msb_eq_decide x

/-- What the control makes of a lane: the three moves. -/
theorem lane_moves {m : Lane} {y g : Int} (hy : |y| < 2 ^ 29) (hm : (m.toNat : Int) = 2 ^ 31 * (g % 2)) :
    (g % 2 = 0 ∧ laneZ m (lane (2 * y + 1)) = lane (2 * (y + 1) + 1) ∧ ∀ a b,
      laneA m a b (lane (2 * y + 1)) = a ∧ laneG m a b (lane (2 * y + 1)) = b.sshiftRight 1) ∨
    (g % 2 = 1 ∧ 0 ≤ y ∧ laneZ m (lane (2 * y + 1)) = lane (2 * -y + 1) ∧ ∀ a b,
      laneA m a b (lane (2 * y + 1)) = b.sshiftRight 1 ∧ laneG m a b (lane (2 * y + 1)) = b.sshiftRight 1 + -a) ∨
    (g % 2 = 1 ∧ y < 0 ∧ laneZ m (lane (2 * y + 1)) = lane (2 * (y + 1) + 1) ∧ ∀ a b,
      laneA m a b (lane (2 * y + 1)) = a ∧ laneG m a b (lane (2 * y + 1)) = b.sshiftRight 1 + a) := by
  rw [abs_lt] at hy
  have two : (2 : Lane) = lane 2 := rfl
  have n1 := lane_toNat (2 * y + 1)
  have n2 := lane_toNat (-(2 * y + 1))
  rcases Int.emod_two_eq_zero_or_one g with hg | hg
  · have e : m = 0 := BitVec.eq_of_toNat_eq (by simp; omega)
    have w : ∀ z, psign z 0 = 0 := fun z => by simp [psign]
    refine .inl ⟨hg, ?_, fun a b => ?_⟩
    · rw [laneZ, e, w, umax, ite_eq_right (by simp), two, lane_add]; congr 1; ring
    · rw [laneA, laneG, e, w, w]; simp
  · have w : psign (lane (2 * y + 1)) m = lane (-(2 * y + 1)) := by
      rw [psign, msb_lane, ite_eq_left (by simp; omega), lane_neg]
    by_cases h : 0 ≤ y
    · have s : (lane (-(2 * y + 1))).msb = true := by rw [msb_lane]; simp only [decide_eq_true_eq]; omega
      refine .inr (.inl ⟨hg, h, ?_, fun a b => ?_⟩)
      · rw [laneZ, w, umax, ite_eq_left (by omega), two, lane_add]; congr 1; ring
      · rw [laneA, laneG, w, psign, s]; simp
    · have s : (lane (-(2 * y + 1))).msb = false := by rw [msb_lane]; simp only [decide_eq_false_iff_not]; omega
      have nz : lane (-(2 * y + 1)) ≠ 0 := fun e => by rw [e] at n2; simp at n2; omega
      refine .inr (.inr ⟨hg, by omega, ?_, fun a b => ?_⟩)
      · rw [laneZ, w, umax, ite_eq_right (by omega), two, lane_add]; congr 1; ring
      · rw [laneA, laneG, w, psign, s, ite_eq_right nz]; simp

theorem half_dvd {x : Lane} {a : Int} {k : Nat} (hk : k + 1 ≤ 32) (h : (2 : Int) ^ (k + 1) ∣ x.toNat - 2 * a) :
    (2 : Int) ^ k ∣ (x.sshiftRight 1).toNat - a := by
  obtain ⟨c, hc⟩ := h
  have p31 : (2 : Int) ^ k ∣ 2 ^ 31 := pow_dvd_pow 2 (by omega)
  have := lane_toNat (x.toInt / 2)
  rw [lane_half_toInt, pow_succ] at *
  have e : (2 : Int) ^ 31 ∣ (lane (x.toInt / 2)).toNat - (a + 2 ^ k * c) := by
    have hc' : (x.toNat : Int) - 2 * a = 2 * (2 ^ k * c) := by linear_combination hc
    generalize (2 : Int) ^ k * c = d at *
    rw [BitVec.toInt_eq_toNat_cond] at *
    split_ifs at * <;> omega
  convert (p31.trans e).add (Dvd.intro c rfl) using 1; ring

theorem add_dvd {x y : Lane} {a b : Int} {k : Nat} (hk : k ≤ 32) (h : (2 : Int) ^ k ∣ x.toNat - a)
    (h' : (2 : Int) ^ k ∣ y.toNat - b) : (2 : Int) ^ k ∣ (x + y).toNat - (a + b) := by
  have e : (2 : Int) ^ 32 ∣ (x + y).toNat - ((x.toNat : Int) + y.toNat) := by rw [BitVec.toNat_add]; omega
  convert (((pow_dvd_pow 2 hk).trans e).add h).add h' using 1; ring

theorem neg_dvd {x : Lane} {a : Int} {k : Nat} (hk : k ≤ 32) (h : (2 : Int) ^ k ∣ x.toNat - a) :
    (2 : Int) ^ k ∣ (-x).toNat - -a := by
  have e : (2 : Int) ^ 32 ∣ (-x).toNat + (x.toNat : Int) := by have := x.isLt; rw [BitVec.toNat_neg]; omega
  convert ((pow_dvd_pow 2 hk).trans e).sub h using 1; ring

/-- STATUS: eight vector instructions on 32-bit lanes perform one half-delta step on the low bits of `f` and `g` and on the matrix of the group, for the 25 steps of a group; the low lanes are exact if the numbers have 25 bits.
It is stated of the model, for odd `f` and |y| + i < 2^29. -/
theorem dual_step {ex : Prop} {i : Nat} {w : DualRegs} {s : State} (h : DualRep ex i w s) (hi : i < 25)
    (ho : s.f % 2 = 1) (hy : |s.y| + i < 2 ^ 29) (hx : ex → s.Fits (2 ^ 24)) : DualRep ex (i + 1) (dualStep w) s := by
  obtain ⟨hu, hv, hq, hr, a1, g1, ⟨z0, z1, z2, z3⟩, hf, hg, ex'⟩ := h
  have hy' := lt_of_le_of_lt (run_y_abs_le halfDelta s i) hy
  have fit := fun e => (hx e).run (by norm_num) halfDelta i
  have odd := run_odd halfDelta s ho i
  obtain ⟨n1, n2⟩ := mat_rowsLe halfDelta s i
  obtain ⟨k, hk⟩ : ∃ k, 25 - i = k + 1 := ⟨24 - i, by omega⟩
  have pk : (2 : Int) ^ k * 2 * 2 ^ i = 2 ^ 25 := by rw [← pow_succ, ← pow_add]; congr 1; omega
  have k0 : (0 : Int) < 2 ^ k := by positivity
  have hm : ((topByte w.g0).toNat : Int) = 2 ^ 31 * ((run halfDelta s i).g % 2) := by
    have := (pow_dvd_pow (2 : Int) (by omega : 8 ≤ 32 - i)).trans hg
    rw [topByte_toNat]; omega
  rw [hk, pow_succ] at hu hv hq hr
  rw [show 32 - i = 32 - (i + 1) + 1 by omega] at hf hg
  have hf' := (pow_dvd_pow (2 : Int) (Nat.le_succ _)).trans hf
  have hh := half_dvd (x := loL w.g0) (k := 32 - (i + 1)) (a := 64 * (run halfDelta s i).g) (by omega) (by convert hg using 1; ring)
  have sz : ∀ x : Int, |x| ≤ 2 ^ i → -2 ^ 25 ≤ 2 ^ k * 2 * x ∧ 2 ^ k * 2 * x ≤ 2 ^ 25 := fun x hx => by
    rw [abs_le] at hx; constructor <;> nlinarith
  have := abs_nonneg (mat halfDelta s i).q; have := abs_nonneg (mat halfDelta s i).r
  have := abs_nonneg (mat halfDelta s i).u
  have zq := sz (mat halfDelta s i).q (by omega)
  have zr := sz (mat halfDelta s i).r (by omega)
  have eq : (lane (2 * (2 ^ k * 2 * (mat halfDelta s i).q))).sshiftRight 1 = lane (2 ^ k * 2 * (mat halfDelta s i).q) := by
    rw [lane_half (by omega) (by omega), Int.mul_ediv_cancel_left _ (by norm_num)]
  have er : (lane (2 * (2 ^ k * 2 * (mat halfDelta s i).r))).sshiftRight 1 = lane (2 ^ k * 2 * (mat halfDelta s i).r) := by
    rw [lane_half (by omega) (by omega), Int.mul_ediv_cancel_left _ (by norm_num)]
  have e0 : (lane 0).sshiftRight 1 = lane 0 := by decide
  have eg : ex → (loL w.g0).sshiftRight 1 = lane (64 * (run halfDelta s i).g) := fun e => by
    obtain ⟨-, -, -, h3, h4⟩ := fit e
    rw [(ex' e).2, lane_half (by omega) (by omega)]; congr 1; omega
  have mv := lane_moves hy' hm
  have hs := half_cases (run halfDelta s i)
  have hT := stepMat_cases halfKind (run halfDelta s i)
  have s1 : sign halfKind.swapAdd = -1 := rfl
  have s2 : sign halfKind.keepAdd = 1 := rfl
  rw [s1, s2] at hT
  have go : ∀ (t' : State) (T : Mat), step halfKind (run halfDelta s i) = t' → stepMat halfKind (run halfDelta s i) = T →
      run halfDelta s (i + 1) = t' ∧ mat halfDelta s (i + 1) = T.mul (mat halfDelta s i) :=
    fun t' T a b => ⟨a, by rw [← b]; rfl⟩
  have k' : 25 - (i + 1) = k := by omega
  generalize run halfDelta s i = t at *
  rw [z0] at z1 z2 z3
  rcases mv with ⟨c, mz, m⟩ | ⟨c, c', mz, m⟩ | ⟨c, c', mz, m⟩
  · obtain ⟨e1, e2⟩ := go ⟨t.y + 1, t.f, t.g / 2⟩ ⟨2, 0, 0, 1⟩
      (by rcases hs with h | h | h | h <;> first | exact h.2.2 | omega)
      (by rcases hT with h | h | h <;> first | exact h.2 | omega)
    constructor <;>
      simp only [dualStep, wordA, wordG, wordZ, loL_pack, hiL_pack, z0, z1, z2, z3, m, mz, e1, e2, k', Mat.mul,
        hu, hv, hq, hr, a1, g1, eq, er, e0, and_self]
    · congr 1; ring
    · congr 1; ring
    · congr 1; ring
    · congr 1; ring
    · exact hf'
    · convert hh using 2; omega
    · exact fun e => ⟨(ex' e).1, by rw [eg e]; congr 1; omega⟩
  · obtain ⟨e1, e2⟩ := go ⟨-t.y, t.g, (t.g - t.f) / 2⟩ ⟨0, 2, -1, 1⟩
      (by rcases hs with h | h | h | h <;> first | exact h.2.2 | omega)
      (by rcases hT with h | h | h <;> first | exact h.2.2 | omega)
    constructor <;>
      simp only [dualStep, wordA, wordG, wordZ, loL_pack, hiL_pack, z0, z1, z2, z3, m, mz, e1, e2, k', Mat.mul,
        hu, hv, hq, hr, a1, g1, eq, er, e0, and_self, lane_neg, lane_add]
    · congr 1; ring
    · congr 1; ring
    · congr 1; ring
    · congr 1; ring
    · rfl
    · exact hh
    · convert add_dvd (by omega) hh (neg_dvd (by omega) hf') using 2; omega
    · exact fun e => ⟨eg e, by rw [eg e, (ex' e).1, lane_neg, lane_add]; congr 1; omega⟩
  · obtain ⟨e1, e2⟩ := go ⟨t.y + 1, t.f, (t.g + t.f) / 2⟩ ⟨2, 0, 1, 1⟩
      (by rcases hs with h | h | h | h <;> first | exact h.2.2 | omega)
      (by rcases hT with h | h | h <;> first | exact h.2.2 | omega)
    constructor <;>
      simp only [dualStep, wordA, wordG, wordZ, loL_pack, hiL_pack, z0, z1, z2, z3, m, mz, e1, e2, k', Mat.mul,
        hu, hv, hq, hr, a1, g1, eq, er, e0, and_self, lane_add]
    · congr 1; ring
    · congr 1; ring
    · congr 1; ring
    · congr 1; ring
    · rfl
    · exact hf'
    · convert add_dvd (by omega) hh hf' using 2; omega
    · exact fun e => ⟨(ex' e).1, by rw [eg e, (ex' e).1, lane_add]; congr 1; omega⟩

/-! ## Start and end of a group -/

/-- The counter in all four lanes. -/
def DualRegs.Counts (w : DualRegs) (y : Int) : Prop :=
  loL w.z0 = lane (2 * y + 1) ∧ hiL w.z0 = loL w.z0 ∧ loL w.z1 = loL w.z0 ∧ hiL w.z1 = loL w.z0

/-- The marks with which a group starts. -/
def DualRegs.Marked (w : DualRegs) : Prop :=
  hiL w.a0 = lane (2 ^ 25) ∧ w.a1 = 0 ∧ hiL w.g0 = 0 ∧ w.g1 = word (2 ^ 58)

/-- The start of a group whose low lanes are right modulo `2^32`. -/
theorem DualRep.start {w : DualRegs} {s : State} (hm : w.Marked) (hz : w.Counts s.y)
    (hf : (2 : Int) ^ 32 ∣ (loL w.a0).toNat - 64 * s.f) (hg : (2 : Int) ^ 32 ∣ (loL w.g0).toNat - 128 * s.g) :
    DualRep True 0 w s := by
  obtain ⟨m1, m2, m3, m4⟩ := hm
  refine ⟨m1, by rw [m2]; rfl, by rw [m3]; rfl, by rw [m4]; rfl, by rw [m2]; rfl, by rw [m4]; rfl, hz, hf, hg, fun _ => ?_⟩
  constructor <;> rw [← lane_of_toNat (loL _)] <;> apply lane_congr <;> simp only [run] <;> omega

theorem DualRep.weaken {ex : Prop} {i : Nat} {w : DualRegs} {s : State} (h : DualRep ex i w s) : DualRep False i w s :=
  ⟨h.u, h.v, h.q, h.r, h.a1, h.g1, h.z, h.f, h.g, False.elim⟩

theorem centre_dvd (g : Int) : (2 : Int) ^ 32 ∣ 128 * g - 128 * centre g := by unfold centre; omega

/-- Half of the lane `128 f` is `64` times the centred residue. -/
theorem half_centre {x : Lane} {f : Int} (h : (2 : Int) ^ 32 ∣ x.toNat - 128 * f) :
    x.sshiftRight 1 = lane (64 * centre f) := by
  have : x = lane (128 * centre f) := by
    rw [← lane_of_toNat x]; apply lane_congr; unfold centre; omega
  rw [this, lane_half (by unfold centre; omega) (by unfold centre; omega)]; congr 1; omega

/-- The start of a first group: the lane of `f` is half of a lane `x = 128 f`, that of `g` is `128 g`, modulo `2^32`. -/
theorem DualRep.start_centred {w : DualRegs} {s : State} (hm : w.Marked) (hz : w.Counts s.y)
    (hf : loL w.a0 = lane (64 * centre s.f)) (hg : (2 : Int) ^ 32 ∣ (loL w.g0).toNat - 128 * s.g) :
    DualRep True 0 w s.centred := by
  refine DualRep.start hm hz ?_ ?_
  · have := lane_toNat (64 * centre s.f)
    rw [hf]; simp only [State.centred]; omega
  · have := centre_dvd s.g
    simp only [State.centred]; omega

theorem centred_fits {s : State} (ho : s.f % 2 = 1) : s.centred.Fits (2 ^ 24) := by
  simp only [State.Fits, State.centred, centre]; omega

/-- The run on the centred low bits and on the whole numbers. -/
theorem centred_run {s : State} (ho : s.f % 2 = 1) :
    mat halfDelta s.centred 25 = mat halfDelta s 25 ∧
    run halfDelta s 25 = ⟨(run halfDelta s.centred 25).y,
      (run halfDelta s.centred 25).f + ((mat halfDelta s 25).u * above s.f + (mat halfDelta s 25).v * above s.g),
      (run halfDelta s.centred 25).g + ((mat halfDelta s 25).q * above s.f + (mat halfDelta s 25).r * above s.g)⟩ ∧
    (run halfDelta s.centred 25).Fits (2 ^ 24) := by
  obtain ⟨er, em⟩ := run_add_high halfDelta s.centred (centred_fits ho).1 25 0 (above s.f) (above s.g)
  have es : (⟨s.centred.y, s.centred.f + above s.f * 2 ^ (25 + 0), s.centred.g + above s.g * 2 ^ (25 + 0)⟩ : State) = s := by
    cases s; simp only [State.centred, centre, above, State.mk.injEq, true_and]; constructor <;> omega
  rw [es] at er em
  rw [← em] at er
  exact ⟨em.symm, by simpa using er, (centred_fits ho).run (by norm_num) _ _⟩

theorem toInt_lanes {x : Word} {a : Int} (h : hiL x = lane a) (h1 : -2 ^ 31 ≤ a) (h2 : a < 2 ^ 31) :
    x.toInt = 2 ^ 32 * a + (loL x).toNat := by
  have e := lane_toNat a
  rw [← h, hiL_toNat] at e
  have := x.isLt
  rw [loL_toNat, BitVec.toInt_eq_toNat_cond]; split_ifs <;> omega

/-- The words at the end of a group, as signed integers. -/
theorem DualRep.ends {ex : Prop} {w : DualRegs} {s : State} (h : DualRep ex 25 w s) :
    w.a0.toInt = 2 ^ 32 * (mat halfDelta s 25).u + (loL w.a0).toNat ∧ w.a1.toInt = 2 ^ 32 * (mat halfDelta s 25).v ∧
    w.g0.toInt = 2 ^ 33 * (mat halfDelta s 25).q + (loL w.g0).toNat ∧ w.g1.toInt = 2 ^ 33 * (mat halfDelta s 25).r ∧
    w.Counts (run halfDelta s 25).y := by
  obtain ⟨n1, n2⟩ := mat_rowsLe halfDelta s 25
  obtain ⟨hu, hv, hq, hr, a1, g1, z, -⟩ := h
  simp only [Nat.sub_self, pow_zero, one_mul] at hu hv hq hr
  simp only [Int.abs_eq_natAbs] at n1 n2
  have l0 : (lane 0).toNat = 0 := rfl
  refine ⟨toInt_lanes hu (by omega) (by omega), ?_, ?_, ?_, z⟩
  · rw [toInt_lanes hv (by omega) (by omega), a1, l0]; simp
  · rw [toInt_lanes hq (by omega) (by omega)]; ring
  · rw [toInt_lanes hr (by omega) (by omega), g1, l0]; simp; ring

/-- The entries of the matrix by arithmetic shifts. -/
theorem DualRep.entries {ex : Prop} {w : DualRegs} {s : State} (h : DualRep ex 25 w s) :
    sar w.a0 32 = word (mat halfDelta s 25).u ∧ sar w.a1 32 = word (mat halfDelta s 25).v ∧
    sar w.g0 33 = word (mat halfDelta s 25).q ∧ sar w.g1 33 = word (mat halfDelta s 25).r := by
  obtain ⟨e1, e2, e3, e4, -⟩ := h.ends
  have k : ∀ (x : Word) (n : Nat), sar x n = word (x.toInt / 2 ^ n) := fun x n => by
    conv_lhs => rw [← word_of_toInt x]
    exact sar_word (by have := x.le_toInt; omega) (by have := @BitVec.toInt_lt 64 x; omega) n
  have := (loL w.a0).isLt; have := (loL w.g0).isLt
  rw [k, k, k, k, e1, e2, e3, e4]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply congrArg word <;> omega

theorem shl_lane {x : Word} {a : Int} (h : loL x = lane a) : x <<< 32 = word (2 ^ 32 * a) := by
  have e := lane_toNat a
  rw [← h, loL_toNat] at e
  rw [← word_of_toNat x, word_shl]; apply word_congr; omega

/-- Four times the exact low results, by two shifts. -/
theorem DualRep.lows {w : DualRegs} {s : State} (h : DualRep True 25 w s) (fit : (run halfDelta s 25).Fits (2 ^ 24)) :
    sar (w.a0 <<< 32) 36 = word (4 * (run halfDelta s 25).f) ∧ sar (w.a1 <<< 32) 36 = word 0 ∧
    sar (w.g0 <<< 32) 37 = word (4 * (run halfDelta s 25).g) ∧ sar (w.g1 <<< 32) 37 = word 0 := by
  obtain ⟨-, f1, f2, f3, f4⟩ := fit
  obtain ⟨a, g⟩ := h.exact trivial
  rw [shl_lane a, shl_lane g, shl_lane h.a1, shl_lane h.g1]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [sar_word (by omega) (by omega)] <;> apply congrArg word <;> omega

/-- The second joint: `2^27 f'' = u (4 f') + v (4 g')`. -/
theorem second_joint {s : State} (ho : s.f % 2 = 1) :
    2 ^ 27 * (run halfDelta s 25).f = (mat halfDelta s 25).u * (4 * s.f) + (mat halfDelta s 25).v * (4 * s.g) ∧
    2 ^ 27 * (run halfDelta s 25).g = (mat halfDelta s 25).q * (4 * s.f) + (mat halfDelta s 25).r * (4 * s.g) := by
  obtain ⟨a, b⟩ := mat_spec halfDelta s ho 25
  constructor
  · linear_combination 4 * a
  · linear_combination 4 * b

/-! ## Passes -/

/-- Registers that describe a state (to use the invariant of the other inversions). -/
def chainOf (s : State) : Chain := ⟨word (64 * (s.f % 2 ^ 26)), word (128 * s.g), word (64 * (s.g % 2 ^ 26)), word s.y⟩

theorem chainOf_starts (s : State) : Starts word (chainOf s) s :=
  ⟨rfl, rfl, .inl (by simp only [chainOf, word_toNat]; omega), rfl⟩

/-- One of the two inversions at the head of a pass, after `n` steps. -/
structure DualInv (M x : Int) (n : Nat) (B f g d e : Int) (P : Mat) (w : DualRegs) : Prop where
  long : FrontInv word halfDelta M x 50 n B f g d e P (chainOf (stateAt halfDelta M x n))
  regs : DualRep True 0 w (stateAt halfDelta M x n).centred

variable {M x B f g d e : Int} {n : Nat} {P : Mat} {w : DualRegs}

theorem DualInv.start (h0 : 0 ≤ x) (hx : x ≤ M) (hw : DualRep True 0 w (start M x).centred) :
    DualInv M x 0 1 M x 0 1 ⟨2 ^ 50, 0, 0, 2 ^ 50⟩ w :=
  ⟨FrontInv.start 50 h0 hx (chainOf_starts _), hw⟩

/-- STATUS: one pass of the two-at-once inversion keeps its invariant, for each of the two.
It is stated for odd `M` and 0 ≤ x ≤ M, given the update of the cofactors and registers that describe the state after the 50 steps. -/
theorem DualInv.pass (h : DualInv M x n B f g d e P w) (hM : M % 2 = 1) (h0 : 0 ≤ x) (hx : x ≤ M) {d' e' t t' : Int}
    (hd : 2 ^ 50 * d' = P.u * d + P.v * e + t * M) (he : 2 ^ 50 * e' = P.q * d + P.r * e + t' * M)
    (ht : |t| ≤ 2 ^ 50) (ht' : |t'| ≤ 2 ^ 50) {w' : DualRegs}
    (hw : DualRep True 0 w' (stateAt halfDelta M x (n + 25 + 25)).centred) :
    DualInv M x (n + 25 + 25) (B + M) (stateAt halfDelta M x n).f (stateAt halfDelta M x n).g d' e'
      ((mat halfDelta (stateAt halfDelta M x (n + 25)) 25).mul (mat halfDelta (stateAt halfDelta M x n) 25)) w' := by
  have := h.long.pass hM h0 hx (N0 := 25) (s0 := 0) (N1 := 25) (s1 := 0) (k := 0) rfl hd he ht ht' (chainOf_starts _)
  simp only [passMat, groupMat, Mat.scale, pow_zero, one_mul, halfDelta_drop] at this
  exact ⟨this, hw⟩

/-- STATUS: the end of the two-at-once inversion: the first row of the last matrix, with the sign from bit 7 of the first lane applied to the result, gives the inverse up to a multiple of `M` if `f = ±1`, and a multiple of `M` for `x = 0`.
It is stated from `DualInv`, for odd `M`. -/
theorem DualInv.tail (h : DualInv M x n B f g d e P w) (hM : M % 2 = 1) (h0 : 0 ≤ M) {d' t sg : Int}
    (hs : sg = if w.a0.getLsbD 7 then -1 else 1) (ht : |t| ≤ 2 ^ 50) (hd : 2 ^ 50 * d' = P.u * d + P.v * e + t * M) :
    ((stateAt halfDelta M x n).f = 1 ∨ (stateAt halfDelta M x n).f = -1 → M ∣ sg * d' * x - 1) ∧
      (x = 0 → M ∣ sg * d') ∧ |sg * d'| ≤ B + M := by
  have s1 : sg = 1 ∨ sg = -1 := by rw [hs]; split_ifs <;> simp
  obtain ⟨a1, a2, a3⟩ := h.long.lag.tail hM h0 s1 (d' := sg * d') (t := sg * t)
    (by rcases s1 with e | e <;> rw [e] <;> simpa using ht) (by linear_combination sg * hd)
  refine ⟨fun hf => a1 ?_, a2, a3⟩
  have e := (h.regs.exact trivial).1
  have b : w.a0.getLsbD 7 = (loL w.a0).getLsbD 7 := by simp [loL]
  simp only [run, State.centred] at e
  generalize (stateAt halfDelta M x n).f = F at *
  rw [hs, b, e]
  rcases hf with rfl | rfl <;> decide +kernel

end NistP.Inversion
