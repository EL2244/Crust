import NistP.Cores.P384Avx2.RecodeDefs
import NistP.Word.NormSound
import NistP.Arith.NetSound
import NistP.Scalar.RecodeWordsThm
/-! # The recodings on words: proofs -/
namespace NistP.Cores.P384Avx2
open Isa NistP.Word NistP.Arith NistP.Models.P384Avx2

theorem adc_eq (a b c : W) : (Op.eval .adc a b c).toNat + 2 ^ 64 * (Op.eval (.carry 64) a b c).toNat =
    a.toNat + b.toNat + c.toNat % 2 ∧ (Op.eval (.carry 64) a b c).toNat ≤ 1 := by
  have := a.isLt; have := b.isLt
  have e : (c &&& 1).toNat = c.toNat % 2 := by rw [BitVec.toNat_and]; exact Nat.and_one_is_mod _
  simp only [Op.eval, W.ofBool, BitVec.toNat_add, e, decide_eq_true_eq]
  split <;> simp <;> omega

theorem sbb_eq (a b c : W) : (Op.eval .sbb a b c).toNat + b.toNat + c.toNat % 2 =
    a.toNat + 2 ^ 64 * (Op.eval (.borrow 64) a b c).toNat ∧ (Op.eval (.borrow 64) a b c).toNat ≤ 1 := by
  have := a.isLt; have := b.isLt
  have e : (c &&& 1).toNat = c.toNat % 2 := by rw [BitVec.toNat_and]; exact Nat.and_one_is_mod _
  simp only [Op.eval, W.ofBool, BitVec.toNat_sub, e, decide_eq_true_eq]
  split <;> simp <;> omega

theorem add_adc (a b : W) : Op.eval .add a b 0 = Op.eval .adc a b 0 := by simp [Op.eval]

theorem sub_sbb (a b : W) : Op.eval .sub a b 0 = Op.eval .sbb a b 0 := by simp [Op.eval]

theorem half_eq (σ : Nat → W) (a b : Atom) :
    (catEval σ [⟨a, 1, 63⟩, ⟨b, 0, 1⟩]).toNat = (a.eval σ).toNat / 2 + 2 ^ 63 * ((b.eval σ).toNat % 2) := by
  have := (a.eval σ).isLt
  simp only [catEval, catNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

/-- The number in six nodes. -/
def six (σ : Nat → W) (a b c d e f : Nat) : Nat :=
  (σ a).toNat + 2 ^ 64 * (σ b).toNat + 2 ^ 128 * (σ c).toNat + 2 ^ 192 * (σ d).toNat + 2 ^ 256 * (σ e).toNat +
    2 ^ 320 * (σ f).toNat

theorem six_lt (σ : Nat → W) (a b c d e f : Nat) : six σ a b c d e f < 2 ^ 384 := by
  have := (σ a).isLt; have := (σ b).isLt; have := (σ c).isLt; have := (σ d).isLt; have := (σ e).isLt
  have := (σ f).isLt
  unfold six
  omega

theorem carry_mod {c : Nat} (h : c ≤ 1) : c % 2 = c := by omega

theorem kOf_eq (x : List W) : kOf x = six (x.getD · 0) 0 1 2 3 4 5 := by
  simp only [kOf, six, List.range, List.range.loop, List.map, wordsVal]
  omega

theorem kOf_nodes (F : Calls) (f : Fn) (h : f.nIn = 6) (x : List W) : kOf x = six (f.nodes F.fn x) 0 1 2 3 4 5 := by
  have := fun i (hi : i < 6) => f.nodes_in F x i (h ▸ hi)
  simp only [kOf_eq, six, this, Nat.reduceLT]

theorem n_eq : params384.n = 0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973 := rfl

theorem add_sat {F : Calls} {σ : Nat → W} (hs : Sat F σ 6 addPlain.body) (h : six σ 0 1 2 3 4 5 < params384.n) :
    six σ 6 8 10 12 14 16 = six σ 0 1 2 3 4 5 + offset := by
  simp only [addPlain, Sat, Stmt.Sat, Stmt.width, Atom.eval, Nat.reduceAdd, add_adc] at hs
  obtain ⟨a0, c0, a1, c1, a2, c2, a3, c3, a4, c4, a5, -⟩ := hs
  have e0 := adc_eq (σ 0) 0x8989f34a999d6b46 0
  have e1 := adc_eq (σ 1) 0x53f2f926dba7ac42 (σ 7)
  have e2 := adc_eq (σ 2) 0x1c4e593f05e46910 (σ 9)
  have e3 := adc_eq (σ 3) 0 (σ 11)
  have e4 := adc_eq (σ 4) 0 (σ 13)
  have e5 := adc_eq (σ 5) 0 (σ 15)
  rw [← a0, ← c0] at e0; rw [← a1, ← c1] at e1; rw [← a2, ← c2] at e2; rw [← a3, ← c3] at e3; rw [← a4, ← c4] at e4
  rw [← a5] at e5
  generalize (Op.eval (.carry 64) (σ 5) 0 (σ 15)).toNat = t at e5
  rw [carry_mod e0.2] at e1; rw [carry_mod e1.2] at e2; rw [carry_mod e2.2] at e3; rw [carry_mod e3.2] at e4
  rw [carry_mod e4.2] at e5
  replace e0 := e0.1; replace e1 := e1.1; replace e2 := e2.1; replace e3 := e3.1; replace e4 := e4.1
  obtain ⟨e5, t1⟩ := e5
  simp only [BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at e0 e1 e2 e3 e4 e5
  have o : offset = 0x1c4e593f05e4691053f2f926dba7ac428989f34a999d6b46 := by decide +kernel
  have : six σ 6 8 10 12 14 16 + 2 ^ 384 * t = six σ 0 1 2 3 4 5 + offset := by
    simp only [six, o]; clear t1 h; omega
  rw [n_eq] at h
  omega

theorem signs_sat {F : Calls} {σ : Nat → W} (hs : Sat F σ 6 signsBody) (h : six σ 0 1 2 3 4 5 < params384.n) :
    six σ 25 26 27 28 29 30 = signs (six σ 0 1 2 3 4 5) ∧
      σ 31 = if negated (six σ 0 1 2 3 4 5) then 0x8000000000000000 else 0 := by
  simp only [signsBody, Sat, Stmt.Sat, Stmt.width, Atom.eval, Nat.reduceAdd, sub_sbb] at hs
  obtain ⟨a0, c0, a1, c1, a2, c2, a3, c3, a4, c4, a5, lo, ev, m0, m1, m2, m3, m4, m5, s0, s1, s2, s3, s4, s5, fl, -⟩ := hs
  have e0 := sbb_eq 0xecec196accc52973 (σ 0) 0
  have e1 := sbb_eq 0x581a0db248b0a77a (σ 1) (σ 7)
  have e2 := sbb_eq 0xc7634d81f4372ddf (σ 2) (σ 9)
  have e3 := sbb_eq 0xffffffffffffffff (σ 3) (σ 11)
  have e4 := sbb_eq 0xffffffffffffffff (σ 4) (σ 13)
  have e5 := sbb_eq 0xffffffffffffffff (σ 5) (σ 15)
  rw [← a0, ← c0] at e0; rw [← a1, ← c1] at e1; rw [← a2, ← c2] at e2; rw [← a3, ← c3] at e3; rw [← a4, ← c4] at e4
  rw [← a5] at e5
  generalize (Op.eval (.borrow 64) 0xffffffffffffffff (σ 5) (σ 15)).toNat = t at e5
  rw [carry_mod e0.2] at e1; rw [carry_mod e1.2] at e2; rw [carry_mod e2.2] at e3; rw [carry_mod e3.2] at e4
  rw [carry_mod e4.2] at e5
  replace e0 := e0.1; replace e1 := e1.1; replace e2 := e2.1; replace e3 := e3.1; replace e4 := e4.1
  obtain ⟨e5, t1⟩ := e5
  simp only [BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at e0 e1 e2 e3 e4 e5
  have d : six σ 6 8 10 12 14 16 = params384.n - six σ 0 1 2 3 4 5 := by
    have : six σ 6 8 10 12 14 16 + six σ 0 1 2 3 4 5 = params384.n + 2 ^ 384 * t := by
      simp only [six, n_eq]; clear t1 h; omega
    have := six_lt σ 6 8 10 12 14 16
    omega
  have hf : six σ 25 26 27 28 29 30 = six σ 19 20 21 22 23 24 / 2 + 2 ^ 383 := by
    simp only [six, s0, s1, s2, s3, s4, s5, half_eq, Atom.eval, BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat]
    omega
  have lo' : (σ 17).toNat = six σ 0 1 2 3 4 5 % 2 := by
    simp only [lo, six, catEval, catNat, Atom.eval, BitVec.toNat_ofNat]; omega
  unfold signs negated makeOdd
  by_cases p : six σ 0 1 2 3 4 5 % 2 = 1
  · have z : σ 18 = 0 := by
      have : σ 17 ≠ 0 := fun e => by rw [e, p] at lo'; cases lo'
      simp only [ev, Op.eval, W.ofBool, this, decide_false]; rfl
    simp only [z, Op.eval, ite_true] at m0 m1 m2 m3 m4 m5
    rw [ite_eq_left p, hf, fl]
    refine ⟨by simp only [six, m0, m1, m2, m3, m4, m5], ?_⟩
    simp only [catEval, catNat, Atom.eval, z]; rfl
  · have z : σ 18 = 1 := by
      have : σ 17 = 0 := BitVec.eq_of_toNat_eq (by rw [lo']; show _ = 0; omega)
      rw [ev, this]; rfl
    simp only [z, Op.eval, show ¬ (1 : W) = 0 by decide, ite_false] at m0 m1 m2 m3 m4 m5
    rw [ite_eq_right p, hf, fl, ← d]
    refine ⟨by simp only [six, m0, m1, m2, m3, m4, m5], ?_⟩
    simp only [catEval, catNat, Atom.eval, z]; rfl

theorem p_eq : params384.p = 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffff0000000000000000ffffffff := rfl

theorem int_full {rs : Ranges} {i : Nat} (hi : i < vbase) (h : (rs.get i).lo = 0) (x : List W) :
    rs.int x i = (x.getD i 0).toNat := by
  have := (x.getD i 0).isLt
  rw [Ranges.int, vword_lt hi, h, dec]
  omega

theorem kFe_val (x : List W) : kFe.val [] x = kOf x := by
  have e := fun i (hi : i < 6) => int_full (rs := []) (i := i) (Nat.lt_trans hi (by decide)) rfl x
  simp only [kFe, List.range, List.range.loop, List.map, Fe.val, e, Nat.reduceLT, kOf_eq, six]
  omega

theorem kSide_val {x : List W} (h : kSide.InRange x) :
    1 ≤ kOf x ∧ kOf x < params384.n ∧ ((kSide.res params384.p x).getD 0 0).val = kOf x := by
  have r := h.2.1 _ (List.mem_singleton.2 rfl)
  simp only [kSide, kFe_val] at r
  have lt : kOf x < params384.n := by omega
  refine ⟨by omega, lt, ?_⟩
  simp only [Side.res, Side.vals, kSide, List.map, kFe_val, List.getD_cons_zero, Int.cast_natCast]
  exact ZMod.val_cast_of_lt (lt.trans (by decide +kernel))

theorem addPlain_val (F : Calls) {x : List W} (h : kOf x < params384.n) : kOf (addPlain.eval F x) = kOf x + offset := by
  rw [kOf_nodes F addPlain rfl x] at h ⊢
  rw [← add_sat (addPlain.nodes_sat F x (by decide)) h, kOf_eq]
  simp only [six, Fn.eval, show addPlain.outs = [.n 6, .n 8, .n 10, .n 12, .n 14, .n 16] from rfl, List.map,
    List.getD_cons_succ, List.getD_cons_zero, Atom.eval]

theorem wordOf_kOf (y : List W) {i : Nat} (hi : i < 6) : wordOf (kOf y) i = (y.getD i 0).toNat := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [wordOf, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, kOf, testBit_wordsVal]
  by_cases hj : j < 64
  · rw [show (64 * i + j) / 64 = i by omega, show (64 * i + j) % 64 = j by omega]
    simp [hj, hi, BitVec.getLsbD]
  · have := (y.getD i 0).isLt
    rw [Nat.testBit_lt_two_pow (this.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
    simp [hj]

theorem invTop_mul : ((invTop * 2 ^ 63 : Int) : ZMod params384.p) = 1 := by
  have : ((invTop * 2 ^ 63 : Int) : ZMod params384.p) = ((1 : Int) : ZMod params384.p) :=
    (ZMod.intCast_eq_intCast_iff' _ _ _).2 (by decide +kernel)
  simpa using this

/-- The words of the signs of `k`, and whether the result is negated. -/
def RecodeRel (a b : List (ZMod params384.p)) : Prop :=
  b = (List.range 6).map (fun i => (wordOf (signs (a.getD 0 0).val) i : ZMod params384.p)) ++
    [if negated (a.getD 0 0).val then 1 else 0]

/-- STATUS: a function with the normal form of `signsPlain` gives the signs of the odd one of `k` and `n - k`.
It is stated for inputs in the ranges of the input side. -/
theorem recode_meets (F : Calls) (f : Fn) (h : sameFn .nil 0 f signsPlain = true) :
    Meets params384.p kSide signsSide (f.eval F) RecodeRel := by
  intro x hx
  obtain ⟨-, lt, hv⟩ := kSide_val hx
  rw [sameFn_sound (Inlines.nil F) h, RecodeRel, hv]
  have k := kOf_nodes F signsPlain rfl x
  obtain ⟨s, b⟩ := signs_sat (signsPlain.nodes_sat F x (by decide)) (k ▸ lt)
  rw [← k] at s b
  have o : signsPlain.outs = [.n 25, .n 26, .n 27, .n 28, .n 29, .n 30, .c 0, .n 31, .c 0, .c 0] := rfl
  have all : kOf (signsPlain.eval F x) = signs (kOf x) ∧
      ((signsPlain.eval F x).getD 7 0 = if negated (kOf x) then 0x8000000000000000 else 0) ∧
      (signsPlain.eval F x).getD 6 0 = 0 ∧ (signsPlain.eval F x).getD 8 0 = 0 ∧ (signsPlain.eval F x).getD 9 0 = 0 := by
    rw [← s, ← b, kOf_eq]
    simp only [six, Fn.eval, o, List.map, List.getD_cons_succ, List.getD_cons_zero, Atom.eval, and_self]
  generalize signsPlain.eval F x = y at all ⊢
  obtain ⟨s', y7, z⟩ := all
  have e : ∀ i < 10, signsSide.words.int y i = (y.getD i 0).toNat := fun i hi =>
    int_full (hi.trans (by decide)) (by revert i; decide) y
  have e7 : signsSide.words.int y 7 = if negated (kOf x) then 2 ^ 63 else 0 := by
    rw [e 7 (by decide), y7]; split <;> rfl
  refine ⟨⟨?_, by simp [signsSide], by simp [signsSide], ?_⟩, ?_⟩
  · intro q hq
    have : q.1 = 6 ∨ q.1 = 7 ∨ q.1 = 8 ∨ q.1 = 9 := by
      revert q; decide
    rcases this with t | t | t | t <;> rw [t]
    · rw [e 6 (by decide), z.1]; decide
    · rw [e7]; split <;> decide
    · rw [e 8 (by decide), z.2.1]; decide
    · rw [e 9 (by decide), z.2.2]; decide
  · intro q hq
    rw [List.mem_singleton.1 hq, relVal, e7]
    split <;> simp
  · rw [← s']
    show (((List.range 6).map (fun i => [(i, 1)]) ++ [[(7, invTop)]] : List Fe).map (·.val signsSide.words y)).map _ = _
    simp only [List.map_append, List.map_map, List.map_cons, List.map_nil, Fe.val, e7, add_zero]
    refine congrArg₂ (· ++ ·) ?_ (congrArg (fun t => [t]) ?_)
    · apply List.map_congr_left
      intro i hi
      have hi := List.mem_range.1 hi
      simp [Fe.val, e i (by omega), wordOf_kOf y hi]
    · split
      · rw [invTop_mul]
      · simp

theorem wordSide_val {m i : Nat} (hm : m ≤ vbase) (hi : i < m) (x : List W) :
    ((wordSide m).res params384.p x).getD i 0 = ((x.getD i 0).toNat : ZMod params384.p) := by
  simp [Side.res, Side.vals, wordSide, hi, Fe.val, int_full (rs := []) (hi.trans_le hm) rfl x]

theorem val_word {a : Nat} (h : a < 2 ^ 64) : (a : ZMod params384.p).val = a :=
  ZMod.val_cast_of_lt (h.trans (by decide +kernel))

theorem digit_testBit (s j c : Nat) {b : Nat} (hb : b < 4) : (digit s j c).testBit b = s.testBit (digitBit j c b) := by
  rw [digit, Nat.add_comm, show (4 : Nat) = 2 ^ 2 from rfl, Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (by decide)), digitBit]
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  split
  · simp [*]
  · rw [decide_eq_true (show b - 2 < 2 by omega), Bool.true_and]; congr 1; omega

/-- If the arguments are the words of `s`, result `4 c + j` has the digit in its low four bits. -/
def DigitsRel (a b : List (ZMod params384.p)) : Prop :=
  b.length = 96 ∧ ∀ s, (∀ i < 6, a.getD i 0 = (wordOf s i : ZMod params384.p)) →
    ∀ c < 24, ∀ j < 4, (b.getD (4 * c + j) 0).val % 16 = digit s j c

/-- STATUS: a function that passes `digitsCheck` gathers the digits of the four lanes. -/
theorem digits_meets (F : Calls) (f : Fn) (h : digitsCheck f = true) :
    Meets params384.p (wordSide 6) (wordSide 96) (f.eval F) DigitsRel := by
  intro x _
  simp only [digitsCheck, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨hn, -⟩, hw⟩, hb⟩ := h
  refine ⟨by simp [Side.InRange, wordSide], by simp [Side.length_res, wordSide], fun s hs c hc j hj => ?_⟩
  rw [wordSide_val (by decide) (by omega), val_word (BitVec.isLt _)]
  have w : ∀ i < 6, (x.getD i 0).toNat = wordOf s i := fun i hi => by
    have := congrArg ZMod.val (hs i hi)
    rwa [wordSide_val (by decide) hi, val_word (BitVec.isLt _), val_word (a := wordOf s i) (Nat.mod_lt _ (by decide))] at this
  apply Nat.eq_of_testBit_eq
  intro b
  rw [show (16 : Nat) = 2 ^ 4 from rfl, Nat.testBit_mod_two_pow]
  by_cases b4 : b < 4
  · have lt : digitBit j c b / 64 < 6 := by unfold digitBit; split <;> omega
    rw [Fn.eval, Net.getD_map, atomBit_eq (f.nodes_sat F x hw) _ (by omega), hb c hc j hj b b4, digit_testBit _ _ _ b4]
    simp only [srcBit, Atom.eval, f.nodes_in F x _ (hn ▸ lt), w _ lt, wordOf, Nat.testBit_mod_two_pow,
      Nat.testBit_shiftRight, Nat.div_add_mod, b4, Nat.mod_lt _ (show 0 < 64 by decide), decide_true, Bool.true_and]
  · have : digit s j c < 2 ^ 4 := by unfold digit; omega
    rw [Nat.testBit_lt_two_pow (this.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
    simp [b4]

end NistP.Cores.P384Avx2
