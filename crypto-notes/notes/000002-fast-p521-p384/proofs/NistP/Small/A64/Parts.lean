import NistP.Small.A64.Code384
import NistP.Small.Words.LagInverse
import NistP.Small.Words.Numbers
import Isa.Sym.SlicesSound
import NistP.Word.NormSound
/-! # The small parts, which both fields share -/
namespace NistP.Small.A64
open Isa Isa.Sym NistP.Inversion NistP.Small.Inv
set_option maxRecDepth 10000
set_option exponentiation.threshold 700
set_option maxHeartbeats 1000000
variable {F : Calls} {σ : ℕ → W}

theorem cat_cons (a : Atom) (lo len : ℕ) (r : List Slice) :
    catEval σ (⟨a, lo, len⟩ :: r) = (a.eval σ >>> lo &&& ~~~(BitVec.allOnes 64 <<< len)) ||| catEval σ r <<< len := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [catEval_bit, Sym.bit, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_not, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_allOnes]
  by_cases h : i < len
  · simp [h, hi]
  · simp [h, hi, show i - len < 64 by omega]

theorem sext_eq (w : ℕ) (h : 0 < w ∧ w ≤ 64) (a b c : W) : Op.eval (.sext w) a b c = (a <<< (64 - w)).sshiftRight (64 - w) := by
  apply BitVec.eq_of_toInt_eq
  obtain ⟨k, e⟩ : ∃ k, 64 = w + k := ⟨64 - w, by omega⟩
  have p : (2 : ℕ) ^ 64 = 2 ^ w * 2 ^ k := by rw [← pow_add, ← e]
  have q : (a <<< (64 - w)).toNat = a.toNat % 2 ^ w * 2 ^ k := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show 64 - w = k by omega, p, Nat.mul_mod_mul_right]
  have lt : a.toNat % 2 ^ w < 2 ^ w := Nat.mod_lt _ (by positivity)
  have le : 2 ^ w ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) h.2
  have kp : 0 < 2 ^ k := by positivity
  show (BitVec.ofInt 64 (a.sval w)).toInt = _
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow, BitVec.toInt_eq_toNat_cond (a <<< _), q, show 64 - w = k by omega, W.sval]
  generalize a.toNat % 2 ^ w = v at *
  have c : 2 * (v * 2 ^ k) < 2 ^ 64 ↔ 2 * v < 2 ^ w := by rw [p, ← mul_assoc]; exact Nat.mul_lt_mul_right kp
  simp only [c]
  split
  · rw [BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]; push_cast; rw [Int.mul_ediv_cancel _ (by positivity)]
  · rw [BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega), p]; push_cast; rw [← sub_mul, Int.mul_ediv_cancel _ (by positivity)]

theorem eqz_eq (a b c : W) : Op.eval .eqz a b c = if a = 0 then 1 else 0 := by simp [Op.eval, W.ofBool]
theorem ltu_eq (a b c : W) : Op.eval .ltu a b c = if a < b then 1 else 0 := by simp [Op.eval, W.ofBool, BitVec.lt_def]
theorem mux_eq (a b c : W) : Op.eval .mux a b c = if a = 0 then c else b := by simp [Op.eval]
theorem sar_eq (a c : W) : Op.eval .sar a 63#64 c = a.sshiftRight 63 := rfl
theorem ovf_eq (a : W) : Op.eval (.ovfSub 64) a 0#64 0#64 = 0 := by
  have := a.isLt
  simp only [Op.eval, W.sval, W.ofBool, BitVec.toNat_ofNat]
  rw [if_neg]; simp; split <;> omega
theorem and_eq (a b c : W) : Op.eval .and a b c = a &&& b := rfl
theorem plain_ops (a b c : W) : Op.eval .add a b c = a + b ∧ Op.eval .sub a b c = a - b ∧ Op.eval .mul a b c = a * b ∧ Op.eval .xor a b c = a ^^^ b ∧ Op.eval .or a b c = a ||| b :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem cut_toNat (a r : W) (len : ℕ) :
    ((a &&& ~~~(BitVec.allOnes 64 <<< len)) ||| r <<< len).toNat = (a.toNat % 2 ^ len + 2 ^ len * r.toNat) % 2 ^ 64 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, add_comm, Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (by positivity)), Nat.testBit_mod_two_pow]
  simp only [BitVec.testBit_toNat, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes]
  by_cases h : i < len <;> by_cases k : i < 64 <;> simp [h, k, show i < 64 → i - len < 64 by omega]

theorem sar_toNat (x : W) (k : ℕ) :
    (x.sshiftRight k).toNat = if 2 ^ 63 ≤ x.toNat then 2 ^ 64 - 1 - (2 ^ 64 - 1 - x.toNat) / 2 ^ k else x.toNat / 2 ^ k := by
  simp only [BitVec.toNat_sshiftRight, BitVec.msb_eq_decide, Nat.shiftRight_eq_div_pow, decide_eq_true_eq]

theorem low_toNat (a : W) (k : ℕ) (m : W) (h : m.toNat = 2 ^ k - 1) : (a &&& m).toNat = a.toNat % 2 ^ k := by
  rw [BitVec.toNat_and, h, Nat.and_two_pow_sub_one_eq_mod]

/-- An equation between words, as one between numbers. -/
scoped macro "word_numbers" : tactic => `(tactic| (
  apply BitVec.eq_of_toNat_eq
  simp only [cut_toNat, sar_toNat, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, BitVec.ofNat_eq_ofNat, Nat.reducePow, Nat.reduceMod, Nat.zero_mod]
  (try split_ifs) <;> omega))

/-- An equation between words, bit by bit. -/
scoped macro "word_bits" : tactic => `(tactic| (
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_allOnes,
    BitVec.getLsbD_sshiftRight, BitVec.msb_eq_getLsbD_last]
  interval_cases i <;> simp))

theorem doubled (x : W) : 0#64 >>> 0 &&& ~~~(BitVec.allOnes 64 <<< 1) ||| (x >>> 0 &&& ~~~(BitVec.allOnes 64 <<< 63) ||| (0 : W) <<< 63) <<< 1 = x <<< 1 := by word_bits
theorem shl_one (x : W) : x <<< 1 = 2 * x := by rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.mul_comm]; rfl

set_option hygiene false in
/-- Opens a function on arguments that are written out. -/
macro "open_fn " f:ident : tactic => `(tactic| (
  generalize hx : (_ :: _ : List W) = x
  obtain ⟨σ, s, e, r⟩ := opened (F := ‹Calls›) $f x (by decide) (by subst hx; rfl)
  rw [r]; subst hx; clear r
  simp only [$f:ident, seg, List.range, List.range.loop, List.map, List.cons.injEq, Sat, Stmt.Sat, Stmt.width, evC, evN, Nat.reduceAdd, cat_cons, catEval_nil, plain_ops,
    sext_eq 63 (by decide), sext_eq 62 (by decide), sext_eq 33 (by decide), sext_eq 31 (by decide), ovf_eq, and_eq, sext_eq 32 (by decide), eqz_eq, ltu_eq, mux_eq, sar_eq, Nat.reduceSub, and_true] at s e ⊢))

theorem sign_eq (f : W) : f384.sign.eval F [f] = [(1 - (f &&& 2)) <<< 23] := by
  open_fn f384.sign
  obtain ⟨a, b⟩ := s
  subst e
  have : σ 1 = σ 0 &&& 2 := by rw [a]; word_bits
  have two : σ 0 &&& 2 = 0 ∨ σ 0 &&& 2 = 2 := by
    cases h : (σ 0).getLsbD 1 <;> [left; right] <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;> rw [BitVec.getLsbD_and] <;> interval_cases i <;> first | simpa using h | simp
  rw [b, this]; rcases two with h | h <;> rw [h] <;> rfl

theorem halves_eq (w : W) : Lag.halvesFn.eval F [w] = [w ^^^ Lag.veil true] := by
  open_fn Lag.halvesFn
  simp only [o, k, Sat, Stmt.Sat, Stmt.width, evC, evN, plain_ops, Lag.veil, if_true] at s ⊢
  rw [show BitVec.ofInt 64 0x55555555 = 0x55555555#64 from rfl] at s
  obtain ⟨a, b, c, d, f⟩ := s
  subst e
  rw [show σ 5 = _ from f, show σ 4 = _ from d, show σ 3 = _ from c, b, a]; word_bits

/-- A function without calls that is one part after another. -/
theorem after_of {a b n k : ℕ} {f g h : Fn} (ha : ∀ x, F.fn a x = f.eval F x) (hb : ∀ x, F.fn b x = g.eval F x) (c : NistP.Word.sameFn ((Trie.nil.set a f).set b g) 1 h (Lag.afterFn b a n k) = true) (x) :
    h.eval F x = (Lag.afterFn b a n k).eval F x := NistP.Word.sameFn_sound (fun i t e y => by
      rw [Trie.get_set] at e; split at e
      · cases e; subst_vars; exact hb y
      · rw [Trie.get_set] at e; split at e
        · cases e; subst_vars; exact ha y
        · simp at e) c x

/-- REDUCE, from the trial subtraction and the choice. -/
theorem reduce_of {f : Fn} {m : ℕ} {P} (h : (lessSpec m).Holds ((exposed f).eval F) P) (o : f.outs = nodes 27 9) (n : f.nIn = 9) (hm : 2 * m ≤ 2 ^ 576)
    (s : ∀ x i, i < 9 → f.nodes F.fn x (27 + i) = if f.nodes F.fn x 26 = 0 then f.nodes F.fn x (9 + 2 * i) else f.nodes F.fn x i) (y : List W) :
    (f.eval F y).length = 9 ∧ (y.length = 9 → number y < 2 * m → number (f.eval F y) = number y % m) := by
  refine ⟨by simp [Fn.eval, o, nodes], fun l hy => ?_⟩
  have w : words y (List.range 9) = y := Cert.Inv.range_map_getD l
  obtain ⟨r, v⟩ := in_range (I := (lessSpec m).inp) (gs := [.result (List.range 9) none]) (x := y) (ns := [number y]) (by simp only [lessSpec]; decide +kernel)
    (.cons ⟨⟨by simp [words], fun e he => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
      simp only [List.getElem_zip, List.getElem_map]; exact Nat.le_sub_one_of_lt (BitVec.isLt _), nofun⟩, by rw [wsum_words, w]⟩ .nil)
  obtain ⟨-, r', c⟩ := h y r
  have c := Cert.Inv.Congr.eq0 c 0
  rw [v] at c
  let z := (List.range 9).map fun i => f.nodes F.fn y (9 + 2 * i)
  have ez : (exposed f).eval F y = z ++ [f.nodes F.fn y 26] := by simp [exposed, Fn.eval, Fn.nodes, z, Function.comp_def, Atom.eval]
  have lz := number_lt z
  have e1 : f.nodes F.fn y 26 = 0 → f.eval F y = z := fun c => by
    simp only [Fn.eval, o, nodes_eval]; exact List.map_congr_left fun i hi => by rw [s y i (List.mem_range.1 hi), if_pos c]
  have e2 : f.nodes F.fn y 26 ≠ 0 → f.eval F y = y := fun c => by
    simp only [Fn.eval, o, nodes_eval]; rw [← w]
    exact List.map_congr_left fun i hi => by rw [s _ i (List.mem_range.1 hi), w, if_neg c, f.nodes_in F y i (n ▸ List.mem_range.1 hi)]
  have b := r'.1 _ (.head _)
  have fz := fe_val (rs := (lessSpec m).out.words) (x := z ++ [f.nodes F.fn y 26]) 1 (List.range 9) ((List.range 9).map (64 * ·)) (by simp only [lessSpec]; decide +kernel)
  have wz : words (z ++ [f.nodes F.fn y 26]) (List.range 9) = z := by simp [words, z, List.range, List.range.loop]
  have nz := wsum_words (z ++ [f.nodes F.fn y 26]) (List.range 9)
  rw [List.length_range, wz] at nz
  rw [ez] at b c
  have i9 : (lessSpec m).out.words.int (z ++ [f.nodes F.fn y 26]) 9 = (f.nodes F.fn y 26).toNat := dec0 _
  change _ * _ + Arith.Fe.val _ _ (((List.range 9).zip ((List.range 9).map (64 * ·))).map fun e => (e.1, (1 : ℤ) * 2 ^ e.2)) = (number y : ℤ) - m at c
  rw [fz, wz, nz, i9] at c
  change _ ≤ (1 : ℤ) at b
  erw [i9] at b
  rw [show z.length = 9 by simp [z]] at lz
  clear_value z
  generalize f.nodes F.fn y 26 = w at *
  clear fz wz nz i9 ez r' v r
  obtain ⟨Z, hZ⟩ : ∃ Z, number z = Z := ⟨_, rfl⟩
  rw [hZ] at c lz
  by_cases k : w = 0
  · rw [e1 k, hZ]; subst k
    have : (Z : ℤ) = number y - m := by simpa using c
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  · have : w.toNat = 1 := by have : w.toNat ≠ 0 := fun z => k (BitVec.eq_of_toNat_eq z); omega
    rw [this] at c
    rw [e2 k, Nat.mod_eq_of_lt (by norm_num at c lz; omega)]

macro "choices " f:term : tactic => `(tactic| (
  intro x i hi
  have s := Fn.nodes_sat ‹Calls› $f x (by decide)
  generalize Fn.nodes _ $f x = σ at s ⊢
  have t : Sat ‹Calls› σ 27 ((List.range 9).map fun i => .op .mux (.n 26) (.n i) (.n (9 + 2 * i))) := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  simp only [List.range, List.range.loop, List.map, Sat, Stmt.Sat, Stmt.width, evN, mux_eq, Nat.reduceAdd, Nat.reduceMul] at t
  interval_cases i <;> simp only [t, Nat.reduceAdd, Nat.reduceMul]))

example : ∀ x i, i < 9 → f384.reduceP.nodes F.fn x (27 + i) = if f384.reduceP.nodes F.fn x 26 = 0 then f384.reduceP.nodes F.fn x (9 + 2 * i) else f384.reduceP.nodes F.fn x i := by
  choices f384.reduceP

end NistP.Small.A64
