import NistP.Cores.P521AdxBase.Pick
import NistP.Cert.Field.Bridge
import NistP.Cert.Shell.Basic
/-! # P-521, AArch64: the odd one of `k` and `n - k` -/
namespace NistP.Cores.P521A64
open Isa NistP.Arith NistP.Arith.Net NistP.Word NistP.Shell NistP.Cores.P521Comb

set_option exponentiation.threshold 600

/-- Nine words of the odd number with bit `512 + t` set, the mask of `n - k`, two words of zero. -/
def oddRef (t : Nat) : Fn where
  nIn := 9
  body := [.op .sub (.c 0xbb6fb71e91386409) (.n 0) (.c 0), .op (.borrow 64) (.c 0xbb6fb71e91386409) (.n 0) (.c 0),
    .op .sbb (.c 0x3bb5c9b8899c47ae) (.n 1) (.n 10), .op (.borrow 64) (.c 0x3bb5c9b8899c47ae) (.n 1) (.n 10),
    .op .sbb (.c 0x7fcc0148f709a5d0) (.n 2) (.n 12), .op (.borrow 64) (.c 0x7fcc0148f709a5d0) (.n 2) (.n 12),
    .op .sbb (.c 0x51868783bf2f966b) (.n 3) (.n 14), .op (.borrow 64) (.c 0x51868783bf2f966b) (.n 3) (.n 14),
    .op .sbb (.c 0xfffffffffffffffa) (.n 4) (.n 16), .op (.borrow 64) (.c 0xfffffffffffffffa) (.n 4) (.n 16),
    .op .sbb (.c 0xffffffffffffffff) (.n 5) (.n 18), .op (.borrow 64) (.c 0xffffffffffffffff) (.n 5) (.n 18),
    .op .sbb (.c 0xffffffffffffffff) (.n 6) (.n 20), .op (.borrow 64) (.c 0xffffffffffffffff) (.n 6) (.n 20),
    .op .sbb (.c 0xffffffffffffffff) (.n 7) (.n 22), .op (.borrow 64) (.c 0xffffffffffffffff) (.n 7) (.n 22),
    .op .sbb (.c 0x1ff) (.n 8) (.n 24), .cat [⟨.n 0, 0, 1⟩], .op .eqz (.n 26) (.c 0) (.c 0),
    .op .mux (.n 27) (.n 9) (.n 0), .op .mux (.n 27) (.n 11) (.n 1), .op .mux (.n 27) (.n 13) (.n 2),
    .op .mux (.n 27) (.n 15) (.n 3), .op .mux (.n 27) (.n 17) (.n 4), .op .mux (.n 27) (.n 19) (.n 5),
    .op .mux (.n 27) (.n 21) (.n 6), .op .mux (.n 27) (.n 23) (.n 7), .op .mux (.n 27) (.n 25) (.n 8),
    .cat [⟨.n 36, 0, t⟩, ⟨.c 1, 0, 1⟩, ⟨.n 36, t + 1, 63 - t⟩], .op .mux (.n 27) (.c (-1)) (.c 0)]
  outs := ((List.range 8).map fun i => .n (28 + i)) ++ [.n 37, .n 38, .c 0, .c 0]

def oddIs (top : Nat) (f : Fn) : Bool :=
  [522, 526, 528].contains top && sameByCases f (oddRef (top - 512)) [([⟨0, 0, 1⟩], List.range 12)]

theorem eq_sub_of {a k n M t : Nat} (hk : k < n) (ha : a < M) (h : a + k = n + M * t) : a = n - k := by
  cases t with
  | zero => omega
  | succ t => rw [Nat.mul_succ] at h; omega

theorem top_bit {t : Nat} (ht : t = 10 ∨ t = 14 ∨ t = 16) (σ : Nat → W) (l : (σ 36).toNat < 512) :
    (catEval σ [⟨.n 36, 0, t⟩, ⟨.c 1, 0, 1⟩, ⟨.n 36, t + 1, 63 - t⟩]).toNat = (σ 36).toNat + 2 ^ t := by
  rcases ht with rfl | rfl | rfl <;>
    simp only [catEval, catNat, Atom.eval, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, show (1 : W).toNat = 1 from rfl, Nat.reducePow,
      Nat.reduceAdd, Nat.reduceSub] <;> omega

theorem top_word {a b n : Nat} (h : a + 2 ^ 512 * b ≤ n) (hn : n < 2 ^ 521) : b < 512 := by
  by_contra c
  have : 2 ^ 512 * 512 ≤ 2 ^ 512 * b := Nat.mul_le_mul_left _ (by omega)
  have e : (2 : Nat) ^ 521 = 2 ^ 512 * 512 := by decide +kernel
  generalize 2 ^ 512 * b = u at *
  generalize 2 ^ 512 * 512 = w at *
  generalize (2 : Nat) ^ 521 = z at *
  omega

theorem oddRef_eval {t : Nat} (ht : t = 10 ∨ t = 14 ∨ t = 16) (F : Calls) (x : List W) (h : wordsVal (pad 9 x) < params521.n) :
    wordsVal (pad 9 ((oddRef t).eval F x)) = (makeOdd params521.n (wordsVal (pad 9 x))).1 + 2 ^ (512 + t) ∧
      ((oddRef t).eval F x).getD 9 0 = if (makeOdd params521.n (wordsVal (pad 9 x))).2 then -1 else 0 := by
  have hs := (oddRef t).nodes_sat F x (by rcases ht with rfl | rfl | rfl <;> decide +kernel)
  have hin : pad 9 x = (List.range 9).map ((oddRef t).nodes F.fn x) :=
    List.map_congr_left fun j hj => ((oddRef t).nodes_in F x j (List.mem_range.1 hj)).symm
  simp only [Fn.eval]
  generalize (oddRef t).nodes F.fn x = σ at hs hin
  rw [hin] at h ⊢
  obtain ⟨h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27,
    h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, -⟩ := hs
  have e0 := n_sub h9
  have b0 := n_borrow h10 (by simp [Atom.eval])
  have e1 := n_sbb_borrow h11 h12 b0.2
  have e2 := n_sbb_borrow h13 h14 e1.2
  have e3 := n_sbb_borrow h15 h16 e2.2
  have e4 := n_sbb_borrow h17 h18 e3.2
  have e5 := n_sbb_borrow h19 h20 e4.2
  have e6 := n_sbb_borrow h21 h22 e5.2
  have e7 := n_sbb_borrow h23 h24 e6.2
  have e8 := n_sbb h25 e7.2
  have e26 : (σ 26).toNat = (σ 0).toNat % 2 := by
    rw [show σ 26 = _ from h26]; simp [catEval, catNat, Atom.eval]; omega
  replace h27 : σ 27 = W.ofBool (decide (σ 26 = 0)) := h27
  have e37 : (σ 36).toNat < 512 → (σ 37).toNat = (σ 36).toNat + 2 ^ t := fun l => by
    rw [show σ 37 = _ from h37]; exact top_bit ht σ l
  have hn : params521.n = 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa51868783bf2f966b7fcc0148f709a5d03bb5c9b8899c47aebb6fb71e91386409 := by
    decide +kernel
  clear h37
  simp only [oddRef, Stmt.Sat, Stmt.width, Op.eval, Atom.eval, Nat.reduceAdd, BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at *
  have l0 := W.lt (σ 0); have l8 := W.lt (σ 8)
  simp only [pad, List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons, List.map_nil, wordsVal, makeOdd,
    Nat.reduceAdd, Nat.reducePow, hn, Atom.eval, List.getD_cons_zero, List.getD_cons_succ] at h ⊢
  have par : ∀ a b : Nat, (a + 18446744073709551616 * b) % 2 = a % 2 := fun a b => by omega
  have h8 : (σ 8).toNat ≤ 511 := by clear * - h; omega
  rw [Nat.pow_add, par]
  generalize 2 ^ t = T at e37
  by_cases o : (σ 0).toNat % 2 = 1
  · have : σ 26 = 1 := BitVec.eq_of_toNat_eq (by rw [e26, o]; rfl)
    replace h27 : σ 27 = 0#64 := by rw [h27, this]; rfl
    simp only [h27, ite_true] at h28 h29 h30 h31 h32 h33 h34 h35 h36 h38
    rw [h36] at e37
    rw [if_pos o, h28, h29, h30, h31, h32, h33, h34, h35, h38, e37 (by omega)]
    exact ⟨by simp only; ring, rfl⟩
  · have : σ 26 = 0 := BitVec.eq_of_toNat_eq (by rw [e26]; simp; omega)
    replace h27 : σ 27 = 1#64 := by rw [h27, this]; rfl
    simp only [h27, show ¬ 1#64 = 0#64 by decide, ite_false] at h28 h29 h30 h31 h32 h33 h34 h35 h36 h38
    rw [h36] at e37
    obtain ⟨c, f8⟩ : ∃ c, (σ 25).toNat + (σ 8).toNat + (σ 24).toNat = 511 + 18446744073709551616 * c :=
      ⟨if (σ 8).toNat + (σ 24).toNat ≤ 511 then 0 else 1, by have := e7.2; clear * - this e8 h8; split <;> omega⟩
    have f0 : (σ 9).toNat + (σ 0).toNat = 13506215149420700681 + 18446744073709551616 * (σ 10).toNat := by
      clear * - e0 b0 l0; omega
    have hA := wordsVal_lt [σ 9, σ 11, σ 13, σ 15, σ 17, σ 19, σ 21, σ 23, σ 25]
    simp only [wordsVal, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMul, Nat.reducePow] at hA
    have key := eq_sub_of (t := c) h hA (by
      have e1 := e1.1; have e2 := e2.1; have e3 := e3.1; have e4 := e4.1; have e5 := e5.1; have e6 := e6.1; have e7 := e7.1
      zify at f0 e1 e2 e3 e4 e5 e6 e7 f8 ⊢
      linear_combination f0 + 2 ^ 64 * e1 + 2 ^ 128 * e2 + 2 ^ 192 * e3 + 2 ^ 256 * e4 + 2 ^ 320 * e5 + 2 ^ 384 * e6 +
        2 ^ 448 * e7 + 2 ^ 512 * f8)
    have l25 : (σ 25).toNat < 512 := top_word (a := wordsVal [σ 9, σ 11, σ 13, σ 15, σ 17, σ 19, σ 21, σ 23]) (n := params521.n)
      (by rw [hn]; refine le_of_eq_of_le ?_ (key.trans_le (Nat.sub_le _ _)); simp only [wordsVal]; ring) (by decide +kernel)
    rw [if_neg o, h28, h29, h30, h31, h32, h33, h34, h35, h38, e37 l25]
    refine ⟨?_, rfl⟩
    simp only
    rw [← key]; ring

theorem odd_ok {top : Nat} {f : Fn} (h : oddIs top f = true) (F : Calls) : OddOk top (f.eval F) := by
  simp only [oddIs, Bool.and_eq_true, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at h
  intro x hx
  have e : pad 9 (pad 9 x) = pad 9 x := List.map_congr_left fun j hj => (pad_getD (List.mem_range.1 hj) x).symm
  have := oddRef_eval (t := top - 512) (by omega) F (pad 9 x) (e ▸ hx)
  rwa [← sameByCases_sound h.2, e, show 512 + (top - 512) = top by omega] at this

end NistP.Cores.P521A64
