import NistP.Cores.P521Ifma256.BitsSound
import NistP.Cores.Common.Spec
import NistP.Cert.Shell.Facts
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Zify
/-! # The scalar of [k]P: k or n - k, whichever is below 2^520 -/
set_option exponentiation.threshold 600
namespace NistP.Cores.P521Ifma256
open Isa NistP.Arith

/-- The words of `K`, then the top word of `k`. -/
def shortFn : Fn :=
  ⟨9, [.op .sub (.c 0xbb6fb71e91386409#64) (.n 0) (.c 0), .op (.borrow 64) (.c 0xbb6fb71e91386409#64) (.n 0) (.c 0),
    .op .sbb (.c 0x3bb5c9b8899c47ae#64) (.n 1) (.n 10), .op (.borrow 64) (.c 0x3bb5c9b8899c47ae#64) (.n 1) (.n 10),
    .op .sbb (.c 0x7fcc0148f709a5d0#64) (.n 2) (.n 12), .op (.borrow 64) (.c 0x7fcc0148f709a5d0#64) (.n 2) (.n 12),
    .op .sbb (.c 0x51868783bf2f966b#64) (.n 3) (.n 14), .op (.borrow 64) (.c 0x51868783bf2f966b#64) (.n 3) (.n 14),
    .op .sbb (.c 0xfffffffffffffffa#64) (.n 4) (.n 16), .op (.borrow 64) (.c 0xfffffffffffffffa#64) (.n 4) (.n 16),
    .op .sbb (.c 0xffffffffffffffff#64) (.n 5) (.n 18), .op (.borrow 64) (.c 0xffffffffffffffff#64) (.n 5) (.n 18),
    .op .sbb (.c 0xffffffffffffffff#64) (.n 6) (.n 20), .op (.borrow 64) (.c 0xffffffffffffffff#64) (.n 6) (.n 20),
    .op .sbb (.c 0xffffffffffffffff#64) (.n 7) (.n 22), .op (.borrow 64) (.c 0xffffffffffffffff#64) (.n 7) (.n 22),
    .op .sbb (.c 0x1ff#64) (.n 8) (.n 24), .cat [⟨.c 0, 0, 8⟩, ⟨.n 8, 8, 1⟩],
    .op .mux (.n 26) (.n 9) (.n 0) , .op .mux (.n 26) (.n 11) (.n 1), .op .mux (.n 26) (.n 13) (.n 2),
    .op .mux (.n 26) (.n 15) (.n 3), .op .mux (.n 26) (.n 17) (.n 4), .op .mux (.n 26) (.n 19) (.n 5),
    .op .mux (.n 26) (.n 21) (.n 6), .op .mux (.n 26) (.n 23) (.n 7), .op .mux (.n 26) (.n 25) (.n 8)],
   [.n 27, .n 28, .n 29, .n 30, .n 31, .n 32, .n 33, .n 34, .n 35, .n 8]⟩

/-- Bits 0 to 519 are those of `K`; bit 584 says that `K = n - k`. -/
def shortNum (k : Nat) : Nat := (if k < 2 ^ 520 then k else params521.n - k) + 2 ^ 576 * (k >>> 512)

theorem baseIn_val {x : List W} (h : (baseIn params521.n fmt521).InRange x) :
    (((baseIn params521.n fmt521).res params521.p x).getD 0 0).val = wordsNat ((List.range 9).map (x.getD · 0)) ∧
      1 ≤ wordsNat ((List.range 9).map (x.getD · 0)) ∧ wordsNat ((List.range 9).map (x.getD · 0)) < params521.n := by
  have e : (limbs 64 0 9).val [] x = (wordsNat ((List.range 9).map (x.getD · 0)) : Nat) := by
    have d : ∀ w : W, dec 0 w = w.toNat := fun w => by have := w.isLt; unfold dec; omega
    have r : ∀ i, i < 9 → Ranges.int [] x i = (x.getD i 0).toNat := fun i hi => by
      rw [Ranges.int_lt _ _ (by unfold vbase; omega)]; exact d _
    simp only [limbs, List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.nil_append,
      List.cons_append, Fe.val, wordsNat, Nat.zero_add]
    simp (disch := decide) only [r]
    push_cast; ring
  have b := h.2.1 _ (List.mem_cons_self ..)
  simp only [baseIn, fmt521, e] at b
  have np : params521.n < params521.p := by decide
  refine ⟨?_, by omega, by omega⟩
  simp only [Side.res, Side.vals, baseIn, fmt521, List.map_cons, List.map_nil, e, List.getD_cons_zero, Int.cast_natCast]
  exact ZMod.val_cast_of_lt (by omega)

theorem low8 (a b c d e f g h : W) : ∃ A : Nat, (∀ t, a.toNat + 2 ^ 64 * (b.toNat + 2 ^ 64 * (c.toNat + 2 ^ 64 * (d.toNat +
    2 ^ 64 * (e.toNat + 2 ^ 64 * (f.toNat + 2 ^ 64 * (g.toNat + 2 ^ 64 * (h.toNat + 2 ^ 64 * t))))))) = A + 2 ^ 512 * t) ∧
    A < 2 ^ 512 := by
  refine ⟨a.toNat + 2 ^ 64 * (b.toNat + 2 ^ 64 * (c.toNat + 2 ^ 64 * (d.toNat +
    2 ^ 64 * (e.toNat + 2 ^ 64 * (f.toNat + 2 ^ 64 * (g.toNat + 2 ^ 64 * h.toNat)))))), fun t => by ring, ?_⟩
  have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt
  have := e.isLt; have := f.isLt; have := g.isLt; have := h.isLt
  omega

open Shell in
theorem shortFn_num (F : Calls) (x : List W) (h : (baseIn params521.n fmt521).InRange x) :
    wordsNat (shortFn.eval F x) = shortNum (((baseIn params521.n fmt521).res params521.p x).getD 0 0).val := by
  obtain ⟨e, lo, hi⟩ := baseIn_val h
  rw [e]
  have s := shortFn.nodes_sat F x (by decide)
  have i := fun j hj => (shortFn.nodes_in F x j hj).symm
  rw [Fn.eval]
  generalize shortFn.nodes F.fn x = σ at s i
  simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.nil_append,
    List.cons_append, i 0 (by decide), i 1 (by decide), i 2 (by decide), i 3 (by decide), i 4 (by decide), i 5 (by decide),
    i 6 (by decide), i 7 (by decide), i 8 (by decide), wordsNat] at lo hi ⊢
  simp only [shortFn, Sat, Stmt.Sat, Stmt.width, Atom.eval, Nat.reduceAdd, List.map_cons, List.map_nil, wordsNat] at s ⊢
  obtain ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4, a5, b5, a6, b6, a7, b7, a8, f, m0, m1, m2, m3, m4, m5, m6, m7, m8, -⟩ := s
  have a0' : σ 9 = Op.eval .sbb 0xbb6fb71e91386409#64 (σ 0) 0 := by rw [a0]; simp [Op.eval]
  have c0 := n_sbb_borrow a0' b0 (by decide)
  have c1 := n_sbb_borrow a1 b1 c0.2
  have c2 := n_sbb_borrow a2 b2 c1.2
  have c3 := n_sbb_borrow a3 b3 c2.2
  have c4 := n_sbb_borrow a4 b4 c3.2
  have c5 := n_sbb_borrow a5 b5 c4.2
  have c6 := n_sbb_borrow a6 b6 c5.2
  have c7 := n_sbb_borrow a7 b7 c6.2
  have c8 := n_sbb a8 c7.2
  have g := n_cat f
  simp only [catNat, Atom.eval, Nat.shiftRight_eq_div_pow] at g
  simp only [shortNum, params521, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
    show (0 : W).toNat = 0 from rfl] at lo hi c0 c1 c2 c3 c4 c5 c6 c7 c8 g ⊢
  obtain ⟨A, hA, A1⟩ := low8 (σ 0) (σ 1) (σ 2) (σ 3) (σ 4) (σ 5) (σ 6) (σ 7)
  obtain ⟨B, hB, B1⟩ := low8 (σ 9) (σ 11) (σ 13) (σ 15) (σ 17) (σ 19) (σ 21) (σ 23)
  have t : B + A = 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa51868783bf2f966b7fcc0148f709a5d03bb5c9b8899c47aebb6fb71e91386409 +
      2 ^ 512 * (σ 24).toNat := by
    have p := hA 0; have q := hB 0
    obtain ⟨c0, -⟩ := c0; obtain ⟨c1, -⟩ := c1; obtain ⟨c2, -⟩ := c2; obtain ⟨c3, -⟩ := c3
    obtain ⟨c4, -⟩ := c4; obtain ⟨c5, -⟩ := c5; obtain ⟨c6, -⟩ := c6; obtain ⟨c7, -⟩ := c7
    zify at p q c0 c1 c2 c3 c4 c5 c6 c7 ⊢
    linear_combination c0 + 2 ^ 64 * c1 + 2 ^ 128 * c2 + 2 ^ 192 * c3 + 2 ^ 256 * c4 + 2 ^ 320 * c5 + 2 ^ 384 * c6 +
      2 ^ 448 * c7 - p - q
  have c7 := c7.2
  simp only [Nat.reducePow] at hA hB
  rw [hA] at lo hi ⊢
  clear c0 c1 c2 c3 c4 c5 c6
  have := (σ 8).isLt
  rcases n_mux m0 with ⟨z, -⟩ | ⟨z, -⟩
  · have e {r b c : W} (h : r = Op.eval .mux (σ 26) b c) : r = c := ((n_mux h).resolve_right fun h => by omega).2
    rw [e m0, e m1, e m2, e m3, e m4, e m5, e m6, e m7, e m8, hA, ite_eq_left (by omega)]
    omega
  · have e {r b c : W} (h : r = Op.eval .mux (σ 26) b c) : r = b := ((n_mux h).resolve_left fun h => by omega).2
    rw [e m0, e m1, e m2, e m3, e m4, e m5, e m6, e m7, e m8, hB, ite_eq_right (by omega)]
    omega

end NistP.Cores.P521Ifma256
