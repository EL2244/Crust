import NistP.Cores.A64P384.Hand
import NistP.Cores.A64P384.Follow
/-!
# Six words and a bit

The vector registers give a product as six words and a bit, below `2^384 + 2^374`.  If the bit is set the words are small, so
`delta` can be added to them (`settleSpec`); the element is brought below `p` by a choice between the words and their sum with `delta` (`chooseSpec`).
-/
set_option exponentiation.threshold 600
namespace NistP.Cores.A64P384.Top
open Isa NistP.Word NistP.Arith Hand

def full (n : Nat) : Ranges := (List.range n).map (·, ⟨0, 2 ^ 64 - 1⟩)

def settleFn : Fn := ⟨7, [], [.n 0, .n 1, .n 2, .n 3, .n 4, .n 5, .n 6]⟩

def settleSpec : Spec where
  m := params384.p
  inp := { words := [(6, ⟨0, 1⟩)], sums := [(seven, ⟨0, 2 ^ 384 + 2 ^ 374⟩)], elems := [seven] }
  out := { words := full 6 ++ [(6, ⟨0, 1⟩)], sums := [(seven, ⟨0, 2 ^ 384 + 2 ^ 374⟩), (six ++ [(6, delta)], ⟨0, 2 ^ 384 - 1⟩)], elems := [seven] }
  prog := same

theorem settle_holds {F : Calls} {f : Fn} (h : f = settleFn) : settleSpec.Holds (f.eval F) (f.Pre F) := by
  subst h
  intro x ⟨hw, hs, _, _⟩
  have e : settleFn.eval F x = [x.getD 0 0, x.getD 1 0, x.getD 2 0, x.getD 3 0, x.getD 4 0, x.getD 5 0, x.getD 6 0] := rfl
  have w6 := hw _ (List.mem_cons_self ..)
  have s := hs _ (List.mem_cons_self ..)
  have a (i : Nat) (hi : i < 7) : settleSpec.inp.words.int x i = (x.getD i 0).toNat :=
    int_zero (by revert i; decide) (Nat.lt_trans hi (by decide)) x
  have b (i : Nat) (hi : i < 7) : settleSpec.out.words.int (settleFn.eval F x) i = (x.getD i 0).toNat := by
    rw [int_zero (by revert i; decide) (Nat.lt_trans hi (by decide)), e]
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => rfl
  have l (i : Nat) : ((x.getD i 0).toNat : Int) < 2 ^ 64 := by have := (x.getD i 0).isLt; omega
  simp only [Fe.val, seven, a, Nat.reduceLT] at s
  rw [a 6 (by decide)] at w6
  change _ ≤ (1 : Int) at w6
  change (0 : Int) ≤ _ ∧ _ ≤ (2 ^ 384 + 2 ^ 374 : Int) at s
  have l0 := l 0; have l1 := l 1; have l2 := l 2; have l3 := l 3; have l4 := l 4; have l5 := l 5
  refine ⟨fun _ h => (nomatch h), ⟨fun e he => ?_, fun e he => ?_, fun _ h => (nomatch h), fun _ h => (nomatch h)⟩, ?_⟩
  · change e ∈ [_, _, _, _, _, _, _] at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [b _ (by decide)]; first | exact w6 | exact Int.le_sub_one_of_lt (l _))
  · simp only [settleSpec, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · change 0 ≤ Fe.val settleSpec.out.words _ _ ∧ Fe.val settleSpec.out.words _ _ ≤ 2 ^ 384 + 2 ^ 374
      simpa only [Fe.val, seven, b, Nat.reduceLT] using s
    · change 0 ≤ Fe.val settleSpec.out.words _ _ ∧ Fe.val settleSpec.out.words _ _ ≤ 2 ^ 384 - 1
      simp only [Fe.val, six, List.cons_append, List.nil_append, b, Nat.reduceLT]
      unfold delta
      by_cases z : (x.getD 6 0).toNat = 0 <;> omega
  · refine congr_same (a := Fe.val settleSpec.out.words _ seven) (b := Fe.val settleSpec.inp.words x seven) ⟨0, ?_⟩
    simp only [Fe.val, seven, a, b, Nat.reduceLT]; omega

/-- The choice by a condition, and by the mask. -/
def byFlag : Fn := ⟨14, [.op .sub (.c 0) (.n 6) (.c 0), .op .sub (.c 0) (.n 13) (.c 0), .op .or (.n 14) (.n 15) (.c 0),
  .op .eqz (.n 16) (.c 0) (.c 0), .op .ltu (.n 17) (.c 1) (.c 0), .op .mux (.n 18) (.n 7) (.n 0), .op .mux (.n 18) (.n 8) (.n 1), .op .mux (.n 18) (.n 9) (.n 2),
  .op .mux (.n 18) (.n 10) (.n 3), .op .mux (.n 18) (.n 11) (.n 4), .op .mux (.n 18) (.n 12) (.n 5)], [.n 19, .n 20, .n 21, .n 22, .n 23, .n 24]⟩

def byMask : Fn := ⟨14, [.op .sub (.c 0) (.n 6) (.c 0), .op .sub (.c 0) (.n 13) (.c 0), .op .or (.n 14) (.n 15) (.c 0),
  .op .xor (.n 0) (.n 7) (.c 0), .op .and (.n 16) (.n 17) (.c 0), .op .xor (.n 0) (.n 18) (.c 0),
  .op .xor (.n 1) (.n 8) (.c 0), .op .and (.n 16) (.n 20) (.c 0), .op .xor (.n 1) (.n 21) (.c 0),
  .op .xor (.n 2) (.n 9) (.c 0), .op .and (.n 16) (.n 23) (.c 0), .op .xor (.n 2) (.n 24) (.c 0),
  .op .xor (.n 3) (.n 10) (.c 0), .op .and (.n 16) (.n 26) (.c 0), .op .xor (.n 3) (.n 27) (.c 0),
  .op .xor (.n 4) (.n 11) (.c 0), .op .and (.n 16) (.n 29) (.c 0), .op .xor (.n 4) (.n 30) (.c 0),
  .op .xor (.n 5) (.n 12) (.c 0), .op .and (.n 16) (.n 32) (.c 0), .op .xor (.n 5) (.n 33) (.c 0)], [.n 19, .n 22, .n 25, .n 28, .n 31, .n 34]⟩

theorem bit {w : W} (h : (w.toNat : Int) ≤ 1) : w = 0 ∨ w = 1 := by
  by_cases z : w.toNat = 0
  · exact .inl (BitVec.eq_of_toNat_eq z)
  · exact .inr (BitVec.eq_of_toNat_eq (show _ = 1 by omega))

theorem chosen {F : Calls} {f : Fn} (h : f = byFlag ∨ f = byMask) {x : List W} (u : x.getD 6 0 = 0 ∨ x.getD 6 0 = 1) (v : x.getD 13 0 = 0 ∨ x.getD 13 0 = 1)
    {c : Nat → W} (hc : ∀ i, c i = if x.getD 6 0 = 0 ∧ x.getD 13 0 = 0 then x.getD i 0 else x.getD (7 + i) 0) : f.eval F x = [c 0, c 1, c 2, c 3, c 4, c 5] := by
  have hm {a b m : W} (ha : a = Op.eval .sub 0 (x.getD 6 0) 0) (hb : b = Op.eval .sub 0 (x.getD 13 0) 0) (h : m = Op.eval .or a b 0) :
      m = if x.getD 6 0 = 0 ∧ x.getD 13 0 = 0 then 0 else -1 := by
    rw [h, ha, hb]; rcases u with u | u <;> rcases v with v | v <;> rw [u, v] <;> decide
  have s := f.nodes_sat F x (by rcases h with rfl | rfl <;> decide)
  have i (j : Nat) (hj : j < 14 := by decide) := f.nodes_in F x j (by rcases h with rfl | rfl <;> exact hj)
  change f.outs.map (·.eval (f.nodes F.fn x)) = _
  generalize f.nodes F.fn x = σ at *
  rcases h with rfl | rfl
  · simp only [byFlag, Sat, Stmt.Sat, Stmt.width, Atom.eval, Nat.reduceAdd, i 0, i 1, i 2, i 3, i 4, i 5, i 6, i 7, i 8, i 9, i 10, i 11, i 12, i 13,
      List.map] at s ⊢
    obtain ⟨a, b, m, z, t, r0, r1, r2, r3, r4, r5, -⟩ := s
    rw [z, hm a b m] at t
    have k (j : Nat) : Op.eval .mux (σ 18) (x.getD (7 + j) 0) (x.getD j 0) = c j := by rw [t, hc]; split <;> rfl
    rw [r0, r1, r2, r3, r4, r5, k 0, k 1, k 2, k 3, k 4, k 5]
  · simp only [byMask, Sat, Stmt.Sat, Stmt.width, Atom.eval, Nat.reduceAdd, i 0, i 1, i 2, i 3, i 4, i 5, i 6, i 7, i 8, i 9, i 10, i 11, i 12, i 13,
      List.map] at s ⊢
    obtain ⟨a, b, m, p0, q0, r0, p1, q1, r1, p2, q2, r2, p3, q3, r3, p4, q4, r4, p5, q5, r5, -⟩ := s
    have k (j : Nat) : Op.eval .xor (x.getD j 0) (Op.eval .and (σ 16) (Op.eval .xor (x.getD j 0) (x.getD (7 + j) 0) 0) 0) 0 = c j := by
      rw [hm a b m, hc]
      split
      · simp [Op.eval]
      · rw [show (-1 : W) = BitVec.allOnes 64 by decide]
        simp only [Op.eval, BitVec.allOnes_and, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
    rw [r0, r1, r2, r3, r4, r5, q0, q1, q2, q3, q4, q5, p0, p1, p2, p3, p4, p5, k 0, k 1, k 2, k 3, k 4, k 5]

def chooseSpec : Spec where
  m := params384.p
  inp := { words := [(6, ⟨0, 1⟩), (13, ⟨0, 1⟩)],
           sums := [(seven, ⟨0, 2 ^ 384 + 2 ^ 374⟩),
             ([(7, 1), (8, 2 ^ 64), (9, 2 ^ 128), (10, 2 ^ 192), (11, 2 ^ 256), (12, 2 ^ 320), (13, 2 ^ 384),
               (0, -1), (1, -1 * 2 ^ 64), (2, -1 * 2 ^ 128), (3, -1 * 2 ^ 192), (4, -1 * 2 ^ 256), (5, -1 * 2 ^ 320)], ⟨delta, delta⟩)],
           elems := [seven] }
  out := { words := full 6, sums := [(six, ⟨0, params384.p⟩)], elems := [six] }
  prog := same

theorem choose_holds {F : Calls} {f : Fn} (h : f = byFlag ∨ f = byMask) : chooseSpec.Holds (f.eval F) (f.Pre F) := by
  intro x ⟨hw, hs, _, _⟩
  have w6 := hw _ (List.mem_cons_self ..)
  have w13 := hw _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have s := hs _ (List.mem_cons_self ..)
  have t := hs _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have a (i : Nat) (hi : i < 14) : chooseSpec.inp.words.int x i = (x.getD i 0).toNat :=
    int_zero (by revert i; decide) (Nat.lt_trans hi (by decide)) x
  rw [a _ (by decide)] at w6 w13
  change _ ≤ (1 : Int) at w6 w13
  let c (i : Nat) : W := if x.getD 6 0 = 0 ∧ x.getD 13 0 = 0 then x.getD i 0 else x.getD (7 + i) 0
  have e : f.eval F x = [c 0, c 1, c 2, c 3, c 4, c 5] ∧ f.Pre F x :=
    ⟨chosen h (bit w6) (bit w13) fun _ => rfl, pre_of_plain (by rcases h with rfl | rfl <;> rfl) x⟩
  have b (i : Nat) (hi : i < 6) : chooseSpec.out.words.int (f.eval F x) i = (c i).toNat := by
    rw [int_zero (by revert i; decide) (Nat.lt_trans hi (by decide)), e.1]
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl
  have l (i : Nat) : ((x.getD i 0).toNat : Int) < 2 ^ 64 := by have := (x.getD i 0).isLt; omega
  have lc (i : Nat) : ((c i).toNat : Int) < 2 ^ 64 := by have := (c i).isLt; omega
  have P : (params384.p : Int) = 2 ^ 384 - delta := by decide
  simp only [Fe.val, seven, a, Nat.reduceLT] at s t
  change (0 : Int) ≤ _ ∧ _ ≤ (2 ^ 384 + 2 ^ 374 : Int) at s
  change delta ≤ _ ∧ _ ≤ delta at t
  have l0 := l 0; have l1 := l 1; have l2 := l 2; have l3 := l 3; have l4 := l 4; have l5 := l 5
  have l7 := l 7; have l8 := l 8; have l9 := l 9; have l10 := l 10; have l11 := l 11; have l12 := l 12
  have v : Fe.val chooseSpec.out.words (f.eval F x) six = Fe.val chooseSpec.inp.words x seven - (if x.getD 6 0 = 0 ∧ x.getD 13 0 = 0 then 0 else params384.p) ∧
      0 ≤ Fe.val chooseSpec.out.words (f.eval F x) six ∧ Fe.val chooseSpec.out.words (f.eval F x) six ≤ params384.p := by
    simp only [Fe.val, six, seven, a, b, c, Nat.reduceLT, Nat.reduceAdd]
    rw [P]
    unfold delta at *
    by_cases z : x.getD 6 0 = 0 ∧ x.getD 13 0 = 0
    · have u : (x.getD 6 0).toNat = 0 := by rw [z.1]; rfl
      have v : (x.getD 13 0).toNat = 0 := by rw [z.2]; rfl
      simp only [if_pos z]; omega
    · have : (x.getD 6 0).toNat ≠ 0 ∨ (x.getD 13 0).toNat ≠ 0 :=
        (not_and_or.1 z).imp (fun h e => h (BitVec.eq_of_toNat_eq e)) fun h e => h (BitVec.eq_of_toNat_eq e)
      simp only [if_neg z]; omega
  refine ⟨e.2, ⟨fun e he => ?_, fun e he => ?_, fun _ h => (nomatch h), fun _ h => (nomatch h)⟩, ?_⟩
  · change e ∈ [_, _, _, _, _, _] at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [b _ (by decide)]; exact Int.le_sub_one_of_lt (lc _))
  · simp only [chooseSpec, List.mem_cons, List.not_mem_nil, or_false] at he
    subst he
    exact v.2
  · refine congr_same (a := Fe.val chooseSpec.out.words _ six) (b := Fe.val chooseSpec.inp.words x seven) ?_
    rw [v.1]
    split
    · exact ⟨0, by omega⟩
    · exact ⟨-1, by change _ = (params384.p : Int) * -1; omega⟩

end NistP.Cores.A64P384.Top
