import NistP.Arith.Spec
import NistP.Spec.Params
/-!
# Two small parts of the P-384 routines in general registers, proved by hand

After the first fold of a reduction the value is at least `delta = 2^384 - p`; then so is the value after the second
fold, since its upper words are either all zero or count at least one `delta` (`liftSpec`, about the words as they are).
The sum of two elements of at most `p` is brought below `p` by a choice between it and it less `p` (`pickSpec`).
-/
set_option exponentiation.threshold 600
namespace NistP.Cores.A64P384.Hand
open Isa NistP.Arith

def delta : Int := 0x100000000ffffffffffffffff00000001

theorem dec_zero (w : W) : dec 0 w = w.toNat := by
  have := w.isLt
  unfold dec; omega

theorem int_zero {rs : Ranges} {i : Nat} (h : (rs.get i).lo = 0) (hi : i < vbase) (x : List W) :
    rs.int x i = (x.getD i 0).toNat := by
  rw [Ranges.int_lt _ _ hi, h, dec_zero]

/-- The program that returns its one input. -/
def same : Slp := ⟨1, [.var 0], [1]⟩

theorem congr_same {m : Nat} {a b : Int} (h : (m : Int) ∣ a - b) : Congr m [a] (same.eval [b]) :=
  ⟨rfl, fun k => match k with
    | 0 => h
    | _ + 1 => ⟨0, by simp [same, Slp.eval]⟩⟩

def liftFn : Fn := ⟨10, [], [.n 0, .n 1, .n 2, .n 3, .n 4, .n 5, .n 6, .n 7, .n 8, .n 9]⟩

def ten : Fe := [(0, 1), (1, 2 ^ 64), (2, 2 ^ 128), (3, 2 ^ 192), (4, 2 ^ 256), (5, 2 ^ 320), (6, 2 ^ 384), (7, 2 ^ 448), (8, 2 ^ 512), (9, 2 ^ 576)]

def liftSpec : Spec where
  m := params384.p
  inp := { words := [(9, ⟨0, 1⟩)], sums := [(ten, ⟨delta, 2 ^ 577 - 1⟩)], elems := [ten] }
  out := { words := [(0, ⟨0, 2 ^ 64 - 1⟩), (1, ⟨0, 2 ^ 64 - 1⟩), (2, ⟨0, 2 ^ 64 - 1⟩), (3, ⟨0, 2 ^ 64 - 1⟩), (4, ⟨0, 2 ^ 64 - 1⟩), (5, ⟨0, 2 ^ 64 - 1⟩), (6, ⟨0, 2 ^ 64 - 1⟩), (7, ⟨0, 2 ^ 64 - 1⟩), (8, ⟨0, 2 ^ 64 - 1⟩), (9, ⟨0, 1⟩)],
           sums := [([(0, 1), (1, 2 ^ 64), (2, 2 ^ 128), (3, 2 ^ 192), (4, 2 ^ 256), (5, 2 ^ 320),
             (6, delta), (7, delta * 2 ^ 64), (8, delta * 2 ^ 128), (9, delta * 2 ^ 192)], ⟨delta, 2 ^ 577⟩)],
           elems := [ten] }
  prog := same

theorem lift_holds {F : Calls} {f : Fn} (h : f = liftFn) : liftSpec.Holds (f.eval F) (f.Pre F) := by
  subst h
  intro x ⟨hw, hs, _, _⟩
  have e : liftFn.eval F x = [x.getD 0 0, x.getD 1 0, x.getD 2 0, x.getD 3 0, x.getD 4 0, x.getD 5 0, x.getD 6 0, x.getD 7 0,
      x.getD 8 0, x.getD 9 0] := rfl
  have w9 := hw _ (List.mem_cons_self ..)
  have s := hs _ (List.mem_cons_self ..)
  have a (i : Nat) (hi : i < 10) : liftSpec.inp.words.int x i = (x.getD i 0).toNat :=
    int_zero (by revert i; decide) (Nat.lt_trans hi (by decide)) x
  have b (i : Nat) (hi : i < 10) : liftSpec.out.words.int (liftFn.eval F x) i = (x.getD i 0).toNat := by
    rw [int_zero (by revert i; decide) (Nat.lt_trans hi (by decide)), e]
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ => rfl
  have l (i : Nat) : ((x.getD i 0).toNat : Int) < 2 ^ 64 := by have := (x.getD i 0).isLt; omega
  simp only [Fe.val, ten, a, Nat.reduceLT] at s
  rw [a 9 (by decide)] at w9
  change _ ≤ (1 : Int) at w9
  change delta ≤ _ ∧ _ at s
  have l0 := l 0; have l1 := l 1; have l2 := l 2; have l3 := l 3; have l4 := l 4; have l5 := l 5; have l6 := l 6; have l7 := l 7; have l8 := l 8
  refine ⟨fun _ h => (nomatch h), ⟨fun e he => ?_, fun e he => ?_, fun _ h => (nomatch h), fun _ h => (nomatch h)⟩, ?_⟩
  · simp only [liftSpec, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [b _ (by decide)]; first | exact w9 | exact Int.le_sub_one_of_lt (l _))
  · simp only [liftSpec, List.mem_cons, List.not_mem_nil, or_false] at he
    subst he
    change delta ≤ Fe.val liftSpec.out.words _ _ ∧ Fe.val liftSpec.out.words _ _ ≤ 2 ^ 577
    simp only [Fe.val, b, Nat.reduceLT]
    unfold delta at *
    by_cases z : (x.getD 6 0).toNat + (x.getD 7 0).toNat + (x.getD 8 0).toNat + (x.getD 9 0).toNat = 0 <;> omega
  · refine congr_same (a := Fe.val liftSpec.out.words _ ten) (b := Fe.val liftSpec.inp.words x ten) ⟨0, ?_⟩
    simp only [Fe.val, ten, a, b, Nat.reduceLT]; omega

def pickFn : Fn := ⟨14, [.op .mux (.n 13) (.n 0) (.n 7), .op .mux (.n 13) (.n 1) (.n 8), .op .mux (.n 13) (.n 2) (.n 9),
  .op .mux (.n 13) (.n 3) (.n 10), .op .mux (.n 13) (.n 4) (.n 11), .op .mux (.n 13) (.n 5) (.n 12)],
  [.n 14, .n 15, .n 16, .n 17, .n 18, .n 19]⟩

def six : Fe := [(0, 1), (1, 2 ^ 64), (2, 2 ^ 128), (3, 2 ^ 192), (4, 2 ^ 256), (5, 2 ^ 320)]
def seven : Fe := [(0, 1), (1, 2 ^ 64), (2, 2 ^ 128), (3, 2 ^ 192), (4, 2 ^ 256), (5, 2 ^ 320), (6, 2 ^ 384)]

def pickSpec : Spec where
  m := params384.p
  inp := { words := [(6, ⟨0, 1⟩), (13, ⟨0, 1⟩)],
           sums := [(seven, ⟨0, 2 * params384.p⟩),
             ([(7, 1), (8, 2 ^ 64), (9, 2 ^ 128), (10, 2 ^ 192), (11, 2 ^ 256), (12, 2 ^ 320), (13, -2 ^ 384),
               (0, -1), (1, -1 * 2 ^ 64), (2, -1 * 2 ^ 128), (3, -1 * 2 ^ 192), (4, -1 * 2 ^ 256), (5, -1 * 2 ^ 320), (6, -1 * 2 ^ 384)], ⟨-params384.p, -params384.p⟩)],
           elems := [seven] }
  out := { words := [(0, ⟨0, 2 ^ 64 - 1⟩), (1, ⟨0, 2 ^ 64 - 1⟩), (2, ⟨0, 2 ^ 64 - 1⟩), (3, ⟨0, 2 ^ 64 - 1⟩), (4, ⟨0, 2 ^ 64 - 1⟩), (5, ⟨0, 2 ^ 64 - 1⟩)], sums := [(six, ⟨0, params384.p⟩)], elems := [six] }
  prog := same

theorem pick_holds {F : Calls} {f : Fn} (h : f = pickFn) : pickSpec.Holds (f.eval F) (f.Pre F) := by
  subst h
  intro x ⟨hw, hs, _, _⟩
  let c (i : Nat) : W := if x.getD 13 0 = 0 then x.getD (7 + i) 0 else x.getD i 0
  have e : pickFn.eval F x = [c 0, c 1, c 2, c 3, c 4, c 5] := rfl
  have w6 := hw _ (List.mem_cons_self ..)
  have w13 := hw _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have s := hs _ (List.mem_cons_self ..)
  have t := hs _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have a (i : Nat) (hi : i < 14) : pickSpec.inp.words.int x i = (x.getD i 0).toNat :=
    int_zero (by revert i; decide) (Nat.lt_trans hi (by decide)) x
  have b (i : Nat) (hi : i < 6) : pickSpec.out.words.int (pickFn.eval F x) i = (c i).toNat := by
    rw [int_zero (by revert i; decide) (Nat.lt_trans hi (by decide)), e]
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl
  have l (i : Nat) : ((x.getD i 0).toNat : Int) < 2 ^ 64 := by have := (x.getD i 0).isLt; omega
  have lc (i : Nat) : ((c i).toNat : Int) < 2 ^ 64 := by have := (c i).isLt; omega
  have P : (params384.p : Int) = 2 ^ 384 - delta := by decide
  simp only [Fe.val, seven, a, Nat.reduceLT] at s t
  rw [a _ (by decide)] at w6 w13
  change _ ≤ (1 : Int) at w6 w13
  change (0 : Int) ≤ _ ∧ _ ≤ 2 * (params384.p : Int) at s
  change -(params384.p : Int) ≤ _ ∧ _ ≤ -(params384.p : Int) at t
  have l0 := l 0; have l1 := l 1; have l2 := l 2; have l3 := l 3; have l4 := l 4; have l5 := l 5
  have l7 := l 7; have l8 := l 8; have l9 := l 9; have l10 := l 10; have l11 := l 11; have l12 := l 12
  have v : Fe.val pickSpec.out.words (pickFn.eval F x) six = Fe.val pickSpec.inp.words x seven - (if x.getD 13 0 = 0 then params384.p else 0) ∧
      0 ≤ Fe.val pickSpec.out.words (pickFn.eval F x) six ∧ Fe.val pickSpec.out.words (pickFn.eval F x) six ≤ params384.p := by
    simp only [Fe.val, six, seven, a, b, c, Nat.reduceLT, Nat.reduceAdd]
    rw [P] at s t ⊢
    unfold delta at *
    by_cases z : x.getD 13 0 = 0
    · have : (x.getD 13 0).toNat = 0 := by rw [z]; rfl
      simp only [z, ite_true]; omega
    · have : (x.getD 13 0).toNat ≠ 0 := fun h => z (BitVec.eq_of_toNat_eq h)
      simp only [z, ite_false]; omega
  refine ⟨fun s h => ?_, ⟨fun e he => ?_, fun e he => ?_, fun _ h => (nomatch h), fun _ h => (nomatch h)⟩, ?_⟩
  · simp only [pickFn, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
  · simp only [pickSpec, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [b _ (by decide)]; exact Int.le_sub_one_of_lt (lc _))
  · simp only [pickSpec, List.mem_cons, List.not_mem_nil, or_false] at he
    subst he
    exact v.2
  · refine congr_same (a := Fe.val pickSpec.out.words _ six) (b := Fe.val pickSpec.inp.words x seven) ?_
    rw [v.1]
    split
    · exact ⟨-1, by change _ = (params384.p : Int) * -1; omega⟩
    · exact ⟨0, by omega⟩

end NistP.Cores.A64P384.Hand
