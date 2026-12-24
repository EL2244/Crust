import NistP.Cores.A64P384.Top
/-! # Six words w and t in [−1, 1]: if w + 2^384 t lies in [−p, 2^384 + p), then w + δ t lies in [0, 2^384), for δ = 2^384 − p -/
set_option exponentiation.threshold 600
namespace NistP.Routines.A64
open Isa NistP.Word NistP.Arith NistP.Cores.A64P384 Hand Top

def signedRange : Rng := ⟨-params384.p, 2 ^ 384 + params384.p - 1⟩

def settleSpec : Spec where
  m := params384.p
  inp := { words := [(6, ⟨-1, 1⟩)], sums := [(seven, signedRange)], elems := [seven] }
  out := { words := full 6 ++ [(6, ⟨-1, 1⟩)], sums := [(seven, signedRange), (six ++ [(6, delta)], ⟨0, 2 ^ 384 - 1⟩)], elems := [seven] }
  prog := same

theorem settle_holds {F : Calls} {f : Fn} (h : f = settleFn) : settleSpec.Holds (f.eval F) (f.Pre F) := by
  subst h
  intro x ⟨hw, hs, _, _⟩
  have e : settleFn.eval F x = [x.getD 0 0, x.getD 1 0, x.getD 2 0, x.getD 3 0, x.getD 4 0, x.getD 5 0, x.getD 6 0] := rfl
  have w6 := hw _ (List.mem_cons_self ..)
  have s := hs _ (List.mem_cons_self ..)
  have a (i : Nat) (hi : i < 6) : settleSpec.inp.words.int x i = (x.getD i 0).toNat :=
    int_zero (by revert i; decide) (Nat.lt_trans hi (by decide)) x
  have b (i : Nat) (hi : i < 6) : settleSpec.out.words.int (settleFn.eval F x) i = (x.getD i 0).toNat := by
    rw [int_zero (by revert i; decide) (Nat.lt_trans hi (by decide)), e]
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl
  have c : settleSpec.out.words.int (settleFn.eval F x) 6 = settleSpec.inp.words.int x 6 := by
    rw [Ranges.int_lt _ _ (by decide), Ranges.int_lt _ _ (by decide), e]; rfl
  have lo : -1 ≤ settleSpec.inp.words.int x 6 := by
    rw [Ranges.int_lt _ _ (by decide)]; change -1 ≤ dec (-1) _; unfold dec; omega
  have l (i : Nat) : ((x.getD i 0).toNat : Int) < 2 ^ 64 := by have := (x.getD i 0).isLt; omega
  simp only [Fe.val, seven, a, Nat.reduceLT] at s
  change settleSpec.inp.words.int x 6 ≤ (1 : Int) at w6
  have p : (params384.p : Int) = 2 ^ 384 - delta := by decide +kernel
  change -(params384.p : Int) ≤ _ ∧ _ ≤ 2 ^ 384 + (params384.p : Int) - 1 at s
  have l0 := l 0; have l1 := l 1; have l2 := l 2; have l3 := l 3; have l4 := l 4; have l5 := l 5
  refine ⟨fun _ h => (nomatch h), ⟨fun e he => ?_, fun e he => ?_, fun _ h => (nomatch h), fun _ h => (nomatch h)⟩, ?_⟩
  · change e ∈ [_, _, _, _, _, _, _] at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | (rw [b _ (by decide)]; exact Int.le_sub_one_of_lt (l _)) | (rw [c]; exact w6)
  · simp only [settleSpec, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · change -(params384.p : Int) ≤ Fe.val settleSpec.out.words _ _ ∧ Fe.val settleSpec.out.words _ _ ≤ 2 ^ 384 + (params384.p : Int) - 1
      simpa only [Fe.val, seven, b, c, Nat.reduceLT] using s
    · change 0 ≤ Fe.val settleSpec.out.words _ _ ∧ Fe.val settleSpec.out.words _ _ ≤ 2 ^ 384 - 1
      simp only [Fe.val, six, List.cons_append, List.nil_append, b, c, Nat.reduceLT]
      rw [p] at s
      generalize settleSpec.inp.words.int x 6 = t at *
      unfold delta at *
      obtain rfl | rfl | rfl : t = -1 ∨ t = 0 ∨ t = 1 := by omega
      all_goals omega
  · refine congr_same (a := Fe.val settleSpec.out.words _ seven) (b := Fe.val settleSpec.inp.words x seven) ⟨0, ?_⟩
    simp only [Fe.val, seven, a, b, c, Nat.reduceLT]; omega

end NistP.Routines.A64
