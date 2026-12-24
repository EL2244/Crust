import NistP.Arith.NetSound
import NistP.Word.NormSound
import NistP.Scalar.RecodeWordsThm
import NistP.Cores.Common.Spec
/-!
# Words that depend on a few bits of a number

A result of a word function that depends on a few bits of its input only is compared, case by case, with a table.
-/
namespace NistP.Cores
open Isa NistP.Arith NistP.Word

/-- The bits of `K` at the bit positions `ps`, the first lowest. -/
def bitIndex (K : Nat) : List Nat → Nat
  | [] => 0
  | p :: r => (K.testBit p).toNat + 2 * bitIndex K r

def placeBits (ps : List Nat) : List Bits := ps.map fun j => ⟨j / 64, j % 64, 1⟩

/-- Result `j` is `t v` where `v` is made of the bits `ps` of the input. -/
def tableOk (f : Fn) (j : Nat) (ps : List Nat) (t : Nat → W) : Bool :=
  match flatten .nil 0 (f.pick [j]) with
  | none => false
  | some h => j < f.outs.length && allBelow (fun v => sameAt true .nil 0 h ⟨h.nIn, [], [.c (t v)]⟩ [] [] h.nIn
      (fixBits (placeBits ps) v (idArgs h.nIn))) (2 ^ bitsLen (placeBits ps))

theorem catNat_placeBits (x : List W) : ∀ ps : List Nat,
    catNat (x.getD · 0) ((placeBits ps).map (·.slice)) = bitIndex (wordsVal x) ps
  | [] => rfl
  | p :: r => by
    have := catNat_placeBits x r
    simp only [placeBits, List.map_cons, catNat, Bits.slice, Atom.eval, bitIndex] at this ⊢
    rw [this, testBit_wordsVal, BitVec.getLsbD, Nat.toNat_testBit, Nat.shiftRight_eq_div_pow]

theorem tableOk_sound {f j ps t} (h : tableOk f j ps t = true) (F : Calls) (x : List W) :
    (f.eval F x).getD j 0 = t (bitIndex (wordsVal x) ps) := by
  unfold tableOk at h
  split at h
  · cases h
  rename_i g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hc := allBelow_spec h.2 _ (catNat_lt (x.getD · 0) (placeBits ps))
  have e := sameAt_sound (Inlines.nil F) hc x
  rw [fixBits_val x _ _ (by simp [placeBits]), eval_idArgs, catNat_placeBits] at e
  · have e2 := flatten_sound (Inlines.nil F) hg x
    rw [e2] at e
    have := congrArg (·.getD 0 0) e
    simpa [Fn.eval, Fn.pick, Fn.nodes, h.1, Atom.eval] using this
  · intro i l hl
    simp only [idArgs, List.getElem?_map, Option.map_eq_some_iff] at hl
    obtain ⟨j, hj, rfl⟩ := hl
    have : j = i := by
      obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 hj
      simpa using h2.symm
    subst this
    exact Sym.catEval_whole (.n j)

theorem dec_zero (w : W) : dec 0 w = w.toNat := by have := w.isLt; unfold dec; omega

/-- `n` words, each an element. -/
def wordsSide (n : Nat) : Side := { words := [], sums := [], elems := (List.range n).map fun i => [(i, 1)] }

theorem wordsSide_res (m n : Nat) (hn : n ≤ vbase) (y : List W) :
    (wordsSide n).res m y = (List.range n).map fun j => (((y.getD j 0).toNat : Nat) : ZMod m) := by
  simp only [Side.res, Side.vals, wordsSide, List.map_map]
  refine List.map_congr_left fun j hj => ?_
  simp [Fe.val, Ranges.int_lt _ _ (Nat.lt_of_lt_of_le (List.mem_range.1 hj) hn), Ranges.get, Rng.full, dec_zero]

theorem wordsSide_inRange (n : Nat) (y : List W) : (wordsSide n).InRange y := by
  simp [Side.InRange, wordsSide]

theorem limbs_val (x : List W) : ∀ n s, s + n ≤ vbase → (limbs 64 s n).val [] x = wordsVal ((List.range n).map fun i => x.getD (s + i) 0)
  | 0, _, _ => by simp [limbs, Fe.val, wordsVal]
  | n + 1, s, h => by
    have ih := limbs_val x n (s + 1) (by omega)
    have sc : ∀ l : List Nat, Fe.val [] x (l.map fun i => (s + (i + 1), (2 : Int) ^ (64 * (i + 1)))) =
        2 ^ 64 * Fe.val [] x (l.map fun i => (s + 1 + i, (2 : Int) ^ (64 * i))) := by
      intro l
      induction l with
      | nil => simp [Fe.val]
      | cons a r ih => simp only [List.map_cons, Fe.val, ih, show s + (a + 1) = s + 1 + a by omega]; ring
    simp only [limbs, List.range_succ_eq_map, List.map_cons, List.map_map, Fe.val, wordsVal] at ih ⊢
    have e1 : ((fun i => (s + i, (2 : Int) ^ (64 * i))) ∘ Nat.succ) = fun i => (s + (i + 1), (2 : Int) ^ (64 * (i + 1))) := rfl
    have e2 : ((fun i => x.getD (s + i) 0) ∘ Nat.succ) = fun i => x.getD (s + 1 + i) 0 := by
      funext i; simp only [Function.comp, Nat.succ_eq_add_one]; congr 1; omega
    rw [e1, e2, sc, ih, Ranges.int_lt _ _ (by omega)]
    simp [Ranges.get, Rng.full, dec_zero]

end NistP.Cores
