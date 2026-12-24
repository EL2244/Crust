import Sylvanite.Proof.Impl.NizkProjDefs
import Sylvanite.Proof.Impl.ZqVec
import Sylvanite.Spec.Lemmas.Eqns.Impl.HashView
open Aeneas Aeneas.Std sylvanite_core Finset
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Nizk
variable {q : ℕ} {z : zq.Zq}

/-- Byte `t` of a word. -/
def byteOf (w t : ℕ) : ℕ := w / 2 ^ (8 * t) % 256

/-- Byte `j` of a list of words. -/
def byteAt (r : List U64) (j : ℕ) : ℕ := byteOf r[j / 8]!.val (j % 8)

/-- Bit `b` of `v`. -/
def bitNat (v b : ℕ) : ℕ := v / 2 ^ b % 2

theorem byteOf_lt (w t : ℕ) : byteOf w t < 256 := Nat.mod_lt _ (by decide)
theorem byteAt_lt (r : List U64) (j : ℕ) : byteAt r j < 256 := byteOf_lt _ _

theorem and255 (a : U64) : (a &&& 255#u64).val = a.val % 256 := by
  rw [UScalar.val_and]; exact Nat.and_two_pow_sub_one_eq_mod a.val 8

theorem bit_byteOf (w : U64) (t b : ℕ) (hb : b < 8) :
    (w.bv.getLsbD (8 * t + b)).toNat = bitNat (byteOf w.val t) b := by
  rw [BitVec.getLsbD, bitNat, ← Nat.toNat_testBit, byteOf, show 256 = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow, decide_eq_true hb, Bool.true_and, add_comm b]; rfl

/-- An entry of the matrix, read from the byte that holds it. -/
theorem RWords.bin {p : nizk_proj.Proj} {r : List U64} {B} {X : Raw B} {sid} (hr : RWords p r X sid)
    (hc : 8 ∣ p.cols.val) {g t j : ℕ} (hg : g < p.rows.val / 4) (ht : t < 4) (hj : j < p.cols.val) :
    X.bin q p.cols.val sid (4 * g + t) j =
      (bitNat (byteOf r[g * (p.cols.val / 8) + j / 8]!.val (j % 8)) (2 * t) : ZMod q) -
        bitNat (byteOf r[g * (p.cols.val / 8) + j / 8]!.val (j % 8)) (2 * t + 1) := by
  obtain ⟨c, hc⟩ := hc
  have e8 : p.cols.val / 8 = c := by omega
  have hlt : g * c + j / 8 < p.rows.val / 4 * c := by
    have : (g + 1) * c ≤ p.rows.val / 4 * c := Nat.mul_le_mul_right _ hg
    rw [Nat.succ_mul] at this; omega
  have hw : X.stream sid (g * c + j / 8) = r[g * c + j / 8]!.bv := by
    have := congrArg (·.getD (g * c + j / 8) 0) hr
    simp only [e8, wordsV] at this
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_map,
      List.getElem?_range hlt] at this
    rw [List.getElem!_eq_getElem?_getD]
    cases h : r[g * c + j / 8]? <;> simp_all
  have e1 : (4 * g + t) / 4 = g := by omega
  have e2 : (4 * g + t) % 4 = t := by omega
  have e3 : (g * p.cols.val + j) / 8 = g * c + j / 8 := by
    rw [hc, show g * (8 * c) = 8 * (g * c) by ring]; omega
  have e4 : (g * p.cols.val + j) % 8 = j % 8 := by
    rw [hc, show g * (8 * c) = 8 * (g * c) by ring]; omega
  simp only [Raw.bin, Sampler.bin1Entry, Sampler.bin1, e1, e2, e3, e4, e8, hw]
  rw [show 2 * (4 * (j % 8) + t) = 8 * (j % 8) + 2 * t by ring, add_assoc,
    bit_byteOf _ _ _ (by omega), bit_byteOf _ _ _ (by omega)]
  push_cast; rfl

theorem RWords.length {p : nizk_proj.Proj} {r : List U64} {B} {X : Raw B} {sid} (hr : RWords p r X sid) :
    r.length = p.rows.val / 4 * (p.cols.val / 8) := by
  simpa [wordsV] using congrArg List.length hr

theorem prange_spec {α : Type} [Inhabited α] (s : Slice α) (a b : Usize) (h1 : a.val ≤ b.val) (h2 : b.val ≤ s.val.length) :
    core.slice.index.SliceIndexRangeUsizeSlice.index { start := a, «end» := b } s
      ⦃ r => r.val.length = b.val - a.val ∧ ∀ i < b.val - a.val, r.val[i]! = s.val[a.val + i]! ⦄ := by
  step as ⟨r, hr, hl⟩
  refine ⟨hl, fun i hi => ?_⟩
  rw [hr]; simp_lists

theorem IsVec.psnoc {n l} {f : ℕ → ZMod q} (h : IsVec q n l f) {x : U64} (hx : x.val < q)
    (he : (x.val : ZMod q) = f n) : IsVec q (n + 1) (l ++ [x]) f := by
  have hl := h.len
  have g : ∀ i < n + 1, (l ++ [x])[i]! = if i < n then l[i]! else x := fun i hi => by
    split_ifs with c
    · simp_lists
    · obtain rfl : i = l.length := by omega
      simp
  refine ⟨by simp [hl], fun i hi => ?_, fun i hi => ?_⟩
  · rw [g i (by simpa [hl] using hi)]; split_ifs with c; exacts [h.bd i (hl ▸ c), hx]
  · unfold vw; rw [g i hi]; split_ifs with c
    · exact h.val i c
    · obtain rfl : i = n := by omega
      exact he

theorem IsVec.pnil (f : ℕ → ZMod q) : IsVec q 0 [] f := ⟨rfl, fun _ h => by simp at h, fun _ h => by omega⟩

end Sylvanite.Impl
