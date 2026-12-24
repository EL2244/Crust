import Refine.Aggregate.Proof.Check.Header
import Refine.Aggregate.Proof.Check.MathParse
import Refine.Aggregate.Proof.Check.ModAbs
import Refine.Aggregate.Proof.Check.ModGet
import Refine.Aggregate.Proof.Check.ModMathOpen
import Rust.AggregateVerify.Funs.Check
open Aggregate.Iop.KeyLists Aggregate.Reader Refine.Aggregate.Address aggregate_verify.header

namespace Refine.Aggregate.Check.Mod
open Aggregate.Iop.Mod.Scheme Refine.Aggregate.Check
open Aggregate.Iop.CompileOuter hiding kindOf pinOf game Lost Unsound wordBuild
open Aggregate.Iop.Entries (Bytes Entry Call listed gives)
open Aggregate.Iop.KeyLists (Addr Salt Dig7 Lst addr tr wd saltOf bitWords Short207 Solver)
open Aggregate.Iop.Mod.Compiled (own kindOf pinOf)
open Aggregate.Iop.Mod.Indices (classOf)
open Aeneas Aeneas.Std Result Aeneas.Std.WP Finset Aggregate.Iop Aggregate.Iop.Compile aggregate_verify Refine.Aggregate.Math.Check
open aggregate_verify.forms.two_layer (Asked)
open aggregate_verify.signers (Signers)
open aggregate_verify.api.need (Need)

variable {c : Header} {com : Words Nw}

theorem HeaderOk.len (h : HeaderOk c com) : c.words.length = com.1.length := by
  rw [← h.words]; simp [wds]

theorem HeaderOk.vals_eq (h : HeaderOk c com) : vals com = u64s c.words.val := by
  rw [vals, ← h.words, wds, u64s, List.map_map]; rfl

theorem indices_a_shard_spec (h : HeaderOk c com) :
    Header.keys_a_shard c ⦃ r => r.val = (classOf (listSize com)).H ⦄ := by
  obtain ⟨-, hs, -, -, hlc, hln, -⟩ := h
  unfold Header.keys_a_shard keys_a_shard
  rw [hs]
  simp only [wide_module, bind_tc_ok, if_true]
  rcases class_cases (listSize com) with ⟨_, e, eH⟩ | ⟨_, _, e, eH⟩ | ⟨_, e, eH⟩ <;> rw [eH] <;> rw [e] at hlc hln <;>
    simp only at hlc hln
  · have : ¬ c.lc > c.ln := by scalar_tac
    simp only [this, if_false]
    step*
    simp_all [U32.size, U32.numBits]
  · have : ¬ c.lc > c.ln := by scalar_tac
    simp only [this, if_false]
    step*
    simp_all [U32.size, U32.numBits]
  · have : c.lc > c.ln := by scalar_tac
    simp only [this, if_true, spare_module, bind_tc_ok]
    step*
    · simp_all [U32.size, U32.numBits]
    · simp_all [U32.size, U32.numBits]

theorem root_spec (h : HeaderOk c com) :
    Header.root c ⦃ r => wds r.val = (List.range 7).map fun i => com.at (1 + i) ⦄ := by
  have hl := length_ge h.opens
  unfold Header.root
  simp (config := {decide := true}) only [ROOT_WORDS, shake.hw, if_false]
  have hw := h.len
  step*
  rw [range_at (by omega), r_post, i1_post, ← h.words]
  simp [List.slice, wds, List.map_take]

theorem sigma_spec (h : HeaderOk c com) :
    Header.sigma c ⦃ r => r.val = (List.range' 0 7).map fun i => c.words.val[8 + i]! ⦄ := by
  have hl := length_ge h.opens
  have hw := h.len
  unfold Header.sigma core.array.from_fn
  step with com_from_fn _ c (fun i => c.words.val[8 + i]!) 7 as ⟨l, hl⟩
  · intro i hi
    simp (config := {decide := true}) only [
      Header.sigma.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut, ROOT_WORDS, shake.hw, if_false]
    step*
    rw [i3_post, getElem!_pos _ _ (by scalar_tac)]
    congr 2
    scalar_tac
  · simpa using hl

theorem clear5 (x : ℕ) (hx : x < 2 ^ 64) : x &&& (2 ^ 64 - 1 - 31) = x / 32 * 32 := by
  have e1 : 2 ^ 64 - 1 - 31 = (2 ^ 59 - 1) <<< 5 := by norm_num [Nat.shiftLeft_eq]
  have e2 : x / 32 * 32 = (x >>> 5) <<< 5 := by simp [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  rw [e1, e2]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  by_cases h5 : 5 ≤ i
  · by_cases h64 : i < 64
    · simp [h5, show i - 5 < 59 by omega, show 5 + (i - 5) = i by omega]
    · have : x.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega)))
      simp [h5, show ¬ i - 5 < 59 by omega, show 5 + (i - 5) = i by omega, this]
  · simp [h5]

theorem salt_spec (h : HeaderOk c com) : Header.salt c ⦃ r => wds r.val = saltOf com ⦄ := by
  have hl := length_ge h.opens
  have hw := h.len
  unfold Header.salt salt_of
  step with sigma_spec h as ⟨a, ha⟩
  have e : ∀ j, j < 7 → com.at (8 + j) = wd a.val[j]! := fun j hj => by
    have hj' : 8 + j < c.words.val.length := by
      have : c.words.val.length = c.words.length := rfl
      omega
    rw [Words.at, ← h.words]
    simp [ha, wds, List.getD_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, hj', hj]
  step as ⟨x0, h0⟩
  step as ⟨x1, h1⟩
  step as ⟨x2, h2⟩
  step as ⟨x3, h3⟩
  step as ⟨x4, h4⟩
  step as ⟨x5, h5⟩
  step as ⟨m, hm⟩
  step as ⟨y5, hy5⟩
  step as ⟨x6, h6⟩
  have c5 : y5.val = x5.val / 32 * 32 := by
    rw [hy5, UScalar.val_and, hm, show (~~~31#u64 : U64).val = 2 ^ 64 - 1 - 31 by decide]
    exact clear5 _ (UScalar.hBounds _)
  have key : ∀ j, (hj : j < 7) → ([x0, x1, x2, x3, x4, y5, x6] : List U64)[j]'(by simpa using hj) =
      if j = 5 then y5 else a.val[j]! := by
    intro j hj
    interval_cases j <;> simp [h0, h1, h2, h3, h4, h6, getElem!_pos]
  apply List.ext_getElem (by simp [saltOf])
  intro j h1' h2'
  have hj : j < 7 := by simpa [saltOf] using h2'
  simp only [wds, List.getElem_map, saltOf, List.getElem_range]
  rw [e j hj]
  show wd (([x0, x1, x2, x3, x4, y5, x6] : List U64)[j]'(by simpa using hj)) = _
  rw [key j hj, cleared]
  split_ifs with j5
  · subst j5
    apply Fin.ext
    rw [wd_val, c5, h5]
    have hb := UScalar.hBounds ((↑a : List U64)[5])
    simp only [KeyLists.wd, Fin.val_ofNat, wd_val, getElem!_pos a.val 5 (by simp)]
    exact (Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_mul_le_self _ _) (by simpa using hb))).symm
  · rfl

theorem weight_spec (h : HeaderOk c com) (i : Usize) (hi : i.val < listSize com) :
    Header.weight c i ⦃ r => r.val = weightOf com i.val ⦄ := by
  rw [weightOf_eq h.opens hi]
  unfold Header.weight
  simp (config := {decide := true}) only [HEAD, ROOT_WORDS, DRAWN_WORDS,
    SALT_BYTES, shake.hw, if_false]
  have hw := h.len
  have hv := h.vals_eq
  have hb := h.opens.2.2.2.1
  step*
  · rw [r_post, hv, u64s, List.getElem?_map, List.getElem?_eq_getElem (by scalar_tac)]
    simp only [Option.map_some, Option.getD_some]
    congr 2
    scalar_tac
  · rw [hv, u64s, List.getElem?_map, List.getElem?_eq_none (by scalar_tac)]
    rfl

theorem class_of_spec (n : U64) : class_of .Module n ⦃ r =>
    r.map (fun p => (p.1.val, p.2.val)) = classForm n.val ⦄ := by
  have e1 : (1#u64 ≤ n) ↔ 1 ≤ n.val := ⟨fun _ => by scalar_tac, fun _ => by scalar_tac⟩
  have e2 : (n ≤ 256#u64) ↔ n.val ≤ 256 := ⟨fun _ => by scalar_tac, fun _ => by scalar_tac⟩
  have e3 : (257#u64 ≤ n) ↔ 257 ≤ n.val := ⟨fun _ => by scalar_tac, fun _ => by scalar_tac⟩
  have e4 : (n ≤ 1024#u64) ↔ n.val ≤ 1024 := ⟨fun _ => by scalar_tac, fun _ => by scalar_tac⟩
  have e5 : (1025#u64 ≤ n) ↔ 1025 ≤ n.val := ⟨fun _ => by scalar_tac, fun _ => by scalar_tac⟩
  have e6 : (n ≤ 16384#u64) ↔ n.val ≤ 16384 := ⟨fun _ => by scalar_tac, fun _ => by scalar_tac⟩
  have e7 : (n ≤ 16320#u64) ↔ n.val ≤ 16320 := ⟨fun _ => by scalar_tac, fun _ => by scalar_tac⟩
  have e8 : (n ≤ 16128#u64) ↔ n.val ≤ 16128 := ⟨fun _ => by scalar_tac, fun _ => by scalar_tac⟩
  unfold class_of classForm
  simp only [LARGE_LN, e1, e2, e3, e4, e5, e6, e7, e8]
  have : n.val = 0 ∨ (1 ≤ n.val ∧ n.val ≤ 256) ∨ (257 ≤ n.val ∧ n.val ≤ 1024) ∨
      (1025 ≤ n.val ∧ n.val ≤ 16128) ∨ 16128 < n.val := by omega
  rcases this with h | h | h | h | h <;>
    simp (disch := omega) only [if_pos, if_neg, ite_self, WP.spec_ok, Option.map_some, Option.map_none] <;> rfl

end Refine.Aggregate.Check.Mod
