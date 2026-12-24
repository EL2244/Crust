-- Copied by test/flat-copies.py. Do not edit.
import Refine.FlatRegistered.Proof.Same.RegClass
import Refine.FlatRegistered.Proof.Same.RegKnown
import Refine.FlatRegistered.Proof.Same.RegHeader
import Refine.FlatRegistered.Proof.Same.RegIndices
/-! # The header and the statement of the registered form -/
noncomputable section
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result Finset Aggregate.Iop Refine.Aggregate Refine.Flat Refine.Registration aggregate_flat_verify_registered
open Refine.FlatRegistered.Listed (suite Under)
open Aggregate.Registered (Sys countOf digestWords)
open Aggregate.Reader (wordsOf)
open Aggregate.Iop.MessageClaim (sw)

theorem header_parse_spec [X : Ext] {G T} (hU : Under X G T) (id header : Slice U8) :
    registered.header.Header.parse id header ⦃ r => match r with
      | .Ok h => Headed suite G (bytes id.val) (bytes header.val) ∧ HeaderIs h (wordsOf (bytes header.val))
      | .Err e => e = .Header ∧ ¬ Headed suite G (bytes id.val) (bytes header.val) ⦄ := by
  have big := Rust.usize_big
  have hw8 : suite.hw = hw := rfl
  unfold hw at hw8
  set cb := wordsOf (bytes header.val) with hcb
  have H : Headed suite G (bytes id.val) (bytes header.val) ↔ 1 ≤ countOf cb ∧ countOf cb ≤ 2 ^ 14 ∧
      (cb.getD 0 0).val / 2 ^ 32 ≤ 1 ∧ header.val.length = 8 * (9 + suite.hw + (cb.getD 0 0).val / 2 ^ 32 *
        ((((Registration.listOf []).seen cb).n * countOf cb + 63) / 64)) ∧ bytes id.val = idOf suite G cb := by
    rw [← bytes_length header.val]; rfl
  rw [H]
  unfold registered.header.Header.parse registered.header.NAME_WORDS
  dsimp only
  split
  · exact (WP.spec_ok _).2 ⟨rfl, fun h => by have := h.2.2.2.1; scalar_tac⟩
  have h8 : 8 ≤ header.val.length := by scalar_tac
  step as ⟨s, hs, hs'⟩
  step with statement_words_spec s (by scalar_tac) as ⟨v, hv⟩
  have e1 : wds v.val = cb.take 1 := by
    rw [hv, hs, hcb, ← Flat203.wordsOf_take 1 _ (by rwa [bytes_length])]
    simp [bytes, List.slice, List.map_take]
  have lc : cb.length = (header.val.length + 7) / 8 := by rw [hcb, Math.Check.length_wordsOf, bytes_length]
  have lv : v.val.length = 1 := by
    have := congrArg List.length e1
    rw [wds_length, List.length_take] at this
    omega
  step as ⟨first, hf⟩
  have e0 : (cb.getD 0 0).val = first.val := by
    have := congrArg (·.getD 0 0) e1
    simp only [wds, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_take_of_lt Nat.one_pos] at this
    rw [List.getD_eq_getElem?_getD, ← this, List.getElem?_eq_getElem (by omega), hf]
    rfl
  simp only [lift, bind_tc_ok]
  step as ⟨flag, hflag, _⟩
  rw [Nat.shiftRight_eq_div_pow] at hflag
  set K := UScalar.cast .Usize (UScalar.cast .U32 first)
  have eK : K.val = countOf cb := by
    have : first.val % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by norm_num)
    rw [countOf, e0, UScalar.cast_val_eq, UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num)
      (by show 32 ≤ System.Platform.numBits; cases System.Platform.numBits_eq <;> omega)))
  rw [e0, ← hflag]
  refine WP.spec_bind (log_indices_spec K ((Registration.listOf []).seen cb) ((seen_length _ _).trans eK.symm)) fun o ho => ?_
  rcases o with _ | n
  · exact (WP.spec_ok _).2 ⟨rfl, fun h => by rw [eK] at ho; omega⟩
  obtain ⟨k1, k2, en, n1, n2, n3⟩ := ho
  rw [← en, ← eK]
  refine WP.spec_bind (Pₘ := fun x : Usize => x.val = if flag.val = 1 then K.val else 0) ?_ fun c hc => ?_
  · split
    · exact (WP.spec_ok _).2 (if_pos (by scalar_tac)).symm
    · exact (WP.spec_ok _).2 (if_neg (by scalar_tac)).symm
  split
  · exact (WP.spec_ok _).2 ⟨rfl, fun h => by have := h.2.2.1; scalar_tac⟩
  have f1 : flag.val ≤ 1 := by scalar_tac
  have cK : c.val ≤ K.val := by rw [hc]; split <;> omega
  have m : n.val * c.val ≤ 14 * 2 ^ 14 := Nat.mul_le_mul n2 (by omega)
  have ec : flag.val * ((n.val * K.val + 63) / 64) = (n.val * c.val + 63) / 64 := by
    rw [hc]
    split
    · rw [‹flag.val = 1›, one_mul]
    · rw [show flag.val = 0 by omega]; simp
  rw [ec]
  step as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  step with HEAD_spec as ⟨i5, h5⟩
  step as ⟨i6, h6⟩
  step as ⟨i7, h7⟩
  have e7 : i7.val = 8 * (9 + suite.hw + (n.val * c.val + 63) / 64) := by omega
  split
  · exact (WP.spec_ok _).2 ⟨rfl, fun h => by have := h.2.2.2.1; scalar_tac⟩
  have hl : header.val.length = 8 * (9 + suite.hw + (n.val * c.val + 63) / 64) := by scalar_tac
  step with statement_words_spec header ⟨_, hl⟩ as ⟨ws, hws⟩
  rw [← hcb] at hws
  have lw : ws.val.length = 9 + suite.hw + (n.val * c.val + 63) / 64 := by rw [← wds_length, hws]; omega
  step with header_digest_spec hU.2.2 ws.deref (by simp; omega) as ⟨a, ha⟩
  rw [Rust.deref_val, hws] at ha
  refine WP.spec_bind (Pₘ := fun d : Slice U8 => d.val = a.val) (by
    simp [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFullSlice.index]) fun s2 hs2 => ?_
  have ne : core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) s2 id =
      ok (!decide (s2.val = id.val)) :=
    Rust.ne_of_eq _ (by simpa [Slice.Insts.CoreCmpPartialEqSlice] using Rust.slice_eq s2 id)
  rw [ne, bind_tc_ok]
  have same : s2.val = id.val ↔ bytes id.val = idOf suite G cb := by
    rw [← ha, hs2, eq_comm]
    exact Rust.bytes_inj.symm
  by_cases q : s2.val = id.val
  swap
  · rw [if_pos (by simp [q])]
    exact (WP.spec_ok _).2 ⟨rfl, fun h => q (same.2 h.2.2.2.2)⟩
  rw [if_neg (by simp [q])]
  simp only [Array.to_slice_mut]
  step as ⟨i8, h8'⟩
  step as ⟨s4, g4, g4'⟩
  have l4 : s4.val.length = 8 := by have : s4.val.length = _ := g4'; omega
  have l4' : (Array.repeat 8#usize 0#u64).to_slice.length = s4.length := by simp [Slice.length, l4]
  step as ⟨s5, g5⟩
  step as ⟨i9, h9⟩
  step with HEAD_spec as ⟨i10, h10⟩
  step as ⟨s7, g7, g7'⟩
  have l7 : s7.val.length = suite.hw := by have : s7.val.length = _ := g7'; omega
  have l7' : (Array.repeat HW 0#u64).to_slice.length = s7.length := by simp [Slice.length, l7, hw8]
  step as ⟨s8, g8⟩
  step with labels_in_spec ws.deref n c ⟨by omega, n2⟩ (by omega) (by simp; omega) as ⟨lab, l1, l2⟩
  rw [Rust.deref_val, hws] at l2
  have N : HeaderIs ⟨K, n, (Array.repeat 8#usize 0#u64).from_slice s5, (Array.repeat HW 0#u64).from_slice s8, lab⟩ cb := by
    refine ⟨⟨eK, eK ▸ k1, eK ▸ k2⟩, en, ?_, fun i hi => ?_⟩
    · dsimp only
      rw [Array.from_slice_val _ _ (by rw [g5]; exact l4), Array.from_slice_val _ _ (by rw [g8]; exact l7), g5, g8, g4, g7,
        h8', h9, h10, ← hws, List.slice, List.slice, wds, wds, wds, ← List.map_append, ← List.map_drop, ← List.map_take,
        List.take_add, List.drop_drop]
      congr 3
    · have l1' : lab.val.length = c.val := l1
      unfold registered.header.Header.label Aggregate.Registered.labelOf
      dsimp only
      rw [e0, ← hflag]
      split
      · have ic : i.val < c.val := by scalar_tac
        step as ⟨x, hx⟩
        have ex : (UScalar.cast .Usize x).val = x.val := by simp
        rw [ex, if_neg (by rw [hc] at ic; split at ic <;> omega), hx, ← getElem!_pos lab.val i.val (by omega), l2 _ ic]
        exact ⟨rfl, Nat.mod_lt _ (by positivity)⟩
      · have ic : c.val ≤ i.val := by scalar_tac
        exact (WP.spec_ok _).2 ⟨(if_pos (by rw [hc] at ic; split at ic <;> omega)).symm, by omega⟩
  exact ⟨k1, k2, f1, hl, same.1 q, N⟩

variable {pin y h cb} {v : Aggregate.Registered.Claim} (bitmap : Slice U8) (ix : Slice Usize) (w : Array U64 27#usize) (ct : Slice U8)
theorem statement_new_spec (hp : ClassIs pin y v.rounded) (hy : y.n = v.n) (hh : HeaderIs h cb) (hk : v.keys.length = countOf cb)
    (hs : v.signers ⊆ range (countOf cb)) (h0 : v.signers ≠ ∅) (hi : ix.val.map (·.val) = v.signers.sort (· ≤ ·)) :
    registered.statement.Statement.new pin h bitmap ix w ct ⦃ r => match r with
      | .Ok st => ct.length = 8 * digestWords y.n v.rounded ∧ st = ⟨pin, h.keys, h.name, h.root, bitmap, ix, w, ct⟩
      | .Err e => (∃ c, e = .Proof c) ∧ ct.length ≠ 8 * digestWords y.n v.rounded ⦄ := by
  obtain ⟨k1, -, k3⟩ := hh.keys
  obtain ⟨-, n2, n3⟩ := index_bits v
  have hn : pin.base.n.val = v.n := hp.sizes.1.trans hy
  have room : countOf cb ≤ 2 ^ v.n := hk ▸ n3 (hk ▸ k3)
  have len : ix.val.length = #v.signers := by simpa using congrArg List.length hi
  have le : #v.signers ≤ countOf cb := (card_le_card hs).trans_eq (card_range _)
  have pos : 0 < #v.signers := card_pos.2 (nonempty_iff_ne_empty.2 h0)
  unfold registered.statement.Statement.new
  step with Refine.Flat.shl_one pin.base.n (by omega) as ⟨N, hN⟩
  step with all_below_spec ix h.keys fun x hx => by
    rw [k1, ← mem_range]
    exact hs ((Finset.mem_sort (· ≤ ·)).1 (hi ▸ List.mem_map_of_mem hx)) as ⟨b, hb⟩
  subst hb
  simp only [if_true, bind_tc_ok]
  step as ⟨b, hb⟩
  rw [if_neg (by rw [hb]; simp [Slice.length, len]; omega)]
  step with slots_spec hp.digest ix.len (by simp; omega) as ⟨sl, hsl⟩
  have fit : sl.val ≤ N.val := by
    rw [hsl, hN, hn]
    cases r : v.rounded
    · simp; omega
    · simpa [len, Aggregate.Registered.Claim.rounded] using r
  rw [if_neg (by scalar_tac), if_pos (by rw [decide_eq_true_eq]; show h.keys.val ≤ N.val; rw [k1, hN, hn]; exact room)]
  step with ct_bytes_spec hp.digest as ⟨c, hc⟩
  rw [hp.sizes.1, if_pos trivial] at hc
  split
  · exact (WP.spec_ok _).2 ⟨⟨_, rfl⟩, by scalar_tac⟩
  · exact (WP.spec_ok _).2 ⟨by scalar_tac, rfl⟩

end Refine.FlatRegistered.Code
