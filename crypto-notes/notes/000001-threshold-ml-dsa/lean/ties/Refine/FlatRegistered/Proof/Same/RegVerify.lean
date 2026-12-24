-- Copied by test/flat-copies.py. Do not edit.
import Refine.FlatRegistered.Proof.Same.RegCheck
import Refine.FlatRegistered.Proof.Same.RegParse
import Refine.FlatRegistered.Proof.Same.RegIndices
import Refine.Flat203.Proof.RegFrames
import Refine.Flat203.Proof.Game.RegModel
import Refine.Flat203.Proof.Math.RegWords
import Refine.Flat203.Proof.Model.Registered
/-! # verify gives the outcome of the model -/
noncomputable section
namespace Refine.FlatRegistered.Code
open Classical Aeneas Aeneas.Std Result Finset Aggregate.Iop Refine.Aggregate Refine.Flat Refine.Registration aggregate_flat_verify_registered
open Refine.FlatRegistered.Listed (suite tag Under Says)
open Aggregate.Registered (frame Sys countOf digestWords pubOf cutOf Fits)
open Aggregate.Reader (wordsOf cut)
open Aggregate.Flat3 (cv)
open Common (Bytes)
open Refine.Flat203.Reg (wordsOf_drop wordsOf_length)

section
variable {v : Aggregate.Registered.Claim} {y : Sys} (hy : y ∈ suite.classes) (hn : y.n = v.n) (hk : v.keys.length ≤ 2 ^ 14)
  (hs : v.signers ⊆ range v.keys.length) (h0 : v.signers ≠ ∅)
include hk in
theorem keys_fit : v.keys.length ≤ 2 ^ v.n := by
  rw [claim_n]; split_ifs <;> omega
theorem index_range : (List.range #v.signers).map v.index = v.signers.sort (· ≤ ·) :=
  List.ext_getElem (by simp) fun i h1 h2 => by
    rw [List.getElem_map, List.getElem_range]; exact List.getD_eq_getElem _ _ h2
include hy hn hk hs h0 in
theorem fits_of : Fits y (pubOf (y, v.rounded) #v.signers v.index v.ct) := by
  have h1 := keys_fit hk
  have h2 : #v.signers ≤ v.keys.length := (card_le_card hs).trans_eq (card_range _)
  refine ⟨⟨(class_numbers hy).1, card_pos.2 (nonempty_iff_ne_empty.2 h0), ?_, fun j hj => ?_⟩, rfl, rfl, rfl, rfl⟩
  · show #v.signers + (if v.rounded then (cutOf y.n).es else 0) ≤ 2 ^ y.n
    rw [hn]
    split
    · exact of_decide_eq_true ‹_›
    · omega
  · have hj : j < #v.signers := hj
    have : v.index j ∈ v.signers := by
      rw [← mem_sort (· ≤ ·), ← index_range]; exact List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩
    show (if j < #v.signers then v.index j else 0) < 2 ^ y.n
    rw [if_pos hj, hn]
    exact (mem_range.1 (hs this)).trans_le h1
end

theorem bytes_take (l : List U8) (k : ℕ) : bytes (l.take k) = (bytes l).take k := List.map_take
theorem bytes_drop (l : List U8) (k : ℕ) : bytes (l.drop k) = (bytes l).drop k := List.map_drop
theorem digestWords_le {n : ℕ} (r : Bool) : digestWords n r ≤ 2 ^ 14 := by
  have : (cutOf n).lc ≤ 1 := by unfold cutOf; split_ifs <;> decide
  have : 2 ^ (cutOf n).lc ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) this
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left 64 this) (show _ ≤ 82 by omega)).trans (by decide)

/-- The name and the root are the words of the header. -/
theorem HeaderIs.parts {h cb} (hh : HeaderIs h cb) :
    (fn h.name : Fin 8 → Word) = (fun j => cb.getD (1 + j.val) 0) ∧
      (fn h.root : Flat203.Reg.DigOf suite) = fun j => cb.getD (9 + j.val) 0 := by
  have l1 : h.name.val.length = 8 := h.name.property
  have l2 : h.root.val.length = suite.hw := h.root.property
  have key (i : ℕ) (hi : i < 8 + suite.hw) : (wds h.name.val ++ wds h.root.val).getD i 0 = cb.getD (1 + i) 0 := by
    rw [hh.named, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi, List.getElem?_drop, List.getD_eq_getElem?_getD]
  refine ⟨funext fun j => ?_, funext fun j => ?_⟩
  · rw [← key j (by omega), List.getD_append _ _ _ _ (by rw [wds_length]; omega), wds_getD _ (by omega)]
    exact congrArg wd (getElem!_pos _ _ _)
  · have hj : j.val < suite.hw := j.isLt
    rw [show 9 + j.val = 1 + (8 + j.val) by omega, ← key _ (by omega),
      List.getD_append_right _ _ _ _ (by rw [wds_length]; omega), wds_length, l1, Nat.add_sub_cancel_left, wds_getD _ (by omega)]
    exact congrArg wd (getElem!_pos _ _ _)

theorem reg_verifies : Listed.Verifies := by
  intro X G T hU R rn u id header message object
  unfold registered.api.verify
  refine WP.spec_bind (header_parse_spec hU id header) fun r h1 => ?_
  rcases r with h | e
  swap
  · obtain ⟨rfl, h1⟩ := h1
    simp only [branch_err, residual_err, bind_tc_ok, WP.spec_ok]
    exact if_pos h1
  obtain ⟨hH, hh⟩ := h1
  simp only [branch_ok, bind_tc_ok]
  set cb := wordsOf (bytes header.val) with hcb
  have kin : keysIn cb = countOf cb := if_pos hh.keys.2.2
  refine WP.spec_bind (public_words_spec message) fun o h2 => ?_
  rcases o with _ | pw
  · rw [WP.spec_ok]
    exact (if_neg (not_not.2 hH)).trans (if_pos (by rw [bytes_length]; exact h2))
  set x := claimOf [] cb (bytes message.val) (bytes object.val) with hx
  set v := x.1.seen cb with hv
  have vk : v.keys.length = countOf cb := List.length_replicate
  have vs : v.signers = signersOf (countOf cb) (bytes object.val) := kin ▸ rfl
  have sub : v.signers ⊆ range (countOf cb) := by rw [vs]; exact fun _ h => (mem_filter.1 h).1
  set acc := Accepts G (Aggregate.Registered.checked suite (fun j => (wordsOf (bytes id.val)).getD j 0) v (cb, x.2)) with hacc
  have ho : outcome suite (bytes message.val) (bytes object.val) G (bytes id.val) (bytes header.val) =
      if ¬ Laid (countOf cb) (bytes object.val) then .length else if v.signers = ∅ then .unsupported
      else if ¬ Set.InjOn (Aggregate.Registered.labelOf cb (8 + suite.hw) v.n) v.signers then .address
      else if acc then .accepted else .proof := by
    refine (if_neg (not_not.2 hH)).trans ((if_neg (by rw [bytes_length]; exact not_lt.2 h2.1)).trans ?_)
    congr 1
  rw [ho, show signersOf (keysIn cb) (bytes object.val) = v.signers from rfl]
  dsimp only
  refine WP.spec_bind (parse_registered_spec object h.keys (hh.keys.1 ▸ hh.keys.2.2) v (vk.trans hh.keys.1.symm)
    (hh.keys.1 ▸ vs)) fun r h3 => ?_
  rw [hh.keys.1] at h3
  rcases r with ⟨pin, o⟩ | e
  swap
  · simp only [branch_err, residual_err, bind_tc_ok, WP.spec_ok]
    rcases h3 with ⟨rfl, h3⟩ | ⟨rfl, h3, h4⟩
    · exact if_pos h3
    · exact (if_neg (not_not.2 h3)).trans (if_pos h4)
  obtain ⟨hl, h0, hi, hb, y, hn, hc, hp⟩ := h3
  simp only [branch_ok, bind_tc_ok, Std.uncurry_apply_pair]
  rw [if_neg (not_not.2 hl), if_neg h0]
  dsimp only at hi hb hc hp
  have hi' : o.indices.deref.val.map (·.val) = v.signers.sort (· ≤ ·) := by rw [Rust.deref_val]; exact hi
  refine WP.spec_bind (require_apart_spec hh o.indices.deref v.signers sub hi') fun r h4 => ?_
  rw [show h.n.val = v.n from hh.n] at h4
  rcases r with _ | e
  swap
  · obtain ⟨rfl, h4⟩ := h4
    simp only [branch_err, residual_err, bind_tc_ok, WP.spec_ok]
    exact if_pos h4
  simp only [branch_ok, bind_tc_ok]
  rw [if_neg (not_not.2 h4)]
  have fit := fits_of hc.mem hn (vk ▸ hh.keys.2.2) (vk ▸ sub) h0
  obtain ⟨look, hbyte⟩ := class_lookup hc.mem v hn.symm
  have iff := Flat203.Reg.accepts_iff suite G v cb x.2 suited look fit fun j => (wordsOf (bytes id.val)).getD j 0
  set d := digestWords y.n v.rounded with hd
  set rest := object.val.drop (8 * mapWords (countOf cb)) with hrest
  have body : bodyOf (keysIn cb) (bytes object.val) = wordsOf (bytes rest) := by
    rw [kin, bodyOf, ← wordsOf_drop, hrest, bytes_drop]
  have vct : v.ct = (wordsOf (bytes rest)).take d := by rw [← body, hd, hn]; rfl
  have vpf : x.2 = (wordsOf (bytes rest)).drop d := by rw [← body, hd, hn]; rfl
  have r8 : 8 ∣ rest.length := by
    have := hl.1
    rw [bytes_length] at this
    rw [hrest, List.length_drop]; omega
  have lw : (wordsOf (bytes rest)).length = rest.length / 8 := by rw [wordsOf_length, bytes_length]; omega
  refine WP.spec_bind (statement_new_spec o.bitmap o.indices.deref pw o.ct hc hn hh vk sub h0 hi') fun r h5 => ?_
  unfold Parted at hp
  simp only [Nat.mul_zero, Nat.zero_add, List.drop_zero] at hp
  rcases r with st | e
  swap
  · obtain ⟨⟨c, rfl⟩, h5⟩ := h5
    simp only [branch_err, residual_err, bind_tc_ok, WP.spec_ok]
    refine if_neg fun a => ?_
    have t : v.ct.length = digestWords v.n v.rounded := (iff.1 a).1.1.2.2.2.2.2.2.1
    rw [vct, List.length_take, ← hn, ← hd, lw] at t
    rw [if_pos (by omega)] at hp
    exact h5 (by rw [Slice.length, hp.2.2.1, List.length_take]; omega)
  obtain ⟨lc, rfl⟩ := h5
  have big : 8 * d ≤ rest.length := by
    by_contra c
    rw [if_neg c] at hp
    exact hp.2 ⟨by omega, lc⟩
  rw [if_pos big] at hp
  obtain ⟨-, -, p1, p2, p3⟩ := hp
  have ect : v.ct = wordsOf (bytes o.ct.val) := by rw [vct, p1, bytes_take, Flat203.Reg.wordsOf_take]
  simp only [branch_ok, bind_tc_ok, need_eq]
  cases hlong : o.long
  swap
  · simp only [not_true, decide_false, Bool.false_eq_true, if_false, branch_err, refused_err, bind_tc_ok, WP.spec_ok]
    refine if_neg fun a => ?_
    have := Flat203.Reg.check_length suite _ _ _ suited hc.mem fit (iff.1 a).2
    have e : x.2.length = (rest.length - 8 * d) / 8 := by rw [vpf, List.length_drop, lw]; omega
    exact absurd (p2.1 hlong) (not_lt.2 (e ▸ this))
  simp only [Bool.false_eq_true, not_false_eq_true, decide_true, if_true, branch_ok, bind_tc_ok]
  have epf : wds o.proof.val = x.2 := by rw [p3 hlong, vpf, bytes_drop, wordsOf_drop]
  have most := (class_numbers hc.mem).2.2.2.2.2.2.2
  have lpf : o.proof.val.length ≤ 2 ^ 17 := by
    have := mt p2.2 (by simp [hlong])
    rw [← wds_length, epf, vpf, List.length_drop, lw]; omega
  have d14 : d ≤ 2 ^ 14 := digestWords_le _
  have card : #v.signers ≤ 2 ^ 14 := ((card_le_card sub).trans_eq (card_range _)).trans hh.keys.2.2
  have lk : (Flat203.Reg.knownOf suite v cb).length ≤ 2 ^ 16 := by
    have := hh.keys.2.2
    have := hw_range
    have := suite_hw
    simp only [Flat203.Reg.knownOf, Aggregate.Registered.Claim.known, List.length_cons, List.length_append, List.length_map,
      List.length_range, List.length_take, vct, vk]
    omega
  have eb : byte pin.base.byte = Aggregate.Registered.byte suite v := Fin.ext (hc.byte.trans hbyte.symm)
  obtain ⟨l1, l2, l3, l4⟩ := labels_eq
  obtain ⟨n1, n2⟩ := hh.parts
  have hst : Stated ⟨pin, h.keys, h.name, h.root, o.bitmap, o.indices.deref, pw, o.ct⟩ y
      (pubOf (y, v.rounded) #v.signers v.index v.ct) (MessageClaim.sw v.message) := by
    obtain ⟨-, a1, a2, a3, a4, -⟩ := class_numbers hc.mem
    refine ⟨⟨⟨hc.sizes.1, hc.sizes.2.1, hc.sizes.2.2.1, ⟨hc.sizes.2.2.2, a1, a2⟩, ⟨hc.nonces.2.2, a3, a4⟩, hc.digest, fit.1⟩,
      hi'.trans ?_, lc, ect ▸ rfl⟩, hc, h2.2⟩
    rw [← index_range]
    exact List.map_congr_left fun j hj => (if_pos (List.mem_range.1 hj)).symm
  refine WP.spec_bind (reg_check_spec (g := Flat203.Reg.hashOf suite G v cb) (hr := l1 ▸ Flat203.Reg.rounds_of hU.2.2 _ _)
    (ht := l2 ▸ Flat203.Reg.trees_of hU.2.2 _ _) _ u ⟨hU.1, hU.2.1⟩ hst (known := Flat203.Reg.knownOf suite v cb)
    (reg_words_spec o.bitmap o.indices.deref pw o.ct object.val hh vk hl vs hb
      (by simpa using congrArg List.length hi') h2.2 ⟨⟨d, lc⟩, by rw [lc]; omega⟩ ect)
    (by rw [eb, l3]; exact Flat203.Reg.key_of hU.2.2 _ _ (lk.trans (by decide)))
    (by rw [l4]; exact n1 ▸ Flat203.Reg.list_of hU.2.2 _ _) o.proof.deref ⟨lk, by simpa using lpf⟩) fun r h6 => ?_
  rw [Rust.deref_val, epf, eb] at h6
  have tests : Aggregate.Registered.Tests suite v cb ∧ cv (G (none, .keys (cut (1 :: cb)))) =
      fun j : Fin 8 => (wordsOf (bytes id.val)).getD j 0 := by
    obtain ⟨-, a2, a3, a4, a5⟩ := hH
    refine ⟨⟨vk ▸ a2, a3, ?_, nonempty_iff_ne_empty.2 h0, vk ▸ sub, ?_, ?_, h4⟩, funext fun j => ?_⟩
    · have := wordsOf_length (bytes header.val)
      rw [a4, Nat.mul_add_div (by decide), Nat.add_zero] at this
      rw [vk]
      exact this
    · show (bytes message.val).length ≤ 207
      rw [bytes_length]; exact h2.1
    · rw [vct, List.length_take, lw, ← hn]; omega
    · rw [a5, idOf, Refine.Registration.wordsOf_bytesOf, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  have fin : (∃ z, r = .Ok z) ↔ acc := by
    rw [hacc, iff, and_iff_right tests, ← n2]
    exact h6
  rcases r with _ | e
  · simp only [branch_ok, bind_tc_ok, WP.spec_ok]
    exact ⟨if_pos (fin.1 ⟨_, rfl⟩), hi⟩
  · simp only [branch_err, refused_err, bind_tc_ok, WP.spec_ok]
    exact if_neg fun a => nomatch fin.2 a

end Refine.FlatRegistered.Code
