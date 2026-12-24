import Refine.Freshet.Witness.Run.Check.Digests
import Refine.Freshet.Witness.Run.Check.First
import Refine.Freshet.Witness.Run.Check.Second
import Refine.Freshet.Witness.Run.Check.Assembles
import Refine.Freshet.Witness.Run.Check.Signatures
import Refine.Freshet.Witness.Run.Check.Vouches
import Refine.Freshet.Proof.Round
import Refine.Freshet.Proof.Progress.Verify
/-! # The steps of the specification on the values of the view -/
noncomputable section
namespace Refine.Freshet.Run
open Common Rust Spec Case
open Fips204.Twin hiding cut first pack tab
open Refine.Nilas (field)
open Refine.RangeKeys (cut_length)
open Refine.RangeKeys.Spec (cut numbers unpack Expands)

theorem marked_eq (a b c : Fin 256) (r : Bytes) :
    marked four ([a, b, c] ++ r) = ((List.range 8).filter fun i => c.val.testBit i).map (· + 1) :=
  congrArg _ (List.filter_congr fun i hi => by
    have : i < 8 := List.mem_range.1 hi
    rw [Nat.div_eq_of_lt this, Nat.mod_eq_of_lt this]; rfl)
theorem entry_w1 (x : Bytes) (a p : ℕ) (h : a + 774 * p + 6 + 768 ≤ x.length) :
    w1Encode (entryAt x a p).w1 = cut x (a + 774 * p + 6) 768 := by
  have l : (cut x (a + 774 * p + 6) 768).length = 768 := by rw [cut_length]; omega
  rewrite [w1Encode_form]
  refine (Fips204.Pack.eq_bitPack _ (dig 4 (piece (number x) (a + 774 * p + 6) 768)) (fun i => ?_) _ l ?_).symm
  · rw [dig_piece x _ i.isLt (by norm_num), entryAt, ZMod.val_natCast, field]; exact (Nat.mod_mod ..).symm
  · have := number_lt (cut x (a + 774 * p + 6) 768)
    rw [l, Fips204.Pack.pow256] at this
    rw [joined_dig, show piece (number x) _ 768 = _ from piece_eq x _ 768]
    exact (Nat.mod_eq_of_lt this).symm
theorem expands_congr {a b : Bytes} (h : cut a 0 32 = cut b 0 32) : Expands a ↔ Expands b := by
  unfold Expands
  rw [show (Fips204.pkDecode Fips204.ml65 a).1 = cut a 0 32 from by rewrite [Fips204.pkDecode_fun]; rfl, show (Fips204.pkDecode Fips204.ml65 b).1 = cut b 0 32 from by rewrite [Fips204.pkDecode_fun]; rfl, h]
theorem get_be (n : ℕ) {l : List ℕ} (hl : l.length = 4) {j : ℕ} (h : j < 4) : (l.map (be n))[j]! = be n l[j]! := by
  rw [getElem!_pos (l.map (be n)) j (by rwa [List.length_map, hl]), getElem!_pos l j (by rwa [hl]), List.getElem_map]
theorem l_four : Hex.holdings.length = 4 ∧ Hex.first.length = 4 ∧ Hex.second.length = 4 := ⟨rfl, rfl, rfl⟩
def keysOf : Bytes := cut table 83 3904
def T₀ : Table := tableAt tab keysOf table
def m₀ : Members := ⟨frame, keys, listHash⟩
def o₀ : Opened := ⟨tab, dg, saltOf, message⟩
def held (i : ℕ) : Bytes := be 9969 Hex.holdings[i]!
set_option maxRecDepth 100000 in
theorem small : cut table 64 19 = le 1 4 ++ be 4 0x6e6f7465 ++ be 8 100 ++ be 4 2 ++ be 2 1 ∧ numbers (cut table 3987 3) = [1, 2, 3] ∧
    (numberAt table 3990 4 = 0 ∧ numberAt table 3994 2 = 918 ∧ numberAt table 4764 4 = 1 ∧ numberAt table 4768 2 = 6091) ∧
    cut table 83 32 = cut table 2035 32 ∧ finalization.take 48 = saltOf ∧ vouches.take 3 = [0, 4, 3] ∧
    ((List.range 4).map (keyAt keys)).Nodup ∧ (∀ i < 4, (held i)[0]!.val = i + 1 ∧ cut (held i) 1 64 = tab) ∧
    numberAt message 0 8 = 101 ∧ message[8]!.val = 4 ∧ cut message 9 4 = be 4 0x6e6f7465 := by decide +kernel
theorem l_table : table.length = 5538 := be_length ..
theorem lengths : keys.length = 7808 ∧ message.length = 20 ∧ head.length = 116 ∧ signatures.length = 9927 ∧
    finalization.length = 3357 ∧ vouches.length = 6621 ∧ tab.length = 64 ∧ saltOf.length = 48 ∧ ∀ i, (held i).length = 9969 :=
  ⟨be_length .., be_length .., be_length .., be_length .., be_length .., be_length .., be_length .., be_length .., fun _ => be_length ..⟩
theorem of_table (a m : ℕ) (h : a + m ≤ 5538 := by omega) : cut table a m = ofTable a m := cut_be 13 _
theorem filled_keys : ∀ i < 4, Mldsa.Filled Fips204.ml65 (keyAt keys i) := by
  simp only [Mldsa.filled_iff]; decide +kernel
attribute [local irreducible] table keys message head signatures Case.finalization vouches held tab dg mu listHash saltOf ct ofTable
  keysOf cutN turned be cut frame
theorem l_keys : keysOf.length = 3904 := by rw [keysOf, cut_length, l_table]; rfl
theorem four_ok : four.Ok := ⟨le_rfl, by decide⟩
theorem key_one : keyAt keysOf 1 = ofTable 2035 1952 := by rw [keyAt, keysOf, cut_cut _ _ (by omega), ← of_table 2035 1952]
theorem count_eq : T₀.terms.count = 2 := by simp only [T₀, tableAt, Terms.count, l_keys]
theorem terms_ok : T₀.terms.Ok four :=
  ⟨(be_length ..).ge.trans' (by omega), (be_length ..).le.trans (by omega), by rw [count_eq]; rfl, by rw [count_eq]; exact l_keys⟩
theorem terms_bytes : T₀.terms.bytes = cut table 64 3923 := by
  rw [cut_add table 64 19 3904, small.1]; simp only [T₀, tableAt, Terms.bytes, be_length, keysOf]
theorem l_terms : T₀.terms.bytes.length = 3923 := by rw [terms_bytes, cut_length, l_table]; rfl
theorem expand (h : Expands (ofTable 2035 1952)) : T₀.terms.Expand := fun k hk => by
  obtain rfl | rfl : k = 0 ∨ k = 1 := by rw [count_eq] at hk; omega
  · have e : cut (keyAt keysOf 0) 0 32 = cut (ofTable 2035 1952) 0 32 := by
      rw [← of_table 2035 1952, keyAt, keysOf, cut_cut _ _ (by omega), cut_cut _ _ (by omega), cut_cut _ _ (by omega)]; exact small.2.2.2.1
    exact (expands_congr e).2 h
  · exact (congrArg Expands key_one).mpr h
theorem view_place : T₀.terms.viewOf message >>= T₀.terms.place = .ok 1 ∧ T₀.placeOf message = .ok 1 := by
  obtain ⟨-, -, ⟨-, -, n, -⟩, -, -, -, -, -, a, b, c⟩ := small
  have v : T₀.terms.viewOf message = .ok 101 := by
    rw [Terms.viewOf, show T₀.terms.note.length = 4 from be_length .., a, b, c, lengths.2.1]
    exact if_neg (by simp [T₀, tableAt])
  have p : T₀.terms.place 101 = .ok 1 := if_neg (by simp [T₀, tableAt])
  rw [Table.placeOf, v, ok_bind, ok_bind, Table.place, p, ok_bind]
  exact ⟨rfl, if_neg fun e => absurd (n.symm.trans e) (by decide)⟩

variable {O : Oracles} (hO : Real O)
include hO
theorem hashed : bytesG O "freshet/table" (le 1 4 ++ table) 64 = tab ∧ bytesG O "freshet/members" (le 1 4 ++ keys ++ frame) 64 = listHash ∧
    digest O tab message = dg ∧ take 64 (O.h (take 64 (O.h (ofTable 2035 1952)) ++ Nilas.formatted [] (saltOf ++ message))) = mu ∧
    Fips204.real.h (mu ++ ofTable 4770 768) 48 = ct := by
  have c := digests_check
  have app (x y : Bytes) : number (x ++ y) = number x + 256 ^ x.length * number y := Fips204.Pack.number_append x y
  have lk := lengths.1
  simp only [digests, Bool.and_eq_true, beq_iff_eq, hash_eq, num_eq] at c
  obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4, c5⟩ := c
  refine ⟨?_, ?_, (bytesG_eq hO _ _ 64).trans c3, by rw [take_h hO _ 64, take_h hO _ 64, c4], c5⟩
  · rw [bytesG_eq hO _ _ 64, gB, gLong_eq, app, List.length_append, le_length, l_table, table, turned_eq (k := 13) (by decide)]; exact c1
  · rw [bytesG_eq hO _ _ 64, gB, gLong_eq, app, app, List.length_append (bs := frame), List.length_append, le_length, lk, keys,
      turned_eq (k := 13) (by decide), show frame.length = 61 by rw [frame, List.length_replicate], pow_one,
      show number (le 1 4) = 4 by decide, show 1 + 7808 = 7809 from rfl, show 7809 + 61 = 7870 from rfl,
      show number frame = Fips204.Pack.number frame from rfl]
    exact c2
theorem members_eq : newMembers O four frame keys = .ok m₀ := by
  rw [newMembers, show four.n = 4 from rfl, if_neg (not_not.2 lengths.1), if_pos small.2.2.2.2.2.2.1]
  exact congrArg (fun h => Except.ok (Members.mk _ _ h)) (hashed hO).2.1
theorem table_eq (h : Expands (ofTable 2035 1952)) : readTable O four table = .ok T₀ := by
  obtain ⟨-, b, ⟨n0, s0, n1, s1⟩, -⟩ := small
  have l : (table.take 64).length = 64 := by rw [List.length_take, l_table]; rfl
  have rt := readTerms_bytes terms_ok four_ok (table.take 64) (table.drop 3987)
  rw [l, l_terms, terms_bytes, ← cut_zero, ← cut_add table 0 64 3923, cut_zero, List.take_append_drop] at rt
  have fit : EntriesFit T₀.terms table 3990 := fun p hp _ => by
    obtain rfl | rfl : p = 0 ∨ p = 1 := by have : p < 2 := hp; omega
    all_goals simp [entryAt, n0, s0, n1, s1, T₀, tableAt, noNonce]
  rw [readTable, rt, ok_bind]
  dsimp only
  rw [show four.t = 3 from rfl, b, if_neg, if_neg (not_not.2 fit), if_neg (not_not.2 (expand h))]
  · exact congrArg (fun h => Except.ok (Table.mk _ h _ _ _ _)) (hashed hO).1
  · exact not_or.2 ⟨not_not.2 l_table, not_not.2 (by unfold Setting.Rising Refine.Nilas.Rising; decide)⟩
omit hO in
theorem keys_filled : ∀ i < 4, Mldsa.Filled Fips204.ml65 (keyAt Case.keys i) := filled_keys
theorem signed_of {i : ℕ} (hi : i < 4) {body σ : Bytes} (h : signs i body σ = true) : m₀.Signed O (i + 1) body σ := by
  refine ⟨by omega, by rw [show m₀.keys.length = 7808 from lengths.1]; omega, (hO.real.verify .MlDsa65 ..).2 ⟨keys_filled i hi, ?_⟩⟩
  have v := (Fips204.external_keeps _ _ _ _ []).2.1 _ Refine.Mldsa.used (by unfold Fips204.Bound.Le; decide) _
    (Fips204.Witness.verifies_spec (.inr (.inl rfl)) h)
  rw [← cut_be 13 (a := 1952 * i) (m := 1952) (n := 7808), ← keys] at v
  obtain ⟨b, hb, e⟩ := Option.map_eq_some_iff.1 v
  exact Option.some.inj e ▸ hb
theorem card_eq (h : Expands (ofTable 2035 1952)) : checkCard O four m₀ 2 (tab ++ T₀.terms.bytes ++ vouches) = .ok ⟨tab, T₀.terms⟩ := by
  have l := lengths.2.2.2.2.2.2.1
  have rt := readTerms_bytes terms_ok four_ok tab vouches
  rw [l] at rt
  rw [checkCard, readCard, rt, ok_bind]
  dsimp only
  rw [if_pos (expand h), List.append_assoc, List.take_left' l]
  refine if_pos ⟨[1, 2], ?_, by decide, fun j hj => ?_⟩ <;>
    rw [← List.append_assoc, List.drop_left' (by rw [List.length_append, l])]
  · rw [← List.take_append_drop 3 vouches, small.2.2.2.2.2.1]
    have : (vouches.drop 3).length = 6618 := by rw [List.length_drop, lengths.2.2.2.2.2.1]
    generalize vouches.drop 3 = r at this
    have m : marked four ([0, 4, 3] ++ r) = [1, 2] := marked_eq _ _ _ _
    rw [signers, m, List.length_append, this]
    exact if_pos ⟨by decide, rfl, rfl, rfl, rfl, by decide⟩
  · rw [vouchBody, terms_bytes, of_table 64 3923, signature, vouches, show four.listLen j = 3 + 3309 * j from rfl,
      cut_be 13 (a := 3 + 3309 * j) (m := 3309) (n := 6621)]
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    exacts [signed_of hO (by omega) vouchesFor0, signed_of hO (by omega) vouchesFor1]

omit hO in
theorem load_eq {i : ℕ} (hi : i < 4) : load T₀ (held i) = .ok ⟨i + 1, tab, held i, blank, blank⟩ := by
  obtain ⟨a, b⟩ := small.2.2.2.2.2.2.2.1 i hi
  have r : T₀.recordAt T₀.terms.views = 9969 := by rw [Table.recordAt, count_eq]; rfl
  rw [load, r, a, b, show T₀.s.n = 4 from rfl,
    if_neg (not_or.2 ⟨not_not.2 (lengths.2.2.2.2.2.2.2.2 i), not_or.2 ⟨fun e => (by rw [e] at a; cases a),
    show ¬ 4 < i + 1 by omega⟩⟩), if_neg fun c => c rfl]
  rfl
variable [Lock]
/-- The challenge of the view. -/
def ch₀ (O : Oracles) : Challenge := ⟨1, entryAt table 3990 1, mu, take 64 (O.h (mu ++ ofTable 4770 768)), sampleInBall (O.h ct)⟩
omit [Lock] in
theorem challenge_eq : o₀.challenge O T₀ = .ok (ch₀ O) ∧ (ch₀ O).ct.take 48 = ct ∧
    ct = Fips204.real.h ((ch₀ O).mu ++ w1Encode (ch₀ O).entry.w1) 48 := by
  obtain ⟨-, -, -, a, b⟩ := hashed hO
  have w : w1Encode (entryAt table 3990 1).w1 = ofTable 4770 768 := (entry_w1 _ _ _ l_table.ge).trans (of_table 4770 768)
  refine ⟨?_, by rw [ch₀, take_h hO _ 64, Fips204.h_take _ (by omega), b], by rw [ch₀, w, b]⟩
  rw [Opened.challenge, if_neg fun c => c rfl, show o₀.message = message from rfl, view_place.2, ok_bind]
  dsimp only
  rw [T₀, key_for, key_one, show o₀.salt = saltOf from rfl, a, show (tableAt tab keysOf table).entry 1 = entryAt table 3990 1 from rfl,
    w, take_h hO _ 48, b]
  rfl
theorem votes_eq {i : ℕ} (hi : i < 4) : Plenty "freshet/multipliers" dg 18 ∧
    (⟨i + 1, tab, held i, blank, blank⟩ : Holding).notarize O T₀ message =
      .ok (be 140 Hex.first[i]!, ⟨i + 1, tab, held i, blank.set 1 dg, blank⟩) ∧
    (⟨i + 1, tab, held i, blank.set 1 dg, blank⟩ : Holding).finalize O T₀ message o₀ =
      .ok (be 2340 Hex.second[i]!, ⟨i + 1, tab, held i, blank.set 1 dg, blank.set 1 mu⟩) ∧
    ∀ row column, (⟨i + 1, tab, held i, blank.set 1 dg, blank⟩ : Holding).parts T₀ 1 3 1 = .ok (row, column) →
      Plenty "freshet/pad" (dg ++ le 1 (i + 1) ++ enc (T₀.across column 0)) 768 := by
  have c : notarizes i = true ∧ finalizes i = true := by
    interval_cases i
    exacts [⟨notarizes0, finalizes0⟩, ⟨notarizes1, finalizes1⟩, ⟨notarizes2, finalizes2⟩, ⟨notarizes3, finalizes3⟩]
  rw [notarizes, finalizes, now_eq, ← turned_eq (by decide), ← turned_eq (by decide), ← held] at c
  obtain ⟨a, b⟩ := notarize_eq hO l_keys view_place.2 (hashed hO).2.2.1 (lengths.2.2.2.2.2.2.2.2 i) c.1
  exact ⟨a, b, finalize_eq hO l_keys (lengths.2.2.2.2.2.2.2.2 i) (be_length ..) (challenge_eq hO).1 rfl (by rw [ch₀]) c.2⟩
omit hO [Lock] in
theorem map_number (k n : ℕ) (l : List ℕ) (h : n ≤ 2 ^ k := by decide) : (l.map (be n)).map number = l.map (turned k n) := by
  rw [List.map_map]; exact List.map_congr_left fun N _ => turned_eq h N
theorem rows_eq : ∃ r, ([1, 2, 3, 4].zip first).foldlM (fun x v => x.add four v.1 v.2) (Rows.new O four tab message) = .ok r ∧
    r.tally.tests = 0 ∧ (r.open O four [1, 2, 3, 4]).1 = some (head, [1, 2, 3]) ∧
    checkClaim O four m₀ message (head ++ listHead four [1, 2, 3] ++ signatures) = .ok o₀ := by
  have c := opens_check
  have lv (j : ℕ) (hj : j < 4) : first[j]!.length = 140 := by rw [first, get_be _ l_four.2.1 hj, be_length]
  rw [opens, ← map_number 8 140] at c
  obtain ⟨c, t1, t2, t3, t4⟩ := tally_spec hO (L := first) rfl (fun j hj => by rw [lv j hj]; omega) c
  have cn := canon_poly 32 (first.map number)
  have lp : (els (polyT 32 (first.map number))).length = 2 := rfl
  generalize polyT 32 _ = p at c t2 t3 t4 cn lp
  rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq, ← encs_els cn] at c
  obtain ⟨-, -, lh, ls, -, -, l, -⟩ := lengths
  refine ⟨_, rows_fold rfl lv t1 (hashed hO).2.2.1, rfl, ?_, ?_⟩
  · rw [Rows.open, t4]
    dsimp only
    rw [if_neg (t3 0 (by omega)).1, (first_four t3).2.2, c.1]; rfl
  have rc : readClaim O four message head = .ok ⟨tab, dg, els p, saltOf, message⟩ := by
    have e : head.take 64 = tab := by rw [c.1, List.take_left' l]
    rw [readClaim, show four.claimLen = 116 from rfl, show four.f + 1 = 2 from rfl, if_neg (not_not.2 lh),
      (readElems_ok (l := els p)).2 ⟨lp, by
      rw [c.1, cut, List.drop_left' l, List.take_of_length_le (by rw [encs_length, lp])]⟩, ok_bind]
    dsimp only
    rw [e, (hashed hO).2.2.1, Spec.salt, bytesG_eq hO _ _ 48, c.2]
    rfl
  have sg : signers four four.t ([0, 4, 7] ++ signatures) = some [1, 2, 3] := by
    generalize signatures = r at ls
    have m : marked four ([0, 4, 7] ++ r) = [1, 2, 3] := marked_eq _ _ _ _
    rw [signers, m, List.length_append, ls]
    exact if_pos ⟨by decide, rfl, rfl, rfl, rfl, by decide⟩
  rw [checkClaim, show listHead four [1, 2, 3] = [0, 4, 7] by decide, show four.claimLen = 116 from rfl, List.append_assoc,
    if_neg (by rw [List.length_append, lh]; omega), List.take_left' lh, List.drop_left' lh, rc, ok_bind]
  dsimp only
  rw [sg]
  refine if_pos fun j hj => ?_
  have hj : j < 3 := hj
  have e : signature four ([0, 4, 7] ++ signatures) j = cutN 14 9927 Hex.signatures (3309 * j) 3309 := by
    rw [← cut_be 14 (a := 3309 * j) (m := 3309) (n := 9927), ← signatures, signature, show four.listLen j = 3 + 3309 * j from rfl, cut, cut,
      ← List.drop_drop, show List.drop 3 ([0, 4, 7] ++ signatures) = signatures from rfl]
  rw [e, show [1, 2, 3][j]! = j + 1 by interval_cases j <;> rfl, Claim.body, ← t2 j (by omega), first, get_be _ l_four.2.1 (by omega)]
  refine signed_of hO (by omega) ?_
  interval_cases j
  exacts [signsVote0, signsVote1, signsVote2]
theorem shares_eq : ([1, 2, 3, 4].zip second).foldlM (fun x v => x.add four v.1 v.2) (Shares.new O four tab message) =
    .ok (shared dg second) ∧ Expands (ofTable 2035 1952) ∧ FirstTry O four (shared dg second) T₀ o₀ [1, 2, 3, 4] finalization := by
  have c := assembles_check
  obtain ⟨a, b, d⟩ := challenge_eq hO
  have lf := lengths.2.2.2.2.1
  have e : finalization = saltOf ++ cutN 12 3357 Hex.finalization 48 3309 := by
    rw [← cut_be 12 (a := 48) (m := 3309) (n := 3357), ← Case.finalization, ← small.2.2.2.2.1, ← cut_zero, ← cut_add _ 0 48 3309,
      cut_zero]
    exact (List.take_of_length_le lf.le).symm
  rw [assembles, now_eq, ← map_number 12 2340, ← turned_eq (by decide), ← table, ← small.2.2.1.2.2.2] at c
  rw [e]
  exact final_spec hO (L := second) ((List.length_map _).trans l_four.2.2) (fun j hj => by rw [second, get_be _ l_four.2.2 hj, be_length])
    (hashed hO).2.2.1 a rfl key_one
    (by rw [← of_table 2035 1952, cut_length, l_table]; rfl) rfl b (by rw [ch₀]) d c

end Refine.Freshet.Run
