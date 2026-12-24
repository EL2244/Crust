import Aggregate.Circuit.Proof.Fidelity.InnerWords
import Refine.Aggregate.Proof.Check.ModHeader
import Refine.Aggregate.Proof.Check.ModRegister
import Refine.Aggregate.Proof.Check.Register
import Refine.Aggregate.Proof.Check.Screened
import Refine.Aggregate.Proof.FramesBytes
import Refine.Aggregate.Proof.Oracle
import Refine.Aggregate.Statement.Lists
import Refine.Registry.Main
open Aggregate.Iop.Fidelity Aggregate.Iop.KeyLists Aggregate.Iop.MessageClaim Aggregate.Iop.Mod.Fidelity Refine.Registry aggregate_verify.api.public_key aggregate_verify.domains aggregate_verify.header aggregate_verify.key_list aggregate_verify.register

namespace Refine.Aggregate.Lists
open Aeneas Aeneas.Std Result Aeneas.Std.WP Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.Mod.Scheme aggregate_verify Aggregate.Reader Aggregate.Reader.Mod Refine.Aggregate.Check Refine.Aggregate.Check.Mod
open Aggregate.Iop.KeyLists (Lst Salt wd tr)
open Aggregate.Iop.Fidelity (limbs)
open Refine.Registry (words table Whole Expands)
open Refine.Aggregate.Oracle

theorem le_number : ∀ c : Common.Bytes, Rust.le c.length (Rust.number c) = c
  | [] => rfl
  | a :: c => by
    rw [List.length_cons, Rust.le_succ, Rust.number_cons, Nat.add_mul_div_left _ _ (by norm_num),
      Nat.div_eq_of_lt a.isLt, Nat.zero_add, le_number c]
    congr 1
    exact Fin.ext (by simp [Nat.mod_eq_of_lt a.isLt])

theorem wordsOf_cons (b : Common.Bytes) (h : b ≠ []) :
    wordsOf b = (leWord (b.take 8)).toFin :: wordsOf (b.drop 8) := by
  cases b with
  | nil => exact absurd rfl h
  | cons a b => rw [wordsOf, chunks8]; rfl

theorem wordsOf_nil : wordsOf [] = [] := by rw [wordsOf, chunks8]; rfl

theorem bytesOf_wordsOf : ∀ (k : ℕ) (b : Common.Bytes), b.length = 8 * k →
    bytesOf (wordsOf b) = b ∧ (wordsOf b).length = k
  | 0, b, h => by obtain rfl := List.length_eq_zero_iff.1 h; rw [wordsOf_nil]; exact ⟨rfl, rfl⟩
  | k + 1, b, h => by
    obtain ⟨h1, h2⟩ := bytesOf_wordsOf k (b.drop 8) (by rw [List.length_drop]; omega)
    have l8 : (b.take 8).length = 8 := by rw [List.length_take]; omega
    rw [wordsOf_cons b (by rintro rfl; simp at h), bytesOf_cons, h1, List.length_cons, h2, leWord_number]
    refine ⟨?_, rfl⟩
    have lt := Rust.number_lt (b.take 8)
    have e := le_number (b.take 8)
    rw [l8] at lt e
    rw [show (BitVec.ofNat 64 (Rust.number (b.take 8))).toFin.val = Rust.number (b.take 8) from Nat.mod_eq_of_lt lt]
    exact (congrArg (· ++ b.drop 8) e).trans (List.take_append_drop 8 b)

def Spells (s : Array U64 7#usize) (σ : KeyLists.Salt) : Prop := wds s.val = wordsOf (List.ofFn σ)

theorem salt_of_spec {s σ} (h : Spells s σ) :
    salt_of s ⦃ a => Refine.Registry.saltOf a = Built.saltOf σ ⦄ := by
  have e : ∀ j < 7, ((chunks8 (List.ofFn σ)).getD j 0).toFin = wd s.val[j]! := fun j hj => by
    have hj' : j < s.val.length := by simpa using hj
    have z : (0 : Word) = BitVec.toFin (0 : W) := rfl
    rw [← List.getD_map (f := BitVec.toFin), ← wordsOf, ← h, wds, List.getD_eq_getElem _ _ (by simpa using hj),
      List.getElem_map, getElem!_pos s.val j hj']
  unfold salt_of
  step*
  have m : i7.val = i5.val / 32 * 32 := by
    rw [i7_post, UScalar.val_and, i6_post, show (~~~31#u64 : U64).val = 2 ^ 64 - 1 - 31 by decide]
    exact clear5 _ (UScalar.hBounds _)
  have lt : i5.val / 32 * 32 < 2 ^ 64 := by have := i5.bv.isLt; show i5.bv.toNat / 32 * 32 < _; omega
  funext j
  rw [Refine.Registry.saltOf, Built.saltOf, e j j.isLt]
  congr 1
  clear i7_post i7_post1
  fin_cases j <;> simp [cleared, *]
  exact (Nat.mod_eq_of_lt (i5_post ▸ lt)).symm

theorem wordsOf_take : ∀ (k : ℕ) (b : Common.Bytes), 8 * k ≤ b.length → wordsOf (b.take (8 * k)) = (wordsOf b).take k
  | 0, b, _ => by simp [wordsOf_nil]
  | k + 1, b, h => by
    have hb : b ≠ [] := by rintro rfl; simp at h
    rw [wordsOf_cons b hb, wordsOf_cons (b.take _) (by simpa using hb), List.take_succ_cons, List.take_take,
      min_eq_left (by omega), List.drop_take, show 8 * (k + 1) - 8 = 8 * k by omega,
      wordsOf_take k _ (by rw [List.length_drop]; omega)]

theorem words_getD (l : List U64) (i : ℕ) (h : i < l.length) :
    KeyLists.wd (Ran.num ((words l).getD i 0)) = wd l[i] := by
  rw [words, List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map, Shown.End.num_word (UScalar.hBounds _)]
  exact Fin.ext (Nat.mod_eq_of_lt (UScalar.hBounds _))

theorem words_append (a b : List U64) : words (a ++ b) = words a ++ words b := List.map_append
theorem cast_small (x : U64) (h : x.val ≤ 12) : (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
  exact lt_of_le_of_lt h (lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num)
    (show 4 ≤ UScalarTy.Usize.numBits by rw [UScalarTy.numBits]; cases System.Platform.numBits_eq <;> omega)))

theorem hash_bind {β : Type} (ws : Slice U64) (dom : U64) (salt : Array U64 7#usize) (hl : ws.val.length < 2 ^ 24)
    (hd : dom.val = 0x1d ∨ dom.val = 0x1e) (k : alloc.vec.Vec U64 → Result β) (post : β → Prop) (hk : ∀ v,
      words v.val = Built.hashed limbs (Refine.Registry.saltOf salt) 0 dom.val (words ws.val) → k v ⦃ post ⦄) : (do
      let a ← aggregate_registry.hash.hash ws dom 0#u64 salt
      let s ← lift (Array.to_slice a)
      let v ← alloc.slice.Slice.to_vec core.clone.CloneU64 s
      k v) ⦃ post ⦄ := by
  step with Refine.Registry.refines.1 ws dom 0#u64 salt hl (by omega) (by omega) (by simp) as ⟨a, ha⟩
  simp only [lift, bind_tc_ok]
  step as ⟨v, hv⟩
  refine hk v (Eq.trans ?_ ha)
  rw [show v.val = v.slice.val from rfl, ← hv, Array.val_to_slice]

section
variable (salt : Array U64 7#usize) (I : ℕ → ℕ → List Fields.K) (h7 : ∀ h j, (I h j).length = 7)
  (hI : ∀ h j, I (h + 1) j = Built.hashed limbs (Refine.Registry.saltOf salt) 0 0x1e (I h (2 * j) ++ I h (2 * j + 1)))
include h7 hI

theorem index_level_spec (below : Slice (alloc.vec.Vec U64)) (h n : ℕ) (hn : below.val.length = 2 * n) (h4 : n ≤ 2)
    (hb : ∀ j < 2 * n, words below.val[j]!.val = I h j) : index_level below salt ⦃ up =>
      up.val.length = n ∧ ∀ j < n, words up.val[j]!.val = I (h + 1) j ⦄ := by
  have := Rust.usize_big
  unfold index_level index_level_loop
  step as ⟨i1, h1⟩
  step as ⟨i3, h3⟩
  refine Rust.range_loop _ n (fun k (up : alloc.vec.Vec (alloc.vec.Vec U64)) => up.val.length = k ∧
    ∀ j < k, words up.val[j]!.val = I (h + 1) j) _ _ _ (by scalar_tac) (by simp) (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_
  · rintro i it it' up hi e ⟨hl, hu⟩
    simp only [index_level_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨v, hv⟩
    rw [show alloc.vec.CloneVec.clone core.clone.CloneU64 v = ok v from list_clone v]
    simp only [bind_tc_ok]
    step as ⟨a2, ha2⟩
    step as ⟨a3, ha3⟩
    step as ⟨w, hw⟩
    have ev : words v.val = I h (2 * i.val) := by rw [← hb _ (by omega), hv, getElem!_pos below.val _ (by omega)]; simp [ha]
    have ew : words w.val = I h (2 * i.val + 1) := by
      rw [← hb _ (by omega), hw, getElem!_pos below.val _ (by omega)]; simp [ha2, ha3]
    have lv : v.val.length = 7 := by rw [← h7 h (2 * i.val), ← ev]; simp [words]
    have lw : w.val.length = 7 := by rw [← h7 h (2 * i.val + 1), ← ew]; simp [words]
    step with Rust.extend_spec' core.clone.CloneU64 (fun _ => rfl) v w.deref (by rw [list_deref]; omega) as ⟨both, hboth⟩
    rw [list_deref] at hboth
    refine hash_bind both.deref INDEX salt (by rw [list_deref, hboth]; simp [lv, lw]) (by simp [INDEX])
      _ _ fun d hd => ?_
    rw [list_deref, hboth, words_append, ev, ew,
      show INDEX.val = 0x1e by simp [INDEX], ← hI] at hd
    step as ⟨up', hup⟩
    refine ⟨_, rfl, by simp [hup, hl], fun j hj => ?_⟩
    rw [hup]
    by_cases c : j < i.val
    · rw [getElem!_pos _ j (by simp; omega), List.getElem_append_left (by omega), ← getElem!_pos up.val j (by omega)]
      exact hu j c
    · obtain rfl : j = up.val.length := by omega
      simpa [hl] using hd
  · rintro it up e hu
    simp only [index_level_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hu⟩

omit h7 hI in
theorem level_eq (lv : List (alloc.vec.Vec U64)) (k n : ℕ) (hl : lv.length = n) (hw : ∀ j < n, words lv[j]!.val = I k j) :
    lv.map (fun x => words x.val) = (List.range n).map (I k) :=
  List.ext_getElem (by simp [hl]) fun j h1 h2 => by
    have hj : j < n := by simpa [hl] using h1
    rw [List.getElem_map, List.getElem_map, List.getElem_range, ← hw j hj, getElem!_pos lv j (by omega)]

theorem index_tree_spec (ds : alloc.vec.Vec (alloc.vec.Vec U64)) (d : ℕ) (hd : d ≤ 2) (hn : ds.val.length = 2 ^ d)
    (hb : ∀ j < 2 ^ d, words ds.val[j]!.val = I 0 j) : index_tree ds salt ⦃ r =>
      ∃ v ∈ r, (∃ top ∈ v.val.getLast?, ∃ root ∈ top.val.head?, words root.val = I d 0) ∧
        v.val.map (fun lv => lv.val.map (fun x => words x.val)) =
          (List.range (d + 1)).map fun k => (List.range (2 ^ (d - k))).map (I k) ⦄ := by
  have := Rust.usize_big
  unfold index_tree index_tree_loop
  refine spec_bind (loop.spec_decr_nat (fun x => x.2.val.length) (fun x => ∃ h ≤ d, x.1.val.length = h ∧
    x.2.val.length = 2 ^ (d - h) ∧ (∀ j < 2 ^ (d - h), words x.2.val[j]!.val = I h j) ∧
    x.1.val.map (fun lv => lv.val.map (fun x => words x.val)) = (List.range h).map fun k => (List.range (2 ^ (d - k))).map (I k))
    (fun x => x.1.val.length ≤ 2 ∧ x.2.val.length = 1 ∧ words x.2.val[0]!.val = I d 0 ∧
      x.1.val.map (fun lv => lv.val.map (fun x => words x.val)) = (List.range d).map (fun k => (List.range (2 ^ (d - k))).map (I k)) ∧
      x.1.val.length = d) _ _ ?_
    ⟨0, by omega, by simp, hn, hb, by simp⟩) ?_
  · rintro ⟨levels, level⟩ ⟨h, hh, l1, l2, hw, hf⟩
    dsimp only at l1 l2 hw hf
    simp only [index_tree_loop.body]
    split
    · rename_i big
      have big' : 1 < level.val.length := by simpa using big
      have lt : h < d := by
        by_contra c
        rw [show d - h = 0 by omega] at l2
        omega
      have e : 2 ^ (d - h) = 2 * 2 ^ (d - (h + 1)) := by rw [show d - h = d - (h + 1) + 1 by omega, pow_succ']
      have p : 2 ^ (d - (h + 1)) ≤ 2 := (Nat.pow_le_pow_right (by norm_num) (by omega : _ ≤ 1))
      step with index_level_spec salt I h7 hI level.deref h _ (by rw [list_deref, l2, e]) p
        (by rw [list_deref, ← e]; exact hw) as ⟨up, u1, u2⟩
      step as ⟨levels', hl'⟩
      refine ⟨⟨h + 1, lt, by simp [hl', l1], u1, u2, ?_⟩, by omega⟩
      rw [hl', List.map_append, hf, List.range_succ, List.map_append, List.map_singleton, List.map_singleton,
        level_eq I level.val h _ l2 hw]
    · rename_i small
      have small' : ¬ 1 < level.val.length := by simpa using small
      obtain rfl : h = d := by
        by_contra c
        have := Nat.one_lt_two_pow (show d - h ≠ 0 by omega)
        omega
      exact (spec_ok _).2 ⟨l1.le.trans hd, by simpa using l2, hw 0 (by simp), hf, l1⟩
  · rintro ⟨levels, level⟩ ⟨l1, l2, hw, hf, l3⟩
    dsimp only at l1 l2 hw hf l3
    step as ⟨v, hv⟩
    refine ⟨v, rfl, ⟨level, by simp [hv], level.val[0]!, ?_, hw⟩, ?_⟩
    · obtain ⟨x, e⟩ := List.length_eq_one_iff.1 l2
      simp [e]
    · have h1 : ∀ j < 1, words level.val[j]!.val = I d j := fun j hj => by
        obtain rfl : j = 0 := by omega
        exact hw
      rw [hv, List.map_append, hf, List.range_succ, List.map_append, List.map_singleton, List.map_singleton,
        level_eq I level.val d 1 (by simpa using l2) h1]
      simp

end

variable [X : aggregate_verify.Ext]

theorem sigma_of_spec (l : Lst) (hl : l.length ≤ 16128) (salt : key_list.Salt) (trs : Slice (Array U8 64#usize))
    (ht : trs.val.map (bytes ·.val) = l.map (tr ·.1)) :
    sigma_of .Module salt trs ⦃ s => Spells s (saltOf X.sha512 l salt) ⦄ := by
  unfold sigma_of
  cases salt with
  | Drawn a =>
    simp only [lift, bind_tc_ok]
    step as ⟨w, hw⟩
    have eb : List.ofFn (saltOf X.sha512 l (.Drawn a)) = bytes a.val := by
      refine List.ext_getElem (by simp) fun i h1 h2 => ?_
      have hi : i < a.val.length := by simpa using h2
      simp only [List.getElem_ofFn, saltOf, bytes, List.getElem_map, getElem!_pos a.val i hi]
    have l7 := (bytesOf_wordsOf 7 (bytes a.val) (by simp)).2
    rw [Array.val_to_slice, List.take_of_length_le (by simp [l7])] at hw
    have lw : w.val.length = 7 := by rw [← wds_length, hw, l7]
    step*
    rw [Spells, eb, ← hw]
    congr 1
    refine List.ext_getElem (by simp [lw]) fun j h1 h2 => ?_
    have : j < 7 := by omega
    interval_cases j <;> simp [*]
  | Hashed =>
    have lt : trs.val.length = l.length := by simpa using congrArg List.length ht
    have lf : (trs.val.flatMap (·.val)).length = 64 * l.length := by
      rw [← lt]; simp [List.length_flatMap, Nat.mul_comm]
    have := Rust.usize_big
    simp only [Version.byte, core.slice.SliceArray.as_flattened, bind_tc_ok,
      dif_pos (show (trs.val.flatMap (·.val)).length ≤ Usize.max by omega)]
    step as ⟨w, hw⟩
    have eb : bytes (trs.val.flatMap (·.val)) = l.flatMap (tr ·.1) := by
      rw [bytes, List.map_flatMap, List.flatMap_def, List.flatMap_def, ← ht]; rfl
    obtain ⟨b1, b2⟩ := bytesOf_wordsOf (8 * l.length) (l.flatMap (tr ·.1)) (by rw [← eb, bytes_length, lf]; omega)
    simp only [Slice.from_val, Slice.length, eb, lf] at hw
    rw [List.take_of_length_le (by omega)] at hw
    have lw : w.val.length = 8 * l.length := by rw [← wds_length, hw, b2]
    unfold oracle.plain.list_salt
    step with counted_spec w.deref.len 0#u16 125#u8 (by simp [list_deref, lw]; omega) as ⟨i, hi⟩
    step with call_spec oracle.plain.SALT "aggregate/salt" (by unfold oracle.plain.SALT; decide) (by unfold oracle.plain.SALT; simp) _ _ w.deref
      (by rw [list_deref, lw]; omega) as ⟨d, hd⟩
    refine spec_mono (first_spec 7#usize (by simp) d) fun s hs => ?_
    rw [fn_noKey, hi, list_deref, hw, b1] at hd
    have ei : begun "aggregate/salt" 0 ++ (le 4 w.deref.len.val ++ le 2 (0#u16).val ++ [byte 125#u8, 0]) ++ l.flatMap (tr ·.1) =
        saltFrame (l.flatMap (tr ·.1)) := by
      have e8 : (l.flatMap (tr ·.1)).length / 8 = 8 * l.length := by
        rw [← eb, bytes_length, lf]; omega
      simp only [saltFrame, e8, Slice.len_val, Slice.length, list_deref, lw, List.append_assoc]; rfl
    replace hd := fun i hi => (hd i hi).trans (congrArg (fun b => wordAt (X.sha512 (slice b)) i) ei)
    simp only [Spells, saltOf, onBytes]
    generalize X.sha512 (slice _) = D at hd ⊢
    have eD : (List.ofFn fun i : Fin 56 => byte D.val[(i.castLE (by norm_num) : Fin 64).val]!) = (bytes D.val).take (8 * 7) := by
      refine List.ext_getElem (by simp) fun i h1 h2 => ?_
      have hi : i < D.val.length := by simp at h1 ⊢; omega
      simp only [List.getElem_ofFn, Fin.val_castLE, bytes, List.getElem_take, List.getElem_map, getElem!_pos D.val i hi]
    have l8 := (bytesOf_wordsOf 8 (bytes D.val) (by simp)).2
    rw [eD, wordsOf_take 7 _ (by simp)]
    refine List.ext_getElem (by simp [l8]) fun j h1 h2 => ?_
    have hj : j < 7 := by simpa using h1
    rw [List.getElem_take]
    refine Eq.trans ?_ ((hd j (by omega)).trans (List.getD_eq_getElem _ _ _))
    rw [← hs j hj, getElem!_pos s.val j (by simpa using hj)]
    simp [wds]

noncomputable def whole (x : Common.Bytes) (i : Fin 64) : Fin 256 :=
  if h : (Rust.unbytes x).length ≤ Usize.max then byte (X.sha512 (.from _ h)).val[i.val]! else 0

omit X in
theorem arr_eq {N : Usize} (a : Array U8 N) (f : Fin N.val → Fin 256) (h : ∀ i, f i = Rust.byte a.val[i.val]!) :
    a = Rust.arr N f := by
  refine Aeneas.Std.Array.ext _ _ ?_
  unfold Rust.arr
  rw [Array.from_val]
  refine List.ext_getElem (by simp [Rust.unbytes]) fun i h1 h2 => ?_
  simp only [Rust.unbytes, List.getElem_map, List.getElem_ofFn, h, getElem!_pos a.val i h1, Rust.unbyte_byte]

theorem whole_eq (s : Slice U8) : X.sha512 s = Rust.arr 64#usize (whole (Rust.bytes s.val)) := by
  have e : ∀ h, Slice.from (Rust.unbytes (Rust.bytes s.val)) h = s := fun h => by
    rw [Slice.eq_iff, Slice.from_val, Rust.unbytes_bytes]
  have hl : (Rust.unbytes (Rust.bytes s.val)).length ≤ Usize.max := by rw [Rust.unbytes_bytes]; exact s.property
  exact arr_eq _ _ fun i => (dif_pos hl).trans (by rw [e]; rfl)

omit X in
theorem frame_length (a : Common.Bytes) (j : ℕ) : (Refine.Digest.frame a j).length = 136 + a.length := by
  have e : "aggregate/matrix".toList.length = 16 := by decide
  (unfold Refine.Digest.frame; rewrite [Fips204.integerToBytes_fun]; beta_reduce)
  rw [List.length_append, List.length_append, List.length_append, List.length_append, List.length_map, e,
    List.length_replicate, List.length_map, List.length_map, List.length_range]

theorem table_whole : Registry.table whole = Registry.table (onBytes X.sha512) := by
  funext α i
  have e : ∀ j, whole (Refine.Digest.frame (List.ofFn α) j) = onBytes X.sha512 (Refine.Digest.frame (List.ofFn α) j) := fun j => by
    have l : (Refine.Digest.frame (List.ofFn α) j).length = 144 := by rw [frame_length, List.length_ofFn]
    generalize Refine.Digest.frame (List.ofFn α) j = x at l
    have hl : (Rust.unbytes x).length ≤ Usize.max := by have := Rust.usize_big; simp [Rust.unbytes]; omega
    funext k
    rw [whole, dif_pos hl, onBytes, slice_eq (s := .from _ hl) (by rw [Slice.from_val]; exact Rust.bytes_unbytes x) (by omega)]
  simp only [Refine.Registry.table, e]

abbrev Fine (k : PublicKey) : Prop := Whole (Registry.table (onBytes X.sha512)) (bytes k.val)

omit X in
theorem descriptor_short {x} (hx : x ∈ End.classes) (rows salt n) :
    (End.descriptor limbs ⟨x, rows, salt⟩ n).length < 2 ^ 24 := by
  have : 2 ^ x.pins.capLog ≤ 32 := by
    simp only [End.classes, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
  simp [End.descriptor, List.length_flatMap, Built.hashed, Pins.Cls.descPre, Pins.Cls.par]
  omega

theorem shard_spec {R : Type} (inst : fast.Runner R) (runner : R) (x) (hx : x ∈ End.classes)
    (p : Array U64 7#usize) (hp : p.val.map (·.val) = x.c.par) (s : Array U64 7#usize) {σ} (hs : Spells s σ) (l : KeySlice)
    (hl : l.val.length ≤ 2 ^ x.pins.n) (first : Usize) (hf : first.val ≤ 16128) (S : Mod.Shard)
    (hS : Refine.Registry.Holds (Registry.table (onBytes X.sha512)) (l.val.map (bytes ·.1.val)) S) :
    shard inst .Module p s l first runner ⦃ r => OrShortAt (Check.Mod.Good Fine (Expands Refine.Registry.absent) l)
      (fun i => ∃ k, i = first.val + k ∧ ShortAt Fine (Expands Refine.Registry.absent) l k) r fun v =>
      words v.val = Built.hashed limbs (Built.saltOf σ) 0 0x1d (End.descriptor limbs
        ⟨x, End.rowsOf _root_.Aggregate.Built.expand S, Built.saltOf σ⟩ l.val.length) ⦄ := by
  have := Rust.usize_big
  have num : x.c.n = x.pins.n ∧ x.c.capLog = x.pins.capLog ∧ x.pins.n ≤ 12 ∧ x.pins.capLog ≤ 5 := by
    simp only [End.classes, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
  have l12 : l.val.length ≤ 4096 := hl.trans (Nat.pow_le_pow_right (by norm_num) num.2.2.1)
  have pj : ∀ j (hj : j < p.val.length), p.val[j].val = x.c.par[j]! := fun j hj => by
    rw [← hp, getElem!_pos _ j (by simpa using hj), List.getElem_map]
  unfold shard com_of com_plain com_plain_loop
  simp only [list_version_eq, decide_true, if_true, bind_tc_ok, bind_assoc_eq]
  refine spec_bind (Rust.range_loop _ l.val.length (fun k (o : alloc.vec.Vec (Array U8 1952#usize)) =>
    o.val = (l.val.take k).map (·.1)) (fun o => o.val = l.val.map (·.1)) _ _ (by simp) (by simp)
    (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_) fun keys hk => ?_
  · rintro i it it' o hi e ho
    have hlo : o.val.length = i.val := by simpa [hi.le] using congrArg List.length ho
    simp only [com_plain_loop.body, e, bind_tc_ok, PublicKey.as_bytes]
    step as ⟨k, w, ht⟩
    step as ⟨o', ho'⟩
    refine ⟨_, rfl, ?_⟩
    rw [ho', List.take_succ_eq_append_getElem hi, List.map_append, ← ho]
    simp [← ht]
  · rintro it o e ho
    simp only [com_plain_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_length] at ho⟩
  step as ⟨n, hn⟩
  step as ⟨n', hn'⟩
  step as ⟨c, hc⟩
  step as ⟨c', hc'⟩
  step with salt_of_spec hs as ⟨a, ha⟩
  have en : n.val = x.pins.n := by rw [hn, pj, ← num.1]; rfl
  have ec : c.val = x.pins.capLog := by rw [hc, pj, ← num.2.1]; rfl
  have ek : keys.deref.val.map (Rust.bytes ·.val) = l.val.map (bytes ·.1.val) := by rw [list_deref, hk, List.map_map]; rfl
  have en' : n'.val = x.pins.n := by rw [hn', cast_small n (by omega), en]
  have com := Refine.Registry.refines.2.1 whole (fun s => congrArg ok (whole_eq s)) x hx n' c' a keys.deref S
    en' (by rw [hc', cast_small c (by omega), ec]) (by rw [en']; simpa [list_deref, hk] using hl)
  simp only [ek, table_whole, ha, List.length_map] at com
  refine spec_bind (com hS) fun r hr => ?_
  cases r with
  | Err i =>
    obtain ⟨hb, hi⟩ := hr
    have le : i.val ≤ l.val.length := by split at hi <;> omega
    simp only [bind_tc_ok]
    step as ⟨j, hj⟩
    refine ⟨fun g => ?_, j, rfl, i.val, by rw [hj], le, fun y hy => ?_, ?_⟩
    · split at hi
      · rename_i lt
        rw [List.getD_eq_getElem _ _ (by simpa using lt), List.getElem_map] at hi
        exact hi (g.1 _ (List.getElem_mem lt))
      · exact hi.2 g.2
    · obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hy
      rw [List.length_take] at hq
      have := hb q (by omega)
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map] at this
      show Whole _ (bytes _)
      rw [List.getElem_take]
      exact this
    · split at hi
      · rename_i lt
        refine .inl ⟨l.val[i.val]'(by simpa using lt), by rw [List.head?_drop, List.getElem?_eq_getElem]; rfl, ?_⟩
        rw [List.getD_eq_getElem _ _ (by simpa using lt), List.getElem_map] at hi
        exact hi
      · exact .inr hi.2
  | Ok com =>
    obtain ⟨g1, g2, hd⟩ := hr
    have ld := congrArg List.length hd
    have c32 : 2 ^ x.pins.capLog ≤ 32 := Nat.pow_le_pow_right (by norm_num) num.2.2.2
    simp [End.descriptor, words, List.length_flatMap, Built.hashed] at ld
    simp only [bind_tc_ok, aggregate_verify.register.prefix, bind_assoc_eq]
    step as ⟨y0, e0⟩
    step as ⟨y1, e1⟩
    step as ⟨y2, e2⟩
    step as ⟨y3, e3⟩
    step as ⟨y4, e4⟩
    step as ⟨y5, e5⟩
    step as ⟨y6, e6⟩
    step as ⟨s1, hs1⟩
    step as ⟨u, hu⟩
    have eu : u.val = [y0, MODE, y0, y1, y2, y3, y4, y5, y6] := by
      rw [show u.val = u.slice.val from rfl, ← hu, hs1, Array.val_to_slice]; rfl
    step with Rust.extend_spec' core.clone.CloneU64 (fun _ => rfl) u com.deref (by
      rw [list_deref, eu]; simp; omega) as ⟨v, hv⟩
    step with salt_of_spec hs as ⟨a', ha'⟩
    rw [list_deref, eu] at hv
    refine hash_bind v.deref SHARD a' (by rw [list_deref, hv]; simp; omega) (by simp [SHARD])
      _ _ fun d e => (spec_ok _).2 ⟨⟨fun y hy => g1 _ (List.mem_map_of_mem hy), g2⟩, ?_⟩
    beta_reduce
    rw [e, ha', ← hd, list_deref, hv, words_append,
      show SHARD.val = 0x1d by simp [SHARD]]
    refine congrArg (fun q => Built.hashed limbs (Built.saltOf σ) 0 0x1d (q ++ words com.val)) ?_
    have ep : p.val = [y0, y1, y2, y3, y4, y5, y6] := by
      refine List.ext_getElem (by simp) fun j h1 h2 => ?_
      have : j < 7 := by simpa using h1
      interval_cases j <;> simp [*]
    have n0 : y0.val = x.c.n := by rw [e0, pj]; rfl
    rw [Pins.Cls.descPre, ← hp, ep, ← n0]
    simp [words, MODE]

end Refine.Aggregate.Lists
