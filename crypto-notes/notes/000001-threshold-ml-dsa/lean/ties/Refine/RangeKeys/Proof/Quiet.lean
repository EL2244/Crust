import Refine.RangeKeys.Proof.Game.Oracles
import Refine.Nilas.Witness
/-! # Oracles that answer zero, and a group of four -/
noncomputable section
namespace Refine.RangeKeys.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Code Bridge
open Refine.Nilas (label first)
open Refine.Nilas.Witness (vecOf vecOf_bytes word word_val firstRow)

/-- All hashes give zero, keys and signatures have their lengths, and each short signature verifies. -/
def quiet : Oracles where
  g _ _ _ := 0
  gq _ _ := 0
  h _ := 0
  mat _ := 0
  keygen _ _ := some (zeros 2592, [0])
  sign _ _ _ _ := some (zeros 4627)
  verify _ _ _ σ := decide (σ.length ≤ 4627)
  domain := 0
  values _ _ _ _ := 0
  kemKey _ := zeros 1568
  kemValid _ := true
  encaps _ _ := some (zeros 1568, zeros 32)
  decaps _ _ := zeros 32
@[simp] theorem zeros_len (n : ℕ) : (zeros n).length = n := List.length_replicate
theorem quiet_lengths : Lengths quiet := by
  refine ⟨fun _ => zeros_len _, fun _ _ y h => ?_, fun _ _ => zeros_len _, fun _ _ k h => ?_, fun _ k h => ?_, fun _ _ _ _ σ h => ?_,
    fun _ _ _ _ σ h => ?_, fun _ _ _ _ h => of_decide_eq_true h⟩ <;> cases h
  · exact ⟨zeros_len _, zeros_len _⟩
  · exact ⟨(zeros_len _).le, by simp⟩
  · exact ⟨zeros_len _, nofun⟩
  · exact (zeros_len _).le
  · exact zeros_len _

/-! ## Outside calls from oracles -/

def wordsOf (v : Vals) : alloc.vec.Vec U32 :=
  if h : v.length ≤ Usize.max then .from (v.map word) (by simpa using h) else .from [] (by simp)
theorem wordsOf_spec {v : Vals} (h : v.length ≤ Usize.max) : Red (wordsOf v).val ∧ fq (wordsOf v).val = v := by
  rw [wordsOf, dif_pos h, alloc.vec.Vec.from_val]
  refine ⟨fun x hx => ?_, ?_⟩
  · obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; rw [word_val]; exact ZMod.val_lt y
  · rw [fq, List.map_map]
    exact (List.map_congr_left fun y _ => by simp [word_val]).trans (List.map_id v)
@[reducible] def calls (O : Oracles) : Ext where
  toExt := Refine.Nilas.Witness.calls O.toOracles
  ext_valid_key k := ok (O.kemValid (bytes k.val))
  ext_open b := ok b
  ext_kem_key s := ok (vecOf (O.kemKey (bytes s.val)))
  hash_g_values l x head n := ok (vecOf (first (O.g (bytes l.val) (bytes x.val)) head.val),
    wordsOf ((List.range n.val).map (O.values (bytes l.val) (bytes x.val) head.val)))
  ext_decapsulate s c := ok (arr 32#usize (fix 32 (O.decaps (bytes s.val) (bytes c.val))))
  ext_encapsulate k r := ok ((O.encaps (bytes k.val) (bytes r.val)).map fun y => (vecOf y.1, arr 32#usize (fix 32 y.2)))
theorem calls_run (O : Oracles) (L : Lengths O) : Runs (calls O) O := by
  have big := usize_big
  have a32 : ∀ x : Bytes, x.length = 32 → bytes (arr 32#usize (fix 32 x)).val = x := fun x h =>
    (bytes_arr 32#usize _).trans (ofFn_fix 32 x h)
  have vl : ∀ x : Bytes, x.length = 1568 → (vecOf x).val.length = 1568 := fun x h => by
    rw [← bytes_length, vecOf_bytes (by omega), h]
  refine ⟨Refine.Nilas.Witness.calls_run _ ⟨fun s seed k h => ?_, fun s k m r σ h => ?_⟩, fun l x head n _ _ => (spec_ok _).2 ?_,
    fun _ => rfl, fun _ => rfl, fun s => (spec_ok _).2 ⟨vecOf_bytes (by rw [L.kemKey]; omega), vl _ (L.kemKey _)⟩,
    fun k r => (spec_ok _).2 ?_, fun s c => (spec_ok _).2 (a32 _ (L.decaps _ _)), fun s k h => (L.once s k h).1, L.made, L.taken⟩
  · have := L.keys s seed k h; omega
  · have := L.made s k m r σ h; omega
  · exact ⟨vecOf_bytes (by rw [first, List.length_ofFn]; scalar_tac), wordsOf_spec (by simp; scalar_tac)⟩
  · cases e : O.encaps (bytes k.val) (bytes r.val) with
    | none => exact ⟨rfl, nofun⟩
    | some y =>
      have := L.encaps _ _ y e
      refine ⟨by simp only [Option.map_some, vecOf_bytes (show y.1.length ≤ Usize.max by omega), a32 _ this.2], fun z hz => ?_⟩
      cases hz; exact vl _ this.1

/-! ## The setting -/

theorem first_row : nilas.suite.ROWS.val[0]? = some firstRow := List.getElem?_eq_getElem _
theorem first_is : Refine.Nilas.RowOk firstRow ∧ Refine.Nilas.RowIs firstRow
    ⟨3, [1, 7], [1, 5], [1, 7, 49, 346, 949], [1, 7, 49, 277], 9, 227400, 4640, 46818⟩ := by
  obtain ⟨r, m, e, em, -, ok, is, -⟩ := Refine.Nilas.rows_fit 0 (by norm_num)
  obtain rfl : r = firstRow := Option.some.inj (e.symm.trans first_row)
  cases em; exact ⟨ok, is⟩
def keyOfParty (i : Fin 4) : Bytes := .replicate 1952 (Fin.ofNat 256 (i.val + 1))
/-- Four parties, of which the first is corrupt, one session and one nonce. -/
def four : Setting where
  n := 4
  row := ⟨3, [1, 7], [1, 5], [1, 7, 49, 346, 949], [1, 7, 49, 277], 9, 227400, 4640, 46818⟩
  w := firstRow
  sh := ⟨1#usize, 0#usize, 0#usize⟩
  U := 1
  C := {0}
  set := .MlDsa65
  last := 0
  domain := arr 32#usize 0
  lasting _ := arr 32#usize 0
  SK := Unit
  keygen := (unif (Fin 4)).map fun i => (keyOfParty i, ())
  sign _ _ := .pure none
  own _ _ _ := keyOfParty 0
  O := quiet
  X := calls
theorem four_ok (h : Wide) : four.Ok := by
  refine ⟨h, by decide, by decide, .inl rfl, by decide, rfl, first_is.2, fun t ht => ?_, ?_, fun k hk => ?_,
    fun _ _ _ => List.length_replicate, quiet_lengths, calls_run⟩
  · obtain ⟨w, e, hw⟩ := spec_imp_exists (Refine.Nilas.params_row_spec t)
    rw [show t.val = 2 from ht] at hw
    rw [e, Option.some.inj (hw.symm.trans first_row)]; rfl
  · have : firstRow.cap.val = 4640 := first_is.2.2.2.2.2.2.2.2.1
    exact ⟨le_rfl, by show 1 ≤ firstRow.cap.val; omega, by decide, by decide⟩
  · obtain ⟨i, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hk
    exact List.length_replicate
/-- The bytes of a list give the list back. -/
theorem listOf_encode {set len : ℕ} (hs : set = 65 ∨ set = 87) (hl : len = if set = 65 then 1952 else 2592) {t n last : ℕ}
    (ht : 2 ≤ t ∧ t ≤ n ∧ n ≤ 128) (hlast : last < 2 ^ 64) (f : Fin n → Bytes) (hf : ∀ i, (f i).length = len) :
    let x := Refine.Nilas.encodeList set ⟨t, n, last, List.ofFn f⟩
    Refine.Nilas.ListWf x ∧ Refine.Nilas.listOf x = (⟨t, n, last, List.ofFn f⟩, set) := by
  have g0 : ∀ x, x < 256 → (Fin.ofNat 256 x).val = x := fun x h => Nat.mod_eq_of_lt h
  have one : ∀ x, le 1 x = [Fin.ofNat 256 x] := fun x => by simp [le]
  have fl := flatten_length f hf
  simp only [Refine.Nilas.ListWf, Refine.Nilas.listOf, Refine.Nilas.encodeList, nilas_le, one, List.cons_append, List.nil_append,
    List.getD_cons_zero, List.getD_cons_succ, List.drop_succ_cons, List.drop_zero, g0 set (by omega), g0 n (by omega), g0 t (by omega),
    List.take_left' (le_length 8 _), number_le, Nat.mod_eq_of_lt (show last < 256 ^ 8 from hlast), List.length_cons,
    List.length_append, le_length, fl, ← hl]
  refine ⟨⟨by omega, hs, ht.1, ht.2.1, ht.2.2, by rw [Nat.mul_comm]; omega⟩, Prod.ext ?_ rfl⟩
  simp only [Nilas.Committee.mk.injEq, true_and]
  refine List.ext_getElem (by simp) fun j hj _ => ?_
  rw [List.getElem_map, List.getElem_range, List.getElem_ofFn, show 11 + len * j = 8 + len * j + 1 + 1 + 1 by omega]
  simp only [List.drop_succ_cons]
  rw [← List.drop_drop, List.drop_left' (le_length 8 _)]
  exact cut_flatten _ hf ⟨j, by simpa using hj⟩

end Refine.RangeKeys.Witness
