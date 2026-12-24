import Refine.GraupelKeygen.Witness.Calls
import Refine.MoulinUnaided.Proof.Cut
import Refine.MoulinUnaided.Proof.Bytes
import Refine.MoulinUnaided.Proof.GatherReply
/-! # Replies of zero bytes -/
noncomputable section
namespace Refine.GraupelKeygen.Witness
open Classical Finset Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust graupel_keygen Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open _root_.Graupel (ZQ RQ chainPrimes)
open _root_.Graupel.Keygen.Checks (prime primeQ count digit)
open Refine.GraupelFhe (Limbs)

/-- Hash, G and PRF give zeros. -/
def mute : Calls := ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ _ => 0⟩
theorem first_zero (n : ℕ) : Stream.first 0 n = noughts n := by simp [Stream.first, List.ofFn_const]
theorem digits_zero (b n : ℕ) : Nat.ofDigits b (List.replicate n 0) = 0 := Nat.ofDigits_replicate_zero
theorem pack_zero (b n : ℕ) : Wire.pack b (List.replicate n 0) = noughts ((n * b + 7) / 8) := by
  simp only [Wire.pack, digits_zero, Nat.zero_div, List.ofFn_const, List.length_replicate]; rfl
theorem unpack_zero (b n k : ℕ) : Wire.unpack b n (noughts k) = List.replicate n 0 := by
  simp only [Wire.unpack, List.map_replicate, Fin.val_zero, digits_zero, Nat.zero_div, Nat.zero_mod, List.ofFn_const]
theorem holds_zero (f : Form) : f.Holds (noughts f.len) :=
  ⟨by rw [Form.read, unpack_zero, pack_zero]; rfl, fun x hx => by
    rw [Form.read, unpack_zero] at hx; rw [List.eq_of_mem_replicate hx]; omega⟩
theorem fits_zero : ∀ fs : List Form, Fits fs (noughts (len fs))
  | [] => ⟨rfl, .nil⟩
  | f :: fs => by
    rw [len_cons, noughts, ← List.replicate_append_replicate]
    exact fits_join (a := [f]) (fits_one.2 (holds_zero f)) (fits_zero fs)
theorem piece_zero {n a b : ℕ} (h : a + b ≤ n) : ((noughts n).drop a).take b = noughts b := by
  rw [List.drop_replicate, List.take_replicate, min_eq_left (by omega)]
theorem cut_zero {ns : List ℕ} {n : ℕ} (h : ns.sum ≤ n) (i : ℕ) : (cut ns (noughts n)).getD i [] = noughts (ns.getD i 0) := by
  rw [cut_getD, piece_zero ((sum_take_succ ns i).symm.trans_le ((sum_take_le ns _).trans h))]
theorem readMod_zero (k : ℕ) : Blank 0 (readMod Moulin.P (noughts k)) := fun i _ => by
  rw [readMod, unpack_zero, List.map_replicate, Nat.cast_zero, getD_replicate]
theorem read_zero : ∀ (fs : List Form) (k a i : ℕ), ((read fs (noughts k)).getD a []).getD i 0 = 0
  | [], _, _, _ => rfl
  | f :: fs, k, 0, i => by rw [read_cons, List.getD_cons_zero, List.take_replicate, Form.read, unpack_zero, getD_replicate]
  | f :: fs, k, a + 1, i => by rw [read_cons, List.getD_cons_succ, List.drop_replicate, read_zero]
theorem write_zero {fs : List Form} {vs} (h : List.Forall₂ (fun (f : Form) v => v = List.replicate f.count 0) fs vs) :
    write fs vs = noughts (len fs) := by
  induction h with
  | nil => rfl
  | cons h _ ih => rw [write_cons, ih, h, pack_zero, len_cons, List.replicate_append_replicate]; rfl
theorem flatMap_zero {α : Type} (n : ℕ) : ∀ l : List α, (l.flatMap fun _ => noughts n) = noughts (n * l.length)
  | [] => rfl
  | _ :: l => by rw [List.flatMap_cons, flatMap_zero n l, List.replicate_append_replicate, List.length_cons, mul_add_one, add_comm]
theorem xor_zero (n : ℕ) : Wire.xor (noughts n) (noughts n) = noughts n := by simp [Wire.xor]
theorem len_formsQ (n : ℕ) : len (formsQ n) = 6 * ((n * 28 + 7) / 8) := by
  have : ∀ l : Fin 6, bitsOf (primeQ l) = 28 := by decide +kernel
  simp only [len, formsQ, List.map_ofFn, Function.comp_def, Form.len, Form.mod, this, List.ofFn_const, List.sum_replicate, smul_eq_mul]
theorem test_pos {a : Stop} {p : Prop} (h : p) : test a p = .ok () := if_pos h
theorem check_pos {a : Abort} {p : Prop} (h : p) : check a p = .ok () := if_pos h

/-! ## The third of three parties -/
theorem old {j : ℕ} (h : j < 3) : ¬ (first 3).IsNew j := by simp [Parties.IsNew, first]; omega
theorem three : (first 3).places .signers = [0, 1, 2] := rfl
def size (fs : List Field) : ℕ := len (fs.flatMap (·.common (first 3))) + len (fs.flatMap (·.own (first 3) 2))
theorem land_app {fs : List Field} {a b : Bytes} (ha : Fits (fs.flatMap (·.common (first 3))) a) (hb : Fits (fs.flatMap (·.own (first 3) 2)) b) :
    land fs (first 3) 2 (a ++ b) = some ⟨fs, first 3, cut (fs.map fun f => len (f.common (first 3))) (a ++ b),
      cut (fs.map fun f => len (f.own (first 3) 2)) b, none⟩ := by
  have r (f : Field) : f.ReadBy (first 3) 2 := .inl (old (by norm_num))
  simp only [land, r, if_true, if_neg (old (show 2 < 3 by norm_num)), List.append_nil, ← ha.1, List.take_left', List.drop_left',
    List.length_append, Nat.le_add_right, ha, hb, and_self]
/-- A reply of zeros to the fields fs. -/
structure Hushed (fs : List Field) (l : Landed) : Prop where
  (parties : l.parties = first 3) (values : Blank 0 (l.values Moulin.P 0))
  entry : ∀ i f j, fs[i]? = some f → f.Lists → f.src = .signers → j < 3 → l.entry i j = noughts (len f.entry)
theorem getD_map {α : Type} {l : List α} {i a} (g : α → ℕ) (h : l[i]? = some a) : (l.map g).getD i 0 = g a := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, h]; rfl
theorem receive_zero {ch : Chan} (hp : ch.parties = first 3) (hj : ch.place = 2) (r : Round) (src : ∀ f ∈ r.fields, f.src = .signers)
    (own : ∀ i f, r.fields[i]? = some f → f.Lists → r.data.getD i [] = noughts (len f.entry)) :
    ∃ l, ch.receive mute r (noughts (size r.fields)) = .ok (l, ch.absorb mute l) ∧ Hushed r.fields l := by
  have e := land_app (fits_zero (r.fields.flatMap (·.common (first 3)))) (fits_zero (r.fields.flatMap (·.own (first 3) 2)))
  rw [List.replicate_append_replicate] at e
  change land _ _ _ (noughts (size r.fields)) = some ⟨_, _, cut _ (noughts (size r.fields)), _, _⟩ at e
  have hz : Hushed r.fields ⟨r.fields, first 3, cut (r.fields.map fun f => len (f.common (first 3))) (noughts (size r.fields)),
      cut (r.fields.map fun f => len (f.own (first 3) 2)) (noughts (len (r.fields.flatMap (·.own (first 3) 2)))), none⟩ := by
    have c (i) := cut_zero (ns := r.fields.map fun f => len (f.common (first 3))) (n := size r.fields)
      (by rw [← len_flatMap]; exact Nat.le_add_right _ _) i
    refine ⟨rfl, by rw [Landed.values, c]; exact readMod_zero _, fun i f j hf hl hs h3 => ?_⟩
    have en (k) (hk : k < 3) : f.entryOf (first 3) k = f.entry := if_neg (old hk)
    have co : len (f.common (first 3)) = len f.entry + (len f.entry + len f.entry) := by
      unfold Field.common Field.Lists at *
      split at hl <;> simp_all [three]
    simp only [Landed.entry, hf, c, getD_map _ hf, hs, three, co, List.map_cons, List.map_nil, en 0, en 1, en 2, Nat.ofNat_pos,
      Nat.one_lt_ofNat, Nat.lt_add_one]
    rw [cut_zero (by simp)]
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    all_goals rfl
  refine ⟨_, ?_, hz⟩
  unfold Chan.receive
  rw [hp, hj, e]
  dsimp only
  rw [check_pos fun i f hf hl _ _ => (hz.entry i f 2 hf hl (src f (List.mem_of_getElem? hf)) (by norm_num)).trans (own i f hf hl).symm,
    check_pos fun i f title hf ht hd => ?_]
  · rfl
  · rw [cut_zero (by rw [← len_flatMap]), getD_map _ hf, Field.own, if_pos hd, ht]
    simp only [Chan.tag, mute, first_zero, flatMap_zero, len_cons, len_nil, len_bytes, add_zero]
theorem size_small : ∀ r ∈ [25, 27, 28, 29, 30, 31], size (ofAll r) < 2 ^ 20 ∧ ∀ f ∈ ofAll r, f.src = .signers := by
  have o := @old
  simp [size, ofAll, Field.common, Field.own, Field.values, echo, plain, three, Field.entryOf, o, Parties.others, len_formsQ,
    Form.len, Form.summed, Form.mod, Form.bytes, bitsOf_P]
end Refine.GraupelKeygen.Witness
