-- Copied by test/flat-copies.py. Do not edit.
import Refine.Flat203.Proof.Same.Hashes
import Refine.Aggregate.Proof.ListsParts
/-! # Holding a list of keys -/
noncomputable section
namespace Refine.Flat203.Code
open Aeneas Aeneas.Std Result Aeneas.Std.WP Aggregate.Iop Refine.Aggregate Refine.Aggregate.Oracle Refine.Flat aggregate_flat_verify_203
open Common (Bytes)
open Aggregate.Reader (wordsOf cut)
open Aggregate.Flat (Addr)
open Aggregate.Flat.Ring (Stream)

theorem key_words : ∀ {pks : List Bytes}, (∀ pk ∈ pks, pk.length = 1952) →
    bytesOf (pks.flatMap wordsOf) = pks.flatten ∧ (pks.flatMap wordsOf).length = 244 * pks.length
  | [], _ => ⟨rfl, rfl⟩
  | pk :: pks, h => by
    obtain ⟨h1, h2⟩ := key_words fun k hk => h k (List.mem_cons_of_mem _ hk)
    obtain ⟨g1, g2⟩ := Lists.bytesOf_wordsOf 244 pk (h pk List.mem_cons_self)
    rw [List.flatMap_cons, Oracle.bytesOf_append, h1, g1, List.length_append, h2, g2]
    exact ⟨rfl, by simp; omega⟩
theorem cut_keys {pks : List Bytes} (h : Holdable pks) : (cut (pks.flatMap wordsOf)).1 = pks.flatMap wordsOf :=
  List.take_of_length_le (by rw [(key_words fun pk hp => (h.2.2 pk hp).1).2]; have := h.2.1; show _ ≤ 2 ^ 18; omega)
theorem cut_hashes {pks : List Bytes} (h : Holdable pks) : (cut (pks.flatMap fun pk => wordsOf (Fips204.real.h pk 64))).1 =
    pks.flatMap fun pk => wordsOf (Fips204.real.h pk 64) := List.take_of_length_le (by
  have : ∀ l : List Bytes, (l.flatMap fun pk => wordsOf (Fips204.real.h pk 64)).length = 8 * l.length := fun l => by
    induction l with
    | nil => rfl
    | cons pk l ih =>
      rw [List.flatMap_cons, List.length_append, ih, Math.Check.length_wordsOf, List.length_cons]
      simp [Fips204.Xof.h]
      omega
  rw [this]; have := h.2.1; show _ ≤ 2 ^ 18; omega)

variable [X : Ext]
/-- The bytes whose hash is the name of the keys, and those whose hash is their digest under a name. -/
def nameFrame (pks : List Bytes) : Bytes := let ws := pks.flatMap fun pk => wordsOf (Fips204.real.h pk 64)
  begun "aggregate/flat-name" 0 ++ le 8 ws.length ++ bytesOf ws
@[inherit_doc nameFrame]
def keysFrame (nm : Fin 8 → Word) (pks : List Bytes) : Bytes :=
  begun "aggregate/flat-keys" nm ++ le 8 (pks.flatMap wordsOf).length ++ bytesOf (pks.flatMap wordsOf)

theorem key_digest_spec (nm : Array U64 8#usize) (list : Slice (Array U8 1952#usize)) (h : list.val.length ≤ 1024) :
    oracle.plain.key_digest nm list ⦃ d => Hashes (keysFrame (fn nm) (list.val.map fun k => bytes k.val)) d ⦄ := by
  have := Rust.usize_big
  have kb : mldsa.KEY_BYTES.val = 1952 := by simp [mldsa.KEY_BYTES, aggregate_hash.frame.KEY_BYTES]
  obtain ⟨w1, w2⟩ := key_words (pks := list.val.map fun k => bytes k.val) (by simp)
  have flat : bytes (list.val.flatMap (·.val)) = (list.val.map fun k => bytes k.val).flatten := by
    simp [bytes, List.flatMap_def, List.map_flatten, Function.comp_def]
  have lf : (list.val.flatMap (·.val)).length = 1952 * list.val.length := by
    rw [← bytes_length, flat, ← w1, Oracle.bytesOf_length, w2, List.length_map]; ring
  unfold oracle.plain.key_digest core.slice.SliceArray.as_flattened
  simp only [lift, bind_tc_ok]
  step as ⟨i, hi⟩
  have e1 : (UScalar.cast .U64 list.len).val = list.val.length := by rw [cast64]; simp
  have e2 : (UScalar.cast .U64 i).val = 244 := by rw [cast64, hi, kb]
  step as ⟨n, hn⟩
  step with begun_spec oracle.plain.KEYS "aggregate/flat-keys" (by unfold Spells oracle.plain.KEYS; decide) as ⟨v, hv, lv⟩
  rw [dif_pos (by omega), bind_tc_ok]
  step with Rust.extend_spec as ⟨u, hu⟩
  refine hashed_spec _ ?_ (by simp [keysFrame, begun, w2]; omega)
  rw [Rust.deref_val, hu, Oracle.bytes_append, hv, hn, e1, e2, keysFrame, w1, w2, List.length_map, Nat.mul_comm,
    Slice.from_val, flat]

/-- What hold and hold_bytes give for the keys pks. -/
def HeldIs (T : Addr → Stream) (pks : List Bytes) (kept : keys.Held) : Prop :=
  Holdable pks ∧ List.Forall₂ (KeyIs T) pks kept.keys.val ∧
    ∃ nm, Hashes (nameFrame pks) nm ∧ Hashes (keysFrame (fn nm) pks) kept.digest

omit X in
theorem max_keys : keys.MAX_KEYS = ok 1024#usize := by
  unfold keys.MAX_KEYS
  obtain ⟨x, e, hx⟩ := spec_imp_exists (show 1#usize <<< 10#i32 ⦃ x => x.val = 1024 ⦄ by
    have := Rust.usize_big
    step as ⟨x, hx⟩
    · rcases System.Platform.numBits_eq with c | c <;> simp [c]
    · rw [hx]
      exact Nat.mod_eq_of_lt (by rcases System.Platform.numBits_eq with c | c <;> simp [Usize.size, Usize.numBits, c]))
  rw [e]
  exact congrArg ok (UScalar.eq_of_val_eq (by simpa using hx))

theorem hold_spec {T : Addr → Stream} (h : Streamed T) {R : Type} (runner : run.Runner R) (r : R)
    (list : Slice (Array U8 1952#usize)) : keys.Held.hold runner list r ⦃ out => match out with
      | .Ok kept => HeldIs T (list.val.map fun k => bytes k.val) kept
      | .Err e => e = .Unsupported ∧ ¬ Holdable (list.val.map fun k => bytes k.val) ⦄ := by
  unfold keys.Held.hold
  simp only [max_keys, ext.tables_hold, bind_tc_ok, if_true]
  step as ⟨b, hb⟩
  split
  · exact (spec_ok _).2 ⟨rfl, fun c => by have := c.1; simp_all⟩
  have h1 : 1 ≤ list.val.length := by
    rcases e : list.val with _ | _ <;> simp_all
  split
  · exact (spec_ok _).2 ⟨rfl, fun c => by have := c.2.1; rw [List.length_map] at this; scalar_tac⟩
  have h2 : list.val.length ≤ 1024 := by scalar_tac
  step with expand_spec h runner r list as ⟨o, ho⟩
  rcases o with v | e
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    step with hashes_spec (T := T) (pks := list.val.map fun k => bytes k.val) v.deref (by rw [Rust.deref_val]; exact ho.2)
      (by rw [List.length_map]; omega) as ⟨w, hw, lw⟩
    step with name_spec w.deref (by rw [Rust.deref_val]; omega) as ⟨nm, hn⟩
    rw [Rust.deref_val, hw] at hn
    step with key_digest_spec nm list h2 as ⟨d, hd⟩
    exact ⟨⟨by simpa, by simpa, by simpa using ho.1⟩, ho.2, nm, hn, hd⟩
  · obtain ⟨rfl, ho⟩ := ho
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    exact (spec_ok _).2 ⟨rfl, fun c => ho fun k hk => (c.2.2 _ (List.mem_map_of_mem hk)).2⟩

theorem hold_bytes_spec {T : Addr → Stream} (h : Streamed T) {R K : Type} (runner : run.Runner R) (r : R)
    (view : core.convert.AsRef K (Slice U8)) (f : K → Slice U8) (hf : ∀ k, view.as_ref k = ok (f k)) (list : Slice K) :
    keys.Held.hold_bytes view runner list r ⦃ out => match out with
      | .Ok kept => HeldIs T (list.val.map fun k => bytes (f k).val) kept
      | .Err e => ¬ Holdable (list.val.map fun k => bytes (f k).val) ∧
        match (list.val.map fun k => bytes (f k).val).findIdx? (·.length ≠ 1952) with
        | some i => ∃ j : Usize, j.val = i ∧ e = .KeyLength j
        | none => e = .Unsupported ⦄ := by
  unfold keys.Held.hold_bytes
  step with wrong_length_spec view f hf list as ⟨o, ho⟩
  rw [← ho]
  rcases o with _ | j
  · have all := List.findIdx?_eq_none_iff.1 ho.symm
    simp only [max_keys, bind_tc_ok]
    split
    · exact (spec_ok _).2 ⟨fun c => by have := c.2.1; rw [List.length_map] at this; scalar_tac, rfl⟩
    step with copied_spec view f hf list (fun k hk => by simpa using all _ (List.mem_map_of_mem hk)) as ⟨v, hv⟩
    refine spec_mono (hold_spec h runner r v.deref) fun out hout => ?_
    rw [Rust.deref_val, hv] at hout
    rcases out with kept | e
    exacts [hout, ⟨hout.2, hout.1⟩]
  · obtain ⟨hj, e, -⟩ := List.findIdx?_eq_some_iff_getElem.1 ho.symm
    exact (spec_ok _).2 ⟨fun c => of_decide_eq_true e (c.2.2 _ (List.getElem_mem hj)).1, j, rfl, rfl⟩

end Refine.Flat203.Code
