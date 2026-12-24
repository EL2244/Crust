import Refine.Chain.Proof.Client
import Rust.Std.SpecFuns
/-!
# Witnesses

Every suite whose keys have 1,952 bytes has hashes and a check of signatures that agree with it. Under a toy suite, a
client starts on a genesis that names a committee of one member, and takes the next header on one finalize vote. These runs
show that the calls can pass. They are not clean runs of the game, since the toy hash is constant and nothing is signed.
-/
noncomputable section
namespace Refine.Chain.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Classical chain_core Refine.Chain
open _root_.Consensus (Suite ascii)

def undig (v : _root_.Consensus.Digest) : Array Std.U8 48#usize :=
  Rust.arr 48#usize fun i => v.get ⟨i.val, by have := i.isLt; simp at this; omega⟩
/-- The hashes and the check of signatures that the suite S gives. -/
abbrev extOf (S : Suite) : Ext where
  hash_committee d := .ok (undig (S.hash (ascii "simplex-lists/committee") (Rust.bytes d.val)))
  hash_header d := .ok (undig (S.hash (ascii "simplex-lists/header") (Rust.bytes d.val)))
  hash_data d := .ok (undig (S.hash (ascii "simplex-lists/data") (Rust.bytes d.val)))
  ext_verify pk m sig := .ok (S.verify (Rust.bytes pk.val) (0 :: 0 :: Rust.bytes m.val) (Rust.bytes sig.val))

theorem dig_arr (v : _root_.Consensus.Digest) : dig (undig v) = v := by
  apply Subtype.ext
  simp only [dig, undig, Rust.bytes_arr]
  apply List.ext_getElem
  · rw [List.length_ofFn, v.2]; rfl
  · intro n _ _
    rw [List.getElem_ofFn]; rfl

/-- Every suite with keys of 1,952 bytes, the standard one among them, has functions that agree with it. -/
theorem agrees (S : Suite) (h : S.keyLen = 1952) : @Agrees S (extOf S) :=
  @Agrees.mk S (extOf S) (fun _ => (spec_ok _).2 (dig_arr _)) (fun _ => (spec_ok _).2 (dig_arr _))
    (fun _ => (spec_ok _).2 (dig_arr _)) (fun _ _ _ => (spec_ok _).2 rfl) h

/-- A toy suite: every hash is 48 bytes of one, and every signature verifies. -/
def toy : Suite where
  hash _ _ := .replicate 48 1
  keyLen := 1952
  keygen := PMF.pure ([], [])
  sign _ _ := PMF.pure none
  verify _ _ _ := true

def ones : Array Std.U8 48#usize := Array.repeat 48#usize 1#u8
def zeros : Array Std.U8 48#usize := Array.repeat 48#usize 0#u8
/-- Genesis names the committee whose digest is all ones. -/
def genesis : header.Header := ⟨0#u64, zeros, zeros, ones, zeros⟩
/-- One member, with the identity all ones and a key of zeros. -/
def seats : Slice Std.U8 :=
  Slice.from ([0#u8, 1#u8] ++ List.replicate 48 1#u8 ++ List.replicate 1952 0#u8) (by
    have := Rust.usize_big
    simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega)
/-- The next header: height 1, on genesis, in the term that genesis seats. -/
def next : header.Header := ⟨1#u64, ones, ones, zeros, zeros⟩
/-- A list of one signature by member 0. -/
def oneVote : Slice Std.U8 :=
  Slice.from ([0#u8, 1#u8, 1#u8] ++ List.replicate 3309 0#u8) (by
    have := Rust.usize_big
    simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega)

/-- The committee that seats holds. -/
def one : _root_.Consensus.Committee := [⟨.replicate 48 1, List.replicate 1952 0⟩]

theorem bytes_replicate (n : ℕ) (x : Std.U8) : Rust.bytes (List.replicate n x) = List.replicate n (Rust.byte x) :=
  List.map_replicate ..
theorem dig_ones : dig ones = .replicate 48 1 := Subtype.ext (by
  show Rust.bytes (Array.repeat 48#usize 1#u8).val = List.replicate 48 1
  rw [Array.repeat_val, bytes_replicate]; rfl)
theorem dig_zeros : dig zeros = .replicate 48 0 := Subtype.ext (by
  show Rust.bytes (Array.repeat 48#usize 0#u8).val = List.replicate 48 0
  rw [Array.repeat_val, bytes_replicate]; rfl)

theorem one_input : one.input = Rust.bytes seats.val := by
  rw [seats, Slice.from_val, Rust.bytes_append, Rust.bytes_append, bytes_replicate, bytes_replicate, List.append_assoc]
  simp only [one, _root_.Consensus.Committee.input, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rfl
theorem one_keys : ∀ m ∈ one, m.key.length = 1952 := by
  intro m hm
  rw [one, List.mem_singleton] at hm
  rw [hm]; exact List.length_replicate
theorem one_fits : _root_.Consensus.Term.Fits toy ⟨toHeader genesis, one⟩ := by
  refine ⟨?_, dig_ones, Nat.le_refl 1, by show 1 ≤ 1024; omega, List.nodup_singleton _, one_keys⟩
  show dig ones ≠ _
  rw [dig_ones]
  decide

theorem one_listed : Listed 1 1 (Rust.bytes oneVote.val) [(0, List.replicate 3309 0)] := by
  refine ⟨by omega, rfl, List.pairwise_singleton _ _, ?_, ?_⟩
  · intro x hx
    rw [List.mem_singleton] at hx
    rw [hx]; exact ⟨Nat.zero_lt_one, List.length_replicate⟩
  · have e : bitmap 1 [0] = [1] := by decide
    rw [oneVote, Slice.from_val, Rust.bytes_append, bytes_replicate]
    simp only [encodeList, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, e]
    rfl

/-- **An honest run.** The client starts on genesis and takes the next header. -/
theorem honest : ∃ c c', @client.Client.start (extOf toy) 2#u64 genesis seats = .ok (some c) ∧
    @client.Client.step (extOf toy) c next 1#u64 0#u64 oneVote = .ok (true, c') := by
  let _ := extOf toy
  have hA : Agrees toy := agrees toy rfl
  obtain ⟨r, hr, hsome, hall⟩ := spec_imp_exists (client_start_spec hA 2#u64 genesis seats)
  obtain ⟨c, rfl⟩ := Option.isSome_iff_exists.1 (hsome.2 ⟨Nat.le_refl 2, one, one_input, one_fits⟩)
  obtain ⟨K, hK, hin⟩ := hall c rfl
  have hfit : _root_.Consensus.Term.Fits toy ⟨toHeader genesis, K⟩ := hin.2.2.2.2.2.2
  obtain rfl : K = one := _root_.Consensus.Committee.input_inj hfit.2.2.2.2.2 one_keys hfit.2.2.2.1
    (by show 1 ≤ 1024; omega) (hK.trans one_input.symm)
  obtain ⟨⟨b, c'⟩, hs, hiff, _⟩ := spec_imp_exists (step_spec hA c _ _ _ next 1#u64 0#u64 oneVote hin)
  obtain rfl : b = true := by
    refine hiff.2 ⟨⟨dig_ones, _, one_listed, List.pairwise_singleton _ _, ?_⟩, Nat.zero_lt_one, fun h => h dig_zeros⟩
    intro x hx
    rw [List.mem_singleton] at hx
    rw [hx]; exact ⟨_, rfl, rfl⟩
  exact ⟨c, c', hr, hs⟩

end Refine.Chain.Witness
end
