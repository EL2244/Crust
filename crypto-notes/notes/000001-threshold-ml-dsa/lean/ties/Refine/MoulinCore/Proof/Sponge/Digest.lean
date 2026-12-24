import Refine.MoulinCore.Proof.Sponge.Squeeze
namespace Refine.MoulinCore.Keccak
open Refine.Moulin
open Rust
open moulin_core (Xof encoded laneInput wordOfFour)
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_core_hash Refine.Moulin.Turns
open Common (Bytes)
open Fips204.Keccak
open moulin_core.hash (spelled labelled)

/-- SHA3-512 as a function on places. -/
def sha (M : Bytes) : Fin 64 → Fin 256 := fun i => sponge 72 0x06 M i
theorem label_spec (l : Str) (h : Named l) : hash.label l ⦃ v => Rust.bytes v.val = labelled l ∧ v.val.length < 2 ^ 61 ⦄ := by
  unfold hash.label core.str.Str.as_bytes labelled spelled
  unfold Named at h
  change Slice U8 at l
  simp only [core.hint.black_box, bind_tc_ok]
  step as ⟨out, ho⟩
  have e : Rust.bytes out.val = [109, 111, 117, 108, 105, 110, 45] := by
    rw [ho]; simp only [labels.PREFIX, Array.val_to_slice, Array.make, Array.from_val]; decide
  have := congrArg List.length e
  rw [Rust.bytes_length, show ([109, 111, 117, 108, 105, 110, 45] : Bytes).length = 7 from rfl] at this
  have big : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  dsimp only at h ⊢
  refine spec_mono (Code.extend_spec out l (by omega)) fun v hv => ?_
  exact ⟨by rw [hv, Rust.bytes_append, e], by rw [hv, List.length_append]; omega⟩
theorem rate72 : Rate 72 := by unfold Rate; decide
theorem rate136 : Rate 136 := by unfold Rate; decide
theorem digest_eq {s : hash.Sponge} {M : Bytes} (h : Holds s 72 (taken 72 M)) :
    (do let t ← hash.Sponge.finish s 6#u8; let (a, _) ← hash.Stream.bytes 64#usize t; ok a) = ok (arr 64#usize (sha M)) := by
  refine ok_of_spec (spec_bind (finish_spec rate72 h 72#usize rfl 6#u8 (by decide)) fun t ⟨f, e⟩ => ?_)
  have held : t.held.val.length = 72 := (congrArg (·.held.val.length) e).trans (by simp [moulin_core.hash.opened])
  refine spec_bind (digest_spec f (congrArg (·.at.val) e) held) ?_
  rintro ⟨a, _⟩ ha
  have c : coming t.sponge = sponge 72 6 M := congrArg (·.sponge.out) e
  refine (spec_ok _).2 (Std.Array.ext _ _ (Rust.bytes_inj.1 ?_))
  rw [ha, c, ← ofFn_fix 64 _ (first_length ..), fix_first]
  exact (Rust.bytes_arr 64#usize _).symm
theorem named_spec (n : Slice U8) (hn : n.val.length < 2 ^ 61) {β : Type} (f : hash.Sponge → Result β) {x : β}
    (hf : ∀ s, Holds s 72 (taken 72 (encoded [Rust.bytes n.val])) → f s = ok x) :
    (do let s ← hash.Sponge.new 72#usize; let s1 ← s.string n; f s1) = ok x := by
  refine ok_of_spec (spec_bind (new_spec 72#usize) fun s hs => spec_bind (string_spec rate72 hs n hn) fun s1 h1 => ?_)
  rw [hf s1 h1, spec_ok]
theorem start_spec (l : Str) (h : Named l) {β : Type} (f : hash.Sponge → Result β) {x : β}
    (hf : ∀ s, Holds s 72 (taken 72 (encoded [labelled l])) → f s = ok x) : (do
      let s ← hash.Sponge.new 72#usize; let v ← hash.label l; let s1 ← s.string v.deref; f s1) = ok x := by
  obtain ⟨v, e, h1, h2⟩ := spec_imp_exists (label_spec l h)
  simp only [e, bind_tc_ok]
  exact named_spec _ (by rwa [Code.deref_val]) f (by rwa [Code.deref_val, h1])
theorem sha3_eq (n : Slice U8) (hn : n.val.length < 2 ^ 61) (p : Slice (Slice U8)) (hp : AllFit p) :
    hash.sha3 n p = ok (arr 64#usize (sha (encoded (Rust.bytes n.val :: parts p.val)))) := by
  refine named_spec n hn _ fun s h => ?_
  obtain ⟨s', e, h'⟩ := spec_imp_exists (strings_spec rate72 h p hp)
  rw [e, bind_tc_ok, digest_eq h', ← encoded_append]; rfl
theorem owned_spec {s : hash.Sponge} {M : Bytes} (h : Holds s 72 (taken 72 M)) (p : Slice (alloc.vec.Vec U8))
    (hp : ∀ x ∈ p.val, Fits x.val) :
    hash.hash_owned_loop ⟨0#usize, Slice.len p⟩ p s ⦃ s' => Holds s' 72 (taken 72 (M ++ encoded (owned p.val))) ⦄ := by
  unfold hash.hash_owned_loop
  refine Moulin.Turns.span_loop _ (fun k s => Holds s 72 (taken 72 (M ++ encoded (owned (p.val.take k))))) _ _ _ _ (Nat.zero_le _)
    (by simpa [owned, moulin_core.encoded_form] using h) (fun i it it' s hi e h => ?_) fun it it' s e h => ?_
  · have hi : i.val < p.val.length := hi
    simp only [hash.hash_owned_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨v, hv⟩
    refine spec_bind (string_spec rate72 h v.deref (by rw [Code.deref_val, hv]; exact hp _ (List.getElem_mem hi)))
      fun s' h' => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [List.take_succ_eq_append_getElem hi, ← hv, owned, List.map_append, encoded_append]
    rwa [Code.deref_val, List.append_assoc] at h'
  · simp only [hash.hash_owned_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by simpa using h⟩

theorem digestOf_eq (X : moulin_core.Ext) {y : Bytes} (h : HashAt X y) :
    moulin_core.hash.digestOf y = ok (arr 64#usize (sha y)) := by
  unfold moulin_core.hash.digestOf
  rw [List.ofFn_injective (h.trans (show sha3 64 y = List.ofFn (sha y) from by rewrite [Fips204.Keccak.sha3_fun]; rfl))]
/-- The three digests are SHA3-512 on their inputs. -/
theorem digests (X : moulin_core.Ext) : Digests X := by
  refine ⟨fun l p hl hp hX => ?_, fun l p hl hp hX => ?_, fun l y hl hX => ?_⟩
  · obtain ⟨v, e, h1, h2⟩ := spec_imp_exists (label_spec l hl)
    rw [moulin_core.hash.hash, digestOf_eq X hX, hash.hash, e, bind_tc_ok]
    dsimp only
    rw [sha3_eq _ (by rwa [Code.deref_val]) p hp, Code.deref_val, h1]
  · rw [moulin_core.hash.hash_owned, digestOf_eq X hX]
    refine start_spec l hl _ fun s h => ?_
    obtain ⟨s', e, h'⟩ := spec_imp_exists (owned_spec h p hp)
    simp only [e, bind_tc_ok]
    rw [digest_eq h', ← encoded_append]; rfl
  · rw [moulin_core.hash.hash_encoded, digestOf_eq X hX]
    refine start_spec l hl _ fun s h => ?_
    obtain ⟨s', e, h'⟩ := spec_imp_exists (absorb_spec rate72 h y)
    rw [e, bind_tc_ok, digest_eq h']
end Refine.MoulinCore.Keccak
