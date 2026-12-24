import Refine.Mqom.Proof.Parties
import Refine.Mqom.Proof.Hash
import Refine.Mqom.Proof.Challenge
/-! The hashes of the protocol -/
namespace Refine.Mqom
open Faest hiding Params PK
open Aeneas Aeneas.Std Aeneas.Std.WP Result Selection Selection.Mqom Selection.Eval TfCore mqom_threshold
open tf_core.shake
variable {P : Params} {D : K → K → K}

/-- The stream has the output of `tagged name fields`, of which `read` bytes are gone. -/
def StreamOf (x : Xof 136#usize) (tag : String) (fields : List Bits) (read : Nat) : Prop :=
  x.read = read ∧ ∀ len, tagged tag fields len = (Standards.Fips202.SHAKE256 x.input len).toList

open Standards.Fips202 in
theorem take_shake256 (x : Bits) {d d' : Nat} (h : d ≤ d') : (SHAKE256 x d').toList.take d = (SHAKE256 x d).toList :=
  List.ext_getElem (by simpa) fun i _ hi => by
    have hi : i < d := by simpa using hi
    rw [List.getElem_take, Vector.getElem_toList, Vector.getElem_toList]
    exact (getElem_SPONGE _ _ 1088 _ d' (by decide) i _).trans (getElem_SPONGE _ _ 1088 _ d (by decide) i hi).symm

theorem length_tagged (tag fields len) : (tagged tag fields len).length = len := Vector.length_toList

theorem tagged_hash_spec (tag : String) (h) (ha : bits (toStr tag h).val = ascii tag) (fields : Slice (Slice U8)) :
    tagged_hash (toStr tag h) fields ⦃ x => StreamOf x tag (fields.val.map (bits ·.val)) 0 ⦄ := by
  refine (spec_ok _).2 ⟨rfl, fun len => ?_⟩
  simp only [tagged, ← ha, List.flatMap_map, List.flatMap_cons, length_bits, Nat.mul_div_cancel_left _ (show 0 < 8 by decide)]
  rfl

theorem stream_bytes_spec {x tag fields read} (h : StreamOf x tag fields read) (N : Usize) {len : Nat}
    (hl : 8 * (read + N.val) ≤ len) : x.bytes N ⦃ a y => StreamOf y tag fields (read + N.val) ∧
      bits a.val = ((tagged tag fields len).drop (8 * read)).take (8 * N.val) ⦄ := by
  obtain ⟨rfl, h⟩ := h
  refine (spec_ok _).2 ⟨⟨rfl, h⟩, ?_⟩
  show bits (Std.Array.from _ _).val = _
  rw [Array.from_val, h, outputAt, ite_eq_left (by simp), bits_bytes (by simp; omega), ← take_shake256 _ hl, List.drop_take,
    List.take_take]
  congr 1; omega

theorem first_bytes_spec {x tag fields} (h : StreamOf x tag fields 0) (N : Usize) :
    x.bytes N ⦃ a _ => bits a.val = tagged tag fields (8 * N.val) ⦄ :=
  spec_mono (stream_bytes_spec h N (len := 8 * N.val) (by omega)) fun ⟨_, _⟩ h =>
    h.2.trans (List.take_of_length_le (by simp [length_tagged]))

theorem label_spec {k : mqom.keys.PublicKey} (h : Set P k.params) :
    key.label k ⦃ a => bits a.val = keyLabel (pkOf P k) ⦄ := by
  have fast : bits (toStr "gf16-fast-ct").val = ascii "gf16-fast-ct" := by decide +kernel
  have short : bits (toStr "gf16-short-ct").val = ascii "gf16-short-ct" := by decide +kernel
  have hk := pk_bits h
  have : ∃ s', ∃ s : Slice U8, core.str.Str.as_bytes s' = ok s ∧ k.params.name = ok s' ∧ keyLabel (pkOf P k) =
      tagged "tmqom key" [bits s.val, (pkOf P k).bits] 256 := by
    obtain ⟨rfl, e⟩ | ⟨rfl, e⟩ := h.field
    · exact ⟨_, _, rfl, by simp only [mqom.params.Params.name, e], congrArg (tagged _ [·, _] _) fast.symm⟩
    · exact ⟨_, _, rfl, by simp only [mqom.params.Params.name, e], congrArg (tagged _ [·, _] _) short.symm⟩
  obtain ⟨s', s, e, e', hs⟩ := this
  simp only [key.label, mqom.keys.PublicKey.set, e, e', Std.lift, bind_tc_ok]
  step with key_to_bytes_spec as ⟨b, hb⟩
  step with tagged_hash_spec as ⟨x, hx⟩
  · decide +kernel
  step with first_bytes_spec hx as ⟨a, y, ha⟩
  simpa [Array.make, hs, hb, hk] using ha

/-- `Y` is the digest that the MACs bind. -/
structure DigestsOf (P : Params) (k : mqom.keys.PublicKey) (msg : Bits) (d : sign.Digests) (Y : Vector K 2) : Prop where
  mu : dig d.mu = xof 3 msg 256
  bound : bits d.bound.val = vecBits Y
  gives : ∀ D, ev (fns P D) (Selection.Mqom.bound (pkOf P k) msg) = Y

theorem ev_mu (msg) : ev (fns P D) (mu P msg) = toBits (xof 3 msg 256) := congrArg toBits (ev_hash (P := P) (D := D) .hash3 msg)

theorem det_bound (pk : PK P) (msg) : Deterministic (bound pk msg) := fun _ => trivial

theorem digests_spec {k : mqom.keys.PublicKey} (h : Set P k.params) (msg : Slice U8) :
    sign.Digests.new k msg ⦃ d => ∃ Y, DigestsOf P k (bits msg.val) d Y ⦄ := by
  unfold sign.Digests.new
  step with message_spec as ⟨μ, hμ⟩
  step with label_spec h as ⟨l, hl⟩
  simp only [Std.lift, bind_tc_ok]
  step with tagged_hash_spec as ⟨x, hx⟩
  · decide +kernel
  step with first_bytes_spec hx as ⟨a, y, ha⟩
  refine ⟨#v[blockAt (bits a.val) 0, blockAt (bits a.val) 1], hμ, ?_, fun D => ?_⟩
  · exact (flatMap_blockAt 2 _ (by simp)).symm
  · have : bits a.val = tagged "tmqom message" [keyLabel (pkOf P k), toBits (xof 3 (bits msg.val) 256)] 256 := by
      simpa [Array.make, hl, ← hμ, toBits_dig] using ha
    rw [this, ← ev_mu (P := P) (D := D)]
    simp only [Selection.Mqom.bound, ev_bind, ev_pure]

theorem halves_spec {k msg d Y} (h : DigestsOf P k msg d Y) : d.halves ⦃ a => a.val = Y.toList ⦄ := by
  have hb := h.bound
  unfold sign.Digests.halves
  step; step with take_array_spec; step; step; step with take_array_spec; step
  obtain ⟨⟨_ | ⟨u, _ | ⟨v, _ | _⟩⟩⟩, hY⟩ := Y <;> simp at hY
  simp [*, Array.make, bits_take, bits_drop, vecBits, TfCore.ofBits_take, TfCore.ofBits_toBits]


end Refine.Mqom
