import Refine.GlazeProof.Proof.Abs
/-! # Labelled sponges, digests and the transcript -/
noncomputable section
namespace Refine.Glaze.Argument
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_proof Finset Classical
open Common (Bytes)
open Fips204.Keccak (encodeString leftEncode)
open Mldsa (Took Gives cshakeHead)

theorem After.absorb {x y l T U} (h : After x l T) (h' : Took y 136 24 0x04 (cshakeHead [] (label l) ++ T ++ U)) :
    After y l (T ++ U) := ⟨h.1, by rwa [← List.append_assoc]⟩
theorem elements_append (a b : List F) : elements (a ++ b) = elements a ++ elements b := List.flatMap_append
theorem strings_two (a b : Bytes) : strings [a, b] = encodeString a ++ encodeString b := by simp [strings]
theorem read_length (f : Flow) (i n : ℕ) : (Mldsa.read f i n).length = n := by simp [Mldsa.read]
theorem digest_length (H L l x) : (digest H L l x).length = L.hash := read_length ..

theorem setSlice_zero {α : Type} (l y : List α) (h : y.length ≤ l.length) : l.setSlice! 0 y = y ++ l.drop y.length := by
  simp [List.setSlice!, Nat.min_eq_left h]

theorem zeros_drop (N : Usize) (k : ℕ) : bytes ((Array.repeat N 0#u8).val.drop k) = List.replicate (N.val - k) 0 := by
  rw [Array.repeat_val, List.drop_replicate, bytes, List.map_replicate]; rfl
theorem le2 (x : U16) : bytes (x.bv.toLEBytes.map UScalar.mk) = le 2 x.val := toLE_bytes 2 x.bv
theorem le4 (x : U32) : bytes (x.bv.toLEBytes.map UScalar.mk) = le 4 x.val := toLE_bytes 4 x.bv

/-- The sponge under a label. -/
theorem labelled_after (s : Slice U8) (l : String) (hs : bytes s.val = label l) (h0 : label l ≠ []) (hl : s.length < 2 ^ 30) :
    mldsa.keccak.Xof.labelled s ⦃ x => After x l [] ⦄ := by
  have : s.val ≠ [] := fun e => h0 (by rw [← hs, e]; rfl)
  refine spec_mono (Mldsa.labelled_spec s this (by simp at hl; omega)) fun x hx => ⟨h0, ?_⟩
  rwa [List.append_nil, ← hs]
theorem after_absorb {l T} (x : mldsa.keccak.Xof) (s : Slice U8) (h : After x l T) :
    mldsa.keccak.Xof.absorb x s ⦃ y => After y l (T ++ bytes s.val) ⦄ :=
  spec_mono (Mldsa.absorb_spec x s h.2) fun _ hy => h.absorb hy
theorem after_string {l T} (x : mldsa.keccak.Xof) (s : Slice U8) (h : After x l T) (hs : s.length < 2 ^ 32) :
    mldsa.keccak.Xof.absorb_string x s ⦃ y => After y l (T ++ encodeString (bytes s.val)) ⦄ :=
  spec_mono (Mldsa.absorb_string_spec x s h.2 (by simp at hs; omega)) fun _ hy => h.absorb hy
theorem after_number {l T} (x : mldsa.keccak.Xof) (n : U64) (h : After x l T) :
    mldsa.keccak.Xof.absorb_number x n ⦃ y => After y l (T ++ leftEncode n.val) ⦄ :=
  spec_mono (Mldsa.absorb_number_spec x n h.2) fun _ hy => h.absorb hy
theorem after_finish {l T} (x : mldsa.keccak.Xof) (h : After x l T) :
    mldsa.keccak.Xof.finish x ⦃ s => Gives s (cshake l T) 0 ⦄ :=
  spec_mono (Mldsa.finish_spec x h.2) fun _ hs => by rwa [Mldsa.labelled_eq _ _ h.1] at hs

@[step] theorem absorb_elements_spec {r n d M} (x : mldsa.keccak.Xof) (v : Slice field.Fp) (V : List F) (h : Took x r n d M)
    (hv : Holds v.val V) : hash.absorb_elements x v ⦃ y => Took y r n d (M ++ elements V) ⦄ := by
  unfold hash.absorb_elements hash.absorb_elements_loop
  have hl := hv.length
  refine index_loop _ (fun k y => Took y r n d (M ++ elements (V.take k))) _ _ _ _ (by simp) (by simpa [elements] using h) ?_ ?_
  · intro i it it' y hi e hy
    have hi' : i.val < v.val.length := by simpa using hi
    simp only [hash.absorb_elements_loop.body, e, bind_tc_ok]
    step as ⟨f, hf⟩
    have c : Canon f := hf ▸ hv.canon hi'
    step as ⟨a, ha⟩
    step as ⟨s, hs⟩
    step with Mldsa.absorb_spec y s hy as ⟨z, hz⟩
    refine ⟨z, rfl, ?_⟩
    rw [List.take_succ_eq_append_getElem (by omega), elements_append, ← List.append_assoc]
    convert hz using 2
    rw [hs, to_slice_val, ha, hf, hv.get hi', List.getD_eq_getElem _ _ (by omega)]
    simp [elements]
  · intro it it' y e hy
    simp only [hash.absorb_elements_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨y, rfl, ?_⟩
    rwa [List.take_of_length_le (by simp; omega)] at hy
theorem after_elements {l T} (x : mldsa.keccak.Xof) (v : Slice field.Fp) (V : List F) (h : After x l T) (hv : Holds v.val V) :
    hash.absorb_elements x v ⦃ y => After y l (T ++ elements V) ⦄ :=
  spec_mono (absorb_elements_spec x v V h.2 hv) fun _ hy => h.absorb hy

/-- The digest of a sponge that has taken the label l and the bytes T. -/
@[step] theorem end_spec {l T} (h : hash.Hasher) (x : mldsa.keccak.Xof) (L : Level) (hx : After x l T) (ho : h.out.val = L.hash)
    (hL : L.hash ≤ 64) :
    hash.Hasher.end h x ⦃ d => bytes d.val = digest cshake L l T ++ List.replicate (64 - L.hash) 0 ⦄ := by
  unfold hash.Hasher.end
  step with after_finish x hx as ⟨s, hs⟩
  step as ⟨s1, back, h1, h2, h3⟩
  step with Mldsa.squeeze_spec s s1 hs as ⟨t, y, e1, e2, e3⟩
  have n : s1.val.length = L.hash := by rw [← ho]; exact h2
  rw [h3, setSlice_zero _ _ (by simp; omega), bytes_append, e2, n, e1, n]
  rw [zeros_drop]; rfl
theorem used_of {L : Level} {d : Digest} {x : Bytes} (hx : x.length = L.hash) (h : bytes d.val = x ++ List.replicate (64 - L.hash) 0) :
    used L.hash d = x := by rw [used, h, List.take_left' hx]
theorem start_spec (h : hash.Hasher) : hash.Hasher.start h ⦃ x => x = h.base ⦄ := Mldsa.xof_clone_spec _
/-- The first bytes of a digest. -/
theorem head_of {d : Digest} {n : ℕ} {s : Slice U8} (h : s.val = List.slice 0 n (Array.to_slice d).val) :
    bytes s.val = used n d := by
  rw [h, used, ← bytes_take]; simp [List.slice]
@[step] theorem node_spec (h : hash.Hasher) (L : Level) (hL : L.hash ≤ 64) (hh : HasherIs h "glaze-proof/node" [] L) (a b : Digest) :
    hash.Hasher.node h a b ⦃ d => used L.hash d = digest cshake L "glaze-proof/node" (used L.hash a ++ used L.hash b) ⦄ := by
  unfold hash.Hasher.node
  obtain ⟨h1, h2⟩ := hh
  step with start_spec h as ⟨x, hx⟩
  step as ⟨s, e, _⟩
  step with after_absorb x s (hx ▸ h1) as ⟨x1, t1⟩
  step as ⟨s', e', _⟩
  step with after_absorb x1 s' t1 as ⟨x2, t2⟩
  refine spec_mono (end_spec h x2 L t2 h2 hL) fun d hd => ?_
  rw [used_of (digest_length ..) hd, head_of e, head_of e', h2, List.nil_append]
@[step] theorem leaf_spec (h : pcs.Hashers) (L : Level) (hL : L.hash ≤ 64) (c : Bytes) (hh : HashersIs h L c) (p : Usize)
    (hp : p.val < 2 ^ 32) (v : Slice field.Fp) (V : List F) (hv : Holds v.val V) (salt : Slice U8) :
    pcs.leaf h p v salt ⦃ d => used L.hash d =
      digest cshake L "glaze-proof/leaf" (encodeString c ++ le 4 p.val ++ elements V ++ bytes salt.val) ⦄ := by
  unfold pcs.leaf
  obtain ⟨h1, h2⟩ := hh.leaf
  step with start_spec h.leaf as ⟨x, hx⟩
  step as ⟨i, hi⟩
  step as ⟨a, ha⟩
  step as ⟨s, hs⟩
  step with after_absorb x s (hx ▸ h1) as ⟨x1, t1⟩
  step with after_elements x1 v V t1 hv as ⟨x2, t2⟩
  step with after_absorb x2 salt t2 as ⟨x3, t3⟩
  refine spec_mono (end_spec h.leaf x3 L t3 h2 hL) fun d hd => ?_
  have : i.val = p.val := by rw [hi, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt hp
  rw [used_of (digest_length ..) hd, hs, to_slice_val, ha, le4, this]
theorem new_spec' (s : Slice U8) (l : String) (n : Usize) (hs : bytes s.val = label l) (h0 : label l ≠ []) (hl : s.length < 2 ^ 30) :
    hash.Hasher.new s n ⦃ h => After h.base l [] ∧ h.out = n ⦄ := by
  unfold hash.Hasher.new
  step with labelled_after s l hs h0 hl as ⟨x, hx⟩
  exact hx
theorem context_spec (s c : Slice U8) (l : String) (n : Usize) (hs : bytes s.val = label l) (h0 : label l ≠ [])
    (hl : s.length < 2 ^ 30) (hc : c.length < 2 ^ 30) :
    hash.Hasher.with_context s c n ⦃ h => After h.base l (encodeString (bytes c.val)) ∧ h.out = n ⦄ := by
  unfold hash.Hasher.with_context
  step with labelled_after s l hs h0 hl as ⟨x, hx⟩
  step with after_string x c hx (by omega) as ⟨y, hy⟩
  simpa using hy
@[step] theorem hashers_spec (su : proof.Setup) (L : Level) (h : ParamsIs su.p L) (c : Slice U8) (hc : c.length < 2 ^ 30) :
    proof.Setup.hashers su c ⦃ r => HashersIs r L (bytes c.val) ⦄ := by
  unfold proof.Setup.hashers
  step as ⟨s, hs⟩
  step with context_spec s c "glaze-proof/leaf" su.p.hash_bytes (by rw [hs]; decide) (by decide) (by rw [hs]; simp) hc as ⟨y, hy, hy'⟩
  step as ⟨s1, hs1⟩
  step with new_spec' s1 "glaze-proof/node" su.p.hash_bytes (by rw [hs1]; decide) (by decide) (by rw [hs1]; simp) as ⟨k, k1, k2⟩
  exact ⟨⟨hy, hy' ▸ h.hash⟩, ⟨k1, k2 ▸ h.hash⟩, h.salt⟩

/-! ## The transcript -/
theorem transcript_new (s : Slice U8) (l : String) (hs : bytes s.val = label l) (h0 : label l ≠ []) (hl : s.length < 2 ^ 30) :
    hash.Transcript.new s ⦃ t => After t.x l [] ⦄ := by
  unfold hash.Transcript.new
  step with labelled_after s l hs h0 hl as ⟨x, hx⟩
  exact hx
@[step] theorem absorb_spec' {l T} (t : hash.Transcript) (tag data : Slice U8) (h : After t.x l T) (h1 : tag.length < 2 ^ 30)
    (h2 : data.length < 2 ^ 32) :
    hash.Transcript.absorb t tag data ⦃ y => After y.x l (T ++ strings [bytes tag.val, bytes data.val]) ⦄ := by
  unfold hash.Transcript.absorb
  step with after_string t.x tag h (by omega) as ⟨x, hx⟩
  step with after_string x data hx h2 as ⟨y, hy⟩
  rwa [strings_two, ← List.append_assoc]
@[step] theorem absorb_fps_spec {l T} (t : hash.Transcript) (tag : Slice U8) (v : Slice field.Fp) (V : List F) (h : After t.x l T)
    (h1 : tag.length < 2 ^ 30) (hv : Holds v.val V) : hash.Transcript.absorb_fps t tag v ⦃ y =>
      After y.x l (T ++ (encodeString (bytes tag.val) ++ leftEncode V.length ++ elements V)) ⦄ := by
  unfold hash.Transcript.absorb_fps
  step with after_string t.x tag h (by omega) as ⟨x, hx⟩
  step as ⟨i, hi⟩
  step with after_number x i hx as ⟨y, hy⟩
  step with after_elements y v V hy hv as ⟨z, hz⟩
  have : i.val = V.length := by rw [hi, usize_cast_u64, ← hv.length]; simp
  rw [this] at hz
  simpa only [List.append_assoc] using hz
@[step] theorem absorb_number_spec' {l T} (t : hash.Transcript) (tag : Slice U8) (n : U64) (h : After t.x l T)
    (h1 : tag.length < 2 ^ 30) : hash.Transcript.absorb_number t tag n ⦃ y =>
      After y.x l (T ++ (encodeString (bytes tag.val) ++ leftEncode n.val)) ⦄ := by
  unfold hash.Transcript.absorb_number
  step with after_string t.x tag h (by omega) as ⟨x, hx⟩
  step with after_number x n hx as ⟨y, hy⟩
  simpa only [List.append_assoc] using hy
@[step] theorem stream_spec {l T} (t : hash.Transcript) (tag : Slice U8) (h : After t.x l T) (h1 : tag.length < 2 ^ 30) :
    hash.Transcript.stream t tag ⦃ s => Gives s (cshake l (T ++ strings [label "challenge", bytes tag.val])) 0 ⦄ := by
  unfold hash.Transcript.stream
  step with Mldsa.xof_clone_spec t.x as ⟨x, hx⟩
  step as ⟨s, hs⟩
  step with after_string x s (hx ▸ h) (by rw [hs]; simp) as ⟨y, hy⟩
  step with after_string y tag hy (by omega) as ⟨z, hz⟩
  have : bytes s.val = label "challenge" := by rw [hs]; decide
  rw [this, List.append_assoc, ← strings_two] at hz
  exact after_finish z hz
/-- The same three calls under a tag that spells the name t. -/
theorem tag_bytes {l T} (x : hash.Transcript) (tag data : Slice U8) (t : String) (h : After x.x l T) (ht : bytes tag.val = label t)
    (h1 : tag.length < 2 ^ 30) (h2 : data.length < 2 ^ 32) :
    hash.Transcript.absorb x tag data ⦃ y => After y.x l (T ++ tagged t (bytes data.val)) ⦄ :=
  spec_mono (absorb_spec' x tag data h h1 h2) fun _ hy => by rwa [ht] at hy
theorem tag_fps {l T} (x : hash.Transcript) (tag : Slice U8) (v : Slice field.Fp) (V : List F) (t : String) (h : After x.x l T)
    (ht : bytes tag.val = label t) (h1 : tag.length < 2 ^ 30) (hv : Holds v.val V) :
    hash.Transcript.absorb_fps x tag v ⦃ y => After y.x l (T ++ taggedF t V) ⦄ :=
  spec_mono (absorb_fps_spec x tag v V h h1 hv) fun _ hy => by rwa [ht] at hy
theorem tag_number {l T} (x : hash.Transcript) (tag : Slice U8) (n : U64) (t : String) (h : After x.x l T)
    (ht : bytes tag.val = label t) (h1 : tag.length < 2 ^ 30) :
    hash.Transcript.absorb_number x tag n ⦃ y => After y.x l (T ++ taggedN t n.val) ⦄ :=
  spec_mono (absorb_number_spec' x tag n h h1) fun _ hy => by rwa [ht] at hy
theorem tag_stream {l T} (x : hash.Transcript) (tag : Slice U8) (t : String) (h : After x.x l T) (ht : bytes tag.val = label t)
    (h1 : tag.length < 2 ^ 30) : hash.Transcript.stream x tag ⦃ s => Gives s (challenges cshake l T t) 0 ⦄ :=
  spec_mono (stream_spec x tag h h1) fun _ hy => by rwa [ht] at hy

end Refine.Glaze.Argument
