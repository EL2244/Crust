import Refine.RimeEarned.Statement.Bodies
import Refine.Mldsa.Proof.Keccak
import Rust.Std.Spec
/-! # The hashes of key generation are cSHAKE256 under their labels -/
noncomputable section
namespace Refine.RimeEarned.Wide
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Fips204 Rust rime_earned_hash
open Refine.Mldsa (Took cshakeHead labelled_spec with_spec finish_spec squeeze_spec digest64_spec labelled_eq)
open Rime (ascii)
set_option linter.unusedSimpArgs false
variable {φ : Fns}

/-- x has taken the label of the tag and the parts. -/
def Has (x : mldsa.keccak.Xof) (tag : String) (l : List Bytes) : Prop :=
  Took x 136 24 4 (cshakeHead [] (ascii ("rime-wider/" ++ tag)) ++ l.flatten)
theorem start (tag : String) (s : Slice U8) (h : bytes s.val = ascii ("rime-wider/" ++ tag)) (hl : s.val ≠ [] ∧ s.val.length < 64) :
    mldsa.keccak.Xof.labelled s ⦃ (Has · tag []) ⦄ :=
  spec_mono (labelled_spec s hl.1 (by omega)) fun x hx => by simpa [Has, ← h] using hx
theorem more {x tag l} (h : Has x tag l) (y : Slice U8) {b} (e : bytes y.val = b) : mldsa.keccak.Xof.with x y ⦃ (Has · tag (l ++ [b])) ⦄ :=
  spec_mono (with_spec x y h) fun z hz => by simpa [Has, ← e] using hz
theorem flow_eq (tag : String) (l : List Bytes) :
    Keccak.spongeP 136 24 4 (cshakeHead [] (ascii ("rime-wider/" ++ tag)) ++ l.flatten) = (standard φ).flow tag l :=
  labelled_eq _ _ (by simp [ascii, String.toList_append])
theorem read_eq (f : ℕ → Fin 256) (n : ℕ) : Mldsa.read f 0 n = RimeCapped.first f n :=
  List.ext_getElem (by simp [RimeCapped.first, Mldsa.read]) fun i _ _ => by simp [RimeCapped.first, Mldsa.read]
theorem digest {x tag l} (h : Has x tag l) : mldsa.keccak.Xof.digest64 x ⦃ a => bytes a.val = (standard φ).HW tag l (64#usize).val ⦄ :=
  spec_mono (digest64_spec x h) fun a e => by rw [e, flow_eq (φ := φ), read_eq]; rfl
theorem fill {x tag l} (h : Has x tag l) {N : Usize} {a : Array U8 N} (s : Slice U8) (hs : s.val.length = N.val) : (do
    let t ← mldsa.keccak.Xof.finish x
    let (_, u) ← mldsa.keccak.Stream.squeeze t s
    ok (a.from_slice u)) ⦃ r => bytes r.val = (standard φ).HW tag l N.val ⦄ := by
  refine spec_bind (finish_spec x h) fun t ht => spec_bind (squeeze_spec t s ht) fun ⟨_, u⟩ ⟨e1, e2, _⟩ => (spec_ok _).2 ?_
  rw [Array.from_slice_val _ _ (e1.trans hs), e2, hs, flow_eq (φ := φ), read_eq]; rfl
theorem read_body {x tag l} (h : Has x tag l) (n : Usize) : pieces.ramp.read x n ⦃ (Same · ((standard φ).HW tag l n.val)) ⦄ := by
  unfold pieces.ramp.read
  step as ⟨v, hv, hv'⟩
  simp only [lift, bind_tc_ok, capped.wipe.Wiped.new, alloc.vec.Vec.deref_mut]
  refine spec_bind (finish_spec x h) fun t ht => spec_bind (squeeze_spec t _ ht) fun ⟨_, u⟩ ⟨e1, e2, _⟩ => (spec_ok _).2 ?_
  have lv : v.slice.val.length = n.val := hv'
  show bytes u.val = _
  rw [e2, lv, flow_eq (φ := φ), read_eq]; rfl
theorem read_add (f : ℕ → Fin 256) (a b : ℕ) : Mldsa.read f 0 (a + b) = Mldsa.read f 0 a ++ Mldsa.read f a b := by
  simp [Mldsa.read, List.ofFn_add]
theorem blocks_body {x tag l} (h : Has x tag l) (n : Usize) :
    pieces.ramp.blocks x n ⦃ v => v.val.flatMap (bytes ·.val) = (standard φ).HW tag l (136 * n.val) ⦄ := by
  unfold pieces.ramp.blocks
  step as ⟨v, hv, hv'⟩
  · exact array_clone _
  simp only [bind_tc_ok, capped.wipe.Wiped.new]
  refine spec_bind (finish_spec x h) fun t ht => ?_
  rw [flow_eq (φ := φ)] at ht
  unfold pieces.ramp.blocks_loop
  refine index_loop _ (fun k (s : alloc.vec.Vec (Array U8 136#usize) × mldsa.keccak.Stream) => s.1.val.length = n.val ∧
    Mldsa.Gives s.2 ((standard φ).flow tag l) (136 * k) ∧ (s.1.val.take k).flatMap (bytes ·.val) = Mldsa.read ((standard φ).flow tag l) 0 (136 * k))
    _ _ _ _ (by simp) ⟨hv', ht, by simp [Mldsa.read]⟩ ?_ ?_
  · rintro i it it' ⟨o, s⟩ hi e ⟨a1, a2, a3⟩
    unfold nextOf at e
    dsimp only at a1 a2 a3
    unfold pieces.ramp.blocks_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨a, back, b1, b2⟩
    simp only [lift, bind_tc_ok, Array.to_slice_mut]
    refine spec_bind (squeeze_spec s _ a2) fun ⟨s1, u⟩ ⟨e1, e2, e3⟩ => (spec_ok _).2 ?_
    have la : a.to_slice.val.length = 136 := by simp
    rw [la] at e1 e2 e3
    refine ⟨_, rfl, by simp [b2, a1], e3, ?_⟩
    simp only [b2, alloc.vec.Vec.set_val_eq]
    rw [List.take_add_one, List.take_set_of_le le_rfl, List.getElem?_set_self (by omega), List.flatMap_append, a3, Nat.mul_succ, read_add]
    simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [Array.from_slice_val _ _ e1, e2]
  · rintro it it' ⟨o, s⟩ e ⟨a1, -, a3⟩
    unfold nextOf at e
    unfold pieces.ramp.blocks_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [List.take_of_length_le a1.le, read_eq] at a3
    exact a3
theorem full_mut {N : Usize} (z : Array U8 N) : core.array.Array.index_mut (core.ops.index.IndexMutSlice
    (core.slice.index.SliceIndexRangeFullSlice U8)) z () = ok (z.to_slice, z.from_slice) := by
  simp [core.array.Array.index_mut, core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexRangeFullSlice, core.slice.index.SliceIndexRangeFullSlice.index_mut]
theorem word8 (x : U64) : bytes (core.num.U64.to_le_bytes x).to_slice.val = le 8 x.val := by rw [to_slice_val, u64_to_le]
theorem word2 (x : U16) : bytes (core.num.U16.to_le_bytes x).to_slice.val = le 2 x.val := by rw [to_slice_val, u16_to_le]
theorem size8 (x : Usize) : bytes (core.num.U64.to_le_bytes (UScalar.cast .U64 x)).to_slice.val = le 8 x.val := by
  rw [word8, UScalar.cast_val_eq, Nat.mod_eq_of_lt (x.hBounds.trans_le (Nat.pow_le_pow_right (by norm_num)
    (by cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits, *])))]
theorem group_body (x) : Fills (standard φ) (pieces.ramp.group x) "group" [bytes x.val] := by
  unfold Fills
  unfold pieces.ramp.group
  simp only [lift, bind_tc_ok, capped.wipe.Wiped.new, full_mut, Array.to_slice_mut]
  refine spec_bind (start "group" _ (by decide) (by decide)) fun _ h => ?_
  refine spec_bind (more h _ rfl) fun _ h => ?_
  exact digest h
theorem piece_body (x) (salt) (m) (n) : Blocks (standard φ) (pieces.ramp.piece x salt m n) n "piece" [bytes x.val, bytes salt.val, le 8 m.val] := by
  intro _
  unfold pieces.ramp.piece
  simp only [lift, bind_tc_ok, capped.wipe.Wiped.new, full_mut, Array.to_slice_mut]
  refine spec_bind (start "piece" _ (by decide) (by decide)) fun _ h => ?_
  refine spec_bind (more h _ rfl) fun _ h => ?_
  refine spec_bind (more h _ (congrArg bytes (to_slice_val _))) fun _ h => ?_
  refine spec_bind (more h _ (size8 _)) fun _ h => ?_
  exact blocks_body h _
theorem group_key_body (G) (x) : Fills (standard φ) (pieces.ramp.group_key G x) "group-key" [le 8 G.val, bytes x.val] := by
  unfold Fills
  unfold pieces.ramp.group_key
  simp only [lift, bind_tc_ok, capped.wipe.Wiped.new, full_mut, Array.to_slice_mut]
  refine spec_bind (start "group-key" _ (by decide) (by decide)) fun _ h => ?_
  refine spec_bind (more h _ (word8 _)) fun _ h => ?_
  refine spec_bind (more h _ rfl) fun _ h => ?_
  exact fill h _ (by simp)
theorem noise_body (k) (salt) (m) (n) : Blocks (standard φ) (pieces.ramp.noise k salt m n) n "noise" [bytes k.val, bytes salt.val, le 8 m.val] := by
  intro _
  unfold pieces.ramp.noise
  simp only [lift, bind_tc_ok, capped.wipe.Wiped.new, full_mut, Array.to_slice_mut]
  refine spec_bind (start "noise" _ (by decide) (by decide)) fun _ h => ?_
  refine spec_bind (more h _ (congrArg bytes (to_slice_val _))) fun _ h => ?_
  refine spec_bind (more h _ (congrArg bytes (to_slice_val _))) fun _ h => ?_
  refine spec_bind (more h _ (word8 _)) fun _ h => ?_
  exact blocks_body h _
theorem sub_seed_body (s) (x) : Fills (standard φ) (pieces.ramp.sub_seed s x) "sub-seed" [bytes s.val, bytes x.val] := by
  unfold Fills
  unfold pieces.ramp.sub_seed
  simp only [lift, bind_tc_ok, capped.wipe.Wiped.new, full_mut, Array.to_slice_mut]
  refine spec_bind (start "sub-seed" _ (by decide) (by decide)) fun _ h => ?_
  refine spec_bind (more h _ (congrArg bytes (to_slice_val _))) fun _ h => ?_
  refine spec_bind (more h _ rfl) fun _ h => ?_
  exact fill h _ (by simp)
theorem sub_seed64_body (s) (x) : Fills (standard φ) (pieces.ramp.sub_seed64 s x) "sub-seed-64" [bytes s.val, bytes x.val] := by
  unfold Fills
  unfold pieces.ramp.sub_seed64
  simp only [lift, bind_tc_ok, capped.wipe.Wiped.new, full_mut, Array.to_slice_mut]
  refine spec_bind (start "sub-seed-64" _ (by decide) (by decide)) fun _ h => ?_
  refine spec_bind (more h _ (congrArg bytes (to_slice_val _))) fun _ h => ?_
  refine spec_bind (more h _ rfl) fun _ h => ?_
  exact fill h _ (by simp)
theorem run_body (s) (did) (fresh) : Fills (standard φ) (pieces.ramp.run s did fresh) "run" [bytes s.val, bytes did.val, bytes fresh.val] := by
  unfold Fills
  unfold pieces.ramp.run
  simp only [lift, bind_tc_ok, capped.wipe.Wiped.new, full_mut, Array.to_slice_mut]
  refine spec_bind (start "run" _ (by decide) (by decide)) fun _ h => ?_
  refine spec_bind (more h _ (congrArg bytes (to_slice_val _))) fun _ h => ?_
  refine spec_bind (more h _ (congrArg bytes (to_slice_val _))) fun _ h => ?_
  refine spec_bind (more h _ (congrArg bytes (to_slice_val _))) fun _ h => ?_
  exact fill h _ (by simp)
theorem draw_body (run) (title) (x) (n) : Streams (standard φ) (pieces.ramp.draw run title x n) n "draw" [bytes run.val, bytes title.val, le 8 x.val] := by
  intro _
  unfold pieces.ramp.draw
  simp only [lift, bind_tc_ok, capped.wipe.Wiped.new, full_mut, Array.to_slice_mut]
  refine spec_bind (start "draw" _ (by decide) (by decide)) fun _ h => ?_
  refine spec_bind (more h _ (congrArg bytes (to_slice_val _))) fun _ h => ?_
  refine spec_bind (more h _ rfl) fun _ h => ?_
  refine spec_bind (more h _ (word8 _)) fun _ h => ?_
  exact read_body h _
theorem coin_commitment_body (did) (j) (cts) (x) : Fills (standard φ) (pieces.ramp.coin_commitment did j cts x) "coin-commitment" [bytes did.val, le 2 j.val, bytes cts.val, bytes x.val] := by
  unfold Fills
  unfold pieces.ramp.coin_commitment
  simp only [lift, bind_tc_ok, capped.wipe.Wiped.new, full_mut, Array.to_slice_mut]
  refine spec_bind (start "coin-commitment" _ (by decide) (by decide)) fun _ h => ?_
  refine spec_bind (more h _ (congrArg bytes (to_slice_val _))) fun _ h => ?_
  refine spec_bind (more h _ (word2 _)) fun _ h => ?_
  refine spec_bind (more h _ rfl) fun _ h => ?_
  refine spec_bind (more h _ rfl) fun _ h => ?_
  exact digest h
theorem contribution_body (did) (vw) (j) (x) : Fills (standard φ) (pieces.ramp.contribution did vw j x) "contribution" [bytes did.val, bytes vw.val, le 2 j.val, bytes x.val] := by
  unfold Fills
  unfold pieces.ramp.contribution
  simp only [lift, bind_tc_ok, capped.wipe.Wiped.new, full_mut, Array.to_slice_mut]
  refine spec_bind (start "contribution" _ (by decide) (by decide)) fun _ h => ?_
  refine spec_bind (more h _ (congrArg bytes (to_slice_val _))) fun _ h => ?_
  refine spec_bind (more h _ (congrArg bytes (to_slice_val _))) fun _ h => ?_
  refine spec_bind (more h _ (word2 _)) fun _ h => ?_
  refine spec_bind (more h _ rfl) fun _ h => ?_
  exact digest h
theorem keygen_mask_body (k) (salt) (n) : Streams (standard φ) (pieces.ramp.keygen_mask k salt n) n "keygen-mask" [bytes k.val, bytes salt.val] := by
  intro _
  unfold pieces.ramp.keygen_mask
  simp only [lift, bind_tc_ok, capped.wipe.Wiped.new, full_mut, Array.to_slice_mut]
  refine spec_bind (start "keygen-mask" _ (by decide) (by decide)) fun _ h => ?_
  refine spec_bind (more h _ (congrArg bytes (to_slice_val _))) fun _ h => ?_
  refine spec_bind (more h _ (congrArg bytes (to_slice_val _))) fun _ h => ?_
  exact read_body h _
theorem seal_body (k) (m) : Fills (standard φ) (pieces.ramp.seal k m) "seal" [bytes k.val, le 8 m.val] := by
  unfold Fills
  unfold pieces.ramp.seal
  simp only [lift, bind_tc_ok, capped.wipe.Wiped.new, full_mut, Array.to_slice_mut]
  refine spec_bind (start "seal" _ (by decide) (by decide)) fun _ h => ?_
  refine spec_bind (more h _ (congrArg bytes (to_slice_val _))) fun _ h => ?_
  refine spec_bind (more h _ (size8 _)) fun _ h => ?_
  exact fill h _ (by simp)
theorem description_body (x) : Fills (standard φ) (pieces.labels.description x) "description" [bytes x.val] := by
  unfold Fills
  unfold pieces.labels.description
  simp only [lift, bind_tc_ok, capped.wipe.Wiped.new, full_mut, Array.to_slice_mut]
  refine spec_bind (start "description" _ (by decide) (by decide)) fun _ h => ?_
  refine spec_bind (more h _ rfl) fun _ h => ?_
  exact digest h
theorem entry_body (did) (vw) (r) (j) (x) : Fills (standard φ) (pieces.labels.entry did vw r j x) "entry" [bytes did.val, bytes vw.val, le 1 r.val, le 2 j.val, bytes x.val] := by
  unfold Fills
  unfold pieces.labels.entry
  simp only [lift, bind_tc_ok, capped.wipe.Wiped.new, full_mut, Array.to_slice_mut]
  refine spec_bind (start "entry" _ (by decide) (by decide)) fun _ h => ?_
  refine spec_bind (more h _ (congrArg bytes (to_slice_val _))) fun _ h => ?_
  refine spec_bind (more h _ (congrArg bytes (to_slice_val _))) fun _ h => ?_
  refine spec_bind (more h _ (le_one _).symm) fun _ h => ?_
  refine spec_bind (more h _ (word2 _)) fun _ h => ?_
  refine spec_bind (more h _ rfl) fun _ h => ?_
  exact digest h
theorem key_identifier_body (did) (vw) (rho) (gid) : Fills (standard φ) (pieces.labels.key_identifier did vw rho gid) "key-identifier" [bytes did.val, bytes vw.val, bytes rho.val, bytes gid.val] := by
  unfold Fills
  unfold pieces.labels.key_identifier
  simp only [lift, bind_tc_ok, capped.wipe.Wiped.new, full_mut, Array.to_slice_mut]
  refine spec_bind (start "key-identifier" _ (by decide) (by decide)) fun _ h => ?_
  refine spec_bind (more h _ (congrArg bytes (to_slice_val _))) fun _ h => ?_
  refine spec_bind (more h _ (congrArg bytes (to_slice_val _))) fun _ h => ?_
  refine spec_bind (more h _ rfl) fun _ h => ?_
  refine spec_bind (more h _ (congrArg bytes (to_slice_val _))) fun _ h => ?_
  exact digest h
theorem pair_body (did) (vw) (i) (j) (low) (high) : Fills (standard φ) (pieces.labels.pair did vw i j low high) "pair" [bytes did.val, bytes vw.val, le 2 i.val, le 2 j.val, bytes low.val, bytes high.val] := by
  unfold Fills
  unfold pieces.labels.pair
  simp only [lift, bind_tc_ok, capped.wipe.Wiped.new, full_mut, Array.to_slice_mut]
  refine spec_bind (start "pair" _ (by decide) (by decide)) fun _ h => ?_
  refine spec_bind (more h _ (congrArg bytes (to_slice_val _))) fun _ h => ?_
  refine spec_bind (more h _ (congrArg bytes (to_slice_val _))) fun _ h => ?_
  refine spec_bind (more h _ (word2 _)) fun _ h => ?_
  refine spec_bind (more h _ (word2 _)) fun _ h => ?_
  refine spec_bind (more h _ (congrArg bytes (to_slice_val _))) fun _ h => ?_
  refine spec_bind (more h _ (congrArg bytes (to_slice_val _))) fun _ h => ?_
  exact fill h _ (by simp)
theorem seed_digest_body (did) (vw) (m) (x) : Fills (standard φ) (pieces.labels.seed_digest did vw m x) "seed-digest" [bytes did.val, bytes vw.val, le 8 m.val, bytes x.val] := by
  unfold Fills
  unfold pieces.labels.seed_digest
  simp only [lift, bind_tc_ok, capped.wipe.Wiped.new, full_mut, Array.to_slice_mut]
  refine spec_bind (start "seed-digest" _ (by decide) (by decide)) fun _ h => ?_
  refine spec_bind (more h _ (congrArg bytes (to_slice_val _))) fun _ h => ?_
  refine spec_bind (more h _ (congrArg bytes (to_slice_val _))) fun _ h => ?_
  refine spec_bind (more h _ (size8 _)) fun _ h => ?_
  refine spec_bind (more h _ rfl) fun _ h => ?_
  exact digest h
theorem opening_body (x) : Fills (standard φ) (pieces.labels.opening x) "opening" [bytes x.val] := by
  unfold Fills
  unfold pieces.labels.opening
  simp only [lift, bind_tc_ok, capped.wipe.Wiped.new, full_mut, Array.to_slice_mut]
  refine spec_bind (start "opening" _ (by decide) (by decide)) fun _ h => ?_
  refine spec_bind (more h _ rfl) fun _ h => ?_
  exact digest h
theorem salt_body (did) (vw) (x) : Fills (standard φ) (pieces.labels.salt did vw x) "salt" [bytes did.val, bytes vw.val, bytes x.val] := by
  unfold Fills
  unfold pieces.labels.salt
  simp only [lift, bind_tc_ok, capped.wipe.Wiped.new, full_mut, Array.to_slice_mut]
  refine spec_bind (start "salt" _ (by decide) (by decide)) fun _ h => ?_
  refine spec_bind (more h _ (congrArg bytes (to_slice_val _))) fun _ h => ?_
  refine spec_bind (more h _ (congrArg bytes (to_slice_val _))) fun _ h => ?_
  refine spec_bind (more h _ rfl) fun _ h => ?_
  exact fill h _ (by simp)
theorem view_body (vw) (r) (x) : Fills (standard φ) (pieces.labels.view vw r x) "view" [bytes vw.val, le 1 r.val, bytes x.val] := by
  unfold Fills
  unfold pieces.labels.view
  simp only [lift, bind_tc_ok, capped.wipe.Wiped.new, full_mut, Array.to_slice_mut]
  refine spec_bind (start "view" _ (by decide) (by decide)) fun _ h => ?_
  refine spec_bind (more h _ (congrArg bytes (to_slice_val _))) fun _ h => ?_
  refine spec_bind (more h _ (le_one _).symm) fun _ h => ?_
  refine spec_bind (more h _ rfl) fun _ h => ?_
  exact digest h
end Refine.RimeEarned.Wide
