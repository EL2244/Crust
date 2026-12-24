import Refine.RimeSeeded.Proof.Links
import Refine.RimeSeeded.Proof.Params
import Refine.Rime.Proof.ShareKeys
/-! # share.rs: boxes and the identifiers of seeds -/
noncomputable section
namespace Rime.Tie.Seeded
attribute [local instance] flagsForm
set_option linter.unusedSectionVars false
open Rime.Tie (part_flatMap slice_part block_take isPair_of_both rest_of_scaled place_of_pairs blankPair)
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime Sess
open Rime.Encoding hiding entryBytes publicBytes
open Common hiding fixed
variable {φ : Fns} {ρ : Estimates.Row} {κ : Tie.Caps ρ.n} {O : Oracles (ρ := ρ.toRow) φ κ} {row : params.Row}

theorem mac_of_box (boxed : Slice U8) {b : Box} (h : bytes boxed.val = boxBytes b) : share.mac_of boxed ⦃ m => dig m = b.2 ⦄ := by
  have lb : boxed.val.length = b.1.length + 64 := by rw [of_bytes h]; simp [boxBytes]
  unfold share.mac_of
  simp only [lift, bind_tc_ok, Array.to_slice_mut, uncurry_apply_pair]
  step as ⟨i, hi⟩
  have el : i.val = b.1.length := by scalar_tac
  step as ⟨t, h1, h2⟩
  step as ⟨u, h3⟩
  refine dig_of ?_
  rw [h3, Array.from_slice_val _ _ (by simp [h1, el, lb]), h1, bytes_drop, h, el, boxBytes, List.drop_left]
section
variable [X : rime.Ext] (hX : Computes φ O)
include hX
theorem seed_id_spec (hr : IsRow row ρ) (seed sid : Slice U8) {s : Key} {d : Dig} (hs : bytes seed.val = s.bytes) (hd : bytes sid.val = d.bytes)
    {c : U16} {C : PieceSet (G φ κ)} (hc : IsSet c C.1) : share.seed_id row seed sid c ⦃ r => dig r = (hk O (.pieceKey s d C)).2 ⦄ := by
  have := big; have l1 := of_bytes hs; have l2 := of_bytes hd
  unfold share.seed_id
  simp only [lift, bind_tc_ok]
  refine spec_bind (h_frame "piece/key" hr _ (by decide) (by decide)) fun f ⟨a0, l0⟩ => ?_
  refine spec_bind (part_frame a0 _ (by simp at l1; omega)) fun f ⟨a1, m1⟩ => ?_
  refine spec_bind (part_frame a1 _ (by simp at l1 l2; omega)) fun f ⟨a2, m2⟩ => ?_
  refine spec_bind (word_frame a2 _ (by simp at l1 l2; omega)) fun f ⟨a3, _⟩ => ?_
  refine spec_bind (secret_frame hX a3 _) fun w hw => ?_
  simp only [Array.to_slice_mut, uncurry_apply_pair]
  step as ⟨s2, h1, h2⟩
  step as ⟨s3, h3⟩
  refine dig_of ?_
  rw [h3, Array.from_slice_val _ _ (by simpa using h2), h1, bytes_drop, to_slice_val, hw, hs, hd, hc]
  exact cut_drop _ 0 32 64
theorem mac_spec (s : Array U8 32#usize) (gid : Array U8 64#usize) {a : U16} {i : Party (G φ κ)} (ha : IsParty a i) (x : Slice U8)
    (h : x.val.length < 2 ^ 31) {β : Type} {k : Array U8 64#usize → Result β} {P : β → Prop}
    (hk' : ∀ m, dig m = hk O (.mac (key s) (dig gid) (number i) (bytes x.val)) → k m ⦃ P ⦄) :
    (do let f ← frame.hk (Array.to_slice (Array.make 3#usize [109#u8, 97#u8, 99#u8])); let f1 ← frame.Framed.part f s.to_slice
        let f2 ← frame.Framed.part f1 gid.to_slice; let f3 ← frame.Framed.word f2 a; let f4 ← frame.Framed.part f3 x
        let m ← frame.Framed.public 64#usize f4; k m) ⦃ P ⦄ := by
  have := big
  refine spec_bind (hk_frame "mac" _ (by decide) (by decide)) fun f ⟨a0, l0⟩ => ?_
  refine spec_bind (part_frame a0 _ (by simp; omega)) fun f ⟨a1, l1⟩ => ?_
  refine spec_bind (part_frame a1 _ (by simp at l1 ⊢; omega)) fun f ⟨a2, l2⟩ => ?_
  refine spec_bind (word_frame a2 _ (by simp at l1 l2; omega)) fun f ⟨a3, l3⟩ => ?_
  refine spec_bind (part_frame a3 _ (by simp at l1 l2; omega)) fun f ⟨a4, _⟩ => ?_
  refine spec_bind (public_frame hX a4 _) fun m hm => hk' m (dig_of ?_)
  rw [hm, to_slice_val, to_slice_val, ← key_bytes, ← dig_bytes, ha]; rfl
theorem pad_spec (s : Array U8 32#usize) (mac : Slice U8) {m : Dig} (hm : bytes mac.val = m.bytes) (n : Usize)
    (hn : n.val ≤ 32 * (G φ κ).width) {β : Type} {k : alloc.vec.Vec U8 → Result β} {P : β → Prop}
    (hk' : ∀ w : alloc.vec.Vec U8, bytes w.val = (B.bytes (n := 32 * (G φ κ).width) (hk O (.box (key s) m))).take n.val → k w ⦃ P ⦄) :
    (do let f ← frame.hk (Array.to_slice (Array.make 3#usize [98#u8, 111#u8, 120#u8])); let f1 ← frame.Framed.part f s.to_slice
        let f2 ← frame.Framed.part f1 mac; let w ← frame.Framed.stream f2 n; k w) ⦃ P ⦄ := by
  have := big; have l := of_bytes hm
  refine spec_bind (hk_frame "box" _ (by decide) (by decide)) fun f ⟨a0, l0⟩ => ?_
  refine spec_bind (part_frame a0 _ (by simp; omega)) fun f ⟨a1, l1⟩ => ?_
  refine spec_bind (part_frame a1 _ (by simp at l1 l; omega)) fun f ⟨a2, _⟩ => ?_
  refine spec_bind (stream_frame hX a2 _) fun w hw => hk' w ?_
  rw [hw, to_slice_val, ← key_bytes, hm]; exact (cut_take _ hn).symm
theorem close_box_at (s : Array U8 32#usize) (gid : Array U8 64#usize) {a : U16} {i : Party (G φ κ)} (ha : IsParty a i)
    (secret : Slice U8) (h : secret.val.length ≤ 32 * (G φ κ).width) (hρ : ρ ∈ Estimates.rows) :
    share.close_box s gid a secret ⦃ r => let mac : Dig := hk O (.mac (key s) (dig gid) (number i) (bytes secret.val))
      bytes r.val = boxBytes (xorBytes (bytes secret.val) (hk O (.box (key s) mac)).bytes, mac) ⦄ := by
  have := big; have := width_le (φ := φ) (κ := κ) hρ
  unfold share.close_box
  simp only [lift, bind_tc_ok]
  refine mac_spec hX s gid ha secret (by omega) fun mac hm => ?_
  refine pad_spec hX s _ (m := dig mac) (by rw [to_slice_val, dig_bytes]) _ (by simpa using h) fun w hw => ?_
  have lw := of_bytes hw
  step as ⟨o, ho⟩
  simp only [alloc.vec.Vec.deref_mut]
  have lo : o.slice.val.length = secret.val.length := by
    rw [show o.slice.val = o.val from rfl, ho, deref_val, lw, List.length_take, length_B]; simp; omega
  refine spec_bind (xor_spec _ secret lo.le) fun x hx => ?_
  have lx := of_bytes hx
  refine spec_mono (extend_spec _ _ (by simp [xorBytes_length] at lx ⊢; omega)) fun r hr => ?_
  rw [hr, bytes_append, ← hm, boxBytes, to_slice_val, dig_bytes]
  congr 1
  refine hx.trans ?_
  rw [show (o.slice).val = o.val from rfl, ho, deref_val, hw, xorBytes_comm, ← xorBytes_take (bytes secret.val) (B.bytes _)]; simp
theorem open_box_at (s : Array U8 32#usize) (gid : Array U8 64#usize) {a : U16} {i : Party (G φ κ)} (ha : IsParty a i)
    (boxed : Slice U8) {b : Box} (h : bytes boxed.val = boxBytes b) (hl : b.1.length ≤ 32 * (G φ κ).width) (hρ : ρ ∈ Estimates.rows) :
    share.open_box s gid a boxed ⦃ r => Matches r (run O () (unbox (key s) (dig gid) (number i) b)) .nobody fun x y => bytes x.val = y ⦄ := by
  have := big; have := width_le (φ := φ) (κ := κ) hρ
  have lb : boxed.val.length = b.1.length + 64 := by rw [of_bytes h]; simp [boxBytes]
  unfold share.open_box
  step as ⟨len, hlen⟩
  have el : len.val = b.1.length := by scalar_tac
  have tail : core.slice.index.SliceIndexRangeFromUsizeSlice.index ⟨len⟩ boxed
      ⦃ t => bytes t.val = b.2.bytes ⦄ := by
    step as ⟨t, h1, h2⟩
    rw [h1, bytes_drop, h, el, boxBytes, List.drop_left]
  obtain ⟨t, et, ht⟩ := spec_imp_exists tail
  simp only [lift, bind_tc_ok, et]
  refine pad_spec hX s t ht len (by omega) fun w hw => ?_
  have lw := of_bytes hw
  simp only [alloc.vec.Vec.deref_mut]
  step as ⟨u, h1, h2⟩
  have lw' : w.slice.val.length = len.val := by
    rw [show w.slice.val = w.val from rfl, lw, List.length_take, length_B]; omega
  refine spec_bind (xor_spec _ u (lw'.trans h2.symm).le) fun x hx => ?_
  have ex : bytes x.val = unmasked O (key s) b := by
    rw [hx, show (w.slice).val = w.val from rfl, hw, h1, List.slice_zero_j, bytes_take, h, el, boxBytes, List.take_left, xorBytes_comm, xorBytes_take]; rfl
  have lx := of_bytes hx
  refine mac_spec hX s gid ha _ (by simp [xorBytes_length, lw'] at lx ⊢; omega) fun mac hm => spec_bind (same_spec _ t) fun c hc => ?_
  rw [deref_val, vec_mk_val, ex] at hm
  rw [run_unbox, ← hm]
  have e : c = true ↔ dig mac = b.2 := by rw [hc, decide_eq_true_eq, ← Rust.bytes_inj, ht, to_slice_val, ← dig_bytes, inj_B]
  split
  · rw [if_pos (e.1 ‹_›)]; exact (spec_ok _).2 ⟨_, rfl, ex⟩
  · rw [if_neg (mt e.2 ‹_›)]; exact (spec_ok _).2 ⟨_, rfl, rfl⟩
end

end Rime.Tie.Seeded
