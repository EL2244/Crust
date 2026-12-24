import Refine.RimeOpen.Proof.GroupAbs
import Refine.RimeOpen.Proof.Params
import Refine.RimeOpen.Proof.Frame
import Refine.Rime.Proof.ShareKeys
/-! # share.rs: boxes, keys and their identifiers, and the share of a signer set -/
noncomputable section
namespace Rime.Tie.OpenTie
attribute [local instance] plainForm
set_option linter.unusedSectionVars false
open Rime.Tie (part_flatMap slice_part block_take isPair_of_both rest_of_scaled place_of_pairs blankPair)
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime Rime.Encoding Sess
open Common hiding fixed
variable {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n} {O : Oracles φ κ} {row : params.Row}

theorem width_le (h : ℓ ∈ lines) : (G φ κ).width ≤ 64 := by
  have := line_facts ℓ h
  have := pieceSets_le (G := G φ κ) this.2.2.1
  show ℓ.n + (pieceSets (G φ κ)).length ≤ 64
  omega

section
variable [X : rime.Ext] (hX : Computes φ O)
include hX
theorem root_keys_row (hr : IsLine row ℓ) (root : Slice U8) {r : Key} (h : bytes root.val = r.bytes) :
    share.root_keys row root ⦃ a b => key a = (hk O (.rootKey r)).1 ∧ key b = (hk O (.rootKey r)).2 ⦄ := by
  have := big; have l1 := of_bytes h
  unfold share.root_keys
  simp only [lift, bind_tc_ok]
  refine spec_bind (h_frame "root/key" hr _ (by decide) (by decide)) fun f ⟨a0, l0⟩ => ?_
  refine spec_bind (part_frame a0 _ (by simp at l1; omega)) fun f ⟨a1, _⟩ => ?_
  refine spec_bind (secret_frame hX a1 _) fun w hw => ?_
  simp only [index_full, bind_tc_ok]
  refine spec_bind (cut_spec _ _ _ (by simp)) fun a ha => spec_bind (cut_spec _ _ _ (by simp)) fun b hb => (spec_ok _).2 ⟨key_of ?_, key_of ?_⟩
  · rw [ha, bytes_take, bytes_drop, to_slice_val, hw, h]; exact cut_take _ (by decide)
  · rw [hb, bytes_take, bytes_drop, to_slice_val, hw, h]
    exact (congrArg (List.take 32) (cut_drop _ 0 32 32)).trans (List.take_of_length_le (by simp))
theorem key_id_row (hr : IsLine row ℓ) (k : Array U8 32#usize) (sid : Slice U8) {s : Dig}
    (h : bytes sid.val = s.bytes) {a b : U16} {i j : Party (G φ κ)} (ha : IsParty a i) (hb : IsParty b j) :
    share.key_id row k sid a b ⦃ r => dig r = keyIdAt O (key k) s i j ⦄ := by
  have := big; have l1 := of_bytes h; have := hr.sizes
  unfold share.key_id
  simp only [lift, bind_tc_ok]
  refine spec_bind (h_frame "id" hr _ (by decide) (by decide)) fun f ⟨a0, l0⟩ => ?_
  refine spec_bind (part_frame a0 _ (by simp at l1; omega)) fun f ⟨a1, _⟩ => ?_
  refine spec_bind (public_frame hX a1 _) fun lab hl => ?_
  have el : dig lab = hk O (.id s) := dig_of (by rw [hl, h]; rfl)
  simp only [Array.to_slice_mut, uncurry_apply_pair]
  refine spec_bind (pair_number_parties (φ := φ) (κ := κ) ha hb (by omega)) fun n hn => ?_
  have small : n.val < 2 ^ 31 := by
    have h1 : i.val < ℓ.n := i.isLt
    have h2 : j.val < ℓ.n := j.isLt
    rw [hn, pairNumber, number, number]; omega
  refine spec_bind (hX.f k frame.ID n 1#usize lab (by simp; omega) (by simp)) fun w hw => ?_
  obtain ⟨x, hx, ex⟩ : ∃ x, w.val = [x] ∧ fixed 136 x.val = φ.F (key k) 1 n.val (dig lab) := by
    rw [show frame.ID.val = 1 by unfold frame.ID; rfl] at hw
    simpa [List.map_eq_singleton_iff] using hw
  have lw : 0 < w.val.length := by simp [hx]
  step as ⟨y, hy⟩
  obtain rfl : y = x := by simp [hy, hx]
  step as ⟨s2, h1, h2⟩
  step as ⟨s3, h3⟩
  refine dig_of ?_
  rw [h3, Array.from_slice_val _ _ h2, h1, keyIdAt, ← el, ← hn, List.slice_zero_j, bytes_take]
  show _ = B.bytes (Block.cut (φ.F (key k) 1 n.val (dig lab)) 0 64)
  rw [← ex, to_slice_val, ← bytes_fixed y.val y.property]
  exact block_take _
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
    (secret : Slice U8) (h : secret.val.length ≤ 32 * (G φ κ).width) (hℓ : ℓ ∈ lines) :
    share.close_box s gid a secret ⦃ r => let mac : Dig := hk O (.mac (key s) (dig gid) (number i) (bytes secret.val))
      bytes r.val = boxBytes (xorBytes (bytes secret.val) (hk O (.box (key s) mac)).bytes, mac) ⦄ := by
  have := big; have := width_le (φ := φ) (κ := κ) hℓ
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
    (boxed : Slice U8) {b : Box} (h : bytes boxed.val = boxBytes b) (hl : b.1.length ≤ 32 * (G φ κ).width) (hℓ : ℓ ∈ lines) :
    share.open_box s gid a boxed ⦃ r => Matches r (run O () (unbox (key s) (dig gid) (number i) b)) .nobody fun x y => bytes x.val = y ⦄ := by
  have := big; have := width_le (φ := φ) (κ := κ) hℓ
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

/-! ## The share of a signer set -/
theorem forall₂_get {α β : Type} [Inhabited α] {R : α → β → Prop} {l : List α} {x : List β} (h : List.Forall₂ R l x) {k : ℕ}
    (hk : k < x.length) : R l[k]! x[k] := by
  rw [getElem!_pos l k (h.length_eq ▸ hk)]; exact (List.forall₂_iff_get.1 h).2 k _ hk
theorem add_pieces_spec (hr : IsLine row ℓ) {a s : U16} {i : Party (G φ κ)} {S : SignerSet (G φ κ)} (ha : IsParty a i) (hs : IsSet s S.1)
    (hi : i ∈ S.1) (sets : Slice U16) (pieces : Slice arith.Pair) {E : PieceSet (G φ κ) → Pair} (h1 : ArePieces sets.val (held i))
    (h2 : List.Forall₂ (fun e C => IsPair (2 ^ 21) e (E C)) pieces.val (held i)) (z : arith.Pair) (hz : IsPair 0 z 0) :
    share.add_pieces row a s sets pieces z ⦃ r => IsPair (2 ^ 29) r (shareOf E i S) ⦄ := by
  have l1 := h1.length; have l2 := h2.length_eq
  have l6 := held_le_six (G := G φ κ) hr.sizes.2.2 i
  unfold share.add_pieces share.add_pieces_loop
  refine index_loop _ (fun m (n : arith.Pair) => IsPair (m * (24 * 2 ^ 21)) n
    (((held i).take m).map fun C => (G φ κ).weight i S.1 C.1 • scaled (E C)).sum) _ _ _ _ (by simp) (by simpa using hz) ?_ ?_
  · intro m it it' n hm e hn
    have hm : m.val < (held i).length := by simpa [l1] using hm
    unfold share.add_pieces_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (slice_index sets m (by omega)) fun c hc => spec_bind (weight_row hr ha hs (hc ▸ h1.get hm) hi) fun w hw =>
      spec_bind (slice_index pieces m (by omega)) fun y hy => ?_
    have w6 : (G φ κ).weight i S.1 (held i)[m.val].1 ≤ 6 := by
      show (if _ then _ else _) ≤ 6
      split <;> omega
    have ew : |w.val|.toNat = (G φ κ).weight i S.1 (held i)[m.val].1 := by rw [hw, Nat.abs_cast, Int.toNat_natCast]
    refine spec_bind (add_scaled_spec w y n (hy ▸ forall₂_get h2 hm) hn (by rw [ew]; nlinarith) (by rw [hw, Nat.abs_cast]; omega)) fun r h => ?_
    refine (spec_ok _).2 ⟨r, rfl, ?_⟩
    rw [List.take_succ_eq_append_getElem hm, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, ← natCast_zsmul, ← hw]
    exact h.mono (by rw [ew]; nlinarith)
  · intro it it' n e hn
    unfold share.add_pieces_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨n, rfl, ?_⟩
    rw [shareOf, sum_held i _ fun C hC => by
      show (if _ then _ else _) • _ = _
      split
      · exact absurd hC (Finset.mem_sdiff.1 (Finset.mem_of_min ‹_›)).2
      · exact zero_smul _ _, ← List.take_length (l := held i), ← l1]
    exact IsPair.mono (by simpa using hn) (by omega)
variable {x : share.Share} {a : Held (G φ κ)}
theorem scaled_raw (hr : IsLine row ℓ) (hi : IsParty x.i a.i) (h1 : ArePieces x.held.val (held a.i))
    (h2 : List.Forall₂ (fun e C => IsPair (2 ^ 21) e (a.E C)) x.pieces.val (held a.i)) {S : SignerSet (G φ κ)} {s : U16} (hs : IsSet s S.1)
    (hS : a.i ∈ S.1) : share.Share.scaled x row s ⦃ y => IsPair (2 ^ 29) y (shareOf a.E a.i S) ⦄ := by
  unfold share.Share.scaled
  exact spec_bind (zero_pair hr.level) fun z hz => spec_bind (add_pieces_spec hr hi hs hS _ _ (by simpa using h1) (by simpa using h2) z hz)
    fun r h => (spec_ok _).2 h
theorem getD_head_mem {α : Type} : ∀ (l : List α), l ≠ [] → ∀ (j : ℕ) (d : α), l.getD j (l.headD d) ∈ l
  | [], h, _, _ => absurd rfl h
  | a :: l, _, j, d => by
    rw [List.getD_eq_getElem?_getD]; cases e : (a :: l)[j]? with
    | none => exact List.mem_cons_self ..
    | some x => exact List.mem_of_getElem? e
theorem place_nb (hℓ : ℓ ∈ lines) (j : ℕ) : (ℓ.place j).nb ≤ 9 := by
  obtain ⟨-, -, -, -, -, -, h1, -, hP⟩ := line_facts ℓ hℓ
  exact (hP _ (getD_head_mem _ (List.ne_nil_of_length_pos (by omega)) j _)).2
set_option maxRecDepth 4000 in
theorem scaled_spec (hr : IsLine row ℓ) (h : IsShare x a) {S : SignerSet (G φ κ)} {s : U16} (hs : IsSet s S.1) (hS : a.i ∈ S.1) :
    share.Share.scaled x row s ⦃ y => IsPair 512 y (shareOf a.E a.i S) ⦄ := by
  have k := h.short S hS
  dsimp only [G, Open.setting, Open.checkAt] at k
  exact spec_mono (scaled_raw hr h.i h.held h.pieces hs hS) fun _ hy => (isPair_of_both hy (keyCheck_small k)).mono
    (Nat.pow_le_pow_right (by decide) (place_nb hr.mem _))

end Rime.Tie.OpenTie
