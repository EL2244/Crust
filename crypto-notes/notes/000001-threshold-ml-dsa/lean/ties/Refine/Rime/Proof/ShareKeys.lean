import Refine.Rime.Proof.Piece
/-! # share.rs: boxes, keys and their identifiers, and the share of a signer set -/
noncomputable section
namespace Rime.Tie
variable [Form]
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime Rime.Encoding Sess
open Common hiding fixed
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {O : Oracles φ κ} {row : params.Row}

instance blankPair : Inhabited arith.Pair := ⟨⟨alloc.vec.Vec.new _, alloc.vec.Vec.new _⟩⟩
theorem part_flatMap {m : ℕ} (l : List (B m)) {k : ℕ} (hk : k < l.length) : ((l.flatMap B.bytes).drop (m * k)).take m = l[k].bytes := by
  rw [drop_flatMap, List.drop_eq_getElem_cons hk, List.flatMap_cons, List.take_left' (length_B _)]
theorem slice_part (b : Slice U8) (s e : Usize) (h : s.val ≤ e.val) (h' : e.val ≤ b.val.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) b ⟨s, e⟩
      ⦃ r => bytes r.val = ((bytes b.val).drop s.val).take (e.val - s.val) ⦄ := by
  step as ⟨r, h1, h2⟩
  rw [h1, List.slice, bytes_take, bytes_drop]
theorem mac_of_spec (boxed : Slice U8) (h : 64 ≤ boxed.val.length) :
    share.mac_of boxed ⦃ r => r.val = boxed.val.drop (boxed.val.length - 64) ⦄ := by
  unfold share.mac_of
  step as ⟨s, back, hs, hback⟩
  step as ⟨j, hj⟩
  step as ⟨s1, h1, h1'⟩
  have l : s1.val.length = 64 := by scalar_tac
  step as ⟨s2, h2⟩
  rw [hback, h2, Array.from_slice_val _ _ l, h1, show j.val = boxed.val.length - 64 by scalar_tac]
theorem block_take (x : Block) : (B.bytes x).take 64 = B.bytes (Block.cut x 0 64) :=
  List.ext_getElem (by simp) fun m m1 m2 => by
    have : m < 64 := by simpa using m2
    simp only [B.bytes, List.getElem_take, List.getElem_ofFn, Block.cut]
    exact congrArg x (Fin.ext (by simp; omega))
theorem width_le (h : ρ ∈ served) : (G φ κ).width ≤ 64 := by
  have := masked_bounds ρ h
  have := pieceSets_le (G := G φ κ) this.2.2
  show ρ.n + (pieceSets (G φ κ)).length ≤ 64
  omega

section
variable [X : rime.Ext] (hX : Computes φ O)
include hX
theorem root_keys_row (hr : IsRow row ρ) (root : Slice U8) {r : Key} (h : bytes root.val = r.bytes) :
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
theorem key_id_row (hr : IsRow row ρ) (k : Array U8 32#usize) (sid : Slice U8) {s : Dig}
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
    have h1 : i.val < ρ.n := i.isLt
    have h2 : j.val < ρ.n := j.isLt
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
    (secret : Slice U8) (h : secret.val.length ≤ 32 * (G φ κ).width) (hρ : ρ ∈ served) :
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
    (boxed : Slice U8) {b : Box} (h : bytes boxed.val = boxBytes b) (hl : b.1.length ≤ 32 * (G φ κ).width) (hρ : ρ ∈ served) :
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

/-! ## The share of a signer set -/
theorem isPair_of_both {b c : ℕ} {x : arith.Pair} {y : Pair} (h : IsPair c x y) (hb : Both b y) : IsPair b x y := by
  obtain ⟨⟨l1, l2⟩, rfl, -⟩ := h
  refine ⟨⟨l1, l2⟩, rfl, in_of_abs fun i hi => ?_, in_of_abs fun i hi => ?_⟩
  · have := hb.1 ⟨i, by omega⟩
    rw [Int.abs_eq_natAbs]; exact_mod_cast this
  · have := hb.2 ⟨i, by omega⟩
    rw [Int.abs_eq_natAbs]; exact_mod_cast this
theorem forall₂_get {α β : Type} [Inhabited α] {R : α → β → Prop} {l : List α} {x : List β} (h : List.Forall₂ R l x) {k : ℕ}
    (hk : k < x.length) : R l[k]! x[k] := by
  rw [getElem!_pos l k (h.length_eq ▸ hk)]; exact (List.forall₂_iff_get.1 h).2 k _ hk
theorem add_pieces_spec (hr : IsRow row ρ) {a s : U16} {i : Party (G φ κ)} {S : SignerSet (G φ κ)} (ha : IsParty a i) (hs : IsSet s S.1)
    (hi : i ∈ S.1) (sets : Slice U16) (pieces : Slice arith.Pair) {E : PieceSet (G φ κ) → Pair} (h1 : ArePieces sets.val (held i))
    (h2 : List.Forall₂ (fun e C => IsPair (2 ^ 21) e (E C)) pieces.val (held i)) (z : arith.Pair) (hz : IsPair 0 z 0) :
    share.add_pieces row a s sets pieces z ⦃ r => IsPair (2 ^ 29) r (shareOf E i S) ⦄ := by
  have l1 := h1.length; have l2 := h2.length_eq
  have l6 := held_le_six (G := G φ κ) hr.sizes.2.2 i
  obtain ⟨-, -, -, -, hL, -⟩ := masked_facts ρ hr.mem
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
      split
      exacts [(Nat.div_le_self ..).trans hL, by omega]
    have ew : |w.val|.toNat = (G φ κ).weight i S.1 (held i)[m.val].1 := by rw [hw, Nat.abs_cast, Int.toNat_natCast]
    refine spec_bind (add_scaled_spec w y n (hy ▸ forall₂_get h2 hm) hn (by rw [ew]; nlinarith) (by rw [hw, Nat.abs_cast]; omega)) fun r h => ?_
    refine (spec_ok _).2 ⟨r, rfl, ?_⟩
    rw [List.take_succ_eq_append_getElem hm, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, ← natCast_zsmul, ← hw]
    exact h.mono (by rw [ew]; nlinarith)
  · intro it it' n e hn
    unfold share.add_pieces_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨n, rfl, ?_⟩
    rw [shareOf, sum_held i _ fun C hC => by simp [hC], ← List.take_length (l := held i), ← l1]
    exact IsPair.mono (by simpa using hn) (by omega)
variable {x : share.Share} {a : Held (G φ κ)}
theorem scaled_raw (hr : IsRow row ρ) (hi : IsParty x.i a.i) (h1 : ArePieces x.held.val (held a.i))
    (h2 : List.Forall₂ (fun e C => IsPair (2 ^ 21) e (a.E C)) x.pieces.val (held a.i)) {S : SignerSet (G φ κ)} {s : U16} (hs : IsSet s S.1)
    (hS : a.i ∈ S.1) : share.Share.scaled x row s ⦃ y => IsPair (2 ^ 29) y (shareOf a.E a.i S) ⦄ := by
  unfold share.Share.scaled
  exact spec_bind (zero_pair hr.level) fun z hz => spec_bind (add_pieces_spec hr hi hs hS _ _ (by simpa using h1) (by simpa using h2) z hz)
    fun r h => (spec_ok _).2 h
theorem rest_of_scaled {P : arith.Pair → Prop} {s : U16} (he : x.estimates.val = []) (h : share.Share.scaled x row s ⦃ P ⦄) :
    share.Share.rest x row s ⦃ P ⦄ := by
  unfold share.Share.rest
  refine spec_bind h fun y hy => ?_
  step as ⟨b, hb⟩
  rw [if_pos (by simp [hb, he])]; exact (spec_ok _).2 hy
theorem scaled_spec (hr : IsRow row ρ) (h : IsShare x a) {S : SignerSet (G φ κ)} {s : U16} (hs : IsSet s S.1) (hS : a.i ∈ S.1) :
    share.Share.scaled x row s ⦃ y => IsPair 512 y (shareOf a.E a.i S) ⦄ :=
  spec_mono (scaled_raw hr h.i h.held h.pieces hs hS) fun _ hy => (isPair_of_both hy (keyCheck_small (h.short S hS))).mono
    (Nat.pow_le_pow_right (by decide) (masked_facts ρ hr.mem).2.2.2.2.2.2)
theorem place_of_pairs (pairs : Slice (U16 × Array U8 32#usize)) (j : U16) :
    share.place_of pairs j ⦃ r => r.val = (pairs.val.map (·.1.val)).idxOf j.val ⦄ := by
  unfold share.place_of share.place_of_loop
  refine index_loop _ (fun k (f : Usize) => f.val = if j.val ∈ (pairs.val.map (·.1.val)).take k then
    ((pairs.val.map (·.1.val)).take k).idxOf j.val else pairs.val.length) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' f hi e hf
    have hi : i.val < pairs.val.length := by simpa using hi
    unfold share.place_of_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    rw [List.take_succ_eq_append_getElem (by simpa using hi), List.getElem_map]
    by_cases c : j.val ∈ (pairs.val.map (·.1.val)).take i.val
    · rw [if_pos c] at hf
      have := List.idxOf_lt_length_of_mem c
      rw [if_neg fun u => by rw [u] at hf; simp at hf this; omega]
      exact (spec_ok _).2 ⟨_, rfl, by rw [hf, if_pos (List.mem_append_left _ c), List.idxOf_append, if_pos c]⟩
    · rw [if_neg c] at hf
      rw [if_pos (UScalar.eq_of_val_eq (by simpa using hf))]
      step as ⟨y, z, hy⟩
      rw [← hy]
      split
      · rename_i k
        exact (spec_ok _).2 ⟨_, rfl, by rw [k, if_pos (by simp), List.idxOf_append, if_neg c, List.idxOf_cons_self]; simp; omega⟩
      · rename_i k
        exact (spec_ok _).2 ⟨_, rfl, by
          rw [hf, if_neg (by rw [List.mem_append, List.mem_singleton]; exact fun u => u.elim c fun u => k (UScalar.eq_of_val_eq u.symm))]⟩
  · intro it it' f e hf
    unfold share.place_of_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [List.take_of_length_le (by simp)] at hf
    rw [hf]; split
    · rfl
    · rw [List.idxOf_eq_length ‹_›, List.length_map]
theorem pair_spec (h : IsShare x a) {j : Party (G φ κ)} {b : U16} (hb : IsParty b j) (hj : j ≠ a.i) :
    share.Share.pair x b ⦃ k => key k = a.pairKeys j ⦄ := by
  have e : x.pairs.val.map (·.1.val) = (others a.i).map number := by simpa [Function.comp_def] using congrArg (List.map Prod.fst) h.pairs
  have hm := (mem_others a.i j).2 hj
  have hk := List.idxOf_lt_length_of_mem hm
  have hl : x.pairs.val.length = (others a.i).length := by simpa using congrArg List.length e
  unfold share.Share.pair
  refine spec_bind (place_of_pairs _ b) fun m em => ?_
  have em : m.val = (others a.i).idxOf j := by
    rw [em, deref_val, e, hb]
    exact idxOf_of_get ((others_nodup _).map fun _ _ u => Fin.ext (by simpa [number] using u)) (by simp [hk, number])
  step as ⟨y, z, hy⟩
  have := congrArg (·[m.val]?) h.pairs
  simp only [List.getElem?_map, List.getElem?_eq_getElem (show m.val < x.pairs.val.length by omega), ← hy] at this
  rw [em, List.getElem?_idxOf hm] at this
  exact congrArg Prod.snd (Option.some.inj this)
end Rime.Tie
