import Refine.RimeSeeded.Proof.Piece
import Refine.RimeSeeded.Proof.Boxes
import Refine.Rime.Proof.Share
import Refine.Rime.Proof.KeygenLoops
/-! # share.rs and estimate.rs: keys from seeds, and the held pieces -/
noncomputable section
namespace Rime.Tie.Seeded
attribute [local instance] flagsForm
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime Sess
open Common hiding fixed
open Rime.Encoding hiding entryBytes publicBytes
variable {φ : Fns} {ρ : Estimates.Row} {κ : Tie.Caps ρ.n} {O : Oracles (ρ := ρ.toRow) φ κ} {row : params.Row}

theorem require_least {f : U16} {Q : Party (G φ κ) → Prop} (hf : f.val = leastNo Q) :
    transcript.require f ⦃ r => (unnamed (parties _) Q).elim (r = .Ok ()) fun w => ∃ e, r = .Err e ∧ why e = w ⦄ := by
  unfold transcript.require
  rw [unnamed_least, ← hf]
  split_ifs <;> first | exact (spec_ok _).2 rfl | exact (spec_ok _).2 ⟨_, rfl, rfl⟩ | (exfalso; scalar_tac)

theorem pair_spec {x : share.Share} {a : Held (G φ κ)}
    (h : x.pairs.val.map (fun y => (y.1.val, key y.2)) = (others a.i).map fun j => (number j, a.pairKeys j)) {j : Party (G φ κ)} {b : U16} (hb : IsParty b j) (hj : j ≠ a.i) :
    share.Share.pair x b ⦃ k => key k = a.pairKeys j ⦄ := by
  have e : x.pairs.val.map (·.1.val) = (others a.i).map number := by simpa [Function.comp_def] using congrArg (List.map Prod.fst) h
  have hm := (mem_others a.i j).2 hj
  have hk := List.idxOf_lt_length_of_mem hm
  have hl : x.pairs.val.length = (others a.i).length := by simpa using congrArg List.length e
  unfold share.Share.pair
  refine spec_bind (place_of_pairs _ b) fun m em => ?_
  have em : m.val = (others a.i).idxOf j := by
    rw [em, deref_val, e, hb]
    exact idxOf_of_get ((others_nodup _).map fun _ _ u => Fin.ext (by simpa [number] using u)) (by simp [hk, number])
  step as ⟨y, z, hy⟩
  have := congrArg (·[m.val]?) h
  simp only [List.getElem?_map, List.getElem?_eq_getElem (show m.val < x.pairs.val.length by omega), ← hy] at this
  rw [em, List.getElem?_idxOf hm] at this
  exact congrArg Prod.snd (Option.some.inj this)
theorem flatMap_filter' {ι β : Type} (p : ι → Prop) [DecidablePred p] (f : ι → β) : ∀ L : List ι,
    (L.flatMap fun j => if p j then [f j] else []) = (L.filter (p ·)).map f
  | [] => rfl
  | a :: L => by by_cases c : p a <;> simp [List.filter_cons, c, flatMap_filter' p f L]
theorem seed_part {ι : Type} {L : List ι} {f : ι → Key} {s : Bytes} {k : ℕ} (hk : k < L.length) (hs : s = ((flat (L.map f)).drop (32 * k)).take 32) :
    s = (f L[k]).bytes := by
  rw [hs, flat, part_flatMap _ (by simpa using hk), List.getElem_map]
theorem map_seedAt {i : Party (G φ κ)} {l : List Key} (hl : l.length = (held i).length) : (held i).map (seedAt i l) = l :=
  List.ext_getElem (by simp [hl]) fun k h1 h2 => by
    have hk : k < (held i).length := by simpa using h1
    rw [List.getElem_map, seedAt, if_neg ((mem_held i _).1 (List.getElem_mem hk)), (held_nodup i).idxOf_getElem, List.getD_eq_getElem _ _ h2]
theorem common_row (hr : IsRow row ρ) {a b : U16} {i j : Party (G φ κ)} (ha : IsParty a i) (hb : IsParty b j) :
    sets.common row.t row.n a b ⦃ r => ArePieces r.val (common i j) ⦄ := by
  unfold sets.common
  exact spec_bind (held_row hr ha) fun v hv => without_model (by simpa using hv) hb
theorem common_le (h : ρ ∈ Estimates.rows) (i j : Party (G φ κ)) : (common i j).length ≤ 84 := (List.length_filter_le ..).trans (held_le h i)
theorem seeds_of_spec (hρ : ρ ∈ Estimates.rows) {x : share.Share} {i : Party (G φ κ)} {f : PieceSet (G φ κ) → Key} (h1 : ArePieces x.held.val (held i))
    (h2 : bytes x.seeds.val = flat ((held i).map f)) (list : Slice U16) {L : List (PieceSet (G φ κ))} (hl : ArePieces list.val L)
    (sub : ∀ C ∈ L, C ∈ held i) (hL : L.length ≤ 84) : share.seeds_of x list ⦃ r => bytes r.val = flat (L.map f) ⦄ := by
  have := big; have l1 := hl.length; have := held_le hρ i
  have ls := of_bytes h2
  rw [flat_length, List.length_map] at ls
  unfold share.seeds_of share.seeds_of_loop
  step as ⟨n, hn⟩
  simp only [wipe.Wiped.new, bind_tc_ok]
  refine spec_mono (Keygen.grow_loop stepsSize (fun y : alloc.vec.Vec U8 => bytes y.val) L (fun C => (f C).bytes) _ _ _ _ (by simp [l1]) ?_ ?_) fun r hr => ?_
  · intro m it it' y k hk e1 e hy
    obtain rfl : k = m.val := by simpa using e1.symm
    unfold share.seeds_of_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (slice_index list m (by omega)) fun c hc => spec_bind (index_spec _ c) fun t ht => ?_
    rw [deref_val, h1.idxOf (hc ▸ hl.get hk)] at ht
    have lt := List.idxOf_lt_length_of_mem (sub _ (List.getElem_mem hk))
    step as ⟨t1, ht1⟩
    step as ⟨t2, ht2⟩
    step as ⟨t3, ht3⟩
    step as ⟨s, s1, s2⟩
    have es : bytes s.val = (f L[m.val]).bytes := by
      have := seed_part (f := f) lt (s := bytes s.val) (by rw [s1, List.slice, bytes_take, bytes_drop, h2, ht3, ht2, ht1, ht, Nat.add_sub_cancel_left])
      rwa [List.getElem_idxOf] at this
    have hf : (L.flatMap fun C => (f C).bytes).length = 32 * L.length := by rw [← List.flatMap_map (g := B.bytes), ← flat, flat_length, List.length_map]
    refine spec_bind (extend_spec _ _ (by simp [alloc.vec.Vec.with_capacity, hf] at hy s2 ⊢; omega)) fun z hz =>
      (spec_ok _).2 ⟨z, rfl, by rw [hz, bytes_append, es]⟩
  · intro it it' y e
    unfold share.seeds_of_loop.body
    simp [e]
  · rw [hr, flat, List.flatMap_map]; rfl
theorem setNo_pair {a b : U16} {i j : Fin ρ.n} (ha : IsParty a i) (hb : IsParty b j) (u v : U16) (hu : u.val = 2 ^ (a.val - 1)) (hv : v.val = 2 ^ (b.val - 1)) :
    (u ||| v).val = setNo ({i, j} : Finset (Fin ρ.n)) := Nat.eq_of_testBit_eq fun k => by
  have ha : a.val = i.val + 1 := ha
  have hb : b.val = j.val + 1 := hb
  rw [UScalar.val_or, Nat.testBit_or, hu, hv, ha, hb, Nat.add_sub_cancel, Nat.add_sub_cancel, Bool.eq_iff_iff, testBit_setNo, Bool.or_eq_true,
    Nat.testBit_two_pow, Nat.testBit_two_pow, decide_eq_true_eq, decide_eq_true_eq]
  exact ⟨fun h => h.elim (fun e => ⟨e ▸ i.isLt, by simp [← e]⟩) fun e => ⟨e ▸ j.isLt, by simp [← e]⟩,
    fun ⟨_, h⟩ => by simpa [Fin.ext_iff, eq_comm] using h⟩

variable {p : Description (G φ κ)} {g : group.Group} {gid : Dig} {P : Public (G φ κ)} (h : HoldsKey O p g gid P)
  {a b c : U16} {i j : Party (G φ κ)} {C : PieceSet (G φ κ)}
section
include h
theorem HoldsKey.sid : dig g.sid = P.sid := h.group.sid
theorem group_image (hc : IsSet c C.1) : group.Group.image g c ⦃ s => IsVq 6 s.val (P.img C) ⦄ := by
  have hk := List.idxOf_lt_length_of_mem (mem_pieceSets C)
  have hl := h.group.images.length_eq
  unfold group.Group.image
  refine spec_bind (pieces_row (φ := φ) (κ := κ) h.group.row) fun v hv => spec_bind (index_spec _ c) fun m hm => ?_
  rw [deref_val, hv.idxOf hc] at hm
  refine spec_bind (vec_index _ m (by omega)) fun x hx => (spec_ok _).2 ?_
  have := forall₂_get h.group.images hk
  rwa [List.getElem_idxOf, ← hm, ← hx, ← deref_val] at this
theorem image_listed_spec {e : arith.Pair} {E : Pair} (he : IsPair 256 e E) (hc : IsSet c C.1) :
    share.image_listed g e c ⦃ r => r = true ↔ Common.image (O.matrix P.rho) E = P.img C ⦄ := by
  unfold share.image_listed
  refine spec_bind (image_spec _ h.group.a e he (by decide)) fun w hw => spec_bind (group_image h hc) fun s hs =>
    spec_mono (equal_spec _ s (by simp [hw.1, hs.1])) fun r hr => ?_
  rw [hr, decide_eq_true_eq]
  exact Iff.trans (by simp) (isVq_eq hw hs)
omit h in
theorem held_dealer (ha : C ∈ held i) (hc : IsSet c C.1) :
    ∃ j, (∀ k, dealer C = some k ↔ k = j) ∧ sets.dealer c ⦃ r => IsParty r j ⦄ := by
  obtain ⟨j, hj, -⟩ := dealer_le ((mem_held i C).1 ha)
  exact ⟨j, fun k => by rw [hj, Option.some.injEq, eq_comm], dealer_model hc hj⟩
theorem wrong_image_spec (sets : Slice U16) (pieces : Slice arith.Pair) {E : PieceSet (G φ κ) → Pair} (h1 : ArePieces sets.val (held i))
    (h2 : List.Forall₂ (fun e C => IsPair 256 e (E C)) pieces.val (held i)) : share.wrong_image g sets pieces ⦃ r => r.val =
      leastNo fun k => ∃ C ∈ held i, dealer C = some k ∧ Common.image (O.matrix P.rho) (E C) ≠ P.img C ⦄ := by
  have l1 := h1.length; have l2 := h2.length_eq
  unfold share.wrong_image share.wrong_image_loop
  refine index_loop _ (fun m (f : U16) => f.val = leastNo (Failing (held i) (dealer · = some ·)
    (fun C => Common.image (O.matrix P.rho) (E C) ≠ P.img C) m)) _ _ _ _ (by simp) (failing_zero ..) ?_ ?_
  · intro m it it' f hm e hf
    have hm : m.val < (held i).length := by simpa [l1] using hm
    unfold share.wrong_image_loop.body
    simp only [e, bind_tc_ok]
    obtain ⟨j, hj, hd⟩ := held_dealer (List.getElem_mem hm) (h1.get hm)
    refine spec_bind (slice_index pieces m (by omega)) fun y hy => spec_bind (slice_index sets m (by omega)) fun c hc =>
      spec_bind (image_listed_spec h (hy ▸ forall₂_get h2 hm) (hc ▸ h1.get hm)) fun b hb => ?_
    split
    · exact (spec_ok _).2 ⟨_, rfl, by rw [failing_good hm hj (not_not.2 (hb.1 ‹_›)), hf]⟩
    · refine spec_bind (slice_index sets m (by omega)) fun c' hc' => spec_bind (hc' ▸ hd) fun d hd' =>
        spec_bind (least_party hf hd') fun r hr => (spec_ok _).2 ⟨_, rfl, by rw [failing_bad hm hj (mt hb.2 ‹_›), hr]⟩
  · intro it it' f e hf
    unfold share.wrong_image_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [failing_all _ _ (by simpa using l1)] at hf⟩
theorem group_seed_id (hc : IsSet c C.1) : group.Group.seed_id g c ⦃ s => ∃ x ∈ P.id C, bytes s.val = x.bytes ⦄ := by
  have hr := h.group.row; have := hr.sizes; have := big
  obtain ⟨j, hj⟩ := dealer_some (G := G φ κ) (by show 1 ≤ ρ.t; omega) hr.sizes.2.1 C
  have mem : C ∈ dealtBy j := by simp [dealtBy, hj, mem_pieceSets]
  have lt := List.idxOf_lt_length_of_mem mem
  have := dealt_le hr.mem j
  have hl : g.ids.val.length = ρ.n := by simpa [owned] using congrArg List.length h.ids
  have jn : j.val < ρ.n := j.isLt
  have li : (P.ids j).length = (dealtBy j).length := h.listed j
  unfold group.Group.seed_id
  refine spec_bind (dealer_model hc hj) fun d hd => spec_bind (dealt_row hr hd) fun v hv => spec_bind (index_spec _ c) fun t ht => ?_
  rw [deref_val, hv.idxOf hc] at ht
  have hd : d.val = j.val + 1 := hd
  simp only [lift, bind_tc_ok]
  step as ⟨t1, ht1⟩
  step as ⟨m, hm⟩
  have em : m.val = j.val := by rw [hm, from16]; omega
  refine spec_bind (vec_index _ m (by omega)) fun x hx => ?_
  have ex : bytes x.val = digs (P.ids j) := by
    rw [hx, ← owned_get, h.ids, em, getElem!_pos _ _ (by simpa using jn)]; simp [parties]
  have lx := of_bytes ex
  rw [digs_length] at lx
  step as ⟨t2, ht2⟩
  step as ⟨s, s1, s2⟩
  refine ⟨(P.ids j)[(dealtBy j).idxOf C], by simp [Estimates.Repair.Public.id, hj], ?_⟩
  rw [s1, List.slice, bytes_take, bytes_drop, ex, ht2, ht1, ht, Nat.add_sub_cancel_left]
  exact part_flatMap _ (by omega)
end
variable [X : rime.Ext] (hX : Computes φ O)
include hX h
theorem seed_listed_spec (s : Slice U8) {k : Key} (hs : bytes s.val = k.bytes) (hc : IsSet c C.1) :
    share.seed_listed g s c ⦃ r => r = true ↔ P.id C = some (hk O (.pieceKey k P.sid C)).2 ⦄ := by
  unfold share.seed_listed
  simp only [lift, bind_tc_ok]
  refine spec_bind (seed_id_spec hX h.group.row s _ hs (d := P.sid) (by rw [to_slice_val, ← dig_bytes, h.sid]) hc) fun x hx =>
    spec_bind (group_seed_id h hc) fun t ⟨y, hy, ht⟩ => spec_mono (same_spec _ t) fun r hr => ?_
  rw [hr, decide_eq_true_eq, ← Rust.bytes_inj, to_slice_val, ← dig_bytes, hx, ht, inj_B, hy, Option.some.injEq, eq_comm]
theorem unlisted_seed_spec (sets : Slice U16) (seeds : Slice U8) {l : List Key} (h1 : ArePieces sets.val (held i))
    (hs : bytes seeds.val = flat ((held i).map (seedAt i l))) : share.unlisted_seed g sets seeds ⦃ r =>
      r.val = leastNo fun k => ∃ C ∈ held i, dealer C = some k ∧ ¬ SeedListed O P i l C ⦄ := by
  have := big; have l1 := h1.length
  have l6 := held_le h.group.row.mem i
  have ls := of_bytes hs
  rw [flat_length, List.length_map] at ls
  unfold share.unlisted_seed share.unlisted_seed_loop
  refine index_loop _ (fun m (f : U16) => f.val = leastNo (Failing (held i) (dealer · = some ·) (¬ SeedListed O P i l ·) m)) _ _ _ _ (by simp)
    (failing_zero ..) ?_ ?_
  · intro m it it' f hm e hf
    have hm : m.val < (held i).length := by simpa [l1] using hm
    obtain ⟨j, hj, hd⟩ := held_dealer (List.getElem_mem hm) (h1.get hm)
    unfold share.unlisted_seed_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨t1, ht1⟩
    step as ⟨t2, ht2⟩
    step as ⟨t3, ht3⟩
    refine spec_bind (slice_part seeds t1 t3 (by omega) (by omega)) fun s hs' => spec_bind (slice_index sets m (by omega)) fun c hc => ?_
    refine spec_bind (seed_listed_spec h hX s (seed_part hm (by rw [hs', hs, ht3, ht2, ht1, Nat.add_sub_cancel_left])) (hc ▸ h1.get hm)) fun b hb => ?_
    split
    · exact (spec_ok _).2 ⟨_, rfl, by rw [failing_good hm hj (not_not.2 (hb.1 ‹_›)), hf]⟩
    · refine spec_bind (slice_index sets m (by omega)) fun c' hc' => spec_bind (hc' ▸ hd) fun d hd' =>
        spec_bind (least_party hf hd') fun r hr => (spec_ok _).2 ⟨_, rfl, by rw [failing_bad hm hj (mt hb.2 ‹_›), hr]⟩
  · intro it it' f e hf
    unfold share.unlisted_seed_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [failing_all _ _ (by simpa using l1)] at hf⟩
theorem pair_key_spec {x : share.Share} {l : List Key} (ha : IsParty x.i i) (h1 : ArePieces x.held.val (held i))
    (h2 : bytes x.seeds.val = flat ((held i).map (seedAt i l))) (hb : IsParty b j) :
    estimate.pair_key g x b ⦃ k => key k = keyAt O P i l j ⦄ := by
  have hr := h.group.row; have := hr.sizes; have := big
  have lc := common_le hr.mem i j
  have a1 : x.i.val = i.val + 1 := ha
  have b1 : b.val = j.val + 1 := hb
  have i1 : i.val < ρ.n := i.isLt
  have j1 : j.val < ρ.n := j.isLt
  unfold estimate.pair_key
  refine spec_bind (common_row hr ha hb) fun v hv => spec_bind (seeds_of_spec hr.mem h1 h2 _ (L := common i j)
    (by rw [deref_val]; exact hv) (fun C hC => (List.mem_filter.1 hC).1) lc) fun w hw => ?_
  have lw := of_bytes hw
  rw [flat_length, List.length_map] at lw
  simp only [lift, bind_tc_ok]
  refine spec_bind (h_frame "pair" hr _ (by decide) (by decide)) fun f ⟨a0, l0⟩ => ?_
  refine spec_bind (part_frame a0 _ (by simp; omega)) fun f ⟨a1', l1⟩ => ?_
  have shl (y : U16) (hy : y.val < 10) : (1#u16 <<< y : Result U16) ⦃ z => z.val = 2 ^ y.val ⦄ := by
    step as ⟨z, hz⟩
    rw [hz, Nat.shiftLeft_eq, one_mul]
    exact Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.pow_lt_pow_right (by norm_num) hy) (by simp [U16.size, U16.numBits]))
  step as ⟨u, hu⟩
  refine spec_bind (shl u (by omega)) fun u' hu' => ?_
  step as ⟨w', hw'⟩
  refine spec_bind (shl w' (by omega)) fun v' hv' => ?_
  refine spec_bind (word_frame a1' _ (by simp at l1; omega)) fun f ⟨a2, l2⟩ => ?_
  rw [setNo_pair ha hb u' v' (by rw [hu', hu]) (by rw [hv', hw']), to_slice_val, ← dig_bytes, h.sid] at a2
  step as ⟨n, hn⟩
  have en : n.val = (common i j).length := by rw [hn, vec_len_val, lw]; omega
  unfold estimate.pair_key_loop
  refine spec_bind (index_loop _ (fun m (y : frame.Framed) => IsFrame y ("rime/flags-65/" ++ "pair") ([P.sid.bytes, le16 (setNo {i, j})] ++
      (((common i j).take m).map (seedAt i l)).map B.bytes) ∧ y.input.val.length ≤ 200 + 40 * m)
    (fun y => IsFrame y ("rime/flags-65/" ++ "pair") ([P.sid.bytes, le16 (setNo {i, j})] ++ ((common i j).map (seedAt i l)).map B.bytes))
    _ _ _ (by simp) ⟨by simpa using a2, by simp at l1; omega⟩ ?_ ?_) fun y hy => spec_mono (secret_frame hX hy _) fun k hk' => key_of (hk'.trans rfl)
  · rintro m it it' y hm e ⟨y1, y2⟩
    unfold estimate.pair_key_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨t1, ht1⟩
    step as ⟨t2, ht2⟩
    step as ⟨t3, ht3⟩
    step as ⟨s, s1, s2⟩
    have hm : m.val < (common i j).length := by omega
    have es : bytes s.val = (seedAt i l (common i j)[m.val]).bytes :=
      seed_part hm (by rw [s1, List.slice, bytes_take, bytes_drop, hw, ht3, ht2, ht1, Nat.add_sub_cancel_left])
    refine spec_bind (part_frame y1 s (by simp at s2; omega)) fun y' ⟨z1, z2⟩ => (spec_ok _).2 ⟨_, rfl, ?_, by simp at s2; omega⟩
    rwa [List.take_succ_eq_append_getElem hm, List.map_append, List.map_append, ← List.append_assoc, List.map_singleton, List.map_singleton, ← es]
  · rintro it it' y e ⟨y1, -⟩
    unfold estimate.pair_key_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [en, List.take_length] at y1⟩
/-- What Load holds once the seeds have passed. -/
structure HasKeys (O : Oracles (ρ := ρ.toRow) φ κ) (P : Public (G φ κ)) (i : Party (G φ κ)) (l : List Key) (x : share.Share) : Prop where
  (i' : IsParty x.i i) (root : key x.key = keyAt O P i l i) (held : ArePieces x.held.val (held i))
  (pairs : x.pairs.val.map (fun y => (y.1.val, key y.2)) = (others i).map fun j => (number j, keyAt O P i l j))
  (seeds : bytes x.seeds.val = flat ((Rime.held i).map (seedAt i l))) (estimates : x.estimates.val = [])
theorem keys_spec {x : share.Share} {l : List Key} (ha : IsParty x.i i) (h1 : ArePieces x.held.val (held i))
    (h2 : bytes x.seeds.val = flat ((held i).map (seedAt i l))) (h3 : x.pairs.val = []) (h4 : x.estimates.val = []) :
    estimate.keys g x ⦃ HasKeys O P i l ⦄ := by
  have hr := h.group.row; have := hr.sizes; have := big; have hn := hr.n
  have a1 : x.i.val = i.val + 1 := ha
  unfold estimate.keys
  refine spec_bind (pair_key_spec h hX ha h1 h2 ha) fun w hw => ?_
  step as ⟨n, en⟩
  unfold estimate.keys_loop
  refine spec_bind (Keygen.grow_loop steps16 (fun y : alloc.vec.Vec (U16 × Array U8 32#usize) => y.val.map fun z => (z.1.val, key z.2)) (parties (G φ κ))
    (fun j => if j ≠ i then [(number j, keyAt O P i l j)] else []) _ _ _ _ (by simp; omega) ?_ ?_) fun v hv => (spec_ok _).2 ⟨ha, hw, h1, ?_, h2, h4⟩
  · intro m it it' y k hk e1 e hy
    have hk' : k < ρ.n := by simpa using hk
    have pm : IsParty m (parties (G φ κ))[k] := by show m.val = _; simp [parties]; simp at e1; omega
    unfold estimate.keys_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    generalize (parties (G φ κ))[k] = j at pm hy ⊢
    have pm' : m.val = j.val + 1 := pm
    by_cases c : j = i
    · rw [if_neg (by subst c; simp; scalar_tac)]
      exact (spec_ok _).2 ⟨y, rfl, by simp [c]⟩
    · have c' : j.val ≠ i.val := fun u => c (Fin.ext u)
      rw [if_pos (by simp; scalar_tac)]
      refine spec_bind (pair_key_spec h hX (x := { x with key := w, pairs := y }) ha h1 h2 pm) fun k' hk' => ?_
      have ly : y.val.length ≤ 16 := by
        have : ((parties (G φ κ)).flatMap fun j => if j ≠ i then [(number j, keyAt O P i l j)] else []).length ≤ ρ.n := by
          rw [flatMap_filter' ]; exact (List.length_map ..).le.trans ((List.length_filter_le ..).trans (by simp))
        simp only [List.length_map, h3, List.map_nil, List.length_nil] at hy; omega
      step as ⟨y', hy'⟩
      exact ⟨y', rfl, by rw [hy', List.map_append, if_pos c, List.map_singleton, hk', pm']; rfl⟩
  · intro it it' y e
    unfold estimate.keys_loop.body
    simp [e]
  · rw [hv, h3, List.map_nil, List.nil_append, flatMap_filter']; rfl
theorem keyed_spec (ha : IsParty a i) (secret : Slice U8) {l : List Key} (hs : bytes secret.val = flat l) (hl : l.length = (held i).length) :
    share.keyed g a secret ⦃ r => (unnamed (parties (G φ κ)) fun j => ∃ C ∈ held i, dealer C = some j ∧ ¬ SeedListed O P i l C).elim
      (Gives r (HasKeys O P i l)) (Refuses r) ⦄ := by
  have := big; have hr := h.group.row
  unfold share.keyed share.unkeyed
  simp only [wipe.Wiped.new, bind_tc_ok, LawfulMonad.bind_assoc]
  refine spec_bind (held_row hr ha) fun v hv => spec_bind (keys_row hr) fun n hn => ?_
  step as ⟨t, ht⟩
  step as ⟨s, s1, s2⟩
  step as ⟨w, hw⟩
  have ew : bytes w.val = flat ((held i).map (seedAt i l)) := by rw [hw, s1, ht, hn, map_seedAt hl, ← hs]; rfl
  rw [hr.seeded, bind_tc_ok, if_pos rfl]
  unfold share.seeded_keys
  refine spec_bind (unlisted_seed_spec h hX _ _ (by simpa using hv) (by simpa using ew)) fun f hf => spec_bind (require_least hf) fun r hr' => ?_
  generalize unnamed (parties (G φ κ)) _ = o at hr'
  cases o with
  | none =>
    obtain rfl : r = .Ok () := hr'
    exact try_ok _ _ (spec_bind (keys_spec h hX ha hv ew rfl rfl) fun y hy => (spec_ok _).2 ⟨_, rfl, hy⟩)
  | some z =>
    obtain ⟨e, rfl, he⟩ := hr'
    refine try_err _ _ ?_
    simp only [Sess.residual]
    exact (spec_ok _).2 ⟨e, rfl, he⟩
theorem draw_pieces_spec (sets : Slice U16) (seeds : Slice U8) {l : List Key} (h1 : ArePieces sets.val (held i))
    (hs : bytes seeds.val = flat ((held i).map (seedAt i l))) : share.draw_pieces g sets seeds ⦃ x =>
      List.Forall₂ (fun e C => IsPiece e (pieceOr O P i l C)) x.1.val (held i) ∧
      x.2.val = leastNo fun k => ∃ C ∈ held i, dealer C = some k ∧ drawnAt O P i l C = none ⦄ := by
  have := big; have l1 := h1.length
  have l6 := held_le h.group.row.mem i
  have ls := of_bytes hs
  rw [flat_length, List.length_map] at ls
  unfold share.draw_pieces share.draw_pieces_loop
  refine index_loop _ (fun m (x : alloc.vec.Vec arith.Pair × U16) =>
    List.Forall₂ (fun e C => IsPiece e (pieceOr O P i l C)) x.1.val ((held i).take m) ∧
    x.2.val = leastNo (Failing (held i) (dealer · = some ·) (drawnAt O P i l · = none) m)) _ _ _ _ (by simp)
    ⟨by simp, failing_zero ..⟩ ?_ ?_
  · rintro m it it' ⟨x, f⟩ hm e ⟨hx, hf⟩
    have hm : m.val < (held i).length := by simpa [l1] using hm
    have lx : x.val.length = m.val := by simpa [hm.le] using hx.length_eq
    obtain ⟨j, hj, hd⟩ := held_dealer (List.getElem_mem hm) (h1.get hm)
    unfold share.draw_pieces_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨t1, ht1⟩
    step as ⟨t2, ht2⟩
    step as ⟨t3, ht3⟩
    refine spec_bind (slice_part seeds t1 t3 (by omega) (by omega)) fun s hs' => spec_bind (slice_index sets m (by omega)) fun c hc => ?_
    have es : bytes s.val = (seedAt i l (held i)[m.val]).bytes := by
      exact seed_part hm (by rw [hs', hs, ht3, ht2, ht1, Nat.add_sub_cancel_left])
    have one : share.held_piece g s c ⦃ y => IsPiece y.1 (pieceOr O P i l (held i)[m.val]) ∧
        (y.2 = true ↔ drawnAt O P i l (held i)[m.val] ≠ none) ⦄ := by
      unfold share.held_piece pieceOr drawnAt
      simp only [lift, bind_tc_ok]
      refine spec_bind (piece_at hX h.group.row h.group.piece s _ es (s := P.sid) (by rw [to_slice_val, ← dig_bytes, h.sid]) (hc ▸ h1.get hm)) fun o ho => ?_
      generalize pieceAt O _ _ _ = y at ho
      cases y with
      | none =>
        obtain rfl : o = none := ho
        exact spec_bind (zero_pair h.group.row.level) fun z hz => (spec_ok _).2 ⟨IsPair.piece hz (by omega), by simp⟩
      | some y =>
        obtain ⟨z, rfl, hz⟩ := ho
        exact (spec_ok _).2 ⟨hz, by simp⟩
    refine spec_bind one ?_
    rintro ⟨y, drawn⟩ ⟨y1, y2⟩
    refine spec_bind (Pₘ := fun r : U16 => r.val = leastNo (Failing (held i) (dealer · = some ·) (drawnAt O P i l · = none) (m.val + 1))) ?_
      fun r hr => ?_
    · split
      · exact (spec_ok _).2 (by rw [failing_good hm hj (y2.1 ‹_›)]; exact hf)
      · refine spec_bind (slice_index sets m (by omega)) fun c' hc' => spec_bind (hc' ▸ hd) fun d hd' =>
          spec_mono (least_party hf hd') fun r hr => by rw [failing_bad hm hj (not_not.1 (mt y2.2 ‹_›)), hr]
    step as ⟨x', hx'⟩
    exact ⟨_, rfl, by rw [hx', List.take_succ_eq_append_getElem hm]; exact List.rel_append hx (.cons y1 .nil), hr⟩
  · rintro it it' ⟨x, f⟩ e ⟨hx, hf⟩
    unfold share.draw_pieces_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [l1])] at hx, by rwa [failing_all _ _ (by simpa using l1)] at hf⟩
end Rime.Tie.Seeded
