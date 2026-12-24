import Refine.RimeOpen.Proof.ShareKeys
import Refine.RimeOpen.Proof.Piece
import Refine.Rime.Proof.Share
/-! # share.rs: Load -/
noncomputable section
namespace Rime.Tie.OpenTie
attribute [local instance] plainForm
attribute [local irreducible] keyCheck Open.checkAt
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime Rime.Encoding Sess
open Common hiding fixed
open Rime.Tie (leastNo leastNo_or leastNo_spec leastNo_of leastNo_none leastNo_congr leastNo_eq_zero Failing failing_succ failing_good failing_bad failing_all cast16 from16 failing_zero least_party isVq_eq key_part)
variable {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n} {O : Oracles φ κ} {row : params.Row}

theorem unnamed_least (Q : Party (G φ κ) → Prop) : unnamed (parties _) Q =
    if leastNo Q = 0 then none else some .nobody := by
  unfold unnamed leastNo parties
  cases (List.finRange _).find? fun j => decide (Q j) with
  | none => rfl
  | some j => simp
theorem require_least {f : U16} {Q : Party (G φ κ) → Prop} (hf : f.val = leastNo Q) :
    transcript.require f ⦃ r => (unnamed (parties _) Q).elim (r = .Ok ()) fun w => ∃ e, r = .Err e ∧ why e = w ⦄ := by
  unfold transcript.require
  rw [unnamed_least, ← hf]
  split_ifs <;> first | exact (spec_ok _).2 rfl | exact (spec_ok _).2 ⟨_, rfl, rfl⟩ | (exfalso; scalar_tac)

/-! ## What the group lists -/
variable {p : Description (G φ κ)} {g : group.Group} {gid : Dig} {P : Public (G φ κ)} (h : HoldsKey O p g gid P)
  {a b c : U16} {i j : Party (G φ κ)} {C : PieceSet (G φ κ)}
section
include h
theorem HoldsKey.id_at (j : Party (G φ κ)) (m : Usize) (hm : m.val = j.val) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec U8)) g.ids m
      ⦃ v => bytes v.val = (P.ids j).1.bytes ++ ((P.ids j).2.2.elim [] fun vk => B.bytes (n := 2592) vk) ⦄ := by
  have hl : g.ids.val.length = ℓ.n := by simpa [owned] using congrArg List.length h.ids
  have : j.val < ℓ.n := j.isLt
  refine spec_mono (vec_index _ m (by omega)) fun v hv => ?_
  rw [hv, ← owned_get, h.ids, hm, getElem!_pos _ _ (by simpa using this)]
  simp [parties]
theorem group_image (hc : IsSet c C.1) : group.Group.image g c ⦃ s => IsVq 6 s.val (P.img C) ⦄ := by
  have hk := List.idxOf_lt_length_of_mem (mem_pieceSets C)
  have hl := h.group.images.length_eq
  unfold group.Group.image
  refine spec_bind (pieces_row (φ := φ) (κ := κ) h.group.row) fun v hv => spec_bind (index_spec _ c) fun m hm => ?_
  rw [deref_val, hv.idxOf hc] at hm
  refine spec_bind (vec_index _ m (by omega)) fun x hx => (spec_ok _).2 ?_
  have := forall₂_get h.group.images hk
  rwa [List.getElem_idxOf, ← hm, ← hx, ← deref_val] at this
theorem image_listed_spec {e : arith.Pair} {E : Pair} (he : IsPair (2 ^ 21) e E) (hc : IsSet c C.1) :
    share.image_listed g e c ⦃ r => r = true ↔ Common.image (O.matrix P.rho) E = P.img C ⦄ := by
  unfold share.image_listed
  refine spec_bind (image_spec _ h.group.a e he (by decide)) fun w hw => spec_bind (group_image h hc) fun s hs =>
    spec_mono (equal_spec _ s (by simp [hw.1, hs.1])) fun r hr => ?_
  rw [hr, decide_eq_true_eq]
  exact Iff.trans (by simp) (isVq_eq hw hs)
theorem held_dealer (ha : C ∈ held i) (hc : IsSet c C.1) :
    ∃ j, (∀ k, dealer C = some k ↔ k = j) ∧ sets.dealer c ⦃ r => IsParty r j ⦄ := by
  obtain ⟨j, hj, -⟩ := dealer_le ((mem_held i C).1 ha)
  exact ⟨j, fun k => by rw [hj]; simp [eq_comm], dealer_model hc hj⟩
theorem wrong_image_spec (sets : Slice U16) (pieces : Slice arith.Pair) {E : PieceSet (G φ κ) → Pair} (h1 : ArePieces sets.val (held i))
    (h2 : List.Forall₂ (fun e C => IsPair (2 ^ 21) e (E C)) pieces.val (held i)) : share.wrong_image g sets pieces ⦃ r => r.val =
      leastNo fun k => ∃ C ∈ held i, dealer C = some k ∧ Common.image (O.matrix P.rho) (E C) ≠ P.img C ⦄ := by
  have l1 := h1.length; have l2 := h2.length_eq
  unfold share.wrong_image share.wrong_image_loop
  refine index_loop _ (fun m (f : U16) => f.val = leastNo (Failing (held i) (dealer · = some ·)
    (fun C => Common.image (O.matrix P.rho) (E C) ≠ P.img C) m)) _ _ _ _ (by simp) (failing_zero ..) ?_ ?_
  · intro m it it' f hm e hf
    have hm : m.val < (held i).length := by simpa [l1] using hm
    unfold share.wrong_image_loop.body
    simp only [e, bind_tc_ok]
    obtain ⟨j, hj, hd⟩ := held_dealer h (List.getElem_mem hm) (h1.get hm)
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
end

/-! ## Keys -/
variable [X : rime.Ext] (hX : Computes φ O)
include hX h
theorem own_listed_spec (ha : IsParty a i) (k : Array U8 32#usize) :
    share.own_listed g a k ⦃ r => r = true ↔ keyIdAt O (key k) P.sid i i = (P.ids i).1 ⦄ := by
  have ha' : a.val = i.val + 1 := ha
  unfold share.own_listed
  simp only [lift, bind_tc_ok]
  refine spec_bind (key_id_row hX h.group.row k _ (by rw [to_slice_val, ← dig_bytes, h.sid]) ha ha) fun x hx => ?_
  step as ⟨m, hm⟩
  refine spec_bind (h.id_at i m (by scalar_tac)) fun v hv => ?_
  have lv := of_bytes hv
  rw [List.length_append, length_B] at lv
  step as ⟨s, s1, s2⟩
  refine spec_mono (same_spec _ s) fun r hr => ?_
  rw [hr, decide_eq_true_eq, ← Rust.bytes_inj, to_slice_val, ← dig_bytes, hx, s1, List.slice_zero_j, bytes_take, hv]
  erw [List.take_left' (length_B _)]
  exact inj_B

omit hX h in
theorem pair_keys_one (a : U16) (secret : Slice U8) : share.pair_keys a secret 1#usize ⦃ r => r.val = [] ⦄ := by
  unfold share.pair_keys share.pair_keys_loop
  refine index_loop _ (fun m (x : alloc.vec.Vec (U16 × Array U8 32#usize)) => 1 ≤ m ∧ x.val = []) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro m it it' x hm e ⟨h0, -⟩; exfalso; simp at hm; omega
  · rintro it it' x e ⟨-, hx⟩
    unfold share.pair_keys_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hx⟩
omit hX h in
theorem unlisted_none (pairs : Slice (U16 × Array U8 32#usize)) (hp : pairs.val = []) : share.unlisted_pair g a pairs ⦃ r => r.val = 0 ⦄ := by
  unfold share.unlisted_pair share.unlisted_pair_loop
  have l0 : pairs.len.val = 0 := by simp [Slice.len, hp]
  refine index_loop _ (fun _ (f : U16) => f.val = 0) _ _ _ _ (by simp) rfl ?_ ?_
  · rintro m it it' f hm e -; exfalso; rw [l0] at hm; omega
  · intro it it' f e hf
    unfold share.unlisted_pair_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hf⟩
theorem session_listed_spec (ha : IsParty a i) (k : Array U8 32#usize) :
    share.session_listed g a k ⦃ r => r = true ↔ φ.made (key k) ∧ (P.ids i).2.2 = some (φ.pub (key k)) ⦄ := by
  have ha' : a.val = i.val + 1 := ha
  have hl := (h.listed i).2
  unfold share.session_listed
  rw [h.group.row.form, bind_tc_ok]
  simp only [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, form_eq, bind_tc_ok, decide_true, Bool.not_true,
    Bool.false_eq_true, if_false, lift, wipe.Wiped.new]
  refine spec_bind (hX.identity k) fun v hv => ?_
  step as ⟨m, hm⟩
  refine spec_bind (h.id_at i m (by scalar_tac)) fun w hw => ?_
  obtain ⟨vk, hvk⟩ := Option.isSome_iff_exists.1 (hl.2 (by simp [Open.setting]))
  rw [hvk] at hw
  simp only [Option.elim_some] at hw
  have lw := of_bytes hw
  rw [List.length_append, length_B, length_B] at lw
  have hI : params.IDENTITY.val = 2592 := by unfold params.IDENTITY; rfl
  step as ⟨n, hn⟩
  rw [hI] at hn
  step as ⟨s, s1, s2⟩
  refine spec_mono (same_spec _ s) fun r hr => ?_
  rw [hr, decide_eq_true_eq, ← Rust.bytes_inj, deref_val, hv, s1, hn, List.slice, bytes_take, bytes_drop, hw,
    List.drop_left' (length_B _), List.take_of_length_le (by simp)]
  rw [hvk]
  split
  · rename_i hm'
    exact ⟨fun e => ⟨hm', by rw [inj_B.1 e]⟩, fun ⟨_, e⟩ => by rw [Option.some.inj e]⟩
  · exact ⟨fun e => absurd (congrArg List.length e) (by simp), fun ⟨m', _⟩ => absurd m' ‹_›⟩

omit hX h in
/-- What keyed gives in the open form: the root and session keys, no pair keys, and the seeds after the root. -/
structure HasKeys (O : Oracles φ κ) (i : Party (G φ κ)) (l : List Key) (x : share.Share) : Prop where
  (i' : IsParty x.i i) (root : key x.key = (rootAt O l).1) (session : key x.session = (rootAt O l).2) (held : ArePieces x.held.val (held i))
  (pairs : x.pairs.val = []) (seeds : bytes x.seeds.val = flat (l.drop 1)) (estimates : x.estimates.val = [])
theorem keyed_spec (ha : IsParty a i) (secret : Slice U8) {l : List Key} (hs : bytes secret.val = flat l) (hl : 1 ≤ l.length) :
    share.keyed g a secret ⦃ r => if ¬ (φ.made (rootAt O l).2 ∧ SessionListed O P i l ∧ OwnListed O P i l) then Refuses r .nobody else
      Gives r (HasKeys O i l) ⦄ := by
  have := big; have hr := h.group.row; have := hr.sizes
  have ls := of_bytes hs
  rw [flat_length] at ls
  unfold share.keyed share.unkeyed
  simp only [wipe.Wiped.new, bind_tc_ok, LawfulMonad.bind_assoc]
  refine spec_bind (held_row hr ha) fun v hv => spec_bind (keys_row hr) fun n hn => ?_
  step as ⟨t, ht⟩
  step as ⟨s, s1, s2⟩
  step as ⟨w, hw⟩
  rw [hr.seeded, bind_tc_ok, if_neg (by simp)]
  unfold share.boxed_keys
  step as ⟨u, u1, u2⟩
  refine spec_bind (root_keys_row hX hr u (r := l.getD 0 0) (key_part (by omega) (by rw [u1, List.slice_zero_j, bytes_take, hs]; rfl))) ?_
  rintro ⟨k, k'⟩ ⟨hk1, hk2⟩
  refine spec_bind (session_listed_spec h hX ha k') fun b hb => ?_
  rw [hk2] at hb
  split
  swap
  · exact (spec_ok _).2 (by rw [if_pos fun u => ‹¬ b = true› (hb.2 ⟨u.1, u.2.1⟩)]; exact ⟨_, rfl, rfl⟩)
  refine spec_bind (own_listed_spec h hX ha k) fun b' hb' => ?_
  replace hb' : b' = true ↔ OwnListed O P i l := by rwa [hk1] at hb'
  split
  swap
  · exact (spec_ok _).2 (by rw [if_pos fun u => ‹¬ b' = true› (hb'.2 u.2.2)]; exact ⟨_, rfl, rfl⟩)
  have all : φ.made (rootAt O l).2 ∧ SessionListed O P i l ∧ OwnListed O P i l := ⟨(hb.1 ‹_›).1, (hb.1 ‹_›).2, hb'.1 ‹_›⟩
  simp only [if_neg (not_not.2 all)]
  refine spec_bind (keys_row hr) fun n' hn' => ?_
  obtain rfl : n' = 1#usize := UScalar.eq_of_val_eq hn'
  refine spec_bind (pair_keys_one a secret) fun y hy => spec_bind (unlisted_none _ (by simpa using hy)) fun f hf =>
    spec_bind (require_least (Q := fun _ : Party (G φ κ) => False) (by rw [hf, Rime.Tie.leastNo_none (fun _ => id)])) fun r hr' => ?_
  rw [show unnamed (parties (G φ κ)) (fun _ : Party (G φ κ) => False) = none by rw [unnamed_least, Rime.Tie.leastNo_none (fun _ => id)]; rfl] at hr'
  obtain rfl : r = .Ok () := hr'
  refine try_ok _ _ ((spec_ok _).2 ⟨_, rfl, ha, hk1, hk2, hv, hy, ?_, rfl⟩)
  rw [hw, s1, bytes_drop, hs, ht, hn]; exact drop_flatMap (m := 32) l 1

/-! ## Pieces -/
theorem draw_pieces_spec (sets : Slice U16) (seeds : Slice U8) {l : List Key} (h1 : ArePieces sets.val (held i))
    (hs : bytes seeds.val = flat (l.drop 1)) (hl : l.length = 1 + (held i).length) : share.draw_pieces g sets seeds ⦃ x =>
      List.Forall₂ (fun e C => IsPair (2 ^ 21) e (pieceOr O P i l C)) x.1.val (held i) ∧
      x.2.val = leastNo fun k => ∃ C ∈ held i, dealer C = some k ∧ drawnAt O P i l C = none ⦄ := by
  have := big; have l1 := h1.length
  have l6 := held_le_six (G := G φ κ) h.group.row.sizes.2.2 i
  have ls := of_bytes hs
  rw [flat_length, List.length_drop] at ls
  unfold share.draw_pieces share.draw_pieces_loop
  refine index_loop _ (fun m (x : alloc.vec.Vec arith.Pair × U16) =>
    List.Forall₂ (fun e C => IsPair (2 ^ 21) e (pieceOr O P i l C)) x.1.val ((held i).take m) ∧
    x.2.val = leastNo (Failing (held i) (dealer · = some ·) (drawnAt O P i l · = none) m)) _ _ _ _ (by simp)
    ⟨by simp, failing_zero ..⟩ ?_ ?_
  · rintro m it it' ⟨x, f⟩ hm e ⟨hx, hf⟩
    have hm : m.val < (held i).length := by simpa [l1] using hm
    have lx : x.val.length = m.val := by simpa [hm.le] using hx.length_eq
    obtain ⟨j, hj, hd⟩ := held_dealer h (List.getElem_mem hm) (h1.get hm)
    unfold share.draw_pieces_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨t1, ht1⟩
    step as ⟨t2, ht2⟩
    step as ⟨t3, ht3⟩
    refine spec_bind (slice_part seeds t1 t3 (by omega) (by omega)) fun s hs' => spec_bind (slice_index sets m (by omega)) fun c hc => ?_
    have es : bytes s.val = (seedAt i l (held i)[m.val]).bytes := by
      rw [seedAt, (held_nodup i).idxOf_getElem, List.getD_eq_getElem _ _ (by omega), ← List.getElem_drop (h := by simp; omega),
        ← List.getD_eq_getElem _ 0]
      exact key_part (by simp; omega) (by rw [hs', hs, ht3, ht2, ht1, Nat.add_sub_cancel_left])
    have one : share.held_piece g s c ⦃ y => IsPair (2 ^ 21) y.1 (pieceOr O P i l (held i)[m.val]) ∧
        (y.2 = true ↔ drawnAt O P i l (held i)[m.val] ≠ none) ⦄ := by
      unfold share.held_piece pieceOr drawnAt
      simp only [lift, bind_tc_ok]
      refine spec_bind (piece_at hX h.group.row h.group.piece s _ es (by rw [to_slice_val, ← dig_bytes, h.sid]) (hc ▸ h1.get hm)) fun o ho => ?_
      generalize pieceAt O _ _ _ = y at ho
      cases y with
      | none =>
        obtain rfl : o = none := ho
        exact spec_bind (zero_pair h.group.row.level) fun z hz => (spec_ok _).2 ⟨hz.mono (by omega), by simp⟩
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
omit hX h in
theorem short_in_all_spec (hr : IsLine row ℓ) {x : share.Share} {y : Held (G φ κ)} (hi : IsParty x.i y.i) (h1 : ArePieces x.held.val (held y.i))
    (h2 : List.Forall₂ (fun e C => IsPair (2 ^ 21) e (y.E C)) x.pieces.val (held y.i)) (he : x.estimates.val = []) (all : Slice U16)
    (a1 : ∀ s ∈ all.val, ∃ S : Finset (Fin ℓ.n), IsSet s S ∧ S.card = ℓ.t) (a2 : ∀ S : Finset (Fin ℓ.n), S.card = ℓ.t → ∃ s ∈ all.val, IsSet s S) :
    share.short_in_all row x all ⦃ r => r = true ↔
      ∀ S : SignerSet (G φ κ), y.i ∈ S.1 → (G φ κ).check y.i S.1 (shareOf y.E y.i S) = true ⦄ := by
  unfold share.short_in_all share.short_in_all_loop
  refine spec_mono (all_loop _ (fun m => ∀ S : SignerSet (G φ κ), IsSet all.val[m]! S.1 → y.i ∈ S.1 →
    (G φ κ).check y.i S.1 (shareOf y.E y.i S) = true) _ _ _ (by simp) ?_ ?_) fun r hr => hr.trans ⟨fun k S hS => ?_, fun k => ?_⟩
  · intro m it it' f _ hm e
    have hm : m.val < all.val.length := by simpa using hm
    obtain ⟨S, hS, hc⟩ := a1 _ (get_mem hm)
    have one : share.short_in row x all.val[m.val]! ⦃ b => b = true ↔
        (y.i ∈ S → (G φ κ).check y.i S (shareOf y.E y.i ⟨S, hc⟩) = true) ⦄ := by
      unfold share.short_in
      refine spec_bind (has_model hS hi) fun b hb => ?_
      split
      · have hy : y.i ∈ S := by simpa [hb] using ‹b = true›
        refine spec_bind (short_at hr (S := ⟨S, hc⟩) hS hi hy) fun t ht => spec_bind (rest_of_scaled he (scaled_raw hr hi h1 h2 (S := ⟨S, hc⟩) hS hy))
          fun z hz => spec_mono (ht z hz.1) fun r hr => by rw [hr, hz.2.1]; simp [hy]
      · have hy : y.i ∉ S := by simpa [hb] using ‹¬ b = true›
        simp [hy]
    unfold share.short_in_all_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (slice_index all m hm) fun s hs => spec_bind (hs ▸ one) fun b hb => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [Bool.and_eq_true, hb]
    refine and_congr_right fun _ => ⟨fun k S' hS' => ?_, fun k => k ⟨S, hc⟩ hS⟩
    obtain rfl : S' = ⟨S, hc⟩ := Subtype.ext (setNo_injective (hS'.symm.trans hS))
    exact k
  · intro it it' f e
    unfold share.short_in_all_loop.body
    simp [e]
  · obtain ⟨s, hs, hs'⟩ := a2 S.1 S.2
    obtain ⟨m, hm, rfl⟩ := mem_get hs
    exact k.2 m (by simp) (by simpa using hm) S hs' hS
  · exact ⟨rfl, fun m _ _ S _ hS => k S hS⟩
theorem load_spec (ha : IsParty a i) (secret : Slice U8) {l : List Key} (hs : bytes secret.val = flat l) (hl : l.length = secretLength i) :
    share.load g a secret ⦃ r => Matches r ((run O () (load (T := T φ κ) P i l)).filter fun z => φ.made z.ks) (loadBlame O P i l) IsShare ⦄ := by
  have hr := h.group.row; have := hr.sizes
  have hl : l.length = 1 + (held i).length := hl
  have fil : (run O () (load (T := T φ κ) P i l)).filter (fun z => φ.made z.ks) =
      if φ.made (rootAt O l).2 ∧ Loads O P i l then some (heldAt O P i l) else none := by
    rw [run_load]
    by_cases u : Loads O P i l
    · rw [if_pos u, Option.filter_some]; exact if_congr (and_iff_left u).symm rfl rfl
    · rw [if_neg u, if_neg fun v => u v.2]; rfl
  rw [fil, loadBlame_eq]
  unfold share.load
  refine spec_bind (keyed_spec h hX ha secret hs (by omega)) fun r k => ?_
  by_cases c1 : φ.made (rootAt O l).2 ∧ SessionListed O P i l ∧ OwnListed O P i l
  swap
  · rw [if_pos c1] at k
    obtain ⟨e, rfl, he⟩ := k
    rw [if_neg fun u => c1 ⟨u.1, u.2.2.1, u.2.1⟩, if_pos c1]
    refine try_err _ _ ?_
    simp only [Sess.residual]
    exact (spec_ok _).2 ⟨e, rfl, he⟩
  rw [if_neg (not_not.2 c1)] at k ⊢
  have none_iff (Q : Party (G φ κ) → Prop) : unnamed (parties (G φ κ)) Q = none ↔ ∀ j, ¬ Q j := by
    rw [unnamed_least, ← leastNo_eq_zero]; split <;> simp [*]
  obtain ⟨x, rfl, k⟩ := k
  refine try_ok _ _ (spec_bind (draw_pieces_spec h hX _ _ (by simpa using k.held) (by simpa using k.seeds) hl) ?_)
  rintro ⟨pieces, f⟩ ⟨hp, hf⟩
  refine spec_bind (require_least hf) fun r k1 => ?_
  cases c3 : unnamed (parties (G φ κ)) fun j => ∃ C ∈ held i, dealer C = some j ∧ drawnAt O P i l C = none with
  | some z =>
    rw [c3] at k1
    obtain ⟨e, rfl, he⟩ := k1
    rw [if_neg fun u => by
      rw [(none_iff _).2 fun j ⟨C, y1, _, y2⟩ => by have := u.2.2.2.1 C y1; rw [y2] at this; cases this] at c3; cases c3]
    refine try_err _ _ ?_
    simp only [Sess.residual]
    exact (spec_ok _).2 ⟨e, rfl, he⟩
  | none =>
  rw [c3] at k1
  obtain rfl : r = .Ok () := k1
  have c3 : ∀ C ∈ held i, (drawnAt O P i l C).isSome := fun C hC => by
    obtain ⟨j, hj, -⟩ := dealer_le ((mem_held i C).1 hC)
    exact Option.isSome_iff_ne_none.2 fun y => (none_iff _).1 c3 j ⟨C, hC, hj, y⟩
  refine try_ok _ _ (spec_bind (wrong_image_spec h _ _ (by simpa using k.held) (by simpa using hp)) fun f hf => ?_)
  have same (j : Party (G φ κ)) : (∃ C ∈ held i, dealer C = some j ∧ Common.image (O.matrix P.rho) (pieceOr O P i l C) ≠ P.img C) ↔
      ∃ C ∈ held i, dealer C = some j ∧ ∃ x ∈ drawnAt O P i l C, Common.image (O.matrix P.rho) x.2 ≠ P.img C :=
    exists_congr fun C => and_congr_right fun hC => and_congr_right fun _ => by
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (c3 C hC); simp [pieceOr, hy]
  refine spec_bind (require_least (hf.trans (leastNo_congr same))) fun r k2 => ?_
  cases c4 : unnamed (parties (G φ κ)) fun j => ∃ C ∈ held i, dealer C = some j ∧ ∃ x ∈ drawnAt O P i l C,
      Common.image (O.matrix P.rho) x.2 ≠ P.img C with
  | some z =>
    rw [c4] at k2
    obtain ⟨e, rfl, he⟩ := k2
    rw [if_neg fun u => by
      rw [(none_iff _).2 fun j y => let ⟨C, y1, _, y2⟩ := (same j).2 y; y2 (u.2.2.2.2.1 C y1)] at c4; cases c4]
    refine try_err _ _ ?_
    simp only [Sess.residual]
    exact (spec_ok _).2 ⟨e, rfl, he⟩
  | none =>
  rw [c4] at k2
  obtain rfl : r = .Ok () := k2
  have c4 : ∀ C ∈ held i, Common.image (O.matrix P.rho) (pieceOr O P i l C) = P.img C := fun C hC => by
    obtain ⟨j, hj, -⟩ := dealer_le ((mem_held i C).1 hC)
    exact by_contra fun y => (none_iff _).1 c4 j ((same j).1 ⟨C, hC, hj, y⟩)
  have est (x : share.Share) : share.estimated g x ⦃ r => r = .Ok x ⦄ := by
    have z (m : Usize) (hm : m.val < 7) : g.row.estimate.index_usize m ⦃ u => u = 0#i64 ⦄ :=
      spec_mono (array_index _ m hm) fun u hu => IScalar.eq_of_val_eq (by
        rw [hu, ← ints_get, hr.estimate]; generalize m.val = t at hm; interval_cases t <;> rfl)
    unfold share.estimated
    refine spec_bind (z _ (by decide)) fun u hu => ?_
    rw [hu, if_neg (by decide)]
    refine spec_bind (z _ (by decide)) fun u hu => ?_
    rw [hu, if_neg (by decide)]; simp
  refine try_ok _ _ (spec_bind (est _) fun r e => ?_)
  subst e
  have hp' : List.Forall₂ (fun e C => IsPair (2 ^ 21) e ((heldAt O P i l).E C)) pieces.val (held i) :=
    List.forall₂_iff_get.2 ⟨hp.length_eq, fun m m1 m2 => by
      simp only [heldAt, List.get_eq_getElem, if_pos (List.getElem_mem m2)]; exact (List.forall₂_iff_get.1 hp).2 m m1 m2⟩
  refine try_ok _ _ (spec_bind (sets_model hr.n (by omega)) fun v ⟨_, v1, v2⟩ => ?_)
  rw [hr.t] at v1 v2
  refine spec_bind (short_in_all_spec hr (x := { x with pieces }) (y := heldAt O P i l) k.i' k.held hp' k.estimates _ (by simpa using v1) (by simpa using v2)) fun b hb => ?_
  simp only [ct.open, bind_tc_ok]
  split
  · have all : φ.made (rootAt O l).2 ∧ Loads O P i l := ⟨c1.1, c1.2.2, c1.2.1, c3, c4, hb.1 ‹_›⟩
    simp only [if_pos all]
    exact (spec_ok _).2 ⟨_, rfl, k.i', k.root, k.session, k.pairs, k.held, hp', k.estimates, hb.1 ‹_›⟩
  · have no : ¬ ∀ S : SignerSet (G φ κ), i ∈ S.1 → (G φ κ).check i S.1 (shareOf (heldAt O P i l).E i S) := mt hb.2 ‹_›
    simp only [if_neg fun u : φ.made (rootAt O l).2 ∧ Loads O P i l => no u.2.2.2.2.2, if_neg no]
    exact (spec_ok _).2 ⟨_, rfl, rfl⟩
end Rime.Tie.OpenTie
