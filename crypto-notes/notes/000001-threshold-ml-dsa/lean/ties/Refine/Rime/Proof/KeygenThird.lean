import Refine.Rime.Proof.KeygenDraws
/-! # keygen.rs: the message of round 3 -/
noncomputable section
namespace Rime.Tie.Keygen
variable [Form]
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime
open Rime.Encoding hiding bytes_length bytes_inj
open Common hiding fixed
variable [X : rime.Ext] {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {O : Oracles φ κ} {p : Description (G φ κ)}
attribute [-simp] above_length
set_option linter.unusedSectionVars false

theorem flat_map {ι : Type} (l : List ι) (f : ι → Key) : flat (l.map f) = l.flatMap fun j => (f j).bytes := by rw [flat, List.flatMap_map]
theorem digs_map {ι : Type} (l : List ι) (f : ι → Dig) : digs (l.map f) = l.flatMap fun j => (f j).bytes := by rw [digs, List.flatMap_map]
theorem flat_get (l : List Key) {k : ℕ} (hk : k < l.length) : ((flat l).drop (32 * k)).take 32 = l[k].bytes := by
  rw [flat, drop_flatMap, List.drop_eq_getElem_cons hk, List.flatMap_cons, List.take_left' (by simp)]
theorem cut_key (x : Slice U8) {l : List Key} (h : bytes x.val = flat l) (n : Usize) {k : ℕ} (hk : k < l.length) (hn : n.val = 32 * k) :
    wipe.cut 32#usize x n ⦃ r => key r = l[k] ⦄ := by
  have := length_of h
  rw [flat_length] at this
  refine spec_mono (cut_spec _ x n (by simp; omega)) fun r hr => key_of ?_
  rw [hr, bytes_take, bytes_drop, h, hn]; exact flat_get l hk
theorem hide_length (l : List Key) (pad : Fin (G φ κ).width → Key) (h : l.length ≤ (G φ κ).width) : (hide l pad).length = l.length := by
  simp [hide, h]
theorem parcel_fits (i : Party (G φ κ)) (draw rs vw₂ e j) : (parcelAt O i draw rs vw₂ e j).2.length = (sent i j).length := by
  rw [parcelAt, hide_length _ _ (by simpa [seedsAt] using sent_width i j)]; simp [seedsAt]
theorem mapM_concat {ι α : Type} (f : ι → Option α) (l : List ι) (x : ι) :
    (l ++ [x]).mapM f = (l.mapM f).bind fun E => (f x).map fun y => E ++ [y] := by
  rw [List.mapM_append]
  cases l.mapM f <;> cases h : f x <;> simp [h]
theorem mapM_length {ι α : Type} (f : ι → Option α) : ∀ (l : List ι) (E : List α), l.mapM f = some E → E.length = l.length
  | [], E, h => by simp at h; simp [h]
  | x :: l, E, h => by
    rw [List.mapM_cons] at h
    obtain ⟨y, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨E', h1, h⟩ := Option.bind_eq_some_iff.1 h
    cases h; simp [mapM_length f l E' h1]
theorem third_shaped (i : Party (G φ κ)) (draw rs vw₂ rho sid e) {E} (h : piecesAt O i rs sid = some E) :
    Shaped i (.three (thirdAt O i draw rs vw₂ rho sid e E)) := by
  have := mapM_length _ _ _ h
  refine ⟨by simp [thirdAt], listed_iff.2 ⟨by simp [thirdAt], rfl⟩, ?_⟩
  simp only [thirdAt, imagesAt, openingAt]
  split <;> simp [this]
theorem xor_zeros (x : Bytes) : xorBytes (List.replicate x.length 0) x = x :=
  List.ext_getElem (by simp [xorBytes]) fun k _ _ => Fin.ext (by simp [xorBytes])

variable (hX : Computes φ O) {i : Party (G φ κ)} {s : Key} {a : keygen.KeyGen} {draw rs : Dig} (h : Core O p i s a draw rs)
include hX h
section
variable {vw₂ : Dig} (hv : ∃ x y, a.run.views.val.map dig = [x, y, vw₂]) {e : Party (G φ κ) → SecondEntry (G φ κ)}
  (h2 : Holds a.run 2 fun j => .two (e j)) (hval : ∀ j, φ.valid (e j).ek)
include hv h2 hval
theorem send_spec {b : U16} {j : Party (G φ κ)} (hb : IsParty b j) : keygen.KeyGen.send a b ⦃ r => dig r.mac = tagAt O i draw rs vw₂ e j ∧
    bytes r.private.val = parcelBytes (parcelAt O i draw rs vw₂ e j) ∧ key r.key = hk O (.pairKey (giveAt O i draw vw₂ e j)) ∧
    dig r.ps = upAt O i draw vw₂ e j ⦄ := by
  unfold keygen.KeyGen.send
  obtain ⟨v0, v1, hv⟩ := hv
  have := kem_val; have := small h.desc.row i j
  refine spec_bind (entry_spec (k := 2#usize) h2 (by simp) hb) fun x hx => ?_
  have : x.val.length = 1600 := (length_of hx).trans (entry_length (j := j) trivial)
  step as ⟨ek, hek, hek'⟩
  have h3 : bytes ek.val = B.bytes (n := 1568) (e j).ek := by
    rw [hek, kem_val, List.slice, List.drop_zero, Nat.sub_zero, bytes_take, hx]; exact two_take _
  simp only [lift, bind_tc_ok, row_eq]
  refine spec_bind (draw_spec h.root (by rw [hv]; rfl) "m" _ (by decide) (by decide)) fun f hf => ?_
  refine spec_bind (word_short hf _ hb.num (by simp)) fun f hf => ?_
  refine spec_bind (part_short hf _ h3 (by simp) (by rw [length_B]; omega)) fun f hf => ?_
  refine spec_bind (secret_frame hX hf.1 _) fun c hc => ?_
  have hc' : key c = hk O (.draw draw vw₂ (.m (number j) (e j).ek)) :=
    key_of (by rw [hk_input]; simp only [input, nameParts, Encoding.read, readName]; exact hc)
  have h4 := hX.enc ek c (slice_length h3) (by rw [fixed_of h3]; exact hval j)
  rw [fixed_of h3, hc'] at h4
  refine spec_bind h4 ?_
  rintro ⟨ct, k⟩ ⟨hct, hk'⟩
  refine spec_bind (views_spec 2#usize (by rw [hv]; rfl)) fun w hw => ?_
  refine spec_bind (pair_secret_spec hX k w h.party hb _ (deref_bytes hct)) fun ps hps => ?_
  rw [hk', hw] at hps
  refine spec_bind (deal_to_spec hX h hb) fun d hd => ?_
  refine spec_bind (padded_spec hX ps _ (deref_bytes hd) (by simpa [seedsAt] using sent_width i j)) fun y hy => ?_
  rw [hps] at hy
  have hl := parcel_fits (O := O) i draw rs vw₂ e j
  refine spec_bind (tag_spec hX ps _ (deref_bytes hy) (by erw [hl]; omega)) fun t ht => ?_
  refine spec_bind (join_bytes (deref_bytes hct) (deref_bytes hy) (by rw [length_B, flat_length]; erw [hl]; omega)) fun z hz => ?_
  refine spec_bind (pair_key_spec hX h.desc.row ps) fun u hu => (spec_ok _).2 ?_
  rw [hps] at ht hu
  exact ⟨ht, hz, hu, hps⟩
theorem send_all_spec (b n : U16) (hb : b.val = i.val + 2) (hn : n.val = ρ.n + 1) : keygen.KeyGen.send_all a b n ⦃ t q k g =>
    bytes t.val = digs ((above i).map (tagAt O i draw rs vw₂ e)) ∧
    bytes q.val = ((above i).map (parcelAt O i draw rs vw₂ e)).flatMap parcelBytes ∧
    bytes k.val = flat ((above i).map fun j => hk O (.pairKey (giveAt O i draw vw₂ e j))) ∧
    bytes g.val = digs ((above i).map (upAt O i draw vw₂ e)) ⦄ := by
  unfold keygen.KeyGen.send_all keygen.KeyGen.send_all_loop
  have := small h.desc.row i i; have := usize_big
  step as ⟨x, hx⟩
  step as ⟨y, hy⟩
  simp only [wiped_eq, bind_tc_ok]
  step as ⟨x', hx'⟩
  step as ⟨y', hy'⟩
  simp only [digs_map, flat_map, List.flatMap_map]
  refine list_loop steps16 (above i).length _ (fun m (z : alloc.vec.Vec U8 × alloc.vec.Vec U8 × alloc.vec.Vec U8 × alloc.vec.Vec U8) =>
    bytes z.1.val = ((above i).take m).flatMap (fun j => (tagAt O i draw rs vw₂ e j).bytes) ∧
    bytes z.2.1.val = ((above i).take m).flatMap (fun j => parcelBytes (parcelAt O i draw rs vw₂ e j)) ∧
    bytes z.2.2.1.val = ((above i).take m).flatMap (fun j => B.bytes (n := 32) (hk O (.pairKey (giveAt O i draw vw₂ e j)))) ∧
    bytes z.2.2.2.val = ((above i).take m).flatMap (fun j => (upAt O i draw vw₂ e j).bytes) ∧
    z.1.val.length ≤ 64 * m ∧ z.2.1.val.length ≤ 2 ^ 11 * m ∧ z.2.2.1.val.length ≤ 32 * m ∧ z.2.2.2.val.length ≤ 64 * m) _ _ _ _ (by omega) (by simp) ?_ ?_
  · rintro c it it' ⟨t, q, k, g⟩ m hm e1 e' ⟨h1, h2', h3, h4, l1, l2, l3, l4⟩
    unfold keygen.KeyGen.send_all_loop.body
    simp only [e', bind_tc_ok, lift, whole]
    dsimp only at h1 h2' h3 h4 l1 l2 l3 l4
    refine spec_bind (send_spec hX h hv h2 hval (j := (above i)[m]) (by rw [IsParty, above_val]; omega)) fun r ⟨r1, r2, r3, r4⟩ => ?_
    have hl := (parcel_length (parcel_fits (O := O) i draw rs vw₂ e (above i)[m])).trans_le (parcelLen_le h.desc.row _ _)
    refine spec_bind (extend_bytes rfl (dig_slice _) (by simp; omega)) fun t' ht => ?_
    refine spec_bind (extend_bytes rfl (deref_bytes r2) (by simp; omega)) fun q' hq => ?_
    refine spec_bind (extend_bytes rfl (key_slice _) (by simp; omega)) fun k' hk' => ?_
    refine spec_bind (extend_bytes rfl (dig_slice _) (by simp; omega)) fun g' hg => (spec_ok _).2 ⟨_, rfl, ?_⟩
    have m1 := length_of ht; have m2 := length_of hq; have m3 := length_of hk'; have m4 := length_of hg
    simp only [List.length_append, Rust.bytes_length, length_B] at m1 m2 m3 m4
    simp only [flatMap_take_succ _ _ hm]
    exact ⟨by rw [ht, h1, r1], by rw [hq, h2'], by rw [hk', h3, r3], by rw [hg, h4, r4], by omega, by omega, by omega, by omega⟩
  · rintro it it' ⟨t, q, k, g⟩ e' ⟨h1, h2', h3, h4, -⟩
    unfold keygen.KeyGen.send_all_loop.body
    simp only [e', bind_tc_ok]
    rw [List.take_length] at h1 h2' h3 h4
    exact (spec_ok _).2 ⟨_, rfl, h1, h2', h3, h4⟩
end
theorem identifiers_spec {ps : Party (G φ κ) → Dig} (hu : bytes a.upper.val = flat ((above i).map fun j => hk O (.pairKey (ps j)))) :
    keygen.KeyGen.identifiers a ⦃ r => bytes r.val = (rootIdAt O i rs (dig a.run.sid)).bytes ++
      digs ((above i).map fun j => pairIdAt O i (dig a.run.sid) (ps j) j) ⦄ := by
  unfold keygen.KeyGen.identifiers keygen.KeyGen.pair_ids keygen.KeyGen.own_id keygen.KeyGen.put_pair_ids keygen.KeyGen.put_pair_ids_loop
  have := small h.desc.row i i; have := usize_big; have hi : a.i.val = i.val + 1 := h.party
  simp only [row_eq, bind_tc_ok, h.desc.row.seeded, h.desc.row.form, form_eq, lift, whole, LawfulMonad.bind_assoc, Bool.false_eq_true,
    if_false, formName_open, decide_false]
  refine spec_bind (own_root_spec hX h) fun w hw => ?_
  refine spec_bind (root_keys_row hX h.desc.row _ ((key_slice w).trans (congrArg B.bytes hw))) ?_
  rintro ⟨k, k'⟩ ⟨hk', -⟩
  refine spec_bind (key_id_row hX h.desc.row k _ (dig_slice _) h.party h.party) fun d hd => ?_
  step as ⟨o, ho⟩
  have ho' : bytes o.val = (rootIdAt O i rs (dig a.run.sid)).bytes := by rw [ho, dig_slice, hd, hk']; rfl
  step as ⟨b, hb⟩
  refine spec_bind (succ_n h.desc.row) fun n hn => ?_
  refine spec_mono (grow_loop steps16 (fun x : alloc.vec.Vec U8 => bytes x.val) (above i)
    (fun j => (pairIdAt O i (dig a.run.sid) (ps j) j).bytes) _ _ _ _ (by omega) ?_ ?_) fun r hr => by rw [hr, ho', digs_map]
  · intro m it it' x k hk e1 e' hx
    unfold keygen.KeyGen.put_pair_ids_loop.body keygen.KeyGen.pair_id
    simp only [e', bind_tc_ok, LawfulMonad.bind_assoc, row_eq]
    step as ⟨x1, h1⟩
    step as ⟨x2, h2⟩
    step as ⟨x3, h3⟩
    step as ⟨x4, h4⟩
    refine spec_bind (cut_key _ (deref_bytes hu) x4 (k := k) (by simpa using hk) (by omega)) fun y hy => ?_
    simp only [lift, bind_tc_ok]
    refine spec_bind (key_id_row hX h.desc.row y _ (dig_slice _) h.party (j := (above i)[k]) (by rw [IsParty, above_val]; omega)) fun z hz => ?_
    rw [← List.flatMap_map, flatMap_bytes_length, ho'] at hx
    simp [-Rust.bytes_length] at hx
    refine spec_bind (extend_bytes rfl (dig_slice z) (by simp [-Rust.bytes_length]; omega)) fun u hu => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hu, hz, hy, List.getElem_map]; rfl
  · intro it it' x e'
    unfold keygen.KeyGen.put_pair_ids_loop.body
    simp [e']
theorem put_images_spec {m : mldsa.ring.Matrix} {A : Mat} (hm : IsMat m A) {shape} (hs : PieceShape shape ρ) (l : Slice U16)
    (hl : ArePieces l.val (dealtBy i)) (out : alloc.vec.Vec U8) (ho : out.val.length ≤ 64) : keygen.KeyGen.put_images a m shape l out
    ⦃ good r => (piecesAt O i rs (dig a.run.sid)).elim (good = false) fun E =>
      good = true ∧ bytes r.val = bytes out.val ++ (E.map fun y => Wide.of (Common.image A y.2)).flatMap wide ⦄ := by
  unfold keygen.KeyGen.put_images keygen.KeyGen.put_images_loop piecesAt
  have := small h.desc.row i i; have := usize_big; have hl' := hl.length
  refine list_loop stepsSize (dealtBy i).length _ (fun k (z : alloc.vec.Vec U8 × Bool) => z.1.val.length ≤ 64 + 4416 * k ∧
    (((dealtBy i).take k).mapM fun C => run O () (piece (hk O (.dealDraw rs (.seed C))) (dig a.run.sid) C)).elim (z.2 = false) fun E =>
      z.2 = true ∧ bytes z.1.val = bytes out.val ++ (E.map fun y => Wide.of (Common.image A y.2)).flatMap wide) _ _ _ _
    (by simp [hl']) (by simpa using ho) ?_ ?_
  · rintro c it it' ⟨x, good⟩ k hk e1 e' ⟨h1, h2⟩
    obtain rfl : k = c.val := by simpa using e1.symm
    unfold keygen.KeyGen.put_images_loop.body keygen.KeyGen.image_of
    simp only [e', bind_tc_ok, lift, whole, row_eq, LawfulMonad.bind_assoc]
    dsimp only at h1 h2
    refine spec_bind (slice_index l c (by omega)) fun d hd => ?_
    have hC : IsSet d (dealtBy i)[c.val].1 := hd ▸ hl.get hk
    refine spec_bind (dealt_seed_spec hX h hC) fun w hw => ?_
    refine spec_bind (piece_at hX h.desc.row hs _ _ ((key_slice w).trans (congrArg B.bytes hw)) (dig_slice _) hC) fun o ho' => ?_
    rw [← run_piece O (), Drew] at ho'
    rw [List.take_succ_eq_append_getElem hk, mapM_concat]
    generalize ((dealtBy i).take c.val).mapM (m := Option) _ = before at h2 ⊢
    generalize run O () (piece _ _ _) = now at ho' ⊢
    rcases now with _ | y
    · obtain rfl : o = none := ho'
      simp only [branch_none, bind_tc_ok, core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual, spec_ok]
      exact ⟨_, rfl, by dsimp only; omega, by cases before <;> rfl⟩
    · obtain ⟨z, rfl, hz⟩ := ho'
      simp only [branch_some, bind_tc_ok, LawfulMonad.bind_assoc]
      refine spec_bind (image_spec m hm z hz (by norm_num)) fun v hv => ?_
      refine spec_bind (put_wide x _ (by rwa [deref_val]) (by show x.val.length + 4416 ≤ _; omega)) fun u hu => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
      · have := length_of hu
        simp only [List.length_append, Rust.bytes_length, wide_length] at this
        dsimp only; omega
      · rcases before with _ | E
        · exact h2
        · exact ⟨h2.1, by rw [hu, h2.2]; simp⟩
  · rintro it it' ⟨x, good⟩ e' ⟨-, h2⟩
    unfold keygen.KeyGen.put_images_loop.body
    simp only [e', bind_tc_ok]
    rw [List.take_length] at h2
    exact (spec_ok _).2 ⟨_, rfl, h2⟩
theorem hidden_images_spec {vw₂ : Dig} (hv : (a.run.views.val.map dig)[2]? = some vw₂) : keygen.KeyGen.hidden_images a ⦃ r =>
    Matches r (piecesAt O i rs (dig a.run.sid)) .nobody fun x E =>
      bytes x.val = (imagesAt O i rs vw₂ (key a.run.rho) E).elim [] fun y => y.1.bytes ++ y.2.flatMap wide ⦄ := by
  unfold keygen.KeyGen.hidden_images
  have := small h.desc.row i i; have := usize_big
  simp only [row_eq, bind_tc_ok, wiped_eq]
  refine spec_bind (dealt_spec h) fun v hv' => ?_
  have hl := hv'.length
  step as ⟨x1, h1⟩
  have h1' : x1.val = min (dealtBy i).length 1 := by simp [h1, hl]
  step as ⟨x2, h2⟩
  refine spec_bind (image_len_row h.desc.row) fun n hn => ?_
  have : n.val * v.len.val ≤ 4416 * 6 := by rw [hn]; simp; omega
  step as ⟨x3, h3⟩
  step as ⟨x4, h4⟩
  have h4' : x4.val = 64 * min (dealtBy i).length 1 + 4416 * (dealtBy i).length := by simp [h4, h3, h2, h1', hn, hl]
  refine spec_bind (alloc.vec.Vec.resize_spec _ _ _ _ rfl) fun z hz => ?_
  have hz' : bytes z.val = List.replicate (64 * min (dealtBy i).length 1) 0 := by
    rw [hz, with_capacity_val, h2, h1']; simp [List.resize, bytes, byte]
  refine spec_bind (expand_a_spec hX h.desc.row.level _) fun m hm => spec_bind (piece_shape_row h.desc.row) fun sh hsh => ?_
  refine spec_bind (put_images_spec hX h hm hsh _ (by rwa [deref_val]) z (by rw [length_of hz']; simp)) ?_
  rintro ⟨good, u⟩ hu
  rcases hE : piecesAt O i rs (dig a.run.sid) with _ | E <;> rw [hE] at hu
  · obtain rfl : good = false := hu
    exact (spec_ok _).2 ⟨_, rfl, rfl⟩
  obtain ⟨rfl, hu⟩ := hu
  have hE' := mapM_length _ _ _ hE
  simp only [uncurry, if_true, lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  refine spec_bind (opening_spec hX h hv) fun op hop => ?_
  refine spec_bind (image_pad_spec hX h.desc hv h.party _ (by
    rw [deref_val, length_of hop, entry_length (opening_shaped vw₂)]; simp only [entryLen, roundNo]; simp) _) fun w hw => ?_
  have hu' : bytes u.slice.val = _ := hu
  refine spec_bind (xor_spec _ _ (by
    rw [length_of hu', deref_val, length_of hw, hz', List.length_append, flatMap_wide_length]; simp [first, h4', hE'])) fun y hy => ?_
  step as ⟨r, hr⟩
  refine ⟨_, rfl, ?_⟩
  beta_reduce
  rw [hr, deref_val, vec_mk_val, hy, hu', deref_val, hw, deref_val, hop, hz', h4', min_one, imagesAt, openingAt]
  split
  · rename_i c
    rw [List.eq_nil_of_length_eq_zero (hE'.trans (by rw [c]; rfl))]; simp [xorBytes]
  · simp only [eb, entryBytes, Option.elim_some, Option.map_some, mul_one]
    rw [pad_bytes, xorBytes_append (by simp), flatMap_wide_xor]
    exact congrArg (· ++ _) (by simpa using xor_zeros (hk O (.image vw₂ i (hk O (.dealDraw rs (.opening vw₂))))).1.bytes)
theorem third_spec {vw₂ : Dig} (hv : ∃ x y, a.run.views.val.map dig = [x, y, vw₂]) {e : Party (G φ κ) → SecondEntry (G φ κ)}
    (h2 : Holds a.run 2 fun j => .two (e j)) (hval : ∀ j, φ.valid (e j).ek) : keygen.KeyGen.third a ⦃ r a' =>
    Matches r (piecesAt O i rs (dig a.run.sid)) .nobody fun x E => let m := thirdAt O i draw rs vw₂ (key a.run.rho) (dig a.run.sid) e E
      bytes x.val = eb (.three m) ++ ((above i).map (parcelAt O i draw rs vw₂ e)).flatMap parcelBytes ∧
      ∃ u g y, a' = { a with upper := u, upper_links := g, mine := y } ∧ bytes y.val = eb (.three m) ∧
        bytes u.val = flat ((above i).map fun j => hk O (.pairKey (giveAt O i draw vw₂ e j))) ∧
        bytes g.val = digs ((above i).map (upAt O i draw vw₂ e)) ⦄ := by
  unfold keygen.KeyGen.third
  have := small h.desc.row i i; have hi : a.i.val = i.val + 1 := h.party
  step as ⟨b, hb⟩
  simp only [row_eq, bind_tc_ok]
  refine spec_bind (succ_n h.desc.row) fun n hn => spec_bind (send_all_spec hX h hv h2 hval b n (by omega) hn) ?_
  rintro ⟨t, q, u, g⟩ ⟨h3, h4, h5, h6⟩
  have h' : Core O p i s { a with upper := u, upper_links := g } draw rs := ⟨h.desc, h.party, h.seed, h.root, h.role⟩
  refine spec_bind (hidden_images_spec hX h' (vw₂ := vw₂) (by obtain ⟨x, y, hv⟩ := hv; rw [hv]; rfl)) fun r hr => ?_
  rcases hE : piecesAt O i rs (dig a.run.sid) with _ | E <;> erw [hE] at hr
  · obtain ⟨x, rfl, hx⟩ := hr
    simp only [branch_err, bind_tc_ok, residual_err, spec_ok]; exact ⟨x, rfl, hx⟩
  obtain ⟨x, rfl, hx⟩ := hr
  simp only [branch_ok, bind_tc_ok]
  refine spec_bind (identifiers_spec hX h' h5) fun ids hids => spec_bind (ids_len_row h.desc.row h.party) fun len hlen => ?_
  rw [if_neg (by have := congrArg List.length hids; simp [idsLen, digs, List.length_flatMap, Function.comp_def] at this hlen ⊢; omega)]
  have hm := entry_small h.desc.row (third_shaped (O := O) i draw rs vw₂ (key a.run.rho) (dig a.run.sid) e hE)
  have e1 : eb (.three (thirdAt O i draw rs vw₂ (key a.run.rho) (dig a.run.sid) e E)) = bytes t.val ++ bytes ids.val ++ bytes x.val := by
    rw [h3, hids, hx]; simp only [entryBytes, idsBytes, thirdAt, Option.elim_none, List.append_nil]
  have l4 : (bytes q.val).length ≤ 5 * 2 ^ 11 := by
    rw [h4, List.flatMap_map, List.length_flatMap]
    refine (List.sum_le_card_nsmul _ (2 ^ 11) fun _ hm => ?_).trans (by simp; omega)
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hm
    exact (parcel_length (parcel_fits i draw rs vw₂ e j)).trans_le (parcelLen_le h.desc.row _ _)
  rw [e1, List.length_append, List.length_append] at hm
  refine spec_bind (join_bytes (deref_bytes rfl) (deref_bytes rfl) (by omega)) fun v1 hv1 => ?_
  refine spec_bind (join_bytes (deref_bytes hv1) (deref_bytes rfl) (by rw [List.length_append]; omega)) fun v2 hv2 => ?_
  refine spec_bind (join_bytes (deref_bytes hv2) (deref_bytes rfl) (by rw [List.length_append, List.length_append]; omega)) fun v3 hv3 => ?_
  rw [spec_ok]
  exact ⟨_, rfl, by rw [hv3, e1, h4], u, g, v2, rfl, by rw [hv2, e1], h5, h6⟩
end Rime.Tie.Keygen
