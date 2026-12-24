import Refine.RimeOpen.Proof.Describe
import Refine.RimeOpen.Proof.LoadModel
import Refine.Rime.Proof.Piece
/-! # piece.rs, and the key check at a place, in the open form -/
noncomputable section
namespace Rime.Tie.OpenTie
attribute [local instance] plainForm
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime Rime.Encoding Sess
open Common hiding fixed
variable [X : rime.Ext] {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n} {O : Oracles φ κ} {row : params.Row}

omit X in
theorem line_gauss : ∀ ℓ ∈ lines, ℓ.dist ≠ .uniform := by decide +kernel
omit X in
theorem gauss_wide : ∀ ℓ ∈ lines, match ℓ.dist with | .gauss a b => 64 ≤ a ∧ 64 ≤ b | .uniform => True := by
  intro ℓ h
  have : ∀ ℓ ∈ lines, 64 ≤ (Refine.Gauss.pieceWidths ℓ.dist).1.1 ∧ 64 ≤ (Refine.Gauss.pieceWidths ℓ.dist).2.1 := by decide +kernel
  have := this ℓ h
  revert this; cases ℓ.dist <;> simp [Refine.Gauss.pieceWidths]
omit X in
theorem lines_tame : ∀ ℓ ∈ lines, ∀ P ∈ ℓ.places, Tame P.nb P.nom ℓ.tilt ℓ.off := by decide +kernel
omit X in
/-- The place that the code reads is that of the model, since a line has one place or one for each rank. -/
theorem place_mod (hℓ : ℓ ∈ lines) {S : Finset (Fin ℓ.n)} (hS : S.card = ℓ.t) {j : Fin ℓ.n} (hj : j ∈ S) :
    ℓ.place (rank S j % ℓ.places.length) = Open.placeOf ℓ j S := by
  have h : ∀ ℓ ∈ lines, ∀ k < ℓ.t, placeCols (ℓ.place (k % ℓ.places.length)) = placeCols (ℓ.place k) := by decide +kernel
  have lt : rank S j < ℓ.t := hS ▸ Finset.card_lt_card (Finset.filter_ssubset.2 ⟨j, hj, lt_irrefl j⟩)
  exact List.singleton_inj.1 (placeCols_inj (congrArg (fun x => [x]) (h ℓ hℓ _ lt)))
omit X in
theorem piece_shape_row (hr : IsLine row ℓ) : piece.piece_shape row ⦃ s => PieceShape s ℓ ⦄ := by
  have h := hr.piece
  have w := gauss_wide ℓ hr.mem
  have fit := (Refine.Gauss.rows_fit.2.1 ℓ hr.mem).1
  unfold piece.piece_shape
  refine spec_bind (array_index _ 0#usize (by decide)) fun a ha => ?_
  step as ⟨a', ha'⟩
  refine spec_bind (array_index _ 1#usize (by decide)) fun b hb => ?_
  step as ⟨b', hb'⟩
  have e1 : a.val = (nats row.piece.val)[0]! := by rw [nats_get, ha]; rfl
  have e2 : b.val = (nats row.piece.val)[1]! := by rw [nats_get, hb]; rfl
  have e : Refine.Gauss.pieceWidths ℓ.dist = ((a'.val, 256), (b'.val, 256)) := by
    have m1 : a'.val = max a.val 64 := by scalar_tac
    have m2 : b'.val = max b.val 64 := by scalar_tac
    rw [m1, m2, e1, e2, h]
    revert w; cases ℓ.dist <;> simp [Refine.Gauss.pieceWidths]
  unfold PieceShape
  rw [e] at fit ⊢
  have := Refine.Gauss.new_spec (a', 256#u64) (b', 256#u64) row.level.l row.level.k
  rw [hr.level.l', hr.level.k] at this
  exact this fit
theorem short_row (hr : IsLine row ℓ) (m : Usize) (hm : m.val < ℓ.places.length) (x : arith.Pair) (hx : Sized x) :
    piece.short row m x ⦃ b => b = Open.checkAt ℓ (ℓ.place m.val) (pair x) ⦄ := by
  unfold piece.short
  simp only [hr.shaped, bind_tc_ok, Bool.false_eq_true, if_false]
  have hl : m.val < row.places.val.length := by rw [hr.places_length]; exact hm
  step as ⟨p, hp⟩
  obtain ⟨-, -, h1, h2, -⟩ : HoldsPlace p (ℓ.places[m.val]) := by
    rw [hp]; simpa using (List.forall₂_iff_get.1 hr.places).2 m.val hl hm
  step as ⟨b, hb⟩
  rw [if_pos (by simp [hb, hr.bases]), Line.place, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm, Option.getD_some, Open.checkAt]
  have := key_check_spec _ hr.level p.nb p.nom row.tilt row.off ℓ.tilt hr.tilt
    (by rw [h1, h2, hr.off]; exact lines_tame ℓ hr.mem _ (List.getElem_mem hm)) x hx
  rwa [h1, h2, hr.off] at this
/-- The key check of a share at the place of its party in a signer set. -/
theorem short_at (hr : IsLine row ℓ) {s i : U16} {S : SignerSet (G φ κ)} {j : Party (G φ κ)} (hs : IsSet s S.1) (hi : IsParty i j)
    (hj : j ∈ S.1) : params.Row.at row s i ⦃ m => ∀ x, Sized x → piece.short row m x ⦃ b => b = (G φ κ).check j S.1 (pair x) ⦄ ⦄ :=
  spec_mono (at_row hr hs hi) fun m hm x hx => by
    have := short_row hr m (by rw [hm]; exact Nat.mod_lt _ (line_facts ℓ hr.mem).2.2.2.2.2.2.1) x hx
    rw [hm, place_mod hr.mem S.2 hj] at this
    exact spec_mono this fun b hb => hb.trans (by dsimp only [G, Open.setting])
theorem attempt_spec (hX : Computes φ O) (hr : IsLine row ℓ) {shape} (hs : PieceShape shape ℓ) (k sid : Slice U8) {K : Key} {s : Dig}
    (h1 : bytes k.val = K.bytes) (h2 : bytes sid.val = s.bytes) {c : U16} {C : PieceSet (G φ κ)} (hc : IsSet c C.1) (r : U8) (hr' : r.val < 64) :
    piece.attempt row shape k sid c r ⦃ x => let y := tryAt O K s C ⟨r.val, hr'⟩
      x.2 = y.isSome ∧ ∀ z ∈ y, IsPair (2 ^ 21) x.1 z ⦄ := by
  have := big; have l1 := of_bytes h1; have l2 := of_bytes h2
  unfold piece.attempt
  refine spec_bind (cut_spec _ k 0#usize (by simp at l1 ⊢; omega)) fun w hw => ?_
  have ek : key w = K := key_of (by rw [hw, ← h1]; simp at l1 ⊢; omega)
  simp only [lift, bind_tc_ok]
  refine spec_bind (h_frame "piece" hr _ (by decide) (by decide)) fun f ⟨a0, l0⟩ => ?_
  refine spec_bind (part_frame a0 _ (by simp at l2; omega)) fun f ⟨a1, l1⟩ => ?_
  refine spec_bind (word_frame a1 _ (by simp at l2; omega)) fun f ⟨a2, l3⟩ => ?_
  refine spec_bind (part_frame a2 _ (by simp at l2 ⊢; omega)) fun f ⟨a3, _⟩ => ?_
  refine spec_bind (public_frame hX a3 _) fun lab hl => ?_
  have el : dig lab = hk O (.piece s C ⟨r.val, hr'⟩) := dig_of (by
    rw [hl, h2, hc, show bytes (Array.to_slice (Array.make 1#usize [r])).val = [.ofNat 256 r.val] by
      rw [to_slice_val]; exact congrArg (fun x => [x]) (Fin.ext (Nat.mod_eq_of_lt (byte r).isLt).symm)]; rfl)
  rw [hr.stock, bind_tc_ok]
  unfold tryAt PieceShape at *
  rw [← el, ← ek]
  dsimp only
  cases hd : ℓ.dist with
  | uniform => exact absurd hd (line_gauss ℓ hr.mem)
  | gauss a b =>
    rw [if_neg (by simp)]
    rw [hd] at hs
    refine spec_mono (gaussian_spec hX hr.level hs w frame.PIECE lab) fun x hx => ?_
    rw [show frame.PIECE.val = 7 by unfold frame.PIECE; rfl] at hx
    have e : PieceDist.draw (.gauss a b) (φ.F.use (key w) (.piece (dig lab))) = gaussianSample (Refine.Gauss.pieceWidths (.gauss a b)).1
      (Refine.Gauss.pieceWidths (.gauss a b)).2 (stringsOf φ (key w) 7 (dig lab)) := rfl
    rw [e]
    generalize gaussianSample _ _ _ = y at hx
    exact ⟨hx.1, fun z hz => by have := hx.2; rwa [Option.mem_def.1 hz] at this⟩
theorem keeps_spec (hr : IsLine row ℓ) {e : arith.Pair} {E : Pair} (he : IsPair (2 ^ 21) e E) :
    piece.keeps row e ⦃ b => b = Open.checkAt ℓ (ℓ.place 0) (scaled E) ⦄ := by
  unfold piece.keeps
  refine spec_bind (zero_pair hr.level) fun z hz => ?_
  step with add_scaled_spec 1#i32 e z he hz as ⟨p, hp⟩
  refine spec_mono (short_row hr 0#usize (line_facts ℓ hr.mem).2.2.2.2.2.2.1 p hp.1) fun b hb => ?_
  rw [hb, hp.2.1]; simp
omit X in
theorem tries_spec (hr : IsLine row ℓ) : piece.tries row ⦃ n => n.val = if ℓ.t < ℓ.n then 1 else 64 ⦄ := by
  have := hr.sizes; have := hr.t; have := hr.n
  unfold piece.tries
  split
  · rw [hr.stock, bind_tc_ok]
    have : ¬ ℓ.t < ℓ.n := by scalar_tac
    simp [*]
  · have : ℓ.t < ℓ.n := by scalar_tac
    simp [*]
omit X in
theorem triesAt_cons (key : Key) (sid : Dig) (C : PieceSet (G φ κ)) (r : Fin 64) (l : List (Fin 64)) : triesAt O key sid C (r :: l) =
    (tryAt O key sid C r).bind fun E => if ℓ.t < ℓ.n ∨ Open.checkAt ℓ (ℓ.place 0) (scaled E) then some (r, E) else triesAt O key sid C l := by
  rw [triesAt, List.foldr_cons, ← triesAt]
theorem search_spec (hX : Computes φ O) (hr : IsLine row ℓ) {shape} (hs : PieceShape shape ℓ) (k sid : Slice U8) {K : Key} {s : Dig}
    (h1 : bytes k.val = K.bytes) (h2 : bytes sid.val = s.bytes) {c : U16} {C : PieceSet (G φ κ)} (hc : IsSet c C.1) (n : U8)
    (hn : n.val = if ℓ.t < ℓ.n then 1 else 64) :
    piece.search row shape k sid c n ⦃ r => Drew r (triesAt O K s C (List.finRange 64)) ⦄ := by
  have h64 : n.val ≤ 64 := by rw [hn]; split <;> decide
  generalize hT : triesAt O K s C (List.finRange 64) = T
  unfold piece.search piece.search_loop
  refine span_loop steps8 _ (fun m (x : Option arith.Pair × Bool) => if x.2 then Drew x.1 T else
    x.1 = none ∧ T = triesAt O K s C ((List.finRange 64).drop m) ∧ (n.val = 1 → m = 0)) _ _ _ _ ⟨rfl, hT.symm, fun _ => rfl⟩ ?_ ?_
  · rintro i it it' ⟨f, ended⟩ - hi e h
    unfold piece.search_loop.body
    simp only [e, bind_tc_ok]
    cases ended with
    | true => exact (spec_ok _).2 (.inl ⟨_, rfl, h⟩)
    | false =>
      obtain ⟨-, h, -⟩ := h
      have hi' : i.val < 64 := by omega
      rw [List.drop_eq_getElem_cons (by simpa using hi'), List.getElem_finRange, triesAt_cons] at h
      have one : piece.try_piece row shape k sid c i n ⦃ x => if x.2 then Drew x.1 T else
          x.1 = none ∧ T = triesAt O K s C ((List.finRange 64).drop (i.val + 1)) ∧ n.val ≠ 1 ⦄ := by
        unfold piece.try_piece
        refine spec_bind (attempt_spec hX hr hs k sid h1 h2 hc i hi') ?_
        rintro ⟨x, good⟩ ⟨g1, g2⟩
        simp only [Fin.cast_mk] at h g1 g2
        generalize tryAt O K s C ⟨i.val, hi'⟩ = y at h g1 g2
        subst g1
        cases y with
        | none => simp only [ct.open, bind_tc_ok]; exact (spec_ok _).2 (by rw [h]; exact rfl)
        | some z =>
          have g2 := g2 z rfl
          rw [Option.bind_some] at h
          simp only [ct.open, bind_tc_ok, Option.isSome_some, if_true]
          split
          · rename_i c1
            have : ℓ.t < ℓ.n := by by_contra m; rw [if_neg m, c1] at hn; simp at hn
            rw [if_pos (.inl this)] at h
            exact (spec_ok _).2 (by rw [h]; exact ⟨x, rfl, g2⟩)
          · rename_i c1
            have c1 : n.val ≠ 1 := fun u => c1 (UScalar.eq_of_val_eq u)
            have : ¬ ℓ.t < ℓ.n := fun m => by rw [if_pos m] at hn; exact c1 hn
            refine spec_bind (keeps_spec hr g2) fun b hb => ?_
            have e : (ℓ.t < ℓ.n ∨ Open.checkAt ℓ (ℓ.place 0) (scaled z) = true) ↔ b = true := by
              rw [hb]; simp [this]
            split
            · rw [if_pos (e.2 ‹_›)] at h
              exact (spec_ok _).2 (by rw [h]; exact ⟨x, rfl, g2⟩)
            · rw [if_neg (mt e.1 ‹_›)] at h
              exact (spec_ok _).2 ⟨rfl, h, c1⟩
      refine spec_bind one ?_
      rintro ⟨x, ended⟩ g
      refine (spec_ok _).2 (.inl ⟨_, rfl, ?_⟩)
      cases ended with
      | true => exact g
      | false => exact ⟨g.1, g.2.1, fun u => absurd u g.2.2⟩
  · rintro it it' ⟨f, ended⟩ e h
    unfold piece.search_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    cases ended with
    | true => exact h
    | false =>
      obtain ⟨rfl, h, h'⟩ := h
      have : n.val = 64 := by split at hn <;> simp_all
      rw [h, this]; exact rfl
theorem piece_at (hX : Computes φ O) (hr : IsLine row ℓ) {shape} (hs : PieceShape shape ℓ) (seed sid : Slice U8)
    {k : Key} {s : Dig} (h1 : bytes seed.val = k.bytes) (h2 : bytes sid.val = s.bytes) {c : U16} {C : PieceSet (G φ κ)} (hc : IsSet c C.1) :
    piece.piece row shape seed sid c ⦃ r => Drew r (pieceAt O k s C) ⦄ := by
  have := big; have l1 := of_bytes h1; have l2 := of_bytes h2
  unfold piece.piece
  simp only [lift, bind_tc_ok]
  refine spec_bind (h_frame "piece/key" hr _ (by decide) (by decide)) fun f ⟨a0, l0⟩ => ?_
  refine spec_bind (part_frame a0 _ (by simp at l1; omega)) fun f ⟨a1, l3⟩ => ?_
  refine spec_bind (part_frame a1 _ (by simp at l1 l2; omega)) fun f ⟨a2, l4⟩ => ?_
  refine spec_bind (word_frame a2 _ (by simp at l1 l2; omega)) fun f ⟨a3, _⟩ => ?_
  refine spec_bind (secret_frame hX a3 _) fun w hw => ?_
  rw [index_full, bind_tc_ok]
  refine spec_bind (tries_spec hr) fun n hn => search_spec hX hr hs _ sid ?_ h2 hc n hn
  rw [to_slice_val, hw, h1, h2, hc]; rfl
end Rime.Tie.OpenTie
