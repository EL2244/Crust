import Refine.Rime87.Proof.Describe
import Refine.Rime87.Proof.Keycheck
import Refine.Rime87.Proof.Sample
/-! # piece.rs -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Tie
variable [Form]
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime Rime.Mldsa87.Encoding Sess
open Common hiding fixed
variable [X : rime.Ext] {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {O : Oracles φ κ} {row : params.Row}

omit X in
theorem IsPair.mono {a b : ℕ} {x : arith.Pair} {y : Pair} (h : IsPair a x y) (hab : a ≤ b) : IsPair b x y :=
  ⟨h.1, h.2.1, fun p hp k hk => by have := h.2.2.1 p hp k hk; omega, fun p hp k hk => by have := h.2.2.2 p hp k hk; omega⟩
omit X in
theorem index_full {N : Usize} (a : Array U8 N) : core.array.Array.index (core.ops.index.IndexSlice
    (core.slice.index.SliceIndexRangeFullSlice U8)) a () = ok a.to_slice := rfl
omit X in
theorem gauss_wide : ∀ ρ ∈ served, match ρ.dist with | .gauss a b => 64 ≤ a ∧ 64 ≤ b | .uniform => True := by
  intro ρ h
  have : ∀ ρ ∈ rows, 64 ≤ (pieceWidths ρ.dist).1.1 ∧ 64 ≤ (pieceWidths ρ.dist).2.1 := by decide +kernel
  have := anyK this (fun _ _ x => x) ρ (served_rows h)
  revert this; cases ρ.dist <;> simp [pieceWidths]
omit X in
open Rime.Lemmas.Sampler in
theorem gauss_narrow : ∀ ρ ∈ served, bound (pieceWidths ρ.dist).1.1 (pieceWidths ρ.dist).1.2 ≤ (2 ^ 12 : ℕ) ∧
    bound (pieceWidths ρ.dist).2.1 (pieceWidths ρ.dist).2.2 ≤ (2 ^ 12 : ℕ) := fun ρ h =>
  anyK (by decide +kernel : ∀ ρ ∈ rows, bound (pieceWidths ρ.dist).1.1 (pieceWidths ρ.dist).1.2 ≤ (2 ^ 12 : ℕ) ∧
    bound (pieceWidths ρ.dist).2.1 (pieceWidths ρ.dist).2.2 ≤ (2 ^ 12 : ℕ)) (fun _ _ x => x) ρ (served_rows h)
omit X in
theorem piece_shape_row (hr : IsRow row ρ) : piece.piece_shape row ⦃ s => PieceShape s ρ ⦄ := by
  have h := hr.piece
  have w := gauss_wide ρ hr.mem
  have fit := (anyK rows_fit (fun _ _ x => x) ρ (masked_rows hr.mem)).2
  unfold piece.piece_shape
  refine spec_bind (array_index _ 0#usize (by decide)) fun a ha => ?_
  step as ⟨a', ha'⟩
  refine spec_bind (array_index _ 1#usize (by decide)) fun b hb => ?_
  step as ⟨b', hb'⟩
  have e1 : a.val = (nats row.piece.val)[0]! := by rw [nats_get, ha]; rfl
  have e2 : b.val = (nats row.piece.val)[1]! := by rw [nats_get, hb]; rfl
  have e : pieceWidths ρ.dist = ((a'.val, 256), (b'.val, 256)) := by
    have m1 : a'.val = max a.val 64 := by scalar_tac
    have m2 : b'.val = max b.val 64 := by scalar_tac
    rw [m1, m2, e1, e2, h]
    revert w; cases ρ.dist <;> simp [pieceWidths]
  unfold PieceShape
  rw [e] at fit ⊢
  have := Refine.Gauss.new_spec (a', 256#u64) (b', 256#u64) row.level.l row.level.k
  rw [hr.level.l', hr.level.k] at this
  exact this fit
theorem short_row (hr : IsRow row ρ) (m : Usize) (hm : m.val = 0) (x : arith.Pair) (hx : Sized x) :
    piece.short row m x ⦃ b => b = keyCheck ρ.nb ρ.nom ρ.tilt ρ.off (pair x) ⦄ := by
  obtain ⟨y, hy, -, -, h1, h2⟩ := hr.places
  unfold piece.short
  have hl : m.val < row.places.val.length := by simp [hy, hm]
  step as ⟨p, hp⟩
  obtain rfl : p = y := by simp [hp, hy, hm]
  rw [hr.shaped, bind_tc_ok, if_neg Bool.false_ne_true]
  step as ⟨b, hb⟩
  rw [if_pos (by simp [hb, hr.bases])]
  exact key_check_row (masked_rows hr.mem) _ hr.level _ _ _ _ h2 h1 hr.tilt hr.off x hx
theorem attempt_spec (hX : Computes φ O) (hr : IsRow row ρ) {shape} (hs : PieceShape shape ρ) (k sid : Slice U8) {K : Key} {s : Dig}
    (h1 : bytes k.val = K.bytes) (h2 : bytes sid.val = s.bytes) {c : U16} {C : PieceSet (G φ κ)} (hc : IsSet c C.1) (r : U8) (hr' : r.val < 64) :
    piece.attempt row shape k sid c r ⦃ x => let y := tryAt O K s C ⟨r.val, hr'⟩
      x.2 = y.isSome ∧ ∀ z ∈ y, IsPair (2 ^ 12) x.1 z ⦄ := by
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
  cases hd : ρ.dist with
  | uniform =>
    rw [if_pos (by simp)]
    exact spec_mono (bounded_spec hX hr.level w lab) fun x hx => ⟨hx.1, fun z hz => (hx.2.2 z hz).mono (by decide)⟩
  | gauss a b =>
    rw [if_neg (by simp)]
    rw [hd] at hs
    have nar := gauss_narrow ρ hr.mem
    rw [hd] at nar
    refine spec_mono (gaussian_tight hX hr.level hs w frame.PIECE lab (2 ^ 12) nar.1 nar.2) fun x hx => ?_
    rw [show frame.PIECE.val = 7 by unfold frame.PIECE; rfl] at hx
    have e : PieceDist.draw (.gauss a b) (Prf.use φ.F (key w) (.piece (dig lab))) = gaussianSample (pieceWidths (.gauss a b)).1
      (pieceWidths (.gauss a b)).2 (stringsOf φ (key w) 7 (dig lab)) := rfl
    rw [e]
    generalize gaussianSample _ _ _ = y at hx
    exact ⟨hx.1, fun z hz => by have := hx.2; rwa [Option.mem_def.1 hz] at this⟩
theorem keeps_spec (hr : IsRow row ρ) {e : arith.Pair} {E : Pair} (he : IsPair (2 ^ 12) e E) :
    piece.keeps row e ⦃ b => b = keyCheck ρ.nb ρ.nom ρ.tilt ρ.off (scaled E) ⦄ := by
  unfold piece.keeps
  refine spec_bind (zero_pair hr.level) fun z hz => ?_
  step with add_scaled_spec 1#i32 e z he hz as ⟨p, hp⟩
  refine spec_mono (short_row hr _ rfl p hp.1) fun b hb => ?_
  rw [hb, hp.2.1]; simp
omit X in
theorem tries_spec (hr : IsRow row ρ) : piece.tries row ⦃ n => n.val = if ρ.t < ρ.n ∨ ρ.dist = .uniform then 1 else 64 ⦄ := by
  have := hr.sizes; have := hr.t; have := hr.n
  unfold piece.tries
  split
  · rw [hr.stock, bind_tc_ok]
    have : ¬ ρ.t < ρ.n := by scalar_tac
    by_cases c : ρ.dist = .uniform <;> simp [*]
  · have : ρ.t < ρ.n := by scalar_tac
    simp [*]
/-- The code's result holds the model's piece. -/
def Drew (r : Option arith.Pair) (y : Option (Fin 64 × Pair)) : Prop := y.elim (r = none) fun y => ∃ x, r = some x ∧ IsPair (2 ^ 12) x y.2
theorem search_spec (hX : Computes φ O) (hr : IsRow row ρ) {shape} (hs : PieceShape shape ρ) (k sid : Slice U8) {K : Key} {s : Dig}
    (h1 : bytes k.val = K.bytes) (h2 : bytes sid.val = s.bytes) {c : U16} {C : PieceSet (G φ κ)} (hc : IsSet c C.1) (n : U8)
    (hn : n.val = if ρ.t < ρ.n ∨ ρ.dist = .uniform then 1 else 64) :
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
      rw [List.drop_eq_getElem_cons (by simpa using hi'), List.getElem_finRange, triesAt] at h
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
            have : ρ.t < ρ.n ∨ ρ.dist = .uniform := by by_contra m; rw [if_neg m, c1] at hn; simp at hn
            rw [if_pos (this.imp id fun u => by simp [Row.keeps, u])] at h
            exact (spec_ok _).2 (by rw [h]; exact ⟨x, rfl, g2⟩)
          · rename_i c1
            have c1 : n.val ≠ 1 := fun u => c1 (UScalar.eq_of_val_eq u)
            have : ¬ (ρ.t < ρ.n ∨ ρ.dist = .uniform) := fun m => by rw [if_pos m] at hn; exact c1 hn
            refine spec_bind (keeps_spec hr g2) fun b hb => ?_
            have e : (ρ.t < ρ.n ∨ ρ.keeps (scaled z) = true) ↔ b = true := by
              rw [hb]; simp [Row.keeps, (not_or.1 this).1, (not_or.1 this).2]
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
theorem piece_at (hX : Computes φ O) (hr : IsRow row ρ) {shape} (hs : PieceShape shape ρ) (seed sid : Slice U8)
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
end Rime.Mldsa87.MaskedForm.Tie
