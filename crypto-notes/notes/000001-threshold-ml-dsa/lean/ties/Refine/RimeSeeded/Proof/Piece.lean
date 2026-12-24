import Refine.RimeSeeded.Proof.Params
import Refine.RimeSeeded.Proof.LoadModel
import Refine.RimeSeeded.Proof.Keycheck
import Refine.Rime.Proof.ShareKeys
/-! # piece.rs, with the bounds of good draws -/
noncomputable section
namespace Rime.Tie.Seeded
attribute [local instance] flagsForm
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime Sess
open Common hiding fixed
open Rime.Encoding hiding entryBytes publicBytes
variable [X : rime.Ext] {φ : Fns} {ρ : Estimates.Row} {κ : Tie.Caps ρ.n} {O : Oracles (ρ := ρ.toRow) φ κ} {row : params.Row}

omit X in
open Refine.Gauss Lemmas.Sampler in
theorem row_fits : ∀ ρ ∈ Estimates.rows, (64 ≤ (pieceWidths ρ.dist).1.1 ∧ 64 ≤ (pieceWidths ρ.dist).2.1) ∧
    Refine.Gauss.Fits (pieceWidths ρ.dist).1 (pieceWidths ρ.dist).2 5 6 ∧ Mild ρ.nb ρ.nom ρ.tilt ρ.off ∧
    bound (pieceWidths ρ.dist).1.1 (pieceWidths ρ.dist).1.2 ≤ (256 : ℕ) ∧ bound (pieceWidths ρ.dist).2.1 (pieceWidths ρ.dist).2.2 ≤ (64 : ℕ) := by
  decide +kernel
theorem gaussian_within (hX : Computes φ O) {l : params.Level} (hl : Is65 l) {s : gauss.Shape} {v₁ v₂ : ℕ × ℕ}
    (hs : Refine.Gauss.IsShape s v₁ v₂ 5 6) (k : Array U8 32#usize) (purpose : U8) (label : Array U8 64#usize) {b b' : ℕ}
    (h₁ : Lemmas.Sampler.bound v₁.1 v₁.2 ≤ b) (h₂ : Lemmas.Sampler.bound v₂.1 v₂.2 ≤ b') (hb : b' ≤ b) :
    sample.gaussian l s k purpose label ⦃ r => let y := gaussianSample v₁ v₂ (stringsOf φ (key k) purpose.val (dig label))
      r.2 = y.isSome ∧ IsPair b r.1 (y.getD 0) ∧ In (-(b' : ℤ)) (b' + 1) r.1.two.val ⦄ := by
  unfold sample.gaussian
  step with Refine.Gauss.blocks_spec hs as ⟨n, hn⟩
  refine spec_bind (blocks_of hX k purpose 0#u32 n label (by simp [hn]) (by simp [hn])) fun w ⟨hw, hf⟩ => ?_
  have hs' : Refine.Gauss.strings w.val = stringsOf φ (key k) purpose.val (dig label) :=
    funext fun m => (hf m (by have := m.isLt; omega)).trans (by simp [stringsOf])
  rw [hn] at hw
  step with zero_spec l as ⟨z, z1, z2⟩
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  have dv : (alloc.vec.Vec.deref w).val = w.val := by simp [alloc.vec.Vec.deref]
  refine spec_bind (Refine.Gauss.sample_spec hs _ _ _ (by rw [dv]; exact hw) (by show z.one.val.length = 5; simp [z1, hl.l'])
    (by show z.two.val.length = 6; simp [z2, hl.k])) ?_
  rintro ⟨good, o1, o2⟩ hd
  have ag := Refine.Gauss.agrees v₁ v₂ _ _ _ _ hd
  rw [dv, hs'] at ag
  dsimp only at hd ag ⊢
  simp only [Std.uncurry_apply_pair]
  have hm : ∃ m : I32, core.num.I32.wrapping_neg (core.convert.num.FromI32Bool.from good) = ok m ∧ m.val = if good then -1 else 0 := by
    cases good
    exacts [⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩]
  obtain ⟨m, e, hm⟩ := hm
  simp only [e, bind_tc_ok, core.hint.black_box]
  have h2 : m.val = -1 ∨ m.val = 0 := by rw [hm]; cases good <;> simp
  refine spec_bind (keep_spec m h2 o1) fun a ⟨a1, a2⟩ => spec_bind (keep_spec m h2 o2) fun c ⟨c1, c2⟩ => (spec_ok _).2 ?_
  rw [ag]
  obtain ⟨l1, l2⟩ := hd.lengths
  have inn (b : ℕ) (B : ℤ) (x y : List Poly) (n : ℕ) (hx : x.length = n) (hy : y.length = n) (hB : B ≤ b)
      (hb' : ∀ j < n, ∀ c < 256, |Refine.Gauss.coeff y j c| ≤ B)
      (h : ∀ l < y.length, ∀ k < 256, co1 x[l]! k = if m.val = -1 then co1 y[l]! k else 0) : In (-(b : ℤ)) ((b : ℤ) + 1) x := by
    intro p hp k hk
    obtain ⟨j, hj, rfl⟩ := mem_get hp
    rw [h j (by omega) k hk]
    have := abs_le.1 (hb' j (by omega) k hk)
    have e : Refine.Gauss.coeff y j k = co1 y[j]! k := rfl
    split_ifs <;> constructor <;> omega
  refine ⟨by cases good <;> rfl, ⟨⟨a1.trans l1, c1.trans l2⟩, ?_, inn b _ _ _ 5 (a1.trans l1) l1 h₁ hd.one_le.2 a2,
    inn b _ _ _ 6 (c1.trans l2) l2 (h₂.trans (by exact_mod_cast hb)) hd.two_le.2 c2⟩, inn b' _ _ _ 6 (c1.trans l2) l2 h₂ hd.two_le.2 c2⟩
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · show co1 a.val[i.val / 256]! (i.val % 256) = _
    rw [a2 _ (by have := i.isLt; omega) _ (by omega), hm]; cases good <;> rfl
  · show co1 c.val[i.val / 256]! (i.val % 256) = _
    rw [c2 _ (by have := i.isLt; omega) _ (by omega), hm]; cases good <;> rfl

/-- x holds a piece: its first part lies within 256 and its second within 64. -/
def IsPiece (x : arith.Pair) (y : Pair) : Prop := IsPair 256 x y ∧ In (-(64 : ℕ)) ((64 : ℕ) + 1) x.two.val
omit X in
theorem IsPair.piece {x : arith.Pair} {y : Pair} {b : ℕ} (h : IsPair b x y) (hb : b ≤ 64) : IsPiece x y :=
  ⟨h.mono (by omega), (h.mono hb).2.2.2⟩
omit X in
theorem piece_shape_row (hr : IsRow row ρ) : piece.piece_shape row ⦃ s => PieceShape s ρ ⦄ := by
  have h := hr.piece
  have w := (row_fits ρ hr.mem).1
  have fit := (row_fits ρ hr.mem).2.1
  unfold piece.piece_shape
  refine spec_bind (array_index _ 0#usize (by decide)) fun a ha => ?_
  step as ⟨a', ha'⟩
  refine spec_bind (array_index _ 1#usize (by decide)) fun b hb => ?_
  step as ⟨b', hb'⟩
  have e1 : a.val = (nats row.piece.val)[0]! := by rw [nats_get, ha]; rfl
  have e2 : b.val = (nats row.piece.val)[1]! := by rw [nats_get, hb]; rfl
  have e : Refine.Gauss.pieceWidths ρ.dist = ((a'.val, 256), (b'.val, 256)) := by
    have m1 : a'.val = max a.val 64 := by scalar_tac
    have m2 : b'.val = max b.val 64 := by scalar_tac
    rw [m1, m2, e1, e2, h]
    revert w; cases ρ.dist <;> simp [Refine.Gauss.pieceWidths]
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
  have := key_check_wide _ hr.level p.nb p.nom row.tilt row.off ρ.tilt hr.tilt (by rw [h1, h2, hr.off]; exact (row_fits ρ hr.mem).2.2.1) x hx
  rwa [h1, h2, hr.off] at this
theorem attempt_spec (hX : Computes φ O) (hr : IsRow row ρ) {shape} (hs : PieceShape shape ρ) (k sid : Slice U8) {K : Key} {s : Dig}
    (h1 : bytes k.val = K.bytes) (h2 : bytes sid.val = s.bytes) {c : U16} {C : PieceSet (G φ κ)} (hc : IsSet c C.1) (r : U8) (hr' : r.val < 64) :
    piece.attempt row shape k sid c r ⦃ x => let y := tryAt O K s C ⟨r.val, hr'⟩
      x.2 = y.isSome ∧ ∀ z ∈ y, IsPiece x.1 z ⦄ := by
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
    exact spec_mono (bounded_spec hX hr.level w lab) fun x hx => ⟨hx.1, fun z hz => IsPair.piece (hx.2.2 z hz) (by decide)⟩
  | gauss a b =>
    rw [if_neg (by simp)]
    have near := (row_fits ρ hr.mem).2.2.2
    rw [hd] at hs near
    refine spec_mono (gaussian_within hX hr.level hs w frame.PIECE lab near.1 near.2 (by decide)) fun x hx => ?_
    rw [show frame.PIECE.val = 7 by unfold frame.PIECE; rfl] at hx
    have e : PieceDist.draw (.gauss a b) (φ.F.use (key w) (.piece (dig lab))) = gaussianSample (Refine.Gauss.pieceWidths (.gauss a b)).1
      (Refine.Gauss.pieceWidths (.gauss a b)).2 (stringsOf φ (key w) 7 (dig lab)) := rfl
    rw [e]
    generalize gaussianSample _ _ _ = y at hx
    exact ⟨hx.1, fun z hz => by have := hx.2; rwa [Option.mem_def.1 hz] at this⟩
omit X in
theorem tries_spec (hr : IsRow row ρ) : piece.tries row ⦃ n => n = 1#u8 ⦄ := by
  have := sizes ρ hr.mem; have := hr.t; have := hr.n
  unfold piece.tries
  rw [if_neg (by scalar_tac)]; simp
/-- The code's result holds the model's piece. -/
def Drew (r : Option arith.Pair) (y : Option (Fin 64 × Pair)) : Prop := y.elim (r = none) fun y => ∃ x, r = some x ∧ IsPiece x y.2
theorem search_spec (hX : Computes φ O) (hr : IsRow row ρ) {shape} (hs : PieceShape shape ρ) (k sid : Slice U8) {K : Key} {s : Dig}
    (h1 : bytes k.val = K.bytes) (h2 : bytes sid.val = s.bytes) {c : U16} {C : PieceSet (G φ κ)} (hc : IsSet c C.1) :
    piece.search row shape k sid c 1#u8 ⦃ r => Drew r ((tryAt O K s C 0).map (0, ·)) ⦄ := by
  unfold piece.search piece.search_loop
  refine span_loop steps8 _ (fun m (x : Option arith.Pair × Bool) => if m = 0 then x.2 = false else Drew x.1 ((tryAt O K s C 0).map (0, ·)))
    _ _ _ _ rfl ?_ ?_
  · rintro i it it' ⟨f, ended⟩ - hi e h
    have i0 : i.val = 0 := by simpa using hi
    rw [if_pos i0] at h
    obtain rfl : ended = false := h
    unfold piece.search_loop.body piece.try_piece
    simp only [e, bind_tc_ok, Bool.false_eq_true, if_false, LawfulMonad.bind_assoc]
    refine spec_bind (attempt_spec hX hr hs k sid h1 h2 hc i (by omega)) ?_
    rintro ⟨x, good⟩ ⟨g1, g2⟩
    simp only [i0] at g1 g2
    change good = (tryAt O K s C 0).isSome at g1
    change ∀ z ∈ tryAt O K s C 0, _ at g2
    generalize tryAt O K s C 0 = y at g1 g2
    subst g1
    cases y with
    | none =>
      simp only [ct.open, bind_tc_ok, Option.isSome_none, Bool.false_eq_true, if_false]
      refine Eq.mpr (congrArg (fun x => x ⦃ _ ⦄) (bind_tc_ok _ _)) ((spec_ok _).2 (Or.inl ⟨_, rfl, ?_⟩))
      rw [if_neg (by omega)]; exact rfl
    | some z =>
      simp only [ct.open, bind_tc_ok, Option.isSome_some, if_true]
      refine Eq.mpr (congrArg (fun x => x ⦃ _ ⦄) (bind_tc_ok _ _)) ((spec_ok _).2 (Or.inl ⟨_, rfl, ?_⟩))
      rw [if_neg (by omega)]; exact ⟨x, rfl, g2 z rfl⟩
  · rintro it it' ⟨f, ended⟩ e h
    unfold piece.search_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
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
  refine spec_bind (tries_spec hr) fun n hn => ?_
  subst hn
  refine search_spec hX hr hs _ sid ?_ h2 hc
  rw [to_slice_val, hw, h1, h2, hc]; rfl
end Rime.Tie.Seeded
