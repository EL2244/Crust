import Refine.RimeWider.Proof.Rows
import Refine.AllLive.Proof.Piece
/-! # Draws, sums, reductions and images -/
noncomputable section
namespace Refine.RimeWider
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)
open AllLive.Tie (get_set slice_index vec_index fill_list fill_held replicate_get word_at copies_spec fqs_apply toVec_vq)
open Refine.Mldsa (read_spec set_get slice_set_get repeat_get rq vq q_val Q_val size32)

/-! ## Coefficients -/
namespace Piece
theorem co_at {ty : IScalarTy} (v : List (Array (IScalar ty) 256#usize)) (l j : ℕ) (hj : j < 256) :
    co v (256 * l + j) = ((v[l]!).val[j]!).val := by
  rw [co, show (256 * l + j) / 256 = l by omega, show (256 * l + j) % 256 = j by omega]
theorem coef_add (a b : Pair) (p : ℕ) : coef (a + b) p = coef a p + coef b p := by
  unfold coef; split_ifs <;> simp
theorem coef_zero (p : ℕ) : coef 0 p = 0 := by unfold coef; split_ifs <;> rfl
theorem coef_fst (a : Pair) (p : Fin (5 * 256)) : coef a p.val = a.1 p := by unfold coef; rw [dif_pos p.isLt]
theorem coef_snd (a : Pair) (p : Fin (6 * 256)) : coef a (1280 + p.val) = a.2 p := by
  unfold coef
  rw [dif_neg (by omega), dif_pos (by have := p.isLt; omega)]
  exact congrArg a.2 (Fin.ext (Nat.add_sub_cancel_left ..))
theorem eleven : params.L + params.K ⦃ n => n = 11#usize ⦄ := by
  rw [L_val, K_val]; step as ⟨n, hn⟩; scalar_tac
theorem vec_zeros {ty : IScalarTy} (z : IScalar ty) (hz : z.val = 0) :
    IsVec (List.replicate 11 (Array.repeat 256#usize z)) 0 := ⟨by simp, fun p hp => by
  rw [co, replicate_get _ _ _ (by omega), repeat_get _ _ _ (by simp; omega), coef_zero, hz]⟩

end Piece
open Piece

@[step] theorem zero_long_spec : piece.zero_long ⦃ x => IsVec x.val 0 ⦄ := by
  unfold piece.zero_long
  refine spec_bind eleven ?_
  rintro _ rfl
  refine spec_bind (copies_spec _ (fun _ => rfl) _ _) fun a ha => (spec_ok _).2 ?_
  rw [ha]; exact vec_zeros _ rfl
theorem Piece.zero_spec : piece.zero ⦃ x => x.val.length = 11 ⦄ := by
  unfold piece.zero
  refine spec_bind eleven ?_
  rintro _ rfl
  refine spec_bind (copies_spec _ (fun _ => rfl) _ _) fun a ha => (spec_ok _).2 ?_
  rw [ha]; simp

/-! ## Draws -/
theorem draw_spec {s : gauss.Shape} {v : (ℕ × ℕ) × (ℕ × ℕ)} (h : IsShape s v.1 v.2 5 6) (bl : Slice Refine.Gauss.Block) (o : Stream)
    (hb : bl.val.map (bytes ·.val) = blocks o 320) : piece.draw s bl ⦃ x good =>
      ∃ y, IsVec x.val y ∧ Small (reach v) y ∧ sample v o = if good then some y else none ⦄ := by
  have hl : bl.val.length = 320 := by
    have k := congrArg List.length hb
    rwa [blocks, List.length_map, List.length_map, List.length_range] at k
  have e : Refine.Gauss.strings bl.val = fun m => o.cut (136 * m.val) 136 := by
    funext m
    have hm : m.val < bl.val.length := by rw [hl]; exact m.isLt
    have k := congrArg (·[m.val]?) hb
    simp only [blocks, List.getElem?_map, List.getElem?_range m.isLt, Option.map_some,
      List.getElem?_eq_getElem hm, Option.some.injEq] at k
    rw [Refine.Gauss.strings, getElem!_pos bl.val m.val hm, Rust.fixed, k, fix_ofFn]
  unfold piece.draw
  refine spec_bind zero_spec fun z hz => ?_
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  rw [L_val]
  have lz : z.slice.val.length = 11 := hz
  refine spec_bind (core.slice.Slice.split_at_mut.spec z.slice 5#usize (by simp only [Slice.length]; scalar_tac)) ?_
  rintro ⟨⟨x, y⟩, back⟩ ⟨h1, h2, -, -, h5⟩
  simp only [Slice.length] at h1 h2 h5
  have h1' : x.val.length = 5 := h1
  have h2' : y.val.length = 6 := by rw [h2, lz]; rfl
  simp only [uncurry_apply_pair]
  refine spec_bind (Refine.Gauss.sample_spec h bl x y hl h1' h2') ?_
  rintro ⟨good, one, two⟩ d
  obtain ⟨l1, l2⟩ := d.lengths
  dsimp only at l1 l2 d
  have j : (back (one, two)).val = one.val ++ two.val := (h5 one two l1 (by rw [l2, lz]; rfl)).1
  refine (spec_ok _).2 ⟨(flat 5 one.val, flat 6 two.val), ⟨?_, fun p hp => ?_⟩, fun p => ?_, ?_⟩
  · show (back (one, two)).val.length = 11
    rw [j, List.length_append, l1, l2]
  · show co (back (one, two)).val p = _
    rw [j, co]
    unfold coef
    split_ifs with a b
    · rw [List.getElem!_eq_getElem?_getD (l := _ ++ _), List.getElem?_append_left (by omega), ← List.getElem!_eq_getElem?_getD]; rfl
    · rw [List.getElem!_eq_getElem?_getD (l := _ ++ _), List.getElem?_append_right (by omega), ← List.getElem!_eq_getElem?_getD, l1,
        show p / 256 - 5 = (p - 1280) / 256 by omega, show p % 256 = (p - 1280) % 256 by omega]; rfl
    · omega
  · have b1 := (abs_nonneg _).trans (d.one_le.2 0 (by omega) 0 (by omega))
    unfold coef
    split_ifs with a b
    · exact (d.one_le.2 _ (by dsimp only; omega) _ (by dsimp only; omega)).trans (le_max_left ..)
    · exact (d.two_le.2 _ (by dsimp only; omega) _ (by dsimp only; omega)).trans (le_max_right ..)
    · exact b1.trans (le_max_left ..)
  · rw [sample, ← e]; exact Refine.Gauss.agrees _ _ _ _ _ _ d
theorem shape_spec (a : Array (U64 × U64) 2#usize) (h : Refine.Gauss.Fits (variances a).1 (variances a).2 5 6) :
    piece.shape a ⦃ s => IsShape s (variances a).1 (variances a).2 5 6 ⦄ := by
  unfold piece.shape
  refine spec_bind (read_spec a _ (by simp)) fun p hp => spec_bind (read_spec a _ (by simp)) fun p' hp' => ?_
  rw [L_val, K_val, hp, hp']
  exact Refine.Gauss.new_spec _ _ _ _ h
theorem piece_shape_spec {x : params.Row} {ρ : Row} (h : IsRow x ρ) : piece.piece_shape x ⦃ s => IsShape s ρ.piece.1 ρ.piece.2 5 6 ⦄ := by
  have := shape_spec x.piece (h.widths.1 ▸ (tame h.listed).fits.1)
  rwa [h.widths.1] at this
theorem noise_shape_spec {x : params.Row} {ρ : Row} (h : IsRow x ρ) : piece.noise_shape x ⦃ s => IsShape s ρ.noise.1 ρ.noise.2 5 6 ⦄ := by
  have := shape_spec x.noise (h.widths.2 ▸ (tame h.listed).fits.2.1)
  rwa [h.widths.2] at this
theorem piece_spec [rime_wider.Ext] {φ : Fns} (hX : Computes φ) {ρ : Row} {s : gauss.Shape} (h : IsShape s ρ.piece.1 ρ.piece.2 5 6)
    (seed : Slice U8) (salt : Array U8 64#usize) (m : Usize) : piece.piece s seed salt m ⦃ x good => ∃ y, IsVec x.val y ∧
      Small (reach ρ.piece) y ∧ RimeWider.piece φ ρ (bytes seed.val) (bytes salt.val) m.val = if good then some y else none ⦄ := by
  unfold piece.piece
  refine spec_bind (Refine.Gauss.blocks_spec h) fun n hn => ?_
  have hn' : n.val = 320 := hn
  refine spec_bind (hX.piece seed salt m n (by omega)) fun w hw => ?_
  exact draw_spec h _ _ (by rw [deref_val, hw, hn'])

/-! ## Loops over the cells of a vector -/
theorem add_small_spec (x : Slice Long) (v : Slice SignedPoly) {a b : Pair} {A B : ℤ} (hx : IsVec x.val a) (hv : IsVec v.val b)
    (ha : Small A a) (hb : Small B b) (h : A + B < 2 ^ 63) : piece.add_small x v ⦃ y => IsVec y.val (a + b) ⦄ := by
  unfold piece.add_small piece.add_small_loop0
  refine spec_bind eleven ?_
  rintro _ rfl
  refine spec_mono (fill_held (fun s : Slice Long => s.val) (fun _ => True) id _
    (fun l (u : Long) => ∀ j < 256, (u.val[j]!).val = coef (a + b) (256 * l + j)) 11#usize x hx.1.symm trivial ?_ ?_) ?_
  · intro l it it' s hl e ls _ same
    have hl' : l.val < 11 := hl
    have ls' : s.val.length = 11 := ls
    unfold piece.add_small_loop0.body piece.add_small_loop0_loop0
    simp only [e, bind_tc_ok]
    refine spec_bind (index_loop _ (fun k (z : Slice Long) => ∃ u : Long, z.val = s.val.set l.val u ∧
      ∀ j < 256, (u.val[j]!).val = coef a (256 * l.val + j) + if j < k then coef b (256 * l.val + j) else 0)
      (fun z => ∃ u : Long, z.val = s.val.set l.val u ∧ ∀ j < 256, (u.val[j]!).val = coef (a + b) (256 * l.val + j)) _ _ _ (by simp)
      ⟨s.val[l.val]!, by rw [getElem!_pos s.val l.val (by omega), List.set_getElem_self], fun j hj => ?_⟩ ?_ ?_) ?_
    · rw [same, ← co_at _ _ _ hj, hx.2 _ (by omega)]; simp
    · rintro j it it' z hj e ⟨u, hz, hu⟩
      have hj' : j.val < 256 := by simpa using hj
      have lz : z.val.length = 11 := by rw [hz, List.length_set, ls']
      have zl : z.val[l.val]! = u := by rw [hz, get_set _ _ _ _ (by omega), if_pos rfl]
      unfold piece.add_small_loop0_loop0.body
      simp only [e, bind_tc_ok, lift]
      refine spec_bind (slice_index v l (by rw [hv.1]; omega)) fun c hc => spec_bind (read_spec c j (by simpa using hj')) fun i hi => ?_
      refine spec_bind (slice_index z l (by omega)) fun c1 hc1 => spec_bind (read_spec c1 j (by simpa using hj')) fun i2 hi2 => ?_
      have v1 : i.val = coef b (256 * l.val + j.val) := by rw [hi, hc, ← co_at _ _ _ hj', hv.2 _ (by omega)]
      have v2 : i2.val = coef a (256 * l.val + j.val) := by rw [hi2, hc1, zl, hu _ hj', if_neg (by omega), add_zero]
      have b1 := abs_le.1 (ha (256 * l.val + j.val))
      have b2 := abs_le.1 (hb (256 * l.val + j.val))
      have up : (core.convert.num.FromI64I32.from i).val = i.val := by simp
      step as ⟨i3, hi3⟩
      step as ⟨a2, back, ha2, hback⟩
      step as ⟨a3, ha3⟩
      rw [← getElem!_pos, zl] at ha2
      refine ⟨_, rfl, a3, by rw [hback, Slice.set_val_eq, hz, List.set_set], fun t ht => ?_⟩
      rw [ha3, set_get _ _ _ _ (by simpa using hj'), ha2]
      by_cases c : t = j.val
      · rw [if_pos c, if_pos (by omega), hi3, up, v1, v2, c]
      · rw [if_neg c, hu t ht]; congr 1; exact if_congr (by omega) rfl rfl
    · rintro it it' z e ⟨u, hz, hu⟩
      simp only [piece.add_small_loop0_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, u, hz, fun j hj => by rw [hu j hj, if_pos (by simpa using hj), coef_add]⟩
    · rintro z ⟨u, hz, hu⟩
      exact (spec_ok _).2 ⟨z, u, hu, hz, trivial, rfl⟩
  · intro it it' s e
    simp [piece.add_small_loop0.body, e]
  · rintro y ⟨y', e, -, ly, hy⟩
    obtain rfl : y = y' := e
    refine ⟨ly, fun p hp => ?_⟩
    rw [co, hy _ (show p / 256 < 11 by omega) _ (by omega), Nat.div_add_mod]
theorem reduce_spec (x : alloc.vec.Vec Long) (_hl : x.val.length ≤ 11) (h : ∀ p < 256 * x.val.length, |co x.val p| < 2 ^ 50) :
    piece.reduce x ⦃ w => w.val.length = x.val.length ∧ AllRed w.val x.val.length ∧
      ∀ p < 256 * x.val.length, (word w.val p : Fq) = co x.val p ⦄ := by
  unfold piece.reduce piece.reduce_loop0
  refine spec_bind (copies_spec _ (fun _ => rfl) _ _) fun o ho => ?_
  simp only [wipe.Wiped.new, bind_tc_ok]
  refine spec_mono (fill_held (fun s : alloc.vec.Vec Poly => s.val) (fun _ => True) id _
    (fun l (u : Poly) => ∀ j < 256, ((u.val[j]!).val : ℤ) = co x.val (256 * l + j) % q) x.len o (by simp [ho]) trivial ?_ ?_) ?_
  · intro l it it' s hl e ls _ _
    have hl' : l.val < x.val.length := by simpa using hl
    have ls' : s.val.length = x.val.length := by simpa using ls
    unfold piece.reduce_loop0.body piece.reduce_loop0_loop0
    simp only [e, bind_tc_ok]
    refine spec_bind (index_loop _ (fun k (z : alloc.vec.Vec Poly) => ∃ u : Poly, z.val = s.val.set l.val u ∧
      ∀ j < k, ((u.val[j]!).val : ℤ) = co x.val (256 * l.val + j) % q)
      (fun z => ∃ u : Poly, z.val = s.val.set l.val u ∧ ∀ j < 256, ((u.val[j]!).val : ℤ) = co x.val (256 * l.val + j) % q) _ _ _ (by simp)
      ⟨s.val[l.val]!, by rw [getElem!_pos s.val l.val (by omega), List.set_getElem_self], by simp⟩ ?_ ?_) ?_
    · rintro j it it' z hj e ⟨u, hz, hu⟩
      have hj' : j.val < 256 := by simpa using hj
      have lz : z.val.length = x.val.length := by rw [hz, List.length_set, ls']
      have zl : z.val[l.val]! = u := by rw [hz, get_set _ _ _ _ (by omega), if_pos rfl]
      unfold piece.reduce_loop0_loop0.body
      simp only [e, bind_tc_ok]
      refine spec_bind (vec_index x l hl') fun c hc => spec_bind (read_spec c j (by simpa using hj')) fun i hi => ?_
      have v1 : i.val = co x.val (256 * l.val + j.val) := by rw [hi, hc, co_at _ _ _ hj']
      have b1 := abs_lt.1 (h (256 * l.val + j.val) (by omega))
      refine spec_bind (Refine.Mldsa.reduce_signed_spec i (by omega)) fun i1 hi1 => ?_
      step as ⟨a2, back, ha2, hback⟩
      step as ⟨a3, ha3⟩
      rw [← getElem!_pos, zl] at ha2
      refine ⟨_, rfl, a3, by rw [hback, alloc.vec.Vec.set_val_eq, hz, List.set_set], fun t ht => ?_⟩
      rw [ha3, set_get _ _ _ _ (by simpa using hj'), ha2]
      by_cases c : t = j.val
      · rw [if_pos c, hi1, v1, c]
      · rw [if_neg c, hu t (by omega)]
    · rintro it it' z e ⟨u, hz, hu⟩
      simp only [piece.reduce_loop0_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, u, hz, hu⟩
    · rintro z ⟨u, hz, hu⟩
      exact (spec_ok _).2 ⟨z, u, hu, hz, trivial, rfl⟩
  · intro it it' s e
    simp [piece.reduce_loop0.body, e]
  · rintro y ⟨y', e, -, ly, hy⟩
    obtain rfl : y = y' := e
    have ly' : y.val.length = x.val.length := by simpa using ly
    have hy' : ∀ l < x.val.length, ∀ j < 256, (((y.val[l]!).val[j]!).val : ℤ) = co x.val (256 * l + j) % q :=
      fun l hl => hy l (by simpa using hl)
    refine ⟨ly', ⟨ly'.ge, fun l hl j hj => ?_⟩, fun p hp => ?_⟩
    · have := hy' l hl j hj
      have := Int.emod_lt_of_pos (co x.val (256 * l + j)) (show (0 : ℤ) < q by decide)
      show ((y.val[l]!).val[j]!).val < q
      omega
    · have := hy' (p / 256) (by omega) (p % 256) (by omega)
      rw [Nat.div_add_mod] at this
      show (((y.val[p / 256]!).val[p % 256]!).val : Fq) = _
      rw [← Int.cast_natCast, this, ZMod.intCast_mod]
theorem scale_by_spec (x : Slice Poly) (a : U32) (hx : AllRed x.val x.val.length) (ha : a.val < q) : piece.scale_by x a ⦃ y =>
    y.val.length = x.val.length ∧ AllRed y.val x.val.length ∧ ∀ p < 256 * x.val.length, (word y.val p : Fq) = a.val * word x.val p ⦄ := by
  unfold piece.scale_by piece.scale_by_loop
  refine spec_mono (fill_held (fun s : Slice Poly => s.val) (fun _ => True) id _
    (fun l (u : Poly) => Red u ∧ rq u = (rq x.val[l]!).map ((a.val : Fq) * ·)) x.len x (by simp) trivial ?_ ?_) ?_
  · intro l it it' s hl e ls _ same
    have hl' : l.val < x.val.length := by simpa using hl
    have ls' : s.val.length = x.val.length := by simpa using ls
    unfold piece.scale_by_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨b, back, hb, hback⟩
    rw [← getElem!_pos, same] at hb
    refine spec_bind (Refine.Mldsa.scale_spec b a (hb ▸ hx.2 _ hl') ha) fun u ⟨u1, u2⟩ => (spec_ok _).2 ?_
    refine ⟨back u, u, u1, hb ▸ u2, ?_, ?_⟩
    exacts [by rw [hback]; simp, by simp]
  · intro it it' s e
    simp [piece.scale_by_loop.body, e]
  · rintro y ⟨y', e, -, ly, hy⟩
    obtain rfl : y = y' := e
    have ly' : y.val.length = x.val.length := by simpa using ly
    refine ⟨ly', ⟨ly'.ge, fun l hl => (hy l (by simpa using hl)).1⟩, fun p hp => ?_⟩
    have := congrArg (·[p % 256]'(by omega)) (hy (p / 256) (by simp; omega)).2
    simpa only [rq, word, Vector.getElem_map, Vector.getElem_ofFn] using this

/-! ## Images -/
theorem image_spec {a : mldsa.ring.Matrix} {A : Mat} (ha : IsMat a A) (x : Slice Poly) (hl : x.val.length = 11) (hx : AllRed x.val 11) :
    piece.image a x ⦃ w => w.val.length = 6 ∧ AllRed w.val 6 ∧ fqs 6 w.val = A.app (fqs 5 x.val) + fqs 6 (x.val.drop 5) ⦄ := by
  obtain ⟨B, hB, rfl⟩ := ha
  unfold piece.image piece.image_loop
  rw [L_val, K_val]
  refine spec_bind (copies_spec _ (fun _ => rfl) _ _) fun v hv => ?_
  simp only [wipe.Wiped.new, bind_tc_ok]
  step as ⟨s, hs, hs'⟩
  have gs (l : ℕ) (h : l < 5) : s.val[l]! = x.val[l]! := by
    rw [hs, List.slice, List.drop_zero]
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_take, if_pos h]
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  have lo : v.slice.val.length = 6 := by rw [show v.slice.val = v.val from rfl, hv]; simp
  refine spec_bind (Refine.Mldsa.times_spec a B s v.slice hB
    ⟨by simpa using hs'.ge, fun l h => gs l h ▸ hx.2 l (by omega)⟩ lo.ge) fun t ⟨t1, t2, t3, _⟩ => ?_
  refine spec_bind (fill_held (fun s : alloc.vec.Vec Poly => s.val) (fun _ => True) id _ (fun l (u : Poly) => Red u ∧
    rq u = Vector.zipWith (· + ·) (rq t.val[l]!) (rq x.val[5 + l]!)) 6#usize (⟨t⟩ : alloc.vec.Vec Poly)
    (t3.trans lo).symm trivial ?_ ?_) ?_
  · intro l it it' s hl e ls _ same
    have hl' : l.val < 6 := hl
    unfold piece.image_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    rw [L_val]
    step as ⟨b, back, hb, hback⟩
    rw [← getElem!_pos, same] at hb
    step as ⟨i, hi⟩
    refine spec_bind (slice_index x i (by omega)) fun c hc => ?_
    refine spec_bind (Refine.Mldsa.add_assign_spec b c (hb ▸ t1.2 _ hl') (hc ▸ hx.2 _ (by omega))) fun w ⟨w1, w2⟩ => (spec_ok _).2 ?_
    refine ⟨back w, w, w1, by rw [w2, hc, hb, hi]; rfl, ?_, ?_⟩
    exacts [by rw [hback]; simp, by simp]
  · intro it it' s e
    simp [piece.image_loop.body, e]
  rintro w ⟨w', e, -, l2, k2⟩
  obtain rfl : w = w' := e
  refine (spec_ok _).2 ⟨l2, ⟨l2.ge, fun l hl => (k2 l hl).1⟩, funext fun i => ?_⟩
  have hi := i.isLt
  have e5 : Fips204.flat (vq s.val 5) = fqs 5 x.val := by
    rw [← Fips204.toVec_eq, toVec_vq]
    exact funext fun j => by have := j.isLt; rw [fqs_apply, fqs_apply, gs _ (by omega)]
  have e6 : fqs 6 t.val = (Fips204.toMat B).app (fqs 5 x.val) := by
    rw [← toVec_vq, t2, Fips204.toVec_eq, Fips204.applied, e5]
    exact funext fun c => Finset.sum_congr rfl fun j _ => by rw [← Fips204.intt_get]; rfl
  rw [fqs_apply, (k2 _ (show i.val / 256 < 6 by omega)).2, Vector.getElem_zipWith, ← fqs_apply, e6, Pi.add_apply, fqs_apply,
    AllLive.Tie.drop_get]
/-- The image of a vector whose words are u times the coefficients of y. -/
theorem image_of {A : Mat} {x : List Poly} {y : Pair} {u : Fq} (h : ∀ p < 2816, (word x p : Fq) = u * coef y p) :
    A.app (fqs 5 x) + fqs 6 (x.drop 5) = u • image A y := by
  have e1 : fqs 5 x = u • modq y.1 := funext fun p => by
    rw [fqs, h _ (by have := p.isLt; omega), coef_fst]; rfl
  have e2 : fqs 6 (x.drop 5) = u • modq y.2 := funext fun p => by
    have := p.isLt
    have k := h (1280 + p.val) (by omega)
    rw [coef_snd, word, show (1280 + p.val) / 256 = 5 + p.val / 256 by omega, show (1280 + p.val) % 256 = p.val % 256 by omega] at k
    rw [fqs, word, AllLive.Tie.drop_get, k]; rfl
  have e3 (v : Vec 5 Fq) : A.app (u • v) = u • A.app v := funext fun c => by
    simp only [Mat.app, ringMul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun e _ => mul_left_comm ..
  rw [e1, e2, image, smul_add, e3]
end Refine.RimeWider
