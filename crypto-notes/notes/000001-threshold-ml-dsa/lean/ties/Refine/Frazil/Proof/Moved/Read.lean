import Refine.Frazil.Proof.Moved.Weights
import Refine.SeedEngine.Proof.Pieces
/-! # Pieces and weights of up to eight sets -/
noncomputable section
namespace Refine.Frazil.Moved
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Refine.Frazil.Proof Classical
open frazil.profile (Profile)
open frazil.keygen.moved (Masks)
open Refine.SeedEngine.Large (P IsP pointP Fp RedP resP)
open Refine.Frazil.Sources (get_set)
open Refine.Mldsa (read)
open Refine.SeedEngine.Proof.Residue (at_spec slice_at_spec)

/-- Half h of a word, cut to 26 bits. -/
def half (x h : ℕ) : ℕ := x / 2 ^ (32 * h) % 2 ^ 26
theorem cut_spec (words : Slice U64) (x : Array U32 256#usize) (h : 128 ≤ words.val.length) :
    keygen.moved.cut words x ⦃ r => ∀ j < 256, (r.val[j]!).val = half (words.val[j / 2]!).val (j % 2) ⦄ := by
  have := usize_big
  unfold keygen.moved.cut keygen.moved.cut_loop
  step as ⟨n, hn⟩
  rw [tile_val] at hn
  refine index_loop _ (fun i (r : Array U32 256#usize) => ∀ j < 2 * i, (r.val[j]!).val = half (words.val[j / 2]!).val (j % 2))
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' r hi e q
    simp only [keygen.moved.cut_loop.body, e, bind_tc_ok, lift]
    refine spec_bind (slice_at_spec words i (by omega)) fun a ha => ?_
    step as ⟨b, hb⟩
    step as ⟨x1, h1⟩
    refine spec_bind (slice_at_spec words i (by omega)) fun a' ha' => ?_
    step as ⟨c, hc⟩
    step as ⟨d, hd⟩
    step as ⟨f, hf⟩
    step as ⟨x2, h2⟩
    refine ⟨_, rfl, fun j hj => ?_⟩
    rw [h2, Array.set_val_eq, get_set _ _ _ _ (by simp; omega), h1, Array.set_val_eq, get_set _ _ _ _ (by simp; omega)]
    split_ifs with c1 c2
    · rw [Scalar.and_low (k := 26) (by simp), UScalar.cast_val_eq, hc, ha', half, show j / 2 = i.val by omega, show j % 2 = 1 by omega,
        Nat.shiftRight_eq_div_pow]
      simp only [UScalarTy.numBits]; omega
    · rw [Scalar.and_low (k := 26) (by simp), UScalar.cast_val_eq, ha, half, show j / 2 = i.val by omega, show j % 2 = 0 by omega]
      simp only [UScalarTy.numBits]; omega
    · exact q j (by omega)
  · intro it it' r e q
    simp only [keygen.moved.cut_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun j hj => q j (by omega)⟩
/-- Lane j of row k of tile t. -/
def lane (x : List Tile) (t k j : ℕ) : ℕ := (((x[t]!).val[k]!).val[j]!).val
theorem lay_spec (words : Slice U64) (k : Usize) (x : Slice Tile) (hw : words.val.length = 1408) (hk : k.val < 8) (hx : x.val.length = 11) :
    keygen.moved.lay words k x ⦃ r => r.val.length = 11 ∧ ∀ t < 11, ∀ b, ∀ j < 256,
      lane r.val t b j = if b = k.val then half (words.val[(256 * t + j) / 2]!).val ((256 * t + j) % 2) else lane x.val t b j ⦄ := by
  have both_is := BOTH_val; have side_is := side_val; have tile_is := tile_val
  have := usize_big
  unfold keygen.moved.lay keygen.moved.lay_loop
  step as ⟨n, hn⟩
  rw [tile_val, BOTH_val] at hn
  refine index_loop _ (fun i (r : Slice Tile) => r.val.length = 11 ∧ ∀ t < 11, ∀ b, ∀ j < 256,
      lane r.val t b j = if t < i ∧ b = k.val then half (words.val[(256 * t + j) / 2]!).val ((256 * t + j) % 2) else lane x.val t b j)
    _ _ _ _ (by simp) (by simpa using hx) ?_ ?_
  · rintro i it it' r hi e ⟨l, q⟩
    simp only [keygen.moved.lay_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    rw [tile_val] at ha
    have ha : a.val = 128 := ha
    refine spec_bind (Usize.mul_spec (x := a) (y := i) (by rw [ha]; omega)) fun c hc => ?_
    rw [ha] at hc
    step as ⟨s, hs, ls⟩
    step as ⟨y, back, hy, hback⟩
    step as ⟨z, back1, hz, hback1⟩
    refine spec_bind (cut_spec s z (by simp only [Slice.length] at ls; omega)) fun u hu => ?_
    refine (spec_ok _).2 ⟨_, rfl, by simp [hback, l], fun t ht b j hj => ?_⟩
    rw [lane, hback, Slice.set_val_eq, get_set _ _ _ _ (by omega)]
    by_cases c1 : t = i.val
    · rw [if_pos c1, hback1, Array.set_val_eq, get_set _ _ _ _ (by simpa using hk)]
      by_cases c2 : b = k.val
      · rw [if_pos c2, if_pos (by omega), hu j hj, hs, List.getElem!_drop]
        rw [show c.val + j / 2 = (256 * t + j) / 2 by omega, show j % 2 = (256 * t + j) % 2 by omega]
      · have := q t ht b j hj
        rw [if_neg (by omega), lane, c1, getElem!_pos r.val _ (by omega), ← hy] at this
        rw [if_neg c2, if_neg (by omega), this, c1]
    · rw [if_neg c1, ← lane, q t ht b j hj]
      exact if_congr (by omega) rfl rfl
  · rintro it it' r e ⟨l, q⟩
    simp only [keygen.moved.lay_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, l, fun t ht b j hj => (q t ht b j hj).trans (if_congr (by omega) rfl rfl)⟩

theorem read_length (t : Tape) (a n : ℕ) : (read t a n).length = n := List.length_ofFn
theorem read_at (t : Tape) (a n o m : ℕ) (h : o + m ≤ n) : ((read t a n).drop o).take m = read t (a + o) m := by
  refine List.ext_getElem (by simp [Mldsa.read]; omega) fun i h1 h2 => ?_
  simp [Mldsa.read, Nat.add_assoc]
theorem wordsOf_read (t : Tape) (n i : ℕ) (h : 8 * i + 8 ≤ n) : (wordsOf (read t (16 * 0) n))[i]! = number (read t (8 * i) 8) := by
  rw [wordsOf, getElem!_pos _ _ (by rw [List.length_map, List.length_range, read_length]; omega), List.getElem_map, List.getElem_range,
    read_at _ _ _ _ _ h, Nat.mul_zero, Nat.zero_add]
theorem number_split (t : Tape) (a : ℕ) : number (read t a 8) = number (read t a 4) + 2 ^ 32 * number (read t (a + 4) 4) := by
  have e : read t a 8 = read t a 4 ++ read t (a + 4) 4 := by
    rw [← read_at t a 8 4 4 le_rfl, show read t a 4 = ((read t a 8).drop 0).take 4 from (read_at t a 8 0 4 (by omega)).symm, List.drop_zero,
      List.take_of_length_le (l := (read t a 8).drop 4) (by simp [Mldsa.read]), List.take_append_drop]
  rw [e, Rust.number, List.map_append, Nat.ofDigits_append, List.length_map, read_length]; rfl
theorem half_word (σ : Source) (a i : ℕ) : half (number (read (σ.tape a) (8 * (i / 2)) 8)) (i % 2) = σ.moving i a := by
  have b := number_lt (read (σ.tape a) (8 * (i / 2)) 4)
  have : (read (σ.tape a) (8 * (i / 2)) 4).length = 4 := by simp [Mldsa.read]
  rw [this] at b
  rw [number_split, half, Source.moving, Source.four]
  rcases Nat.mod_two_eq_zero_or_one i with c | c <;> rw [c]
  · rw [show 4 * i = 8 * (i / 2) by omega]; omega
  · rw [show 4 * i = 8 * (i / 2) + 4 by omega]; omega

variable [X : Ext] {σ : Source} {p : Profile}
/-- The shapes of the room for one pass. -/
structure Room (σ : Source) (p : Profile) (s : keygen.moved.Sums) : Prop where
  words : s.words.val.val.length = 1408
  x : s.x.val.val.length = 11
  w : s.w.val.length = columns σ p
/-- The first n rows hold the pieces and weights of the sets from number a on, and the other weights are zero. -/
def Laid (σ : Source) (p : Profile) (a n : ℕ) (x : List Tile) (w : List Column) : Prop :=
  (∀ t < 11, ∀ k < n, ∀ j < 256, lane x t k j = σ.moving (256 * t + j) (a + k)) ∧
  ∀ v < columns σ p, ∀ k < 8, cell w v k = if k < n then weight σ p v (σ.set (a + k)) else 0
omit X in
theorem clone_array {T : Type} {N : Usize} (c : core.clone.Clone T) (h : ∀ x, c.clone x = ok x) (a : Array T N) : (core.clone.CloneArray N c).clone a = ok a := by
  obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec c a fun _ _ => h _)
  exact e
omit X in
theorem fill_spec (s : Slice Column) (a : Column) :
    core.slice.Slice.fill (core.clone.CloneArray 8#usize core.clone.CloneU32) s a ⦃ r => r.val = List.replicate s.val.length a ⦄ :=
  spec_mono (core.slice.Slice.fill.spec _ s a (clone_array core.clone.CloneU32 (fun _ => rfl) a ▸ (spec_ok _).2 rfl)) fun _ e => e.2
theorem read_spec (R : Real X σ.aes) (G : Good σ p) {o} (ho : IsOver σ p o) (s : keygen.moved.Sums) (hs : Room σ p s) (x) (hx : Opens x σ.keys σ.title)
    (a : Usize) (ha : a.val ≤ σ.keys.sets.val.length) : keygen.moved.Sums.read s x o a ⦃ s' x' => Opens x' σ.keys σ.title ∧ Room σ p s' ∧
      s'.wide = s.wide ∧ s'.narrow = s.narrow ∧ s'.large = s.large ∧ Laid σ p a.val (min (σ.keys.sets.val.length - a.val) 8) s'.x.val.val s'.w.val ⦄ := by
  have both_is := BOTH_val; have side_is := side_val; have tile_is := tile_val
  have H := (Sources.hands R.words _ _ R.cipher _ G.fit).2
  obtain ⟨f1, f2⟩ := Sources.sets_facts G.fit
  have := usize_big
  unfold keygen.moved.Sums.read keygen.moved.Sums.read_loop
  refine spec_bind (H x _ hx).1 fun u hu => ?_
  have lu : u.len.val = σ.keys.sets.val.length := by simp [hu]
  step as ⟨left, hl⟩
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  refine spec_bind (fill_spec _ _) fun w0 hw0 => ?_
  rw [show s.w.slice.val.length = columns σ p from hs.w] at hw0
  have key : ∀ n : Usize, n.val = min (σ.keys.sets.val.length - a.val) 8 →
      loop (fun (y : Span × _) => keygen.moved.Sums.read_loop.body o a y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2) (⟨0#usize, n⟩, s.words, s.x, ⟨w0⟩, x)
        ⦃ r => Opens r.2.2.2 σ.keys σ.title ∧ r.1.val.val.length = 1408 ∧ r.2.1.val.val.length = 11 ∧ r.2.2.1.val.length = columns σ p ∧
          Laid σ p a.val n.val r.2.1.val.val r.2.2.1.val ⦄ := by
    intro n hn
    refine index_loop _ (fun k (r : _ × _ × alloc.vec.Vec Column × _) => Opens r.2.2.2 σ.keys σ.title ∧ r.1.val.val.length = 1408 ∧
      r.2.1.val.val.length = 11 ∧ r.2.2.1.val.length = columns σ p ∧ Laid σ p a.val k r.2.1.val.val r.2.2.1.val) _ _ _ _ (by simp)
      ⟨hx, hs.words, hs.x, by simp [hw0], by simp, fun v hv k hk => ?_⟩ ?_ ?_
    · simp only [vec_mk_val, hw0, cell]
      rw [getElem!_pos _ v (by simpa using hv), List.getElem_replicate, Gr.repeat_at _ _ (by simpa using hk)]; simp
    · rintro k it it' ⟨z, z1, v, y⟩ hk e ⟨h1, h2, h3, h4, h5, h6⟩
      dsimp only at h1 h2 h3 h4 h5 h6
      simp only [keygen.moved.Sums.read_loop.body, e, bind_tc_ok, lift, alloc.vec.Vec.deref_mut,
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
      refine spec_bind (H y _ h1).1 fun u' hu' => ?_
      step as ⟨i, hi⟩
      refine spec_bind (slice_at_spec u' i (by rw [hu']; omega)) fun U hU => ?_
      step as ⟨i1, hi1⟩
      step as ⟨c, hc⟩
      rw [BOTH_val] at hc
      have hr : runsOf (Array.to_slice (Array.make 1#usize [(0#usize, c)])).val = [(0, 704)] := by simp [runsOf, hc]
      refine spec_bind (((H y _ h1).2.2 i1 (by omega)).1 _ z.val (by rw [hr]; simp [Short, blocksIn]) (by rw [hr, h2]; simp [blocksIn]))
        fun ⟨y', words⟩ ⟨o1, o2⟩ => ?_
      rw [hr] at o2
      simp only [runBytes, blocksIn, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at o2
      rw [List.drop_of_length_le (by simp [h2]), List.append_nil] at o2
      have lw : words.val.length = 1408 := by rw [← nats_length, o2, wordsOf, List.length_map, List.length_range, read_length]
      refine spec_bind (lay_spec _ k _ (by simpa using lw) (by omega) h3) fun x1 ⟨l1, q1⟩ => ?_
      have eU : U.val = σ.set (a.val + k.val) := by rw [hU, hu', Source.set, Gr.nats_at, hi]
      refine spec_bind (put_spec G ho U (by rw [hU, hu']; exact f2 _ (by omega)) k (by omega) _ h4) fun w1 ⟨l2, q2⟩ => ?_
      refine (spec_ok _).2 ⟨_, rfl, o1, lw, l1, l2.trans h4, fun t ht b hb j hj => ?_, fun v' hv b hb => ?_⟩
      · dsimp only
        rw [vec_mk_val, q1 t ht b j hj]
        split
        · subst b
          rw [deref_val, ← Gr.nats_at, o2, wordsOf_read _ _ _ (by omega), ← half_word, hi1, Source.tape]
        · exact h5 t ht b (by omega) j hj
      · dsimp only
        rw [vec_mk_val, q2, eU]
        by_cases c1 : b = k.val
        · rw [if_pos ⟨hv, c1⟩, if_pos (by omega), c1]
        · rw [if_neg (by tauto)]
          exact (h6 v' hv b hb).trans (if_congr (by omega) rfl rfl)
    · rintro it it' ⟨z, z1, v, y⟩ e h
      simp only [keygen.moved.Sums.read_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h⟩
  split
  · simp only [bind_tc_ok]
    refine spec_bind (key left (by scalar_tac)) fun ⟨z, z1, v, y⟩ ⟨h1, h2, h3, h4, h5⟩ => ?_
    exact (spec_ok _).2 ⟨h1, ⟨h2, h3, h4⟩, rfl, rfl, rfl, by rwa [show left.val = min (σ.keys.sets.val.length - a.val) 8 by scalar_tac] at h5⟩
  · simp only [bind_tc_ok]
    refine spec_bind (key keygen.moved.SIDE (by scalar_tac)) fun ⟨z, z1, v, y⟩ ⟨h1, h2, h3, h4, h5⟩ => ?_
    exact (spec_ok _).2 ⟨h1, ⟨h2, h3, h4⟩, rfl, rfl, rfl, by rwa [show keygen.moved.SIDE.val = min (σ.keys.sets.val.length - a.val) 8 by scalar_tac] at h5⟩

end Refine.Frazil.Moved
