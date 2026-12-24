import Refine.Frazil.Proof.Keygen.Pure
import Refine.Frazil.Proof.Moved
/-! # The values and tests after each round of key generation -/
noncomputable section
namespace Refine.Frazil.Keygen.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Classical
open frazil.profile (Profile)
open frazil.keygen (Layout Work)
open seed_engine (Abort)
open seed_engine.program (Wire Public)
open seed_engine.run (Run)
open seed_engine.store (Data)
open Refine.SeedEngine.Large (P Fp RedP IsP resP)
open Refine.SeedEngine (q Fq Fit)
open Refine.Frazil.Proof
open _root_.MoulinTables (unwrapped)

variable {σ : Source} {p : Profile} {l : Layout} {r : Run} {h : Held} {w : Work}

theorem size_facts (hp : Loose p) {n k : ℕ} (hn : 25 ≤ n) (hk : k < p.n.val) :
    cut p n k + size p n k = cut p n (k + 1) ∧ cut p n (k + 1) ≤ n ∧ 0 < size p n k := by
  have := hp.sizes
  obtain ⟨-, h2, h3⟩ := cut_le hp.toTabled n
  have a := h3 k (k + 1) (by omega)
  have b := h3 (k + 1) p.n.val hk
  have c : cut p n k + 1 ≤ cut p n (k + 1) := by
    unfold cut
    rw [← Nat.add_div_right _ (by omega), Nat.mul_succ]
    exact Nat.div_le_div_right (by omega)
  unfold size
  omega
theorem slice_eq {α : Type} [Inhabited α] {v : List α} {a c : ℕ} {f : ℕ → α} (hl : a + c ≤ v.length) (hf : ∀ i < c, f i = v[a + i]!) :
    (List.range c).map f = (v.drop a).take c :=
  List.ext_getElem (by simp; omega) fun i h1 _ => by
    have hi : i < c := by simpa using h1
    simp [hf i hi, getElem!_pos v (a + i) (by omega)]
theorem drop_get {v : List U64} (a i : ℕ) : (residues (v.drop a))[i]! = (residues v)[a + i]! := by
  simp [residues, List.getElem!_eq_getElem?_getD]
theorem mem_mapIdx {α β : Type} {v : List α} {f : ℕ → α → β} {k : ℕ} (hk : k < v.length) : f k v[k] ∈ v.mapIdx f :=
  List.mem_iff_getElem.2 ⟨k, by simpa using hk, by simp⟩
theorem mem_sized {α : Type} {v : List α} (f : α → Wire) (n : ℕ) {k : ℕ} (hk : k < v.length) : (f v[k], size p n k) ∈ sized p n (v.map f) := by
  have := mem_mapIdx (v := v.map f) (f := fun k w => (w, size p n k)) (k := k) (by simpa using hk)
  simpa [sized] using this
theorem take_pieces {α : Type} (n : ℕ) (parts : List (Wire × Public)) (v : List α) {k : ℕ} (hk : k < parts.length) :
    (inPieces p n parts v).take (k + 1) = (inPieces p n parts v).take k ++ [(parts[k].1, (v.drop (cut p n k)).take (size p n k))] := by
  rw [List.take_succ_eq_append_getElem (by simpa [inPieces] using hk)]; simp [inPieces]
theorem wipe_vec {ty} (i : zeroize.DefaultIsZeroes (UScalar ty)) (hi : i.coredefaultDefaultInst.default ⦃ _ => True ⦄) (v : alloc.vec.Vec (UScalar ty)) :
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket i) v ⦃ u => u.val = [] ⦄ := by
  unfold alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
  exact spec_bind (Refine.SeedEngine.Proof.Reader.wipe_each _ (fun _ => hi) _) fun _ _ => (spec_ok _).2 rfl
theorem wipe_polys {n : Usize} (a : Std.Array (Std.Array U32 256#usize) n) : Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 256#usize
    (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) a ⦃ _ => True ⦄ := by
  unfold Array.Insts.ZeroizeZeroize.zeroize
  refine spec_bind (Refine.SeedEngine.Proof.Reader.wipe_each _ (fun x => ?_) _) fun _ _ => (spec_ok _).2 trivial
  show Array.Insts.ZeroizeZeroize.zeroize _ x ⦃ _ ⦄
  unfold Array.Insts.ZeroizeZeroize.zeroize
  exact spec_bind (Refine.SeedEngine.Proof.Reader.wipe_each _ (fun _ => (spec_ok _).2 trivial) _) fun _ _ => (spec_ok _).2 trivial
theorem vec_of {α : Type} {n : Usize} (a : Std.Array α n) : (alloc.slice.Slice.into_vec a.to_slice).val = a.val := to_slice_val a
theorem setSlice_val {α : Type} (v : alloc.vec.Vec α) (i : ℕ) (x : List α) : (v.setSlice! i x).val = v.val.setSlice! i x :=
  Slice.setSlice!_val ..
theorem test_ok {c : Prop} (hc : c) : orTest c = .Ok () := if_pos hc
theorem test_err {c : Prop} (hc : ¬ c) : orTest c = .Err .Test := if_neg hc

/-- The state after the values of round d, before the level moves on. -/
structure Mid (σ : Source) (p : Profile) (d : ℕ) (w : Work) (h : Held) : Prop where
  keys : Seeded σ.keys ∧ Frazil.Serves σ.keys.terms p
  covers : if d < 2 then σ.Covers w.masks else w.masks.large.val = []
  masks : if d < 3 then σ.Masked p w.masks else σ.Moved p h.opened w.masks
  bits : Hold w.bits.val.val h.bits ∧ h.bits.length = if d = 0 then 0 else if d < 5 then 134 else 232
  level : IsLevel w.tree h.level ∧ (h.level.width, h.level.rows.length) = if 2 ≤ d ∧ d ≤ 4 ∨ 7 ≤ d ∧ d ≤ 11 then shape (d - 1) else shape d
/-- The call gave what the specification gives. -/
def Did (σ : Source) (p : Profile) (d : ℕ) (r : Run) : Except Abort (Held × List (Wire × Data)) → Outcome Unit → Work → Run → Prop
  | .error e, y, _, _ => y = .Err e
  | .ok x, y, w', r' => y = .Ok () ∧ r' = x.2.foldl give r ∧ After r r' ∧ Mid σ p d w' x.1

theorem candidates_spec (H : Holds σ p 0 w h) (h1 : Has r (l.bits.1, 134)) (h2 : Shows r (l.bits.2, 134)) :
    keygen.candidates l w r ⦃ y w' => Did σ p 1 r (values σ p l r h 1) y w' r ⦄ := by
  unfold keygen.candidates
  rcases e : l.bits with ⟨a, u⟩
  rw [e] at h1 h2
  step with has_spec r a h1 (by decide) as ⟨s, s1, s2, s3⟩
  step with shows_spec r u h2 (by decide) as ⟨t, t1, t2, t3⟩
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok]
  have b0 : h.bits = [] := List.length_eq_zero_iff.1 H.bits.2
  have l0 := H.bits.1.length
  rw [b0] at l0
  step with bits_spec s t w.bits.val _ s2 t2 H.bits.1 (by omega) (by simp at l0; simp [l0]; omega) as ⟨y, v, hy, hv⟩
  rw [s3, t3, b0, List.nil_append] at hv
  rw [t3] at hy
  simp only [values, e, need]
  set bits := bitPoints (points r a) (shown r u)
  have lb : bits.length = 134 := by simp [bits, bitPoints, ← s3, ← t3, residues_length, s1, t1]
  by_cases c : ∀ y ∈ shown r u, Square y
  · rw [hy, test_ok c, if_pos c]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    have sh := H.level.2
    simp only [shape, List.getD_cons_zero, Prod.mk.injEq] at sh
    have lv := hv.length
    have : keygen.candidates_loop ⟨0#usize, keygen.CANDIDATES⟩ ⟨v⟩ w.tree ⦃ t =>
        let T := (List.range 6).foldl (fun T i => T.add (bits.drop (9 * i)) 460) h.level
        IsLevel t T ∧ T.width = 9 ∧ T.rows.length = 6 ⦄ := by
      unfold keygen.candidates_loop
      have := cands
      refine index_loop _ (fun k t => let T := (List.range k).foldl (fun T i => T.add (bits.drop (9 * i)) 460) h.level
        IsLevel t T ∧ T.width = 9 ∧ T.rows.length = k) _ _ _ _ (by simp) ⟨H.level.1, sh.1, sh.2⟩ ?_ ?_
      · rintro i it it' t hi en ⟨g1, g2, g3⟩
        unfold keygen.candidates_loop.body
        simp only [en, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
        step as ⟨j, hj⟩
        step as ⟨x, hx, hx'⟩
        step with add_level t _ g1 (by omega) (by omega) x keygen.TOP (fun y hy => hv.red y (List.mem_of_mem_drop (hx ▸ List.mem_of_mem_take hy)))
          (by rw [g2, hx]; simp; omega) as ⟨t', ht'⟩
        refine ⟨_, rfl, ?_⟩
        have ex : residues x.val = bits.drop (9 * i.val) := by rw [hx, ← hv.eq, hj]; simp [residues]
        rw [ex, top_val] at ht'
        simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        exact ⟨ht', g2, (List.length_append ..).trans (congrArg (· + 1) g3)⟩
      · intro it it' t en g
        unfold keygen.candidates_loop.body
        simp only [en, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, cands ▸ g⟩
    step with this as ⟨t', g1, g2, g3⟩
    exact ⟨rfl, rfl, .refl r, H.keys, H.covers, H.masks, ⟨hv, lb⟩, g1, by rw [g2, g3]; rfl⟩
  · rw [hy, test_err c, if_neg c]
    simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, Did]

theorem all_trits_spec (hp : Loose p) (S : Sized p l) (out : alloc.vec.Vec U64) (ho : out.val = [])
    (h1 : ∀ x ∈ sized p 5632 (l.trits.val.map (·.1)) ++ sized p 5632 (l.trits.val.map (·.2.1)), Has r x)
    (h2 : ∀ x ∈ l.trits.val.mapIdx fun k x => (x.2.2, size p 5632 k), Shows r x) :
    keygen.all_trits l r out ⦃ y v => y = orTest (∀ x ∈ l.trits.val, ∀ y ∈ shown r x.2.2, Cube y) ∧ v.val.length = 5632 ∧
      Hold v.val (l.trits.val.flatMap fun x => tritPoints (points r x.1) (points r x.2.1) (shown r x.2.2)) ⦄ := by
  unfold keygen.all_trits
  have : keygen.all_trits_loop ⟨0#usize, l.trits.len⟩ l.trits r out true ⦃ v g => (g = true ↔ ∀ x ∈ l.trits.val, ∀ y ∈ shown r x.2.2, Cube y) ∧
      v.val.length = 5632 ∧ Hold v.val (l.trits.val.flatMap fun x => tritPoints (points r x.1) (points r x.2.1) (shown r x.2.2)) ⦄ := by
    unfold keygen.all_trits_loop
    refine index_loop _ (fun k (s : alloc.vec.Vec U64 × Bool) => (s.2 = true ↔ ∀ x ∈ l.trits.val.take k, ∀ y ∈ shown r x.2.2, Cube y) ∧
      s.1.val.length = cut p 5632 k ∧ Hold s.1.val ((l.trits.val.take k).flatMap fun x => tritPoints (points r x.1) (points r x.2.1) (shown r x.2.2)))
      _ _ _ _ (by simp) ⟨by simp, by simp [ho, cut], by simpa [ho] using hold_nil⟩ ?_ ?_
    · rintro i it it' ⟨v, g⟩ hi en ⟨g1, g2, g3⟩
      have hi' : i.val < l.trits.val.length := by simpa using hi
      have sz := size_facts hp (n := 5632) (by decide) (S.1 ▸ hi')
      dsimp only at g1 g2 g3
      unfold keygen.all_trits_loop.body
      simp only [en, bind_tc_ok]
      step as ⟨a, b, u, e⟩
      have k1 := h1 _ (List.mem_append_left _ (mem_sized (·.1) 5632 hi'))
      have k2 := h1 _ (List.mem_append_right _ (mem_sized (·.2.1) 5632 hi'))
      have k3 := h2 _ (mem_mapIdx hi')
      simp only [← e] at k1 k2 k3
      step with has_spec r a k1 sz.2.2 as ⟨s, s1, s2, s3⟩
      step with has_spec r b k2 sz.2.2 as ⟨t, t1, t2, t3⟩
      step with shows_spec r u k3 sz.2.2 as ⟨z, z1, z2, z3⟩
      step with trits_spec s t z v _ s2 t2 z2 g3 (by omega) (by omega) (by omega) as ⟨y, v', hy, hv⟩
      rw [s3, t3, z3] at hv
      rw [z3] at hy
      have ok' : core.result.Result.is_ok y ⦃ c => (c = true ↔ ∀ y ∈ shown r u, Cube y) ⦄ := by
        rw [hy]
        by_cases c : ∀ y ∈ shown r u, Cube y
        · rw [test_ok c]; simpa [core.result.Result.is_ok] using c
        · rw [test_err c]; simpa [core.result.Result.is_ok] using c
      step with ok' as ⟨c, hc⟩
      rw [List.take_succ_eq_append_getElem hi', ← e]
      refine ⟨_, rfl, by simp only [Bool.and_eq_true, g1, hc, List.forall_mem_append, List.forall_mem_singleton], ?_, by simpa using hv⟩
      rw [hv.length, List.length_append, ← g3.length, g2, ← sz.1, ← z3]
      simp [tritPoints, residues_length, z1]
    · rintro it it' ⟨v, g⟩ en g1
      unfold keygen.all_trits_loop.body
      simp only [en, bind_tc_ok]
      simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length, List.take_length] at g1
      exact (spec_ok _).2 ⟨_, rfl, g1.1, by rw [g1.2.1, S.1, (cut_le hp _).2.1], g1.2.2⟩
  step with this as ⟨v, g, g1, g2, g3⟩
  split
  · rename_i c; exact (spec_ok _).2 ⟨(test_ok (g1.1 c)).symm, g2, g3⟩
  · rename_i c; exact (spec_ok _).2 ⟨(test_err fun e => c (g1.2 e)).symm, g2, g3⟩

theorem covers_hold {x : keygen.moved.Masks} (c : σ.Covers x) : Hold x.large.val ((List.range 2816).map fun i => σ.overM P 0 (σ.moving i)) := by
  rw [Hold, c, Frazil.residues, List.map_map]; rfl
theorem parts_spec (hp : Loose p) (S : Sized p l) (H : Holds σ p 1 w h)
    (h1 : ∀ x ∈ sized p 5632 (l.trits.val.map (·.1)) ++ sized p 5632 (l.trits.val.map (·.2.1)), Has r x)
    (h2 : ∀ x ∈ l.trits.val.mapIdx fun k x => (x.2.2, size p 5632 k), Shows r x)
    (h3 : ∀ x ∈ sized p 2816 (l.moved.val.map (·.1)) ++ l.gamma.1.val.zip [2816, 2816, 128], Takes r .Large x) :
    keygen.parts l w r ⦃ y w' r' => Did σ p 2 r (values σ p l r h 2) y w' r' ⦄ := by
  have gamma_is := GAMMA_val; have both_is := BOTH_val
  unfold keygen.parts
  step as ⟨n, hn⟩
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step with all_trits_spec hp S (alloc.vec.Vec.with_capacity U64 n) rfl h1 h2 as ⟨y, v, hy, lv, hv⟩
  simp only [values, need]
  by_cases c : ∀ x ∈ l.trits.val, ∀ y ∈ shown r x.2.2, Cube y
  swap
  · rw [hy, test_err c, if_neg c]
    simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, Did]
  rw [hy, test_ok c, if_pos c]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  step with coefficients_spec v.deref _ (by rw [deref_val]; exact hv) (hv.length ▸ lv) as ⟨s, g, hs, hg⟩
  generalize (l.trits.val.flatMap fun x => tritPoints (points r x.1) (points r x.2.1) (shown r x.2.2)) = y at *
  have lc : (coefficients y).length = 2816 := by simp [coefficients]
  have hm := covers_hold (show σ.Covers w.masks from H.covers)
  have ls := hs.length
  have lm := hm.length
  simp only [List.length_map, List.length_range] at lm
  set all := (inPieces p 2816 l.moved.val ((coefficients y).mapIdx fun i x => x + σ.overM P 0 (σ.moving i))) with hall
  have : keygen.parts_loop ⟨0#usize, l.moved.len⟩ l.moved w r 0#usize s ⦃ w' r' => w' = w ∧
      r' = (all.map fun x => large x.1 x.2).foldl give r ∧ After r r' ⦄ := by
    unfold keygen.parts_loop
    refine index_loop _ (fun k (x : Run × Usize) => x.2.val = cut p 2816 k ∧ x.1 = ((all.take k).map fun x => large x.1 x.2).foldl give r ∧ After r x.1)
      _ _ _ _ (by simp) ⟨by simp [cut], rfl, .refl r⟩ ?_ ?_
    · rintro i it it' ⟨r1, a⟩ hi en ⟨g1, g2, g3⟩
      have hi' : i.val < l.moved.val.length := by simpa using hi
      have sz := size_facts hp (n := 2816) (by decide) (S.2.1 ▸ hi')
      dsimp only at g1 g2 g3
      have k1 := h3 _ (List.mem_append_left _ (mem_sized (·.1) 2816 hi'))
      unfold keygen.parts_loop.body
      simp only [en, bind_tc_ok, Run.impl.plan]
      step as ⟨w1, u1, e1⟩
      rw [← e1] at k1
      step with count_spec r1 w1 (g3.takes k1) as ⟨n, hn⟩
      step as ⟨w2, u2, e2⟩
      cases e2.trans e1.symm
      step as ⟨x1, x2, x3⟩
      step as ⟨y1, y2, y3⟩
      step with covered_spec x1 y1 n (fun z hz => hs.red z (List.mem_of_mem_drop (x2 ▸ hz))) (fun z hz => hm.red z (List.mem_of_mem_drop (y2 ▸ hz)))
        (by rw [x2]; simp; omega) (by rw [y2]; simp; omega) as ⟨v1, hv1⟩
      rw [slice_eq (v := (coefficients y).mapIdx fun i x => x + σ.overM P 0 (σ.moving i)) (a := a.val) (by simp; omega) fun j hj => by
        rw [x2, y2, drop_get, drop_get, hs.eq, hm.eq, getElem!_pos _ (a.val + j) (by omega), getElem!_pos _ (a.val + j) (by simp; omega),
          getElem!_pos _ (a.val + j) (by simp; omega)]
        simp] at hv1
      step with give_large_spec r1 w1 v1 (g3.takes k1) hv1 (by simp; omega) as ⟨r2, hr2⟩
      step as ⟨a', ha'⟩
      refine ⟨_, rfl, by dsimp only; omega, ?_, hr2 ▸ g3.give k1 _⟩
      rw [hall, take_pieces _ _ _ hi', List.map_append, List.foldl_append, ← hall, ← g2, hr2, ← e1, g1, hn]
      rfl
    · rintro it it' ⟨r1, a⟩ en ⟨-, g2, g3⟩
      unfold keygen.parts_loop.body
      simp only [en, bind_tc_ok]
      rw [List.take_of_length_le (by simp [hall, inPieces])] at g2
      exact (spec_ok _).2 ⟨_, rfl, rfl, g2, g3⟩
  step with this as ⟨w1, r1, e1, e2, A1⟩
  subst e1
  step with wipe_vec U64.Insts.ZeroizeDefaultIsZeroes ((spec_ok _).2 trivial) w1.masks.large as ⟨z, hz⟩
  change (Array.index_usize l.gamma.1 0#usize >>= _) ⦃ _ ⦄
  have la : l.gamma.1.val.length = 3 := l.gamma.1.property
  have mem (i : ℕ) (hi : i < 3) : Takes r .Large (l.gamma.1.val[i], [2816, 2816, 128][i]) :=
    h3 _ (List.mem_append_right _ (List.mem_iff_getElem.2 ⟨i, by simpa using hi, by simp⟩))
  step as ⟨a0, ea0⟩
  step with give_large_spec r1 a0 g (A1.takes (ea0 ▸ mem 0 (by decide))) hg (by rw [weighted, List.length_mapIdx, lc]; rfl) as ⟨r2, hr2⟩
  have A2 : After r r2 := hr2 ▸ A1.give (ea0 ▸ mem 0 (by decide)) _
  step as ⟨a1, ea1⟩
  step with give_large_spec r2 a1 s (A2.takes (ea1 ▸ mem 1 (by decide))) hs lc as ⟨r3, hr3⟩
  have A3 : After r r3 := hr3 ▸ A2.give (ea1 ▸ mem 1 (by decide)) _
  step as ⟨a2, ea2⟩
  step with zeros64 profile.GAMMA as ⟨z0, hz0⟩
  rw [GAMMA_val] at hz0
  step with give_large_spec r3 a2 z0 (A3.takes (ea2 ▸ mem 2 (by decide))) (hz0 ▸ hold_zeros 128) (List.length_replicate ..) as ⟨r4, hr4⟩
  refine ⟨rfl, ?_, hr4 ▸ A3.give (ea2 ▸ mem 2 (by decide)) _, H.keys, hz, ⟨H.masks.long, H.masks.ring⟩, H.bits, H.level⟩
  rw [List.foldl_append, ← e2, hr4, hr3, hr2, ea0, ea1, ea2]
  rfl

theorem cast_get (v : List U64) (i : ℕ) : (((nats v)[i]! : ℕ) : Fp) = (residues v)[i]! := by
  by_cases hi : i < v.length
  · rw [residues_get hi, getElem!_pos _ i (by simpa [nats] using hi)]; simp [nats, resP]
  · rw [getElem!_neg _ i (by simpa [nats] using hi), getElem!_neg _ i (by simpa [residues] using hi)]; rfl
theorem spread_spec [X : Ext] {aes} (R : Real X aes) (hp : Loose p) (S : Sized p l) (H : Holds σ p 2 w h) (h1 : Has r (l.gamma.2, 128))
    (h2 : ∀ x ∈ l.moved.val.mapIdx fun k x => (x.2, size p 2816 k), Shows r x) (h3 : ∀ x ∈ l.spread.1.val.zip [256, 1], Takes r .Large x) :
    keygen.spread p l w r ⦃ w' r' => Did σ p 3 r (values σ p l r h 3) (.Ok ()) w' r' ⦄ := by
  have gamma_is := GAMMA_val; have both_is := BOTH_val
  unfold keygen.spread
  step with zeros64 256#usize as ⟨z, hz⟩
  have lz : z.val.length = 256 := by rw [hz]; exact List.length_replicate ..
  step as ⟨s, back, s1, s2, s3⟩
  rcases eg : l.gamma with ⟨g, u⟩
  rw [eg] at h1
  step with has_spec r u h1 (by decide) as ⟨t, t1, t2, t3⟩
  step as ⟨t', e1, e2⟩
  step as ⟨s', es⟩
  rcases ea : l.spread with ⟨a, u'⟩
  rw [ea] at h3
  have la : a.val.length = 2 := a.property
  have mem (i : ℕ) (hi : i < 2) : Takes r .Large (a.val[i], [256, 1][i]) := h3 _ (List.mem_iff_getElem.2 ⟨i, by simpa using hi, by simp⟩)
  step as ⟨a0, ea0⟩
  have hb : Hold (back s').val (0 :: (points r u).tail ++ List.replicate 128 0) := by
    have : (back s').val = [0#u64] ++ t.val.drop 1 ++ List.replicate 128 0#u64 := by
      rw [s3, setSlice_val, es, e1, hz, List.setSlice!]
      simp only [List.length_replicate, List.length_drop, t1]
      rw [List.take_of_length_le (l := List.drop _ _) (by simp [t1]), List.take_replicate, List.drop_replicate]
      rfl
    rw [this, ← t3]
    refine Hold.append (Hold.append (l := [0]) (hold_zeros 1) ?_) (hold_zeros 128)
    have := hold_self (v := t.val.drop 1) fun x hx => t2 x (List.mem_of_mem_drop hx)
    rwa [List.drop_one, residues, List.map_tail, ← List.drop_one] at this
  step with give_large_spec r a0 (back s') (ea0 ▸ mem 0 (by decide)) hb (by simp only [← t3, List.length_append, List.length_cons, List.length_tail, residues_length, t1, List.length_replicate]; rfl) as ⟨r1, hr1⟩
  have A1 : After r r1 := hr1 ▸ (After.refl r).give (ea0 ▸ mem 0 (by decide)) _
  step as ⟨a1, ea1⟩
  simp only [lift, bind_tc_ok]
  step with give_large_spec r1 a1 (alloc.slice.Slice.into_vec (Array.make 1#usize [0#u64]).to_slice) (l := [0]) (A1.takes (ea1 ▸ mem 1 (by decide)))
    (by rw [vec_of]; exact hold_zeros 1) rfl as ⟨r2, hr2⟩
  have A2 : After r r2 := hr2 ▸ A1.give (ea1 ▸ mem 1 (by decide)) _
  have : keygen.spread_loop ⟨0#usize, l.moved.len⟩ l.moved r2 (alloc.vec.Vec.with_capacity U64 profile.BOTH) ⦃ v =>
      v.val.length = 2816 ∧ Hold v.val (l.moved.val.flatMap fun x => shown r x.2) ⦄ := by
    unfold keygen.spread_loop
    refine index_loop _ (fun k (v : alloc.vec.Vec U64) => v.val.length = cut p 2816 k ∧ Hold v.val ((l.moved.val.take k).flatMap fun x => shown r x.2))
      _ _ _ _ (by simp) ⟨by simp [cut, alloc.vec.Vec.with_capacity], hold_nil⟩ ?_ ?_
    · rintro i it it' v hi en ⟨g1, g2⟩
      have hi' : i.val < l.moved.val.length := by simpa using hi
      have sz := size_facts hp (n := 2816) (by decide) (S.2.1 ▸ hi')
      have k := A2.shows (h2 _ (mem_mapIdx hi'))
      unfold keygen.spread_loop.body
      simp only [en, bind_tc_ok]
      step as ⟨w1, u1, e1⟩
      rw [← e1] at k
      step with shows_spec r2 u1 k.1 sz.2.2 as ⟨x, x1, x2, x3⟩
      step with extend_spec' core.clone.CloneU64 (fun _ => rfl) v x (by scalar_tac) as ⟨v', hv'⟩
      rw [List.take_succ_eq_append_getElem hi', ← e1, List.flatMap_append, List.flatMap_singleton, ← k.2, ← x3]
      exact ⟨_, rfl, by rw [hv', List.length_append]; omega, hv' ▸ g2.append (hold_self x2)⟩
    · intro it it' v en g
      unfold keygen.spread_loop.body
      simp only [en, bind_tc_ok]
      simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length, List.take_length] at g
      exact (spec_ok _).2 ⟨_, rfl, by rw [g.1, S.2.1, (cut_le hp _).2.1], g.2⟩
  step with this as ⟨v, lv, hv⟩
  step with (moves_holds X aes R p hp).2 σ w.masks v.deref H.keys.1 H.keys.2 H.masks (by rw [deref_val]; exact lv.ge)
    (by rw [deref_val]; exact hv.red) as ⟨m, m1, m2⟩
  simp only [values, eg, ea]
  refine ⟨rfl, by rw [hr2, hr1, ea0, ea1]; rfl, A2, H.keys, m1 ▸ H.covers, ?_, H.bits, H.level⟩
  rw [← hv.eq]
  simp only [cast_get, deref_val] at m2
  exact m2

end Refine.Frazil.Keygen.Proof
