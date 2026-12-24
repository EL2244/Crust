import Refine.SeedEngineFirm.Proof.Sweep.AddWords
import Refine.SeedEngineFirm.Proof.Sweep.Read
import Refine.SeedEngine.Proof.LargeDraw.Draw
/-! # Adding rows of numbers and of residues modulo the large prime -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Pass
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Classical Finset
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.firm.sweep (Logs Table Job Drawn Units)
open seed_engine.firm.sweep (Sums)
open Common (Bytes)
variable {m : ℕ} {e : small.Small} {J : Job}

theorem two32 : (2 : Lam 32) ^ UScalarTy.U32.numBits = 0 := two_pow_L le_rfl
theorem times_row (into x : Slice U32) (w : U32) (h : into.val.length ≤ x.val.length) : firm.sweep.add_times into x w ⦃ r => r.val.length = into.val.length ∧
    ∀ j < into.val.length, ((r.val[j]!).val : Lam 32) = (into.val[j]!).val + (x.val[j]!).val * w.val ⦄ := by
  unfold firm.sweep.add_times firm.sweep.add_times_loop
  refine spec_mono (each_loop _ (fun j (v : U32) => (v.val : Lam 32) = (into.val[j]!).val + (x.val[j]!).val * w.val) _ into le_rfl ?_ ?_) fun r h => ⟨h.1, h.2.1⟩
  · intro i it it' y hi nx l g
    have hi : i.val < into.val.length := hi
    simp only [firm.sweep.add_times_loop.body, nx, bind_tc_ok, lift]
    refine spec_bind (at_slice y i (by omega)) fun a ha => spec_bind (at_slice x i (by omega)) fun b hb => ?_
    step as ⟨s, hs⟩
    exact ⟨_, by rw [hs]; rfl, (Gr.wadd two32 a (core.num.U32.wrapping_mul b w)).trans (by rw [ha, g, ← hb]; exact congrArg _ (Gr.wmul two32 b w))⟩
  · intro it it' y nx
    simp only [firm.sweep.add_times_loop.body, nx, bind_tc_ok]; rfl
/-- The point in lane j of m planes of len numbers. -/
def pt32 (m len : ℕ) (l : List U32) (j : ℕ) : Lam 32 := ∑ c ∈ range m, ((l[c * len + j]!).val : Lam 32) * zetaL m 32 ^ c
/-- S' holds the sums S of numbers, plus a. -/
structure NumbersAdd (m : ℕ) (S S' : Sums) (a : ℕ → Lam 32) : Prop where
  same : S'.len = S.len ∧ S'.by_weight = S.by_weight ∧ S'.words = S.words ∧ S'.plain.val.val = S.plain.val.val ∧ S'.big = S.big
  length : S'.short.val.val.length = m * S.len.val
  sums : ∀ j < S.len.val, pt32 m S.len.val S'.short.val.val j = pt32 m S.len.val S.short.val.val j + a j
theorem add_row_spec (he : IsSmall e m) (S : Sums) (h : S.short.val.val.length = m * S.len.val) (x : Slice U32) (hx : x.val.length ≤ S.len.val)
    (w : Array U64 8#usize) : firm.sweep.add_row e S x w ⦃ S' => NumbersAdd m S S' fun j => elZ m 32 w * upTo x.val.length (fun j => (x.val[j]!).val) j ⦄ := by
  have := S.short.val.property
  have em := he.2.1
  have m8 := he.1.bounds.2.1
  unfold firm.sweep.add_row firm.sweep.add_row_loop
  refine index_loop _ (fun i (y : Sums) => (y.len = S.len ∧ y.by_weight = S.by_weight ∧ y.words = S.words ∧ y.plain.val.val = S.plain.val.val ∧ y.big = S.big) ∧
    y.short.val.val.length = m * S.len.val ∧ ∀ c < m, ∀ j < S.len.val, ((y.short.val.val[c * S.len.val + j]!).val : Lam 32) =
      (S.short.val.val[c * S.len.val + j]!).val + if c < i then (upTo x.val.length (fun j => (x.val[j]!).val) j : Lam 32) * (w.val[c]!).val else 0)
    _ _ _ _ (by simp) ⟨by simp, h, by simp⟩ ?_ ?_
  · rintro c it it' y hc nx ⟨h1, h2, h3⟩
    have := row_le (n := S.len.val) (em ▸ hc)
    simp only [firm.sweep.add_row_loop.body, nx, bind_tc_ok, z_lend, uncurry_apply_pair, h1.1]
    step as ⟨i, ei⟩
    refine part_mut y.short.val i x.len (by simp; omega) fun s b1 b0 ls gs hb => spec_bind (Residue.at_spec w c (by simp; omega)) fun a ha => ?_
    simp only [lift, bind_tc_ok]
    refine spec_bind (times_row s x _ ls.le) fun s2 ⟨l2, g2⟩ => ?_
    obtain ⟨l3, g3⟩ := hb s2 (l2.trans ls)
    refine (spec_ok _).2 ⟨_, rfl, rfl, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2, l3.trans h2, fun d hd j hj => ?_⟩
    have := Gr.in_plane (c := c.val) (c' := d) (a := 0) (len := x.val.length) hj (by omega)
    simp only [add_zero, zero_add, zero_le, true_and] at this
    dsimp only
    rw [g3, ei, show x.len.val = x.val.length from rfl]
    by_cases f : d = c.val ∧ j < x.val.length
    · obtain ⟨rfl, f⟩ := f
      rw [if_pos (by omega), Nat.add_sub_cancel_left, g2 _ (by rw [ls]; exact f), gs _ f, ei, h3 _ hd j hj, if_neg (by omega), if_pos (by omega), add_zero,
        upTo, if_pos f, UScalar.cast_val_eq, cast_mod_pow two32, ha]
    · rw [if_neg (mt this.1 f), h3 d hd j hj]
      by_cases f' : d = c.val
      · rw [if_neg (by omega), if_pos (by omega), upTo, if_neg (by tauto)]; simp
      · exact congrArg _ (if_congr (by omega) rfl rfl)
  · rintro it it' y nx ⟨h1, h2, h3⟩
    simp only [firm.sweep.add_row_loop.body, nx, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h1, h2, fun j hj => ?_⟩
    rw [pt32, pt32, elZ_eq, Gr.el, sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun c hc => by rw [h3 c (mem_range.1 hc) j hj, if_pos (em ▸ mem_range.1 hc)]; ring
theorem plain_none (s : Slice U64) (x : Slice U32) : firm.sweep.add_plain s x 0#usize ⦃ r => r = s ⦄ := by
  unfold firm.sweep.add_plain firm.sweep.add_plain_loop
  refine index_loop _ (fun _ y => y = s) _ _ _ _ le_rfl rfl (fun i _ _ _ h => by simp at h) ?_
  rintro it it' y nx rfl
  simp only [firm.sweep.add_plain_loop.body, nx, bind_tc_ok]
  exact (spec_ok _).2 ⟨_, rfl, rfl⟩
theorem numbers_spec (W : Words64) (he : IsSmall e m) (hJ : Sized J) (hc : J.own = false) {s w} (hs : IsZ m J.step.2.2.2.1 s) (S : Sums)
    (h : S.short.val.val.length = m * S.len.val) (hl : S.len.val = len0 J) (b : Slice U8) (t : Usize) (ht : t.val < rows J) (a : Array U64 8#usize)
    (hw : IsZ m a w) {z} (hb : HasUnits 4 b.val z J.«at».val (units J t.val)) (x : Slice U32) (hx : len0 J ≤ x.val.length) :
    firm.sweep.add_numbers e J S b t a x ⦃ S' x' => x'.val.length = x.val.length ∧
      NumbersAdd m S S' fun j => ∑ d ∈ range (rows J), w 32 * s 32 ^ d * seedRow J t.val z d j ⦄ := by
  have := umax W
  have hu := hJ.units_lt t.val
  unfold firm.sweep.add_numbers firm.sweep.add_numbers_loop
  generalize J.step = u at hs
  obtain ⟨u1, u2, u3, u4, u5⟩ := u
  rw [hc]
  refine index_loop _ (fun i (y : Bool × Sums × Array U64 8#usize × Slice U32 × Usize) => t.val ≤ i ∧ y.1 = false ∧
    (i < rows J → IsZ m y.2.2.1 fun n => w n * s n ^ (i - t.val)) ∧ y.2.2.2.1.val.length = x.val.length ∧ y.2.2.2.2.val = pre (lensFrom J t.val) (i - t.val) ∧
      NumbersAdd m S y.2.1 fun j => ∑ d ∈ range (i - t.val), w 32 * s 32 ^ d * seedRow J t.val z d j) _ _ _ _ ht.le
    ⟨le_rfl, rfl, fun _ => by simpa using hw, rfl, by simp [pre_zero], by simp, h, by simp⟩ ?_ ?_
  · rintro i it it' ⟨_, y, a, x', f⟩ hi nx ⟨h1, rfl, h3, h4, h5, h6⟩
    dsimp only at *
    simp only [firm.sweep.add_numbers_loop.body, nx, bind_tc_ok]
    refine spec_bind (cell_spec J.lens i hi) fun n en => ?_
    have en : n.val = (lensFrom J t.val)[i.val - t.val]! := by rw [lens_get, en]; congr 3; omega
    have p1 := pre_succ (lensFrom J t.val) (i.val - t.val)
    have p2 : _ ≤ units J t.val := pre_le (lensFrom J t.val) (i.val - t.val + 1)
    have p3 := hJ.le t.val (i.val - t.val)
    step as ⟨u, back, _, lu, hu⟩
    have lu : u.val.length = n.val := lu
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    refine row_chunks 4#usize (by simp) b hb i1 i3 (k := n.val) (by simp; omega) (by simp; omega) (by omega) fun c lc gc =>
      spec_bind (load_spec u c (by omega)) fun u1 ⟨l1, g1⟩ => ?_
    have lb : (back u1).val.length = x.val.length := by simp [hu, h4]
    step as ⟨v, ev, lv⟩
    have lv : v.val.length = n.val := lv
    have ey : y.len.val = len0 J := h6.same.1 ▸ hl
    refine spec_bind (add_row_spec he y (h6.same.1 ▸ h6.length) v (by omega) a) fun y' hy => ?_
    have row : upTo v.val.length (fun j => (v.val[j]!).val) = seedRow J t.val z (i.val - t.val) := funext fun j => by
      rw [upTo, seedRow, lv, en]; split
      · rw [← h5, ← gc j (by omega), ← g1 j (by omega), ev, hu, List.slice, List.drop_zero, get_take _ (by omega), get_put _ _ (by omega), if_pos (by omega)]
        rfl
      · rfl
    simp only [z_lend, bind_tc_ok, uncurry_apply_pair, Bool.false_eq_true, if_false]
    refine spec_bind (Polys.lend_vec _) fun ⟨p, bp⟩ ⟨gp, hp⟩ => spec_bind (plain_none p _) fun p' ep => ?_
    have add : NumbersAdd m S { y' with plain := ⟨bp p'⟩ } fun j => ∑ d ∈ range (i.val + 1 - t.val), w 32 * s 32 ^ d * seedRow J t.val z d j := by
      obtain ⟨a1, a2, a3, a4, a5⟩ := h6.same
      obtain ⟨⟨b1, b2, b3, b4, b5⟩, b6, b7⟩ := hy
      rw [row, a1, (h3 hi).2 32 (by omega) (by omega)] at *
      simp only [show i.val + 1 - t.val = i.val - t.val + 1 by omega, sum_range_succ]
      exact ⟨⟨b1, b2.trans a2, b3.trans a3, by rw [← a4, ← b4, ← gp, ← ep, ← hp], b5.trans a5⟩, b6, fun j hj => by rw [b7 j hj, h6.sums j hj, add_assoc]⟩
    step as ⟨f', ef⟩
    step as ⟨i4, e4⟩
    have ef : f'.val = pre (lensFrom J t.val) (i.val + 1 - t.val) := by rw [show i.val + 1 - t.val = i.val - t.val + 1 by omega]; omega
    split <;> rename_i c
    · refine spec_bind (mulZ he (h3 hi) hs) fun a' ha => (spec_ok _).2 ⟨_, rfl, by omega, rfl, fun _ => ?_, lb, ef, add⟩
      simpa only [show i.val + 1 - t.val = i.val - t.val + 1 by omega, pow_succ, mul_assoc] using ha
    · exact (spec_ok _).2 ⟨_, rfl, by omega, rfl, fun d => absurd (by unfold rows at d; scalar_tac) c, lb, ef, add⟩
  · rintro it it' ⟨_, y, a, x', f⟩ nx ⟨_, _, _, h4, _, h6⟩
    simp only [firm.sweep.add_numbers_loop.body, nx, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h4, h6.same, h6.length, fun j hj => (h6.sums j hj).trans (congrArg _ ?_)⟩
    exact sum_subset (range_subset_range.2 (by simp [rows])) fun d _ hd => by simp [seedRow_past z (show rows J ≤ t.val + d by simp [rows] at hd ⊢; omega)]

variable [X : Ext] {aes : Cipher}
theorem string_spec (W : Words64) (A : Aes X aes) (b : Array U8 8#usize) (a : Usize) (ha : a.val < 2 ^ 60) (form : keys.Long) (key : Array U8 64#usize) :
    firm.sweep.string b a form key ⦃ x => x.val = LargeDraw.mended aes form (bytes key.val) (number (bytes b.val)) (2 * a.val) ⦄ := by
  have := umax W
  unfold firm.sweep.string
  simp only [lift, bind_tc_ok]
  step as ⟨i, ei⟩
  step as ⟨c, ec⟩
  rw [LargeDraw.mended, ← u64_from_le]
  split <;> rename_i d
  · step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    refine spec_mono (spare_under_spec A form key i1 i2) fun x hx => ?_
    rw [if_neg (by rw [ec] at d; simp at d; omega), hx, e1, e2, spareUnder]
  · exact (spec_ok _).2 (by rw [if_pos (by rw [ec] at d; simp at d; omega)])
theorem large_spec (W : Words64) (A : Aes X aes) (hJ : Sized J) (S : Sums) (h : S.big.val.val.length = S.len.val) (hl : S.len.val = len0 J) (b : Slice U8)
    (w : U64) (hw : w.val < Large.P) (form : keys.Long) (key : Array U8 64#usize) {B : ℕ} (hB : ∀ j < S.len.val, (S.big.val.val[j]!).val ≤ B)
    (hB' : B + 2 ^ 113 < 2 ^ 128) (hb : HasUnits 8 b.val (Draw.wordAt (longTape aes form (bytes key.val))) J.«at».val S.len.val) :
    firm.sweep.add_large J S b w form key ⦃ S' => (∃ z, S' = { S with big := z }) ∧ S'.big.val.val.length = S.len.val ∧ ∀ j < S.len.val,
      (S'.big.val.val[j]!).val ≤ B + 2 ^ 113 ∧ ((S'.big.val.val[j]!).val : Large.Fp) =
        (S.big.val.val[j]!).val + Large.resP w * largeAt aes form (bytes key.val) (J.«at».val + j) ⦄ := by
  have := umax W
  have := hJ.place
  have := hJ.len
  unfold firm.sweep.add_large
  rw [z_lend, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (Polys.lend_vec _) fun ⟨s, back⟩ ⟨gs, gb⟩ => spec_bind (chunks 8#usize (by simp) b) fun ⟨c, _⟩ ⟨lc, gc⟩ => ?_
  have lc : S.len.val ≤ c.val.length := by have := hb.1; rw [lc]; simp; omega
  refine spec_bind (Pₘ := fun r : Slice U128 => r.val.length = s.val.length ∧ ∀ j < S.len.val, (r.val[j]!).val ≤ B + 2 ^ 113 ∧ ((r.val[j]!).val : Large.Fp) =
    (s.val[j]!).val + Large.resP w * largeAt aes form (bytes key.val) (J.«at».val + j)) ?_ fun r hr =>
    (spec_ok _).2 ⟨⟨_, rfl⟩, by simp [gb, hr.1, gs, h], by rw [← gs, ← gb r] at *; exact hr.2⟩
  unfold firm.sweep.add_strings firm.sweep.add_strings_loop
  refine spec_mono (each_loop _ (fun j (v : U128) => v.val ≤ B + 2 ^ 113 ∧ (v.val : Large.Fp) =
    (s.val[j]!).val + Large.resP w * largeAt aes form (bytes key.val) (J.«at».val + j)) _ s (by rw [gs, h]) ?_ ?_) fun r h => ⟨h.1, h.2.1⟩
  · intro i it it' y hi nx l g
    simp only [firm.sweep.add_strings_loop.body, nx, bind_tc_ok, lift]
    refine spec_bind (at_slice c i (by omega)) fun a ha => ?_
    step as ⟨i1, e1⟩
    refine spec_bind (string_spec W A a i1 (by omega) form key) fun x hx => spec_bind (at_slice y i (by rw [l, gs]; omega)) fun o ho => ?_
    have := hB _ hi
    rw [← gs, ← g, ← ho] at this
    have lt : x.val * w.val ≤ 2 ^ 113 := (Nat.mul_le_mul x.hBounds.le (show w.val ≤ 2 ^ 49 by unfold Large.P q at hw; omega)).trans (by decide)
    have le := Nat.add_le_add this lt
    have := Large.add_mul_wide o x w (le.trans_lt hB')
    have ly : i.val < y.val.length := by rw [l, gs]; omega
    step as ⟨r, hr⟩
    refine ⟨_, by rw [hr], this ▸ le, ?_⟩
    have ea : number (bytes a.val) = Draw.wordAt (longTape aes form (bytes key.val)) i1.val := by rw [e1, ← hb.2 _ hi, ha, gc _ (by omega)]; rfl
    rw [this, ← e1, LargeDraw.largeAt_cast, ← g, ← ho, ← ea, ← hx, Nat.cast_add, Nat.cast_mul, mul_comm, Large.resP]
  · intro it it' y nx
    simp only [firm.sweep.add_strings_loop.body, nx, bind_tc_ok]; rfl

end Refine.SeedEngineFirm.Proof.Pass
