import Refine.LargeEngine.Statement.Ring
import Refine.LargeEngine.Proof.Calls.Laws
/-! The laws of Check as steps. -/
noncomputable section
namespace Refine.LargeEngine.Calls
open Aeneas Aeneas.Std Aeneas.Std.WP Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring Planes)

variable {Self L T S G U R : Type} {ty : UScalarTy} (C : check.ring.Check Self L T S G U R (UScalar ty)) {ρ : Ring}
  {I : Sight ρ L T S G U R} [K : CheckLaws C ρ I]
include K
theorem Check.computes : ρ ≠ .Huge := K.computes
theorem Check.ten_congr {a : T} {f g : Ten ρ} (h : I.ten a f) (e : ∀ c < coords ρ, f c = g c) : I.ten a g := K.ten_congr a f g e h
theorem Check.sum_congr {a : S} {f g : Ten ρ} (h : I.sum a f) (e : ∀ c < coords ρ, f c = g c) : I.sum a g := K.sum_congr a f g e h
theorem Check.group_congr {a : G} {g k : Grid} (h : I.group a g) (e : Grid.Same ρ g k) : I.group a k := K.group_congr a g k e h
theorem Check.turns_congr {a : U} {g k : Grid} (h : I.turns a g) (e : Grid.Same ρ g k) : I.turns a k := K.turns_congr a g k e h
theorem Check.group_count {a : G} {g : Grid} (h : I.group a g) : g.count ≤ degreeOf ρ := K.group_count a g h

/-! ## Copies and cleared values -/
@[step] theorem Check.clone_one_spec (a : L) : C.SingleInst.coremarkerCopyInst.cloneInst.clone a ⦃ r => r = a ⦄ := by rw [K.copies.1]; simp
@[step] theorem Check.clone_ten_spec (a : T) : C.TensorInst.coremarkerCopyInst.cloneInst.clone a ⦃ r => r = a ⦄ := by rw [K.copies.2]; simp
@[step] theorem Check.ones_spec (a : L) (n : Usize) :
    alloc.vec.from_elem C.SingleInst.coremarkerCopyInst.cloneInst a n ⦃ v => v.val = List.replicate n.val a ⦄ :=
  spec_mono (alloc.vec.from_elem_spec _ a n (K.copies.1 a)) fun _ h => h.1
@[step] theorem Check.tens_spec (a : T) (n : Usize) :
    alloc.vec.from_elem C.TensorInst.coremarkerCopyInst.cloneInst a n ⦃ v => v.val = List.replicate n.val a ⦄ :=
  spec_mono (alloc.vec.from_elem_spec _ a n (K.copies.2 a)) fun _ h => h.1
@[step] theorem Check.ones_to_vec_spec (s : Slice L) :
    alloc.slice.Slice.to_vec C.SingleInst.coremarkerCopyInst.cloneInst s ⦃ v => v.val = s.val ⦄ := by
  rw [to_vec _ K.copies.1]; simp [alloc.vec.Vec.val]
@[step] theorem Check.tens_to_vec_spec (s : Slice T) :
    alloc.slice.Slice.to_vec C.TensorInst.coremarkerCopyInst.cloneInst s ⦃ v => v.val = s.val ⦄ := by
  rw [to_vec _ K.copies.2]; simp [alloc.vec.Vec.val]
@[step] theorem Check.ones_clone_spec (v : alloc.vec.Vec L) :
    alloc.vec.CloneVec.clone C.SingleInst.coremarkerCopyInst.cloneInst v ⦃ r => r = v ⦄ := by rw [vec_clone _ K.copies.1]; simp
@[step] theorem Check.tens_clone_spec (v : alloc.vec.Vec T) :
    alloc.vec.CloneVec.clone C.TensorInst.coremarkerCopyInst.cloneInst v ⦃ r => r = v ⦄ := by rw [vec_clone _ K.copies.2]; simp
omit K in
theorem wiped {Z : Type} {z : zeroize.Zeroize Z} (h : ∀ a, ∃ b, z.zeroize a = .ok b) (a : Z) : z.zeroize a ⦃ _ => True ⦄ := by
  obtain ⟨b, e⟩ := h a
  rw [e]; simp
omit K in
theorem wiped_vec {Z : Type} {z : zeroize.Zeroize Z} (h : ∀ a, ∃ b, z.zeroize a = .ok b) (v : alloc.vec.Vec Z) :
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize z v ⦃ r => r.val = [] ⦄ := by
  obtain ⟨m, e⟩ := each_ok z.zeroize h v.val
  rw [alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize, e]; simp
@[step] theorem Check.wipe_one_spec (a : L) : C.SingleInst.zeroizeZeroizeInst.zeroize a ⦃ _ => True ⦄ := wiped K.wipes.1 a
@[step] theorem Check.wipe_ten_spec (a : T) : C.TensorInst.zeroizeZeroizeInst.zeroize a ⦃ _ => True ⦄ := wiped K.wipes.2.1 a
@[step] theorem Check.wipe_sum_spec (a : S) : C.SummedInst.zeroizeZeroizeInst.zeroize a ⦃ _ => True ⦄ := wiped K.wipes.2.2.1 a
@[step] theorem Check.wipe_group_spec (a : G) : C.GroupedInst.zeroizeZeroizeInst.zeroize a ⦃ _ => True ⦄ := wiped K.wipes.2.2.2.1 a
@[step] theorem Check.wipe_turns_spec (a : U) : C.TurnedInst.zeroizeZeroizeInst.zeroize a ⦃ _ => True ⦄ := wiped K.wipes.2.2.2.2 a
@[step] theorem Check.wipe_ones_spec (v : alloc.vec.Vec L) :
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize C.SingleInst.zeroizeZeroizeInst v ⦃ r => r.val = [] ⦄ := wiped_vec K.wipes.1 v
@[step] theorem Check.wipe_tens_spec (v : alloc.vec.Vec T) :
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize C.TensorInst.zeroizeZeroizeInst v ⦃ r => r.val = [] ⦄ := wiped_vec K.wipes.2.1 v
@[step] theorem Check.wipe_sums_spec (v : alloc.vec.Vec S) :
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize C.SummedInst.zeroizeZeroizeInst v ⦃ r => r.val = [] ⦄ := wiped_vec K.wipes.2.2.1 v
@[step] theorem Check.wipe_groups_spec (v : alloc.vec.Vec G) :
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize C.GroupedInst.zeroizeZeroizeInst v ⦃ r => r.val = [] ⦄ := wiped_vec K.wipes.2.2.2.1 v
@[step] theorem Check.wipe_all_turns_spec (v : alloc.vec.Vec U) :
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize C.TurnedInst.zeroizeZeroizeInst v ⦃ r => r.val = [] ⦄ := wiped_vec K.wipes.2.2.2.2 v

/-! ## Elements of the check ring -/
@[step] theorem Check.ZERO_spec : C.ZERO ⦃ r => I.one r 0 ⦄ := K.zero_one
@[step] theorem Check.NONE_spec : C.NONE ⦃ r => I.ten r 0 ⦄ := K.none
@[step] theorem Check.room_spec : C.room ⦃ r => I.room r ⦄ := K.room
@[step] theorem Check.plus_spec (a b : L) (x y : Chk ρ) (ha : I.one a x) (hb : I.one b y) : C.plus a b ⦃ r => I.one r (x + y) ⦄ :=
  K.plus a b x y ha hb
@[step] theorem Check.times_spec (a b : L) (x y : Chk ρ) (ha : I.one a x) (hb : I.one b y) : C.times a b ⦃ r => I.one r (x * y) ⦄ :=
  K.times a b x y ha hb
@[step] theorem Check.add_value_spec (a b : L) (x y : Chk ρ) (s : U64) (v : ℤ) (ha : I.one a x) (hb : I.one b y) (hs : IsValue ρ s v) :
    C.add_value a b s ⦃ r => I.one r (x + y * v) ⦄ := K.add_value a b x y s v ha hb hs
@[step] theorem Check.invert_spec (a : L) (x : Chk ρ) (ha : I.one a x) (u : IsUnit x) (h : ρ = .Q → ∃ v : ℤ, x = v) :
    C.invert a ⦃ r => I.one r (Ring.inverse x) ⦄ := K.invert a x ha u h
@[step] theorem Check.draw_one_spec (st : mldsa.keccak.Stream) (s : Source) (y : Chk ρ) (s' : Source) (hs : From st s)
    (e : drawChk ρ s = some (y, s')) : C.draw_one st ⦃ r st' => I.one r y ∧ From st' s' ⦄ := K.draw_one st s y s' hs e
@[step] theorem Check.node_spec (m : Usize) (h : m.val < 16) : C.node m ⦃ r => I.one r (knot ρ m.val) ⦄ := K.node m h
@[step] theorem Check.is_node_spec (a : L) (x : Chk ρ) (ha : I.one a x) : C.is_node a ⦃ r => (r = true ↔ MeetsNode ρ x) ⦄ := K.is_node a x ha
@[step] theorem Check.read_spec (p : Slice (UScalar ty)) (a : Usize) (h : a.val + degreeOf ρ ≤ per ρ * p.val.length) (ha : a.val < 2 ^ 62)
    (hp : Reduced ρ p.val) : C.read p a ⦃ r => I.one r (ofCoefs ρ fun i => (lane ρ p.val (a.val + i) : ℕ)) ⦄ := K.read p a h ha hp
@[step] theorem Check.write_spec (p : Slice (UScalar ty)) (a : Usize) (b : L) (y : Chk ρ) (hb : I.one b y)
    (h : a.val + degreeOf ρ ≤ per ρ * p.val.length) (ha : a.val < 2 ^ 62) (hp : Reduced ρ p.val) :
    C.write p a b ⦃ r => Became ρ p.val r.val fun i =>
      see ρ p.val i + if a.val ≤ i ∧ i < a.val + degreeOf ρ then (coef ρ y (i - a.val) : ZMod (size ρ)) else 0 ⦄ := K.write p a b y h ha hp hb

/-! ## Elements of the tensor product -/
@[step] theorem Check.powers_spec : C.powers ⦃ r => I.ten r fun c => rootOf ρ ^ c ⦄ := K.powers
@[step] theorem Check.lane_spec (a : T) (f : Ten ρ) (c : Usize) (ha : I.ten a f) (h : c.val < coords ρ) :
    C.lane a c ⦃ r => I.one r (f c.val) ⦄ := K.lane a f c ha h
@[step] theorem Check.set_lane_spec (a : T) (f : Ten ρ) (c : Usize) (b : L) (y : Chk ρ) (ha : I.ten a f) (hb : I.one b y)
    (h : c.val < coords ρ) : C.set_lane a c b ⦃ r => I.ten r (Function.update f c.val y) ⦄ := K.set_lane a f c b y ha h hb
@[step] theorem Check.add_to_spec (a b : T) (f g : Ten ρ) (ha : I.ten a f) (hb : I.ten b g) : C.add_to a b ⦃ r => I.ten r (f + g) ⦄ :=
  K.add_to a b f g ha hb
@[step] theorem Check.shift_spec (a : T) (f : Ten ρ) (t : Usize) (ha : I.ten a f) (h : t.val < degreeOf ρ) :
    C.shift a t ⦃ r => I.ten r fun c => f c * ex ρ ^ t.val ⦄ := K.shift a f t ha h
@[step] theorem Check.sum_spec : C.sum ⦃ r => I.sum r 0 ⦄ := K.sum
@[step] theorem Check.add_lanewise_spec (s : S) (a b : T) (m : R) (e f g : Ten ρ) (hs : I.sum s e) (ha : I.ten a f) (hb : I.ten b g)
    (hm : I.room m) : C.add_lanewise s a b m ⦃ r m' => I.sum r (e + f * g) ∧ I.room m' ⦄ := K.add_lanewise s a b m e f g hs ha hb hm
@[step] theorem Check.add_scaled_by_spec (s : S) (a : L) (b : T) (m : R) (e : Ten ρ) (x : Chk ρ) (g : Ten ρ) (hs : I.sum s e)
    (ha : I.one a x) (hb : I.ten b g) (hm : I.room m) : C.add_scaled_by s a b m ⦃ r m' => I.sum r (e + x • g) ∧ I.room m' ⦄ :=
  K.add_scaled_by s a b m e x g hs ha hb hm
@[step] theorem Check.take_spec (s : S) (e : Ten ρ) (hs : I.sum s e) : C.take s ⦃ r s' => I.ten r e ∧ I.sum s' 0 ⦄ := K.take s e hs
@[step] theorem Check.total_spec (s : S) (e : Ten ρ) (hs : I.sum s e) :
    C.total s ⦃ r s' => I.one r (∑ c ∈ range (coords ρ), e c) ∧ I.sum s' 0 ⦄ := K.total s e hs
@[step] theorem Check.add_outer_spec (a : T) (b : L) (p : Element) (f : Ten ρ) (y : Chk ρ) (v : ℕ → ℤ) (ha : I.ten a f) (hb : I.one b y)
    (hp : AreValues ρ p v) : C.add_outer a b p ⦃ r => I.ten r fun c => f c + y * v c ⦄ := K.add_outer a b p f y v ha hb hp

/-! ## Groups and turns -/
@[step] theorem Check.group_spec (x : Planes Self (UScalar ty)) (g : Grid) (a count first step width : Usize) (hx : Holds ρ x g)
    (hp : g.planes = coords ρ) (ha : a.val + count.val ≤ g.count) (hs : 1 ≤ step.val) (hw : width.val ≤ degreeOf ρ)
    (hf : first.val + step.val * count.val < width.val + step.val) :
    C.group x a count first step width ⦃ r => I.group r (spaced g a.val count.val first.val step.val width.val) ⦄ :=
  K.group x g a count first step width hx hp ha hs hw hf
@[step] theorem Check.whole_spec (a : G) (g : Grid) (ha : I.group a g) : C.whole a ⦃ r => I.ten r (tensor ρ g) ⦄ := K.whole a g ha
@[step] theorem Check.point_spec (a : G) (g : Grid) (t : Usize) (ha : I.group a g) (h : t.val < g.count) :
    C.point a t ⦃ r => AreValues ρ r (g.val · t.val) ⦄ := K.point a g t ha h
@[step] theorem Check.turns_spec (a : G) (g : Grid) (ha : I.group a g) : C.turns a ⦃ r => I.turns r g ⦄ := K.turns a g ha
@[step] theorem Check.product_spec (a : G) (b : U) (o : G) (g h k : Grid) (ha : I.group a g) (hb : I.turns b h) (ho : I.group o k)
    (hh : h.count = g.count) (hk : k.count = g.count) : C.product a b o ⦃ r => I.group r (g.mul ρ h) ⦄ := K.product a b o g h k ha hb ho hh hk
@[step] theorem Check.add_group_spec (s : S) (a : L) (b : G) (m : R) (e : Ten ρ) (x : Chk ρ) (g : Grid) (hs : I.sum s e) (ha : I.one a x)
    (hb : I.group b g) (hm : I.room m) : C.add_group s a b m ⦃ r m' => I.sum r (e + x • tensor ρ g) ∧ I.room m' ⦄ :=
  K.add_group s a b m e x g hs ha hb hm
@[step] theorem Check.run_spec (x : Planes Self (UScalar ty)) (g : Grid) (a p : Usize) (hx : Holds ρ x g) (e : ρ ≠ .Q) (hg : g.planes = 8)
    (hp : p.val = 128 ∨ p.val = 256) (ha : a.val + p.val ≤ g.count) : C.run x a p ⦃ r => I.turns r (twice g a.val p.val) ⦄ :=
  K.run e x g a p hx hg hp ha
@[step] theorem Check.add_run_spec (a : T) (f : Ten ρ) (u : U) (h : Grid) (i p : Usize) (b : Element) (v : ℕ → ℤ) (ha : I.ten a f)
    (hu : I.turns u h) (hb : AreValues ρ b v) (e : ρ ≠ .Q) (hp : p.val = 128 ∨ p.val = 256) (hh : h.count = 2 * p.val) (hi : i.val ≤ p.val) :
    C.add_run a u i p b ⦃ r => I.ten r (f + tensor ρ ((h.part i.val p.val).times ρ (elem ρ v))) ⦄ := K.add_run e a f u h i p b v ha hu hp hh hi hb
@[step] theorem Check.run_at_spec (u : U) (h : Grid) (i p : Usize) (hu : I.turns u h) (e : ρ ≠ .Q) (hp : p.val = 128 ∨ p.val = 256)
    (hh : h.count = 2 * p.val) (hi : i.val ≤ p.val) : C.run_at u i p ⦃ r => I.ten r (tensor ρ (h.part i.val p.val)) ⦄ :=
  K.run_at e u h i p hu hp hh hi

end Refine.LargeEngine.Calls
