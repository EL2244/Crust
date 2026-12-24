import Refine.LargeEngine.Statement.Base
import Rust.Std.Spec
/-! The laws of Base and Held, clones, cleared vectors and the numbers of rules, as steps. -/
noncomputable section
namespace Refine.LargeEngine.Calls
open Aeneas Aeneas.Std Aeneas.Std.WP Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.text (Text)
open seed_engine (Abort)

theorem wide [W : Fact Words64] : Usize.max = 2 ^ 64 - 1 := by
  simp [Usize.max, Usize.numBits, UScalarTy.numBits, show System.Platform.numBits = 64 from W.out]
/-- A call has one result, so claims on it join. -/
theorem spec_all {α ι : Type} {f : Result α} {P : ι → Prop} {Q : ι → α → Prop} (h : ∀ i, P i → f ⦃ r => Q i r ⦄) (i : ι) (hi : P i) :
    f ⦃ r => ∀ i, P i → Q i r ⦄ := by
  obtain ⟨r, rfl, -⟩ := spec_imp_exists (h i hi)
  simp only [spec_ok] at h ⊢
  exact h
theorem vec_clone {T : Type} (inst : core.clone.Clone T) (h : ∀ x, inst.clone x = .ok x) (v : alloc.vec.Vec T) :
    alloc.vec.CloneVec.clone inst v = .ok v := by
  obtain ⟨r, e, rfl⟩ := spec_imp_exists (Slice.clone_spec (clone := inst.clone) (s := v.slice) fun x _ => h x)
  simp [alloc.vec.CloneVec.clone, e]
theorem to_vec {T : Type} (inst : core.clone.Clone T) (h : ∀ x, inst.clone x = .ok x) (s : Slice T) :
    alloc.slice.Slice.to_vec inst s = .ok ⟨s⟩ := by
  obtain ⟨r, e, rfl⟩ := spec_imp_exists (Slice.clone_spec (clone := inst.clone) (s := s) fun x _ => h x)
  simp [alloc.slice.Slice.to_vec, e]
theorem each_ok {Z : Type} (f : Z → Result Z) (h : ∀ x, ∃ y, f x = .ok y) (l : List Z) : ∃ m, zeroize.each f l = .ok m := by
  induction l with
  | nil => exact ⟨_, rfl⟩
  | cons a l ih =>
    obtain ⟨y, e⟩ := h a
    obtain ⟨m, e'⟩ := ih
    rw [zeroize.each, e, e']; simp

/-! ## Base -/
section
variable {Self : Type} {ty : UScalarTy} (B : base.Base Self (UScalar ty)) {ρ : Ring} [L : Laws B ρ]
include L
set_option synthInstance.checkSynthOrder false in
instance words64 : Fact Words64 := ⟨L.words64⟩
@[step] theorem Base.RING_spec : B.RING ⦃ r => r = ρ ⦄ := by rw [L.ring]; simp
@[step] theorem Base.BLOCK_spec : B.BLOCK ⦃ r => r.val = blockOf ρ ⦄ := L.block
@[step] theorem Base.default_spec : B.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst.default ⦃ r => r.val = 0 ⦄ := L.zero
@[step] theorem Base.clone_spec (x : UScalar ty) : B.zeroizeDefaultIsZeroesInst.coremarkerCopyInst.cloneInst.clone x ⦃ r => r = x ⦄ := by
  rw [L.clone]; simp
@[step] theorem Base.from_elem_spec (x : UScalar ty) (n : Usize) :
    alloc.vec.from_elem B.zeroizeDefaultIsZeroesInst.coremarkerCopyInst.cloneInst x n ⦃ v => v.val = List.replicate n.val x ⦄ :=
  spec_mono (alloc.vec.from_elem_spec _ x n (L.clone x)) fun _ h => h.1
@[step] theorem Base.to_vec_spec (s : Slice (UScalar ty)) :
    alloc.slice.Slice.to_vec B.zeroizeDefaultIsZeroesInst.coremarkerCopyInst.cloneInst s ⦃ v => v.val = s.val ⦄ := by
  rw [to_vec _ L.clone]; simp [alloc.vec.Vec.val]
@[step] theorem Base.vec_clone_spec (v : alloc.vec.Vec (UScalar ty)) :
    alloc.vec.CloneVec.clone B.zeroizeDefaultIsZeroesInst.coremarkerCopyInst.cloneInst v ⦃ r => r = v ⦄ := by
  rw [vec_clone _ L.clone]; simp
@[step] theorem Base.zeroize_spec (v : alloc.vec.Vec (UScalar ty)) :
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket B.zeroizeDefaultIsZeroesInst) v ⦃ r => r.val = [] ⦄ := by
  obtain ⟨z, e, -⟩ := spec_imp_exists L.zero
  obtain ⟨m, e'⟩ := each_ok (zeroize.Zeroize.Blanket B.zeroizeDefaultIsZeroesInst).zeroize (fun _ => ⟨z, e⟩) v.val
  rw [alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize, e']; simp
@[step] theorem Base.words_spec (count : Usize) : B.words count ⦃ r => r.val = wordsFor ρ count.val ⦄ := L.words count
@[step] theorem Base.add_spec (a b : U64) (x y : ℤ) (h : ρ ≠ .Huge) (ha : IsScalar ρ a x) (hb : IsScalar ρ b y) :
    B.add a b ⦃ r => IsScalar ρ r (x + y) ⦄ := L.add h a b x y ha hb
@[step] theorem Base.neg_spec (a : U64) (x : ℤ) (h : ρ ≠ .Huge) (ha : IsScalar ρ a x) : B.neg a ⦃ r => IsScalar ρ r (-x) ⦄ := L.neg h a x ha
@[step] theorem Base.minus_spec : B.neg 1#u64 ⦃ r => IsScalar ρ r (-1) ⦄ := L.minus
@[step] theorem Base.mul_spec (a b : U64) (x y : ℤ) (h : ρ ≠ .Huge) (ha : IsScalar ρ a x) (hb : IsScalar ρ b y) :
    B.mul a b ⦃ r => IsScalar ρ r (x * y) ⦄ := L.mul h a b x y ha hb
@[step] theorem Base.unit_spec (a : U64) (x : ℤ) (h : ρ ≠ .Huge) (ha : IsScalar ρ a x) :
    B.unit a ⦃ r => (r = true ↔ IsUnit (x : ZMod (pub ρ))) ⦄ := L.unit h a x ha
@[step] theorem Base.inverse_spec (a : U64) (x : ℤ) (h : ρ ≠ .Huge) (ha : IsScalar ρ a x) : B.inverse a ⦃ r => ∃ y, IsScalar ρ r y ∧
    (ρ = .Q ∨ IsUnit (x : ZMod (pub ρ)) → (y : ZMod (pub ρ)) = Ring.inverse (x : ZMod (pub ρ))) ⦄ := L.inverse h a x ha
@[step] theorem Base.of_spec (a : U64) (h : ρ = .Q → a.val < q) : B.of a ⦃ r => IsScalar ρ r (scalar ρ a) ⦄ := L.of a h
@[step] theorem Base.add_scaled_spec (out x : Slice (UScalar ty)) (a : U64) (s : ℤ) (ha : IsScalar ρ a s) (h : out.val.length ≤ x.val.length)
    (ho : Reduced ρ out.val) (hx : Reduced ρ x.val) :
    B.add_scaled out x a ⦃ r => Became ρ out.val r.val fun i => see ρ out.val i + s * see ρ x.val i ⦄ := L.add_scaled out x a s h ho hx ha
@[step] theorem Base.add_product_spec (out x y : Slice (UScalar ty)) (h : out.val.length ≤ x.val.length) (h' : out.val.length ≤ y.val.length)
    (ho : Reduced ρ out.val) (hx : Reduced ρ x.val) (hy : Reduced ρ y.val) :
    B.add_product out x y ⦃ r => Became ρ out.val r.val fun i => see ρ out.val i + see ρ x.val i * see ρ y.val i ⦄ :=
  L.add_product out x y h h' ho hx hy
@[step] theorem Base.add_rows_spec (out x : Slice (UScalar ty)) (a b : Slice U64) (f g : ℕ → ℤ) (ha : IsRow ρ a.val f) (hb : IsRow ρ b.val g)
    (hc : a.val.length < 2 ^ 17) (h : out.val.length = 2 * blockOf ρ) (hx : x.val.length = a.val.length * blockOf ρ)
    (hl : b.val.length = a.val.length) (ho : Reduced ρ out.val) (hr : Reduced ρ x.val) :
    B.add_rows out (a, b) x ⦃ r => Became ρ out.val r.val fun i => see ρ out.val i + ∑ c ∈ range a.val.length,
      ((if i < per ρ * blockOf ρ then f c else g c : ℤ) : ZMod (size ρ)) * see ρ x.val (c * (per ρ * blockOf ρ) + i % (per ρ * blockOf ρ)) ⦄ :=
  L.add_rows out x a b f g _ hc h hx rfl hl ho hr ha hb
@[step] theorem Base.add_high_spec (out x : Slice (UScalar ty)) (a b : Slice U64) (hc : a.val.length < 2 ^ 17)
    (h : out.val.length = 2 * blockOf ρ) (hx : x.val.length = a.val.length * blockOf ρ) (hl : b.val.length = a.val.length)
    (ho : Reduced ρ out.val) : B.add_high out (a, b) x ⦃ r => Became ρ out.val r.val fun i => see ρ out.val i + ∑ c ∈ range a.val.length,
      (above ρ ((nats (if i < per ρ * blockOf ρ then a.val else b.val)).getD c 0) : ZMod (size ρ)) *
        see ρ x.val (c * (per ρ * blockOf ρ) + i % (per ρ * blockOf ρ)) ⦄ := L.add_high out x a b _ hc h hx rfl hl ho
@[step] theorem Base.high_spec (x : Slice (UScalar ty)) (i : Usize) (h : i.val < per ρ * x.val.length) :
    B.high x i ⦃ r => r.val = lane ρ x.val i.val / 2 ^ 64 ⦄ := L.high x i h
@[step] theorem Base.put_high_spec (x : Slice (UScalar ty)) (i : Usize) (v : U64) (h : i.val < per ρ * x.val.length) (hx : Reduced ρ x.val) :
    B.put_high x i v ⦃ r => Became ρ x.val r.val fun j => see ρ x.val j + if j = i.val then (above ρ v.val : ZMod (size ρ)) else 0 ⦄ :=
  L.put_high x i v h hx
@[step] theorem Base.fill_spec (out : Slice (UScalar ty)) (count : Usize) (v : U64) (s : ℤ) (hv : IsScalar ρ v s)
    (h : out.val.length = wordsFor ρ count.val) : B.fill out count v ⦃ r => Plane ρ count.val r.val fun _ => s ⦄ := L.fill out count v s h hv
@[step] theorem Base.add_lanes_spec (out x : Slice (UScalar ty)) (a b len : Usize) (h : a.val + len.val ≤ per ρ * out.val.length)
    (h' : b.val + len.val ≤ per ρ * x.val.length) (ha : a.val + len.val < 2 ^ 63) (hb : b.val + len.val < 2 ^ 63) (ho : Reduced ρ out.val)
    (hx : Reduced ρ x.val) : B.add_lanes out a x b len ⦃ r => Became ρ out.val r.val fun i =>
      see ρ out.val i + if a.val ≤ i ∧ i < a.val + len.val then see ρ x.val (b.val + (i - a.val)) else 0 ⦄ :=
  L.add_lanes out x a b len h h' ha hb ho hx
@[step] theorem Base.word_spec (x : Slice (UScalar ty)) (i : Usize) (e : ρ = .Bit) (h : i.val < x.val.length) :
    B.word x i ⦃ r => r.val = (nats x.val).getD i.val 0 ⦄ := L.word e x i h
@[step] theorem Base.add_bits_spec (out : Slice (UScalar ty)) (x : Slice U64) (a b len : Usize) (e : ρ = .Bit)
    (h : a.val + len.val ≤ 64 * out.val.length) (h' : b.val + len.val ≤ 64 * x.val.length) (ha : a.val + len.val < 2 ^ 63)
    (hb : b.val + len.val < 2 ^ 63) : B.add_bits out a x b len ⦃ r => Became ρ out.val r.val fun i =>
      see ρ out.val i + if a.val ≤ i ∧ i < a.val + len.val then (lane .Bit x.val (b.val + (i - a.val)) : ZMod (size ρ)) else 0 ⦄ :=
  L.add_bits e out x a b len h h' ha hb
@[step] theorem Base.get_spec (x : Slice (UScalar ty)) (i : Usize) (h : i.val < per ρ * x.val.length) :
    B.get x i ⦃ r => r.val = lane ρ x.val i.val % 2 ^ 64 ⦄ := L.get x i h
@[step] theorem Base.put_spec (x : Slice (UScalar ty)) (i : Usize) (v : U64) (h : i.val < per ρ * x.val.length) :
    B.put x i v ⦃ r => r.val.length = x.val.length ∧ (Reduced ρ x.val → (ρ = .Q → v.val < q) →
      Became ρ x.val r.val fun j => see ρ x.val j + if j = i.val then (v.val : ZMod (size ρ)) else 0) ⦄ := L.put x i v h
@[step] theorem Base.draw_spec (st : mldsa.keccak.Stream) (s : Source) (out : Slice (UScalar ty)) (count bits : Usize) (v : List ℕ)
    (s' : Source) (hs : From st s) (e : drawPlane ρ bits.val count.val s = some (v, s')) (hw : Width ρ bits.val) (hc : count.val < 2 ^ 56)
    (h : out.val.length = wordsFor ρ count.val) :
    B.draw st out count bits ⦃ st' r => From st' s' ∧ Plane ρ count.val r.val fun i => (v.getD i 0 : ℕ) ⦄ :=
  L.draw st s out count bits v s' hs hw hc h e
@[step] theorem Base.encode_spec (out : alloc.vec.Vec U8) (x : Slice (UScalar ty)) (count bits : Usize) (hw : Width ρ bits.val)
    (hc : count.val < 2 ^ 52) (ho : out.val.length < 2 ^ 60) (h : count.val ≤ per ρ * x.val.length) (hx : Reduced ρ x.val) :
    B.encode out x count bits ⦃ r =>
      bytes r.val = bytes out.val ++ pack bits.val ((List.range count.val).map fun i => lane ρ x.val i % 2 ^ bits.val) ⦄ :=
  L.encode out x count bits hw hc ho h hx
@[step] theorem Base.decode_spec (b : Slice U8) (out : Slice (UScalar ty)) (count bits : Usize) (hw : Width ρ bits.val)
    (hc : count.val < 2 ^ 52) (h : out.val.length = wordsFor ρ count.val) : B.decode b out count bits ⦃ r out' =>
      out'.val.length = out.val.length ∧ Matches (fun _ v => Plane ρ count.val out'.val fun i => (v.getD i 0 : ℕ)) r
        (orElse .Malformed (planeOf ρ bits.val count.val (bytes b.val))) ⦄ := L.decode b out count bits hw hc h
@[step] theorem Planes.drop_spec (x : Planes Self (UScalar ty)) : base.Planes.Insts.CoreOpsDropDrop.drop B x ⦃ _ => True ⦄ := by
  unfold base.Planes.Insts.CoreOpsDropDrop.drop
  step*
end

/-! ## Held -/
section
variable {Self : Type} {ty : UScalarTy} (H : base.Held Self (UScalar ty)) {ρ : Ring} [L : HeldLaws H ρ]
include L
@[step] theorem Held.hold_spec (x : Planes Self (UScalar ty)) :
    H.hold x ⦃ d => H.view d = .ok (some x) ∧ ∀ g, IsData d (some (ρ, g)) ↔ Holds ρ x g ⦄ := L.hold x
@[step] theorem Held.view_spec (d : base.Data) : H.view d ⦃ o => match o with
    | some x => H.hold x = .ok d ∧ ∀ v, IsData d v ↔ ∃ g, v = some (ρ, g) ∧ Holds ρ x g
    | none => ∀ g, ¬ IsData d (some (ρ, g)) ⦄ := L.view d
@[step] theorem seen_spec (d : base.Data) (g : Grid) (h : IsData d (some (ρ, g))) :
    base.seen H d ⦃ x => Holds ρ x g ∧ H.hold x = .ok d ⦄ := by
  obtain ⟨o, e, ho⟩ := spec_imp_exists (L.view d)
  rw [base.seen, e]
  cases o with
  | none => exact (ho g h).elim
  | some x =>
    obtain ⟨g', e', hg⟩ := (ho.2 _).1 h
    cases e'
    simpa [core.option.Option.expect, Result.ofOption] using ⟨hg, ho.1⟩
end

/-! ## Clones and comparisons -/
theorem Planes.clone_eq {Self W : Type} (c : core.clone.Clone Self) (B : base.Base Self W) (c' : core.clone.Clone W)
    (h : ∀ x, c'.clone x = .ok x) (x : Planes Self W) : base.Planes.Insts.CoreCloneClone.clone c B c' x = .ok x := by
  simp [base.Planes.Insts.CoreCloneClone.clone, vec_clone c' h, lift]
@[step] theorem Planes.clone_spec {Self : Type} {ty : UScalarTy} (c : core.clone.Clone Self) (B : base.Base Self (UScalar ty)) {ρ : Ring}
    [L : Laws B ρ] (x : Planes Self (UScalar ty)) :
    base.Planes.Insts.CoreCloneClone.clone c B B.zeroizeDefaultIsZeroesInst.coremarkerCopyInst.cloneInst x ⦃ r => r = x ⦄ := by
  rw [Planes.clone_eq _ _ _ L.clone]; simp
@[step] theorem Planes.clone_spec32 {Self : Type} (c : core.clone.Clone Self) (B : base.Base Self U32) (x : Planes Self U32) :
    base.Planes.Insts.CoreCloneClone.clone c B core.clone.CloneU32 x ⦃ r => r = x ⦄ := by rw [Planes.clone_eq _ _ _ fun _ => rfl]; simp
@[step] theorem Planes.clone_spec64 {Self : Type} (c : core.clone.Clone Self) (B : base.Base Self U64) (x : Planes Self U64) :
    base.Planes.Insts.CoreCloneClone.clone c B core.clone.CloneU64 x ⦃ r => r = x ⦄ := by rw [Planes.clone_eq _ _ _ fun _ => rfl]; simp
@[step] theorem Planes.clone_spec128 {Self : Type} (c : core.clone.Clone Self) (B : base.Base Self U128) (x : Planes Self U128) :
    base.Planes.Insts.CoreCloneClone.clone c B core.clone.CloneU128 x ⦃ r => r = x ⦄ := by rw [Planes.clone_eq _ _ _ fun _ => rfl]; simp
theorem Data.clone_eq (d : base.Data) : base.Data.Insts.CoreCloneClone.clone d = .ok d := by
  cases d <;> simp only [base.Data.Insts.CoreCloneClone.clone] <;> rw [Planes.clone_eq _ _ _ fun _ => rfl] <;> simp
@[step] theorem Data.clone_spec (d : base.Data) : base.Data.Insts.CoreCloneClone.clone d ⦃ r => r = d ⦄ := by rw [Data.clone_eq]; simp
theorem Matrix.clone_eq (m : base.Matrix) : base.Matrix.Insts.CoreCloneClone.clone m = .ok m := by
  simp [base.Matrix.Insts.CoreCloneClone.clone, vec_clone core.clone.CloneU64 fun _ => rfl, lift]
@[step] theorem Matrix.clone_spec (m : base.Matrix) : base.Matrix.Insts.CoreCloneClone.clone m ⦃ r => r = m ⦄ := by
  rw [Matrix.clone_eq]; simp
@[step] theorem Ring.clone_spec (a : Ring) : base.Ring.Insts.CoreCloneClone.clone a ⦃ r => r = a ⦄ := by
  simp [base.Ring.Insts.CoreCloneClone.clone]
@[step] theorem Terms.clone_spec (a : Terms) : points.Terms.Insts.CoreCloneClone.clone a ⦃ r => r = a ⦄ := by
  simp [points.Terms.Insts.CoreCloneClone.clone]
theorem Ring.eq_eq (a b : Ring) : base.Ring.Insts.CoreCmpPartialEqRing.eq a b = .ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [base.Ring.Insts.CoreCmpPartialEqRing.eq, read_discriminant, base.Ring.read_discriminant]
@[step] theorem Ring.eq_spec (a b : Ring) : base.Ring.Insts.CoreCmpPartialEqRing.eq a b ⦃ r => (r = true ↔ a = b) ⦄ := by
  rw [Ring.eq_eq]; simp
@[step] theorem Ring.ne_spec (a b : Ring) :
    core.cmp.PartialEq.ne.trait_default base.Ring.Insts.CoreCmpPartialEqRing a b ⦃ r => (r = true ↔ a ≠ b) ⦄ := by
  rw [ne_of_eq base.Ring.Insts.CoreCmpPartialEqRing (Ring.eq_eq a b)]; simp

/-! ## The numbers of rules -/
@[step] theorem rule.LIST_ENDS_spec : rule.LIST_ENDS ⦃ _ => True ⦄ := by unfold rule.LIST_ENDS; step*
@[step] theorem rule.LIST_OWN_spec : rule.LIST_OWN ⦃ _ => True ⦄ := by unfold rule.LIST_OWN; step*
@[step] theorem rule.LIST_MACS_spec : rule.LIST_MACS ⦃ _ => True ⦄ := by unfold rule.LIST_MACS; step*
@[step] theorem rule.JOIN_spec : rule.JOIN ⦃ _ => True ⦄ := by unfold rule.JOIN; step*
@[step] theorem rule.FIRST_spec : rule.FIRST ⦃ _ => True ⦄ := by unfold rule.FIRST; step*
@[step] theorem rule.SECOND_spec : rule.SECOND ⦃ _ => True ⦄ := by unfold rule.SECOND; step*
@[step] theorem rule.NOTES_spec : rule.NOTES ⦃ _ => True ⦄ := by unfold rule.NOTES; step*
@[step] theorem rule.FORM_spec : rule.FORM ⦃ _ => True ⦄ := by unfold rule.FORM; step*
@[step] theorem rule.LAST_SUM_spec : rule.LAST_SUM ⦃ _ => True ⦄ := by unfold rule.LAST_SUM; step*
@[step] theorem rule.MIX_spec : rule.MIX ⦃ _ => True ⦄ := by unfold rule.MIX; step*
@[step] theorem rule.ECHO_ENDS_spec : rule.ECHO_ENDS ⦃ _ => True ⦄ := by unfold rule.ECHO_ENDS; step*
@[step] theorem rule.GROUP_ECHO_spec : rule.GROUP_ECHO ⦃ _ => True ⦄ := by unfold rule.GROUP_ECHO; step*
@[step] theorem rule.KEPT_ROWS_spec : rule.KEPT_ROWS ⦃ _ => True ⦄ := by unfold rule.KEPT_ROWS; step*
@[step] theorem rule.ROOT_ROW_spec : rule.ROOT_ROW ⦃ _ => True ⦄ := by unfold rule.ROOT_ROW; step*
@[step] theorem rule.IOTA_ROW_spec : rule.IOTA_ROW ⦃ _ => True ⦄ := by unfold rule.IOTA_ROW; step*
@[step] theorem rule.DOMAIN_spec : rule.DOMAIN ⦃ _ => True ⦄ := by unfold rule.DOMAIN; step*
@[step] theorem rule.RAISED_spec : rule.RAISED ⦃ _ => True ⦄ := by unfold rule.RAISED; step*
@[step] theorem rule.BLIND_spec : rule.BLIND ⦃ _ => True ⦄ := by unfold rule.BLIND; step*
@[step] theorem rule.Y0_spec : rule.Y0 ⦃ _ => True ⦄ := by unfold rule.Y0; step*
@[step] theorem rule.X0_spec : rule.X0 ⦃ _ => True ⦄ := by unfold rule.X0; step*

end Refine.LargeEngine.Calls
