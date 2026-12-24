import Refine.FrazilRobust.Proof.Basics
import Refine.Frazil.Proof.Batch.Lifted
import Refine.Frazil.Proof.Batch.Words
import Refine.SeedEngine.Proof.Keys
import Refine.SeedEngine.Proof.Hash
import Refine.SeedEngineFirm.Statement.Rest
/-! # The claims of other parts, small calls, and numbers of a holder and a source -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Ahead
open Aeneas Aeneas.Std Aeneas.Std.WP Result frazil_robust Refine.SeedEngine Refine.Frazil Classical
open Rust hiding vec
open frazil.profile (Profile)
open frazil.key (Group Share)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open seed_engine.run (Run)
open seed_engine.run.firm (Phase)
open Common (Bytes)
open Refine.SeedEngine.Large (P)
open frazil_robust.holder (Holder)
open frazil_robust.ahead (Ahead Nonce)
open frazil_robust.batch (Layout Opening)
open Refine.Frazil.Script (word vec)

/-- The claims on the calls below, as the proofs on batches take them. -/
class Laws [X : Ext] : Prop where
  rows : Rows
  orders : Orders
  sources : Sources
  stocks : Stocks
  draws : FrazilRobust.Draws
  sites : Sites
  centres : Centres
  commits : FrazilRobust.Commits
  adds : FrazilRobust.Adds
  sets : Sets
  openings : Openings
  blends : Blends
  answers : FrazilRobust.Answers
  tests : Tests
  programs : FrazilRobust.Programs
  hearing : Hearing
  describes : Describes
  nonces : FrazilRobust.Nonces
  reruns : Reruns
  early : EarlyCases
  dead : DeadCases
  holding : FrazilRobust.Holding
  readers : Readers
  even : SeedEngineFirm.EvenLifts
  fits : SeedEngineFirm.FitCalls
  expands : Expands
  seeded : ∀ k, Fit k → Seeded k
  digests : Digests

/-! ## Calls that return at once -/
section
variable {α : Type}
theorem go_on (a : α) : core.result.Result.Insts.CoreOpsTry.branch (.Ok a : Res α) = ok (.Continue a) := rfl
theorem stop_at (e : Abort) : core.result.Result.Insts.CoreOpsTry.branch (.Err e : Res α) = ok (.Break (.Err e)) := rfl
theorem phase_eq (a b : Phase) : seed_engine.run.firm.Phase.Insts.CoreCmpPartialEqPhase.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [seed_engine.run.firm.Phase.Insts.CoreCmpPartialEqPhase.eq, read_discriminant, Phase.read_discriminant]
theorem phase_ne (a b : Phase) :
    core.cmp.PartialEq.ne.trait_default seed_engine.run.firm.Phase.Insts.CoreCmpPartialEqPhase a b = ok (!decide (a = b)) :=
  ne_of_eq _ (phase_eq a b)
theorem mark_ne (a b : stock.Mark) : core.cmp.PartialEq.ne.trait_default stock.Mark.Insts.CoreCmpPartialEqMark a b = ok (!decide (a = b)) :=
  ne_of_eq _ (by cases a <;> cases b <;> simp [stock.Mark.Insts.CoreCmpPartialEqMark.eq, read_discriminant, stock.Mark.read_discriminant])
theorem rule_eq (w r : U64) : rule.holds w r = ok true := rfl
theorem holds_eq (h : Holder) (r : U64) : Holder.holds h r = ok true := rfl
theorem me_eq (h : Holder) : Holder.me h = ok h.keys.me := rfl
theorem group_eq (h : Holder) : Holder.group h = ok h.share.group := rfl
theorem share_group (s : Share) : Share.impl.group s = ok s.group := rfl
theorem done_eq (r : Run) : Run.impl.done r = ok r.done := rfl
theorem plan_eq (r : Run) : Run.impl.plan r = ok r.plan := rfl
theorem wrap_eq (i : zeroize.Zeroize α) (x : α) : zeroize.Zeroizing.new i x = ok ⟨x⟩ := rfl
theorem unwrap_eq (i : zeroize.Zeroize α) (x) : zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref i x = ok x.val := rfl
theorem rewrap_eq (i : zeroize.Zeroize α) (x) : zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut i x = ok (x.val, fun y => ⟨y⟩) := rfl
theorem take_vec (v : alloc.vec.Vec α) : core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault α) v = ok (v, alloc.vec.Vec.new α) := by
  simp [core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default]
theorem open_slice_eq (i : core.marker.Copy α) (x : Slice α) : ct.open_slice i x = ok () := rfl
theorem open_eq (i : core.marker.Copy α) (x : α) : ct.open i x = ok x := rfl
theorem empty_eq (v : alloc.vec.Vec α) : alloc.vec.Vec.is_empty Global v = ok (decide (v.val = [])) := by
  rw [alloc.vec.Vec.is_empty]; cases v.val <;> rfl
theorem lift_eq (x : α) : Std.lift x = ok x := rfl
theorem rule_view : ∃ x, rule.AUDIT_VIEW = ok x := (spec_imp_exists (show rule.AUDIT_VIEW ⦃ _ => True ⦄ by unfold rule.AUDIT_VIEW; step)).imp fun _ => And.left
theorem rule_new : ∃ x, rule.NEW_BATCH = ok x := (spec_imp_exists (show rule.NEW_BATCH ⦃ _ => True ⦄ by unfold rule.NEW_BATCH; step)).imp fun _ => And.left
theorem rule_root : ∃ x, rule.ROOT = ok x := (spec_imp_exists (show rule.ROOT ⦃ _ => True ⦄ by unfold rule.ROOT; step)).imp fun _ => And.left
theorem rule_keys : ∃ x, rule.TERM_KEYS = ok x := (spec_imp_exists (show rule.TERM_KEYS ⦃ _ => True ⦄ by unfold rule.TERM_KEYS; step)).imp fun _ => And.left
theorem clone_eq (i : core.clone.Clone α) (h : ∀ x, i.clone x = ok x) (v : alloc.vec.Vec α) : alloc.vec.CloneVec.clone i v = ok v := by
  obtain ⟨s', e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := i.clone) (s := v.slice) fun x _ => h x)
  simp [alloc.vec.CloneVec.clone, e, ← h]
theorem copy_eq (i : core.clone.Clone α) (h : ∀ x, i.clone x = ok x) (s : Slice α) : alloc.slice.Slice.to_vec i s = ok (vec s.val) := by
  obtain ⟨⟨s'⟩, e, rfl⟩ := spec_imp_exists (alloc.slice.Slice.to_vec_spec i s fun x _ => h x)
  rw [e]; exact congrArg ok (toVec_of rfl)
theorem source_clone (s : items.Source) : items.Source.Insts.CoreCloneClone.clone s = ok s := by
  simp [items.Source.Insts.CoreCloneClone.clone, seed_engine.firm.tally.Birth.Insts.CoreCloneClone.clone, array_clone, vec_clone,
    items.Order.Insts.CoreCloneClone.clone, lift]
theorem each_ok (f : α → Result α) (h : ∀ x, ∃ y, f x = ok y) (l : List α) : ∃ y, zeroize.each f l = ok y := by
  induction l with
  | nil => exact ⟨_, rfl⟩
  | cons x l ih =>
    obtain ⟨y, e⟩ := h x
    obtain ⟨m, e'⟩ := ih
    simp [zeroize.each, e, e']
theorem wipe_eq (i : zeroize.Zeroize α) (h : ∀ x, ∃ y, i.zeroize x = ok y) (v : alloc.vec.Vec α) :
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize i v = ok (alloc.vec.Vec.new α) := by
  obtain ⟨y, e⟩ := each_ok i.zeroize h v.val
  simp [alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize, e]
theorem wipe_kits (z) : zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize (alloc.vec.Vec.Insts.ZeroizeZeroize draw.OfKit.Insts.ZeroizeZeroize) z =
    ok ⟨vec []⟩ := by
  have : ∀ x, ∃ y, draw.OfKit.Insts.ZeroizeZeroize.zeroize x = ok y := fun x => by
    obtain ⟨y, e⟩ := each_ok (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes).zeroize (fun _ => ⟨_, rfl⟩) x.scaled.val
    simp [draw.OfKit.Insts.ZeroizeZeroize.zeroize, Array.Insts.ZeroizeZeroize.zeroize, e, zeroize.Zeroize.Blanket.zeroize]
  simp only [zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize, wipe_eq draw.OfKit.Insts.ZeroizeZeroize this, bind_tc_ok, toVec_nil]
theorem at_mut (v : alloc.vec.Vec α) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = ok (v.val[i.val], v.set i) := by
  obtain ⟨⟨x, y⟩, e, rfl, rfl⟩ := spec_imp_exists (alloc.vec.Vec.index_mut_usize_spec v i h)
  rw [alloc.vec.Vec.index_mut_slice_index, e]
theorem get_eq (v : alloc.vec.Vec α) (i : Usize) (h : i.val < v.val.length) : v.index_usize i = ok v.val[i.val] := by
  rw [← alloc.vec.Vec.index_slice_index, Batch.at_vec v i h]
theorem mut_eq (v : alloc.vec.Vec α) (i : Usize) (h : i.val < v.val.length) : v.index_mut_usize i = ok (v.val[i.val], v.set i) := by
  rw [← alloc.vec.Vec.index_mut_slice_index, at_mut v i h]
theorem push_eq (v : alloc.vec.Vec α) (x : α) (h : v.val.length < 2 ^ 31) : v.push x = ok (vec (v.val ++ [x])) := by
  obtain ⟨w, e, hw⟩ := spec_imp_exists (alloc.vec.Vec.push_spec v x (by have := usize_big; omega))
  rw [e, toVec_of hw]
theorem whole_eq {N : Usize} (a : Array α N) : core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice α)) a () =
    ok a.to_slice := rfl
theorem whole_mut {N : Usize} (a : Array α N) : core.array.Array.index_mut
    (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeFullSlice α)) a () = ok (a.to_slice, a.from_slice) := by
  simp [core.array.Array.index_mut, core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeFullSlice.index_mut]
theorem none_slice : (Std.Array.empty α).to_slice = sliceOf (vec []) := (sliceOf_list rfl).symm
theorem one_slice (x : α) : (Array.make 1#usize [x]).to_slice = sliceOf (vec [x]) := (sliceOf_list (by simp)).symm

/-! ## Words for values -/
theorem low_self {ty : UScalarTy} (x : UScalar ty) : (⟨.ofNat _ x.val⟩ : UScalar ty) = x := by
  obtain ⟨n⟩ := x
  exact congrArg UScalar.mk (BitVec.ofNat_toNat .. |>.trans (BitVec.setWidth_eq _))
theorem low_of {ty : UScalarTy} {v : alloc.vec.Vec (UScalar ty)} {l : List ℕ} (h : nats v.val = l) :
    vec (l.map fun x => (⟨.ofNat _ x⟩ : UScalar ty)) = v := by
  rw [← h, nats, List.map_map]
  exact (toVec_of (by conv_lhs => rw [← List.map_id v.val]
                      exact List.map_congr_left fun x _ => (low_self x).symm)).symm
theorem numbers32_of {v : alloc.vec.Vec U32} {l} (h : nats v.val = l) : numbers32 l = v := low_of h
theorem words_to {v : alloc.vec.Vec Usize} {l} (h : nats v.val = l) : vec (l.map word) = v := low_of h
theorem salted_of {a : Array U8 32#usize} {b} (h : bytes a.val = b) : salted b = a :=
  Std.Array.ext _ _ (bytes_inj.1 ((epsilon_spec (p := fun x : Array U8 32#usize => bytes x.val = b) ⟨a, h⟩).trans h.symm))
theorem zero_digest : digestOf (zeros 64) = Array.repeat 64#usize 0#u8 := digestOf_of (by simp [zeros, bytes]; rfl)
theorem zero_salt : salted (zeros 32) = Array.repeat 32#usize 0#u8 := salted_of (by simp [zeros, bytes]; rfl)
theorem nats_inj {ty : UScalarTy} {a b : List (UScalar ty)} (h : nats a = nats b) : a = b :=
  List.map_injective_iff.2 (fun _ _ => UScalar.eq_of_val_eq) h
theorem mem_nats {ty : UScalarTy} {l : List (UScalar ty)} {x} (h : x ∈ l) : x.val ∈ nats l := List.mem_map_of_mem h
theorem bool_val (c : Bool) : (UScalar.cast_fromBool .Usize c).val = c.toNat := by cases c <;> simp
theorem vec_nats {ty : UScalarTy} {a b : alloc.vec.Vec (UScalar ty)} (h : nats a.val = nats b.val) : a = b := alloc.vec.Vec.ext _ _ (nats_inj h)
theorem sized_of {ty : UScalarTy} {l : List (UScalar ty)} {n m} (h : Bounded n m (nats l)) : Sized n m l :=
  ⟨by simpa using h.1, fun x hx => h.2 _ (List.mem_map_of_mem hx)⟩
theorem bounded_of {ty : UScalarTy} {l : List (UScalar ty)} {n m} (h : Sized n m l) : Bounded n m (nats l) :=
  ⟨by simpa using h.1, fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact h.2 y hy⟩
theorem residues_bounded {m : ℕ} [NeZero m] (n : ℕ) (x : ℕ → ZMod m) : Bounded n m (residues n x) :=
  ⟨by simp [residues], fun y hy => by obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy; exact ZMod.val_lt _⟩
theorem word_nat (W : Words64) {n : ℕ} (h : n < 2 ^ 64) : (word n).val = n := Nat.mod_eq_of_lt (by rwa [show UScalarTy.Usize.numBits = 64 from W])
theorem huge (W : Words64) : Usize.max = 2 ^ 64 - 1 := by simp [Usize.max, Usize.numBits, UScalarTy.numBits, show System.Platform.numBits = 64 from W]
end

/-- A loop on 0..n that writes place i of a list in its state at turn i. -/
theorem write_loop {σ β T : Type} [Inhabited T] (body : Span × σ → Result (ControlFlow (Span × σ) β)) (view : σ → List T) (J : ℕ → σ → Prop)
    (P : ℕ → T → Prop) (post : β → Prop) (n : Usize) (s : σ) (hn : n.val ≤ (view s).length) (h0 : J 0 s)
    (hs : ∀ (i : Usize) it it' x, i.val < n.val → nextOf it = ok (some i, it') → J i.val x → (view x).length = (view s).length →
      (view x)[i.val]! = (view s)[i.val]! → body (it, x) ⦃ r => ∃ x' v, r = .cont (it', x') ∧ J (i.val + 1) x' ∧ view x' = (view x).set i.val v ∧ P i.val v ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → J n.val x → (view x).length = (view s).length → (∀ j < n.val, P j (view x)[j]!) →
      body (it, x) ⦃ r => ∃ y, r = .done y ∧ post y ⦄) : loop body (⟨0#usize, n⟩, s) ⦃ post ⦄ := by
  refine index_loop body (fun k x => J k x ∧ (view x).length = (view s).length ∧ (∀ j < k, P j (view x)[j]!) ∧ ∀ j ≥ k, (view x)[j]! = (view s)[j]!)
    post _ n s (by simp) ⟨h0, rfl, by simp, fun _ _ => rfl⟩ ?_ fun it it' x e h => hd it it' x e h.1 h.2.1 h.2.2.1
  rintro i it it' x hi e ⟨a, b, c, d⟩
  refine spec_mono (hs i it it' x hi e a b (d _ le_rfl)) ?_
  rintro _ ⟨x', v, rfl, a', e', p⟩
  refine ⟨_, rfl, a', by rw [e', List.length_set, b], fun j hj => ?_, fun j hj => ?_⟩
  · rw [e']
    by_cases g : i.val = j
    · subst g; rwa [SeedEngine.Proof.Roots.set_same (by omega)]
    · rw [SeedEngine.Proof.Roots.set_other _ g]; exact c j (by omega)
  · rw [e', SeedEngine.Proof.Roots.set_other _ (by omega)]; exact d j (by omega)

/-! ## Numbers -/
/-- The numbers of a robust row with terms that serve it. -/
structure Row (p : Profile) (t : Terms) : Prop where
  robust : Robust p
  loose : Loose p
  valid : Valid t
  serves : Serves t p
  deg : degreeOf t = deg p
  degree : Degree (Frazil.deg p)
  m : 2 ≤ Frazil.deg p ∧ Frazil.deg p ≤ 8
  n : p.n.val ≤ 25 ∧ 3 ≤ p.t.val ∧ p.t.val ≤ 17 ∧ p.slots.val ≤ 9 ∧ p.f.val < p.t.val
  panel : panelSize p 1 = p.t.val
  cells : cells p = 128
  digits : p.digits.val ≤ 13
/-- The numbers of a source. -/
structure Counts (p : Profile) (s : items.Source) : Prop where
  attempts : s.order.attempts.val ≤ 128
  kits : s.order.kits.val ≤ 512
  coins : s.order.coins.val ≤ 128
  slots : 0 < s.slots.val ∧ s.slots.val ≤ p.slots.val
  body : s.birth.body.val.length = 39
variable [X : Ext] [L : Laws]
theorem row_of {p t} (h : Robust p) (v : Valid t) (s : Serves t p) : Row p t := by
  have l := ((L.rows.1 p).1 h).1
  have z := l.sizes
  obtain ⟨x, -, e, -⟩ := h.row
  have f8 : p.f.val ≤ 8 := by have := h.sizes; omega
  exact ⟨h, l, v, s, by simp only [degreeOf, deg, s.1, s.2.2], l.toTabled.degree.1, ⟨l.toTabled.deg_le.1, l.toTabled.deg_le.2.1⟩, by omega,
    by simp [panelSize, e], (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (L.rows.2 p h).2.2.1).2).2).1, l.toTabled.digits_le.2.1⟩
theorem holder_row {h : Holder} (H : FitHolder h) : Row h.share.group.profile h.keys.terms :=
  row_of H.holds.share.group.row H.holds.keys.1.valid H.holds.keys.2.1
omit X L in
theorem holder_me {h : Holder} (H : FitHolder h) : h.keys.me.val < h.share.group.profile.n.val := H.holds.keys.2.1.1 ▸ H.holds.keys.1.me
theorem counts_of (W : Words64) {g s} (h : Robust g.profile) (S : IsSource g s) : Counts g.profile s :=
  have z := ((L.sources W).2.2.2 g h).2.2 s S
  ⟨S.body.1.1, S.body.1.2.1, S.body.1.2.2.1, ⟨z.2.1, z.2.2.1⟩, by simpa [bodyOf] using (congrArg List.length S.body.2).symm⟩
omit X L in
theorem small_m {p t} (R : Row p t) : Terms.small t ⦃ e => e.m.val = deg p ⦄ :=
  spec_mono (SeedEngine.Proof.small_spec t R.valid) fun _ h => h.2.1.trans R.deg
omit X L in
/-- Item number n of slot k lies among the items, and an item lies in its slot. -/
theorem slot_lt {count κ k n : ℕ} (hk : k < κ) (h : n < inSlotOf count κ k) : κ * n + k < count := by
  have := (Nat.le_div_iff_mul_le (by omega : 0 < κ)).1 (Nat.succ_le_of_lt h)
  rw [Nat.succ_mul, Nat.mul_comm] at this; omega
omit X L in
theorem in_slot {count κ y : ℕ} (hκ : 0 < κ) (h : y < count) : y / κ < inSlotOf count κ (y % κ) := by
  have := Nat.div_add_mod y κ
  have := Nat.mod_lt y hκ
  exact (Nat.le_div_iff_mul_le hκ).2 (by rw [Nat.succ_mul, Nat.mul_comm]; omega)
omit X L in
theorem slot_le (count κ k : ℕ) (hκ : 0 < κ) : inSlotOf count κ k ≤ count := by
  refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hκ).2 ?_)
  have := Nat.le_mul_of_pos_right count hκ
  rw [Nat.succ_mul]; omega

end Refine.FrazilRobust.Proof.Ahead
