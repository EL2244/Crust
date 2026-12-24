import Refine.Frazil.Proof.Garble.Base.Walk
import Refine.SeedEngine.Proof.Hash
/-! # The hashes on an attempt -/
noncomputable section
namespace Refine.Frazil.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Classical
open Common (Bytes)
open Refine.Mldsa (read Gives)
open frazil.profile (Profile)
open frazil.key (Group Share)
open frazil.small (Modulus)
open seed_engine (Abort)
attribute [-step] Proof.late_spec Proof.signs_spec Proof.all_spec Proof.folds_spec Proof.small_spec Proof.slot_spec
attribute [-step] Proof.held_spec Proof.primes_spec Proof.modulus_spec Proof.lanes_spec Proof.stored_lanes_spec Proof.bundles_spec
attribute [-step] Proof.first_cell_spec Proof.arc_spec Proof.piece_spec Proof.panel_spec Proof.garblers_spec Proof.row_panel_spec
attribute [-step] Proof.in_slot_spec Proof.order_fits_spec
attribute [local step] Proof.all_served Proof.folds_served Proof.small_served Proof.slot_served Proof.held_served Proof.primes_served Proof.modulus_served
attribute [local step] Proof.lanes_served Proof.bundles_served Proof.first_cell_served Proof.arc_served Proof.piece_served Proof.in_slot_served Proof.order_fits_served
set_option linter.unusedSectionVars false
variable [X : Ext] {p : Profile} {w : garble.Walk}

theorem wipe_all {Z : Type} (f : Z → Result Z) (h : ∀ x, f x ⦃ _ => True ⦄) (l : List Z) : zeroize.each f l ⦃ _ => True ⦄ := by
  induction l with
  | nil => simp [zeroize.each]
  | cons x l ih => unfold zeroize.each; exact spec_bind (h x) fun _ _ => spec_bind ih fun _ _ => (spec_ok _).2 trivial
/-- The wipe of an array of bytes returns. -/
theorem wipe_array {N : Usize} (a : Array U8 N) :
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes) a ⦃ _ => True ⦄ := by
  unfold Array.Insts.ZeroizeZeroize.zeroize
  exact spec_bind (wipe_all _ (fun _ => (spec_ok _).2 trivial) _) fun _ _ => (spec_ok _).2 trivial

theorem name_oracle_spec (n : garble.Name) (s : String) (a : Array Usize 3#usize) (x : Slice U8) {i j k : Usize} (hs : Label s)
    (ha : a.val = [i, j, k]) : garble.Name.oracle n (toStr s) a x ⦃ t => Gives t (hashOn (nameOf n) s i.val j.val k.val (bytes x.val)) 0 ⦄ := by
  unfold garble.Name.oracle
  simp only [lift, bind_tc_ok]
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  step as ⟨d, hd⟩
  refine spec_mono (oracle_spec _ _ hs) fun t ht => ?_
  have : b = i ∧ c = j ∧ d = k := by simp [hb, hc, hd, ha]
  obtain ⟨rfl, rfl, rfl⟩ := this
  rw [hashOn, nameOf, attemptName, ← cast8, ← cast8, ← cast8, ← cast8]
  simpa [joined, Rust.parts] using ht
theorem first_spec (h : InTwo p) (hw : IsWalk w p) (n : garble.Name) (g t x : Usize) (label out : Slice U64) {l} (ht : t.val < 5)
    (hl : ∀ a ∈ label.val, a.val < 2 ^ 32) (ho : out.val.length = lastCount p)
    (e : firstCover p (nameOf n) g.val t.val x.val (nats label.val) = some l) :
    garble.Name.first n w (g, t, x) label out ⦃ y => nats y.val = l ⦄ := by
  obtain ⟨⟨l', j⟩, e', rfl⟩ := Option.map_eq_some_iff.1 e
  unfold garble.Name.first
  simp only [alloc.vec.Vec.index_slice_index]
  refine spec_bind (prime_entry hw t ht) ?_
  rintro ⟨m, c, o⟩ ⟨hm, -⟩
  refine spec_bind (packM_spec hm label hl) fun b hb => ?_
  simp only [lift, bind_tc_ok]
  refine spec_bind (name_oracle_spec n _ _ _ (by constructor <;> decide +kernel) rfl) fun st hs => ?_
  rw [to_slice_val, hb] at hs
  refine spec_bind (drawM_spec hw.last.1 st out hs (ho ▸ e')) ?_
  rintro ⟨u, y⟩ ⟨hy, -⟩
  exact spec_bind (wipe_array _) fun _ _ => (spec_ok _).2 hy
theorem firstCover_facts (h : InTwo p) {nm g t x label l} (e : firstCover p nm g t x label = some l) :
    l.length = lastCount p ∧ ∀ a ∈ l, a < lastPrime p := by
  obtain ⟨⟨l', j⟩, e', rfl⟩ := Option.map_eq_some_iff.1 e
  exact manyBelowM_facts (by rcases h.last with h | h <;> omega) e'
theorem last_spec (hw : IsWalk w p) (n : garble.Name) (g d : Usize) (label : Slice U64) (hl : ∀ a ∈ label.val, a.val < 2 ^ 32) :
    garble.Name.last n w g d label ⦃ y => bytes y.val = lastCover p (nameOf n) g.val d.val (nats label.val) ⦄ := by
  unfold garble.Name.last
  refine spec_bind (packM_spec hw.last.1 label hl) fun b hb => ?_
  simp only [lift, bind_tc_ok, Array.to_slice_mut]
  refine spec_bind (name_oracle_spec n _ _ _ (by constructor <;> decide +kernel) rfl) fun st hs => ?_
  rw [to_slice_val, hb] at hs
  refine spec_bind (squeeze_array st _ hs) ?_
  rintro ⟨u, y⟩ ⟨hy, -⟩
  exact spec_bind (wipe_array _) fun _ _ => (spec_ok _).2 hy
theorem cover_row_spec (n : garble.Name) (all : Slice Usize) (rank j : Usize) (key : Array U8 32#usize) (without : U64) (row : Slice U8)
    (h : rank.val < all.val.length) : garble.Name.cover n (all, rank) j key without row ⦃ y =>
      bytes y.val = coverRow (nameOf n) (nats all.val)[rank.val]! j.val (bytes key.val) (bytes row.val) ∧ y.val.length = row.val.length ⦄ := by
  unfold garble.Name.cover
  dsimp only
  step with alloc.vec.from_elem_spec core.clone.CloneU8 0#u8 row.len rfl as ⟨v, _, lv⟩
  have lv : v.val.length = row.val.length := by simpa using lv
  have lv' : v.slice.val.length = row.val.length := lv
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  step as ⟨g, hg⟩
  simp only [lift, bind_tc_ok]
  refine spec_bind (name_oracle_spec n _ _ _ (by constructor <;> decide +kernel) rfl) fun st hs => ?_
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, lift, bind_tc_ok,
    alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  refine spec_bind (Refine.Mldsa.squeeze_spec st _ hs) ?_
  rintro ⟨u, y⟩ ⟨h1, h2, -⟩
  simp only [uncurry_apply_pair]
  refine spec_mono (add_cover_spec row _ _ _ (by simp at h1 ⊢; omega)) fun r hr => ⟨?_, hr.2⟩
  have : (nats all.val)[rank.val]! = g.val := by simp [nats, h, hg]
  rw [hr.1, coverRow, under, bytes_length, ← lv', this]
  simpa using congrArg (xorBytes (bytes row.val)) h2
@[step] theorem part_spec (n : garble.Name) (key : Array U8 32#usize) (g l b : Usize) :
    garble.Name.part n key g l b ⦃ y => bytes y.val = partOf (nameOf n) g.val l.val b.val (bytes key.val) ⦄ := by
  simp only [garble.Name.part, lift, bind_tc_ok]
  refine spec_mono (short_spec _ _ _ (by constructor <;> decide +kernel)) fun r hr => ?_
  rw [hr, partOf, nameOf, attemptName, ← cast8, ← cast8, ← cast8, ← cast8]
  simp [joined, Rust.parts]
@[step] theorem wrap_bundle_spec (n : garble.Name) (g b : Usize) (seed x : Slice U8) : garble.Name.wrap n g b seed x ⦃ y =>
    bytes y.val = bundled (nameOf n) g.val b.val (bytes seed.val) (bytes x.val) ∧ y.val.length = x.val.length ⦄ := by
  unfold garble.Name.wrap
  step with alloc.vec.from_elem_spec core.clone.CloneU8 0#u8 x.len rfl as ⟨v, _, lv⟩
  have lv : v.val.length = x.val.length := by simpa using lv
  have lv' : v.slice.val.length = x.val.length := lv
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  refine spec_bind (name_oracle_spec n _ _ _ (by constructor <;> decide +kernel) rfl) fun st hs => ?_
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, lift, bind_tc_ok,
    alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  refine spec_bind (Refine.Mldsa.squeeze_spec st _ hs) ?_
  rintro ⟨u, y⟩ ⟨h1, h2, -⟩
  simp only [uncurry_apply_pair]
  refine spec_mono (xorG_spec x _ (by simp at h1 ⊢; omega)) fun r hr => ⟨?_, hr.2⟩
  rw [hr.1, bundled, under, bytes_length, ← lv']
  simpa using congrArg (xorBytes (bytes x.val)) h2
@[step] theorem key_of_spec (n : garble.Name) (l b : Usize) (x : Slice U8) :
    garble.Name.key n l b x ⦃ y => bytes y.val = keyOf (nameOf n) l.val b.val (bytes x.val) ⦄ := by
  unfold garble.Name.key
  refine spec_bind (name_oracle_spec n _ _ _ (by constructor <;> decide +kernel) rfl) fun st hs => ?_
  simp only [lift, bind_tc_ok, Array.to_slice_mut]
  refine spec_bind (squeeze_array st _ hs) ?_
  rintro ⟨u, y⟩ ⟨hy, -⟩
  exact (spec_ok _).2 hy

end Refine.Frazil.Proof
