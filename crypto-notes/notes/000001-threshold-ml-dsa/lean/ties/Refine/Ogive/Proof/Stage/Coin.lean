import Refine.Ogive.Proof.Stage.Tools
import Refine.Ogive.Proof.Lists.Hashes
import Refine.Ogive.Proof.Sets.Math
/-! # The test of the coin -/
noncomputable section
namespace Refine.Ogive
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar ogive
open Common hiding fixed
open Fips204 (part)
open Refine.Mldsa (read)
variable [X : ogive.Ext] {φ : Fns}

theorem IsPool.three {τ : Terms} {y a} (ha : IsPool τ y a) (hf : τ.form = .three) :
    a.places.length = 3 ∧ a.p < 3 ∧ a.links.length = 2 ∧ a.shares.length = 2 ∧ ∀ q < 3, a.places[q]! ∈ τ.parties := by
  have w : τ.width = 3 := if_pos hf
  have l : a.places.length = 3 := by rw [ha.places.2.1, ha.set.2.2.length, w]
  have k : a.links.length = 2 := by rw [ha.links.2.1, if_pos hf]
  refine ⟨l, ?_, k, by rw [ha.shares.2.1, k], fun q hq => by rw [ha.places.2.1]; exact (ha.set.2.2.place (by omega)).1⟩
  have := (List.getElem?_eq_some_iff.1 ha.places.2.2.2).1
  omega
theorem IsPool.place {τ : Terms} {y a} (ha : IsPool τ y a) (q : Usize) (hq : q.val < a.places.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U16) y.places q ⦃ l => l.val = a.places[q.val]! ⦄ :=
  spec_mono (vec_at _ _ (by rw [← nats_length, ha.places.1]; exact hq)) fun l hl => by rw [hl, ← nats_at, ha.places.1]
theorem true_coin_spec (hX : Computes φ) {τ : Terms} {y a} (hf : τ.form = .three) (ha : IsPool τ y a) (d1 : Array U8 64#usize)
    (coin : Slice U8) (hc : coin.val.length = 96) :
    stage.true_coin y d1 coin ⦃ b => b = true ↔ a.TrueCoin φ (bytes d1.val) (bytes coin.val) ⦄ := by
  obtain ⟨l3, p3, k2, -, -⟩ := ha.three hf
  have ep := ha.places.2.2.1
  unfold stage.true_coin stage.true_coin_loop
  refine spec_mono (all_loop _ (fun m => xor (half φ a.links[m]! (bytes d1.val) a.places[(a.p + 2 * m) % 3]!)
    (half φ a.links[m]! (bytes d1.val) a.places[((a.p + 2 * m) % 3 + 1) % 3]!) = part (bytes coin.val) (32 * ((a.p + 2 * m) % 3)) 32)
    _ _ _ (by simp) ?_ ?_) fun b hb => hb.trans ⟨fun h m hm => h.2 m (by simp) hm, fun h => ⟨rfl, fun m _ hm => h m hm⟩⟩
  · intro m it it' x _ hm e
    have hm : m.val < 2 := hm
    simp only [stage.true_coin_loop.body, e, bind_tc_ok, kept_eq, if_true, full_at, full_mut]
    refine spec_bind (size_mul _ _ (by simp; omega)) fun i hi => spec_bind (size_add _ _ (by simp at hi; omega)) fun j hj => ?_
    refine spec_bind (size_mod _ _ (by simp)) fun g hg => ?_
    have hg : g.val = (a.p + 2 * m.val) % 3 := by rw [hg, hj, hi, ep]; rfl
    refine spec_bind (vec_rel ha.links.1 _ rfl (by omega)) fun l hl => spec_bind (ha.place _ (by omega)) fun u hu => ?_
    refine spec_bind (half_spec hX hl _ _) fun h1 e1 => spec_bind (Pₘ := fun (r : Array U8 32#usize) => bytes r.val =
      xor (bytes h1.val) (half φ a.links[m.val]! (bytes d1.val) a.places[(g.val + 1) % 3]!)) ?_ fun z z2 => ?_
    · refine spec_bind (vec_rel ha.links.1 _ rfl (by omega)) fun l' hl' => ?_
      refine spec_bind (size_add _ _ (by simp; omega)) fun i3 e3 => spec_bind (size_mod _ _ (by simp)) fun i4 e4 => ?_
      have e4 : i4.val = (g.val + 1) % 3 := by rw [e4, e3]; rfl
      refine spec_bind (ha.place _ (by omega)) fun v hv => spec_bind (half_spec hX hl' _ _) fun h2 e2 => ?_
      refine spec_bind (xor_spec _ _ (by simp)) fun z ⟨z1, z2⟩ => (spec_ok _).2 ?_
      rw [Array.from_slice_val _ _ (by simpa using z1), z2, to_slice_val, to_slice_val, e2, hv, e4]
    refine spec_bind (size_mul _ _ (by simp; omega)) fun i5 e5 => ?_
    refine spec_bind (size_add _ _ (by simp; omega)) fun i6 e6 => spec_bind (size_mul _ _ (by simp at e6 ⊢; omega)) fun i7 e7 => ?_
    have e5 : i5.val = 32 * g.val := e5
    have e7 : i7.val = 32 * g.val + 32 := by rw [e7, e6]; rfl
    step as ⟨w, hw, hw'⟩
    refine spec_bind (same_spec _ _) fun b hb => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [to_slice_val, z2, e1, hu, hw, slice_part, bytes_part, e7, e5, hg, Nat.add_sub_cancel_left] at hb
    simp [hb]
  · intro it it' x e
    simp [stage.true_coin_loop.body, e]
end Refine.Ogive
