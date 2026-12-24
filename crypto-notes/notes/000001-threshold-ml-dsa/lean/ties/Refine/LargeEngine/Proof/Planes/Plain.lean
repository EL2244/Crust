import Refine.LargeEngine.Proof.Calls.Laws
import Refine.LargeEngine.Proof.Lanes.Scalars
/-! The calls on planes with no loop. -/
noncomputable section
namespace Refine.LargeEngine.Proof.Planes
open Aeneas Aeneas.Std Aeneas.Std.WP Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.text (Text)
open seed_engine (Abort)
open Calls
theorem width_le {ρ : Ring} {bits : ℕ} (h : Width ρ bits) : bits ≤ 104 := by cases ρ <;> simp only [Width, bitsOf] at h <;> omega
/-- The ends of part c, with parts of length w. -/
theorem ends_spec {β : Type} {c w : Usize} {f : Usize → Usize → Result β} {post : β → Prop} (h : c.val * w.val + w.val ≤ Usize.max)
    (h' : c.val < Usize.max) (k : ∀ i j : Usize, i.val = c.val * w.val → j.val = c.val * w.val + w.val → f i j ⦃ post ⦄) :
    (do let i ← c * w; let i1 ← c + 1#usize; let i2 ← i1 * w; f i i2) ⦃ post ⦄ := by
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  have : j.val * w.val = c.val * w.val + w.val := by rw [hj]; ring
  step as ⟨l, hl⟩
  exact k i l hi (by omega)
variable {Self : Type} {ty : UScalarTy} (B : base.Base Self (UScalar ty)) {ρ : Ring} [L : Laws B ρ]
include L
@[local step] theorem new_spec (planes count : Usize) (h : planes.val < 2 ^ 16) (hc : count.val < 2 ^ 44) :
    Planes.new B planes count ⦃ r => Holds ρ r (.zero planes.val count.val) ⦄ := by
  have := Calls.wide
  have : planes.val * wordsFor ρ count.val ≤ 2 ^ 16 * 2 ^ 44 := Nat.mul_le_mul h.le ((wordsFor_le ..).trans hc.le)
  unfold Planes.new
  step as ⟨t, ht⟩
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  step as ⟨v, hv⟩
  exact holds_zeros ht rfl rfl h hc (by rw [hv, hj, hi])
@[local step] theorem words_spec (x : Planes Self (UScalar ty)) : Planes.words B x ⦃ r => r.val = wordsFor ρ x.count.val ⦄ := L.words _
theorem plane_words (x : Planes Self (UScalar ty)) (c : Usize) (hl : x.data.val.length = x.planes.val * wordsFor ρ x.count.val)
    (hc : c.val < x.planes.val) : Planes.plane B x c ⦃ r =>
      r.val = (x.data.val.drop (c.val * wordsFor ρ x.count.val)).take (wordsFor ρ x.count.val) ⦄ := by
  have u := succ_mul_le (n := wordsFor ρ x.count.val) hc
  have := x.data.property
  unfold Planes.plane
  step as ⟨w, hw⟩
  rw [← hw] at hl u ⊢
  refine ends_spec (by omega) (by scalar_tac) fun i k hi hk => ?_
  step as ⟨s, hs, hs'⟩
  rw [hs, List.slice, hi, show k.val - c.val * w.val = w.val by omega]
theorem plane_mut_words (x : Planes Self (UScalar ty)) (c : Usize) (hl : x.data.val.length = x.planes.val * wordsFor ρ x.count.val)
    (hc : c.val < x.planes.val) : Planes.plane_mut B x c ⦃ r back =>
      r.val = (x.data.val.drop (c.val * wordsFor ρ x.count.val)).take (wordsFor ρ x.count.val) ∧ ∀ y, (back y).planes = x.planes ∧
        (back y).count = x.count ∧ (back y).data.val = x.data.val.setSlice! (c.val * wordsFor ρ x.count.val) y.val ⦄ := by
  have u := succ_mul_le (n := wordsFor ρ x.count.val) hc
  have := x.data.property
  unfold Planes.plane_mut
  step as ⟨w, hw⟩
  rw [← hw] at hl u ⊢
  refine ends_spec (by omega) (by scalar_tac) fun i k hi hk => ?_
  step as ⟨s, back, hs, hs', hb⟩
  refine ⟨by rw [hs, List.slice, hi, show k.val - c.val * w.val = w.val by omega], fun y => ?_⟩
  simp [hb, hi, alloc.vec.Vec.setSlice!, alloc.vec.Vec.val]
variable (x : Planes Self (UScalar ty)) (g : Grid) (hx : Holds ρ x g)
include hx
@[local step] theorem plane_spec (c : Usize) (h : c.val < g.planes) : Planes.plane B x c ⦃ r => Plane ρ g.count r.val (g.val c.val) ⦄ :=
  spec_mono (plane_words B x c (by rw [hx.planes, hx.count, hx.length]) (hx.planes ▸ h)) fun r e => by
    rw [e, hx.count]; exact hx.plane _ h
@[local step] theorem plane_mut_spec (c : Usize) (h : c.val < g.planes) : Planes.plane_mut B x c ⦃ r back =>
    Plane ρ g.count r.val (g.val c.val) ∧ ∀ y f, Plane ρ g.count y.val f → Holds ρ (back y) (g.setPlane c.val f) ⦄ :=
  spec_mono (plane_mut_words B x c (by rw [hx.planes, hx.count, hx.length]) (hx.planes ▸ h)) fun ⟨r, back⟩ ⟨e, hb⟩ =>
    ⟨by rw [e, hx.count]; exact hx.plane _ h, fun y f hy => hx.setSlice h hy (hb y).1 (hb y).2.1 (hx.count ▸ (hb y).2.2)⟩
theorem rows_spec (a len : Usize) (h : a.val + len.val ≤ g.planes) : Planes.rows B x a len ⦃ r => Holds ρ r (g.rows a.val len.val) ⦄ := by
  have := Calls.wide
  have := hx.small
  have := hx.caps
  have hl := hx.length
  unfold Planes.rows
  step as ⟨w, hw⟩
  rw [hx.count] at hw
  rw [← hw] at hl
  have u : (a.val + len.val) * w.val ≤ g.planes * w.val := Nat.mul_le_mul_right _ h
  have e := Nat.add_mul a.val len.val w.val
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  rw [← hj] at u e
  step as ⟨k, hk⟩
  step as ⟨s, hs, hs'⟩
  step as ⟨v, hv⟩
  rw [hs, List.slice, hi, show k.val - a.val * w.val = len.val * w.val by omega, hw] at hv
  refine holds_of_see rfl hx.count ⟨by simp; omega, hx.caps.2⟩ (by simp [hv, ← hw]; omega) (hv ▸ (hx.reduced.drop _).take _) fun c hc i hi => ?_
  simp only [rows_planes, rows_count, rows_val] at hc hi ⊢
  rw [hv, see_take, if_pos (by rw [Nat.mul_left_comm (per ρ)]; exact index_lt hc hi), see_drop]
  exact (congrArg _ (by ring)).trans (hx.see (c := a.val + c) (by omega) hi)
theorem add_scaled_spec (y : Planes Self (UScalar ty)) (h : Grid) (hy : Holds ρ y h) (a : U64) (s : ℤ) (hc : h.count = g.count)
    (hp : g.planes ≤ h.planes) (ha : IsScalar ρ a s) : Planes.add_scaled B x y a ⦃ r => Holds ρ r (g.addScaled h s) ⦄ := by
  have hl : x.data.val.length ≤ y.data.val.length := by rw [hx.length, hy.length, hc]; exact Nat.mul_le_mul_right _ hp
  simp only [Planes.add_scaled, alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  step with Base.add_scaled_spec B x.data.slice y.data.deref a s ha (by rw [alloc.vec.Vec.deref, Slice.from_val]; exact hl) hx.reduced
    (by simpa [alloc.vec.Vec.deref] using hy.reduced) as ⟨r, hr⟩
  refine hx.became (x' := { x with data := ⟨r⟩ }) hr rfl rfl rfl rfl fun c k i hi => ?_
  have := hy.see (k.trans_le hp) (hc ▸ hi)
  rw [hc] at this
  simp only [alloc.vec.Vec.deref, Slice.from_val, this]
  rw [show x.data.slice.val = x.data.val from rfl, hx.see k hi]
  split <;> simp

end Refine.LargeEngine.Proof.Planes
