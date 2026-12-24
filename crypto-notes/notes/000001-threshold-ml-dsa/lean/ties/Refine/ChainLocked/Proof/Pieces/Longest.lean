import Refine.ChainLocked.Proof.Base
import Refine.Freshet.Proof.Prepare.Shape
/-! # wire.rs: the greatest length of each kind -/
noncomputable section
namespace Refine.ChainLocked
open Aeneas Aeneas.Std Result Aeneas.Std.WP Common Rust chain_locked Spec Classical
open Refine.Freshet (max_eq be_length u32_to_be u64_to_be)
open Refine.Freshet.Spec (be numberAt)
open Refine.RangeKeys (Wide)
open Refine.RangeKeys.Spec (cut)
open Refine.Maps prepare
open Refine.Freshet Refine.Freshet.Prepare
open freshet.prepare (shape.Shape shape.Group)

theorem packed_spec (hw : Wide) (v : Usize) (h : v.val < 2 ^ 40) : wire.packed v ⦃ r => r.val = (23 * v.val + 7) / 8 ⦄ := by
  have w := max_eq hw
  unfold wire.packed
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  rw [hb, ha]; rfl
theorem seed_len : freshet.prepare.shape.SEED_LEN ⦃ r => r.val = 51 ⦄ := by
  have := seed_val
  unfold freshet.prepare.shape.SEED_LEN
  step*
theorem mul_lt {a b x y : ℕ} (ha : a ≤ x) (hb : b ≤ y) : a * b ≤ x * y := Nat.mul_le_mul ha hb

theorem longest_other (g : Group) (sh : Refine.Freshet.Prepare.Shape) (k : ℕ)
    (h : k ∉ [1, 2, 3, 5, 6, 9, 8, 10, 12, 32, 17, 18, 20, 22, 23, 25, 27, 33, 34]) :
    longest g sh k = if k < 16 then g.s.n else max 3309 (32 * g.s.n) := by
  unfold longest
  split <;> first | rfl | simp at h

set_option maxHeartbeats 1000000 in
theorem longest_spec (hw : Wide) {grp : shape.Group} {g : Group} {sh : shape.Shape} (kind : U8) (h : GroupIs grp g)
    (hx : (shapeOf sh).Fits g) : wire.longest grp sh kind ⦃ r => r.val = longest g (shapeOf sh) kind.val ⦄ := by
  have w := max_eq hw
  have z := hx.sizes h.setting.ok; have u := h.setting.ok.sizes; have y := shape_fields sh; have n2 := h.setting.ok.2
  have gs := Group.sizes h.setting.ok
  have hn := h.setting.n; have hf := h.setting.f; have ht := h.setting.t
  have k1 := kem_len; have k2 := seed_val
  have k3 : freshet.prepare.shape.ECHO_LEN.val = 32 := by unfold freshet.prepare.shape.ECHO_LEN; rfl
  have k4 : freshet.prepare.shape.SPOT_TESTS.val = 2 := by unfold freshet.prepare.shape.SPOT_TESTS; rfl
  have k5 : nilas.suite.PK_LEN.val = 1952 := by unfold nilas.suite.PK_LEN; rfl
  have k6 : nilas.suite.SIG_LEN.val = 3309 := by unfold nilas.suite.SIG_LEN; rfl
  have k7 : wire.DIGEST.val = 48 := by unfold wire.DIGEST; rfl
  have k8 : wire.REPLY.val = 16 := by unfold wire.REPLY; rfl
  have e1 : g.shownJoinLen = 64 * g.s.n + 1568 + 3309 := rfl
  have e2 : (shapeOf sh).frontLen g = g.headerLen + 7219 + 64 * (shapeOf sh).keyLots := rfl
  have e3 := (hx.back_lt h.setting.ok le_rfl).2
  have e4 : (shapeOf sh).opened ≤ 17 * 2 ^ 16 := by
    have : (shapeOf sh).spares = (shapeOf sh).keys * (shapeOf sh).spareKeys + (shapeOf sh).spareNonces := rfl
    unfold Refine.Freshet.Prepare.Shape.opened; omega
  have e5 : (shapeOf sh).showingLen g < 2 ^ 28 := by
    have : g.s.shareLen = 736 * g.s.groups := rfl
    have := Nat.mul_le_mul (show 32 + g.s.shareLen ≤ 2240 by omega) (show (shapeOf sh).spares ≤ 2 ^ 15 by omega)
    unfold Refine.Freshet.Prepare.Shape.showingLen; omega
  have e6 : g.s.listLen g.s.t ≤ 18 + 3309 * 128 := by unfold Spec.Setting.listLen; omega
  have e7 : (shapeOf sh).keyLots ≤ (shapeOf sh).lots g := by unfold Refine.Freshet.Prepare.Shape.lots; omega
  have nl : sh.note.val.length ≤ 255 := by simpa [shapeOf] using hx.2.2.1
  unfold wire.longest
  step as ⟨d, hd⟩
  step with low_spec hw h hx as ⟨a, ha⟩
  step with high_spec hw h hx as ⟨b, hb⟩
  step as ⟨c, hc⟩
  step with packed_spec hw c (by omega) as ⟨p, hp⟩
  step as ⟨parcel, hpar⟩
  have ep : parcel.val = 1568 + (23 * ((shapeOf sh).low g + (shapeOf sh).high g) + 7) / 8 := by rw [hpar, hp, hc, ha, hb, k1]
  have bp : parcel.val < 2 ^ 28 := by omega
  have front := front_len_spec hw h hx; have keys := Refine.Freshet.Prepare.keys_spec hw h hx
  split
  · step as ⟨r, hr⟩; rw [hr, hn]; rfl
  · step as ⟨r, hr⟩; rw [hr, hn, k7]; rfl
  · step with shown_join_len_spec h as ⟨a1, h1⟩
    step as ⟨a2, h2⟩
    have := mul_lt (show grp.setting.n.val ≤ 128 by omega) (show a2.val ≤ 2 ^ 14 by omega)
    step as ⟨r, hr⟩; rw [hr, hn, h2, h1]; rfl
  · step as ⟨a1, h1⟩; step as ⟨r, hr⟩; rw [hr, h1, hn, k3]; rfl
  · step as ⟨a1, h1⟩; step as ⟨r, hr⟩; rw [hr, h1, hn, k3]; rfl
  · step as ⟨a1, h1⟩; step as ⟨r, hr⟩; rw [hr, h1, hn, k3]; rfl
  · step with keys as ⟨a1, h1⟩
    step with key_body_len as ⟨a2, h2⟩
    have := mul_lt (show a2.val ≤ 4416 by omega) (show a1.val ≤ 16 by omega)
    step as ⟨a3, h3⟩; step as ⟨a4, h4⟩; step as ⟨r, hr⟩
    rw [hr, h4, h3, h2, h1, hn]; rfl
  · step with seed_len as ⟨a1, h1⟩
    have := mul_lt (show a1.val ≤ 51 by omega) (show d.val ≤ 43 by omega)
    step as ⟨a2, h2⟩
    step with keys as ⟨a3, h3⟩
    have := mul_lt (show a2.val ≤ 51 * 43 by omega) (show a3.val ≤ 16 by omega)
    step as ⟨a4, h4⟩
    step with entry_len_spec as ⟨a5, h5⟩
    have := mul_lt (show a5.val ≤ 774 by omega) (show sh.views.val ≤ 16384 by omega)
    step as ⟨a6, h6⟩; step as ⟨r, hr⟩
    rw [hr, h6, h5, h4, h3, h2, h1, hd, hf]; rfl
  · step with front as ⟨a1, h1⟩; step as ⟨r, hr⟩; rw [hr, h1, ep]; rfl
  · step with front as ⟨a1, h1⟩; step as ⟨r, hr⟩; rw [hr, h1, ep]; rfl
  · exact (spec_ok _).2 ep
  · step with view_len as ⟨a1, h1⟩
    have := mul_lt (show a1.val ≤ 36 by omega) (show sh.views.val ≤ 16384 by omega)
    step as ⟨a2, h2⟩
    step with packed_spec hw a2 (by omega) as ⟨a3, h3⟩
    step as ⟨r, hr⟩
    rw [hr, h3, h2, h1, k3]; rfl
  · step with shape_encode_spec hw sh (by unfold Short; omega) as ⟨v, hv, lv⟩
    step as ⟨a1, h1⟩
    step with keys as ⟨a2, h2⟩
    have := mul_lt (show nilas.suite.PK_LEN.val ≤ 1952 by omega) (show a2.val ≤ 16 by omega)
    step as ⟨a3, h3⟩; step as ⟨a4, h4⟩
    step with list_len_spec h.setting grp.setting.t (by omega) as ⟨a5, h5⟩
    rw [ht] at h5
    step as ⟨r, hr⟩
    rw [hr, h5, h4, h3, h2, h1, k5, alloc.vec.Vec.len_val, alloc.vec.Vec.length, ← bytes_length, hv]; rfl
  · rename_i c1 c3 c2 c5 c6 c9 c8 c10 c12 c32 c27 c33 c34
    have ne : ∀ {x y : U8}, (x = y → False) → x.val ≠ y.val := fun c e => c (UScalar.eq_of_val_eq e)
    have n1 : kind.val ≠ 1 := ne c1; have n3 : kind.val ≠ 3 := ne c3; have n2' : kind.val ≠ 2 := ne c2
    have n5 : kind.val ≠ 5 := ne c5; have n6 : kind.val ≠ 6 := ne c6; have n9 : kind.val ≠ 9 := ne c9
    have n8 : kind.val ≠ 8 := ne c8; have n10 : kind.val ≠ 10 := ne c10; have n12 : kind.val ≠ 12 := ne c12
    have n32 : kind.val ≠ 32 := ne c32; have n27 : kind.val ≠ 27 := ne c27; have n33 : kind.val ≠ 33 := ne c33
    have n34 : kind.val ≠ 34 := ne c34
    split
    · have : kind.val < 16 := by scalar_tac
      rw [spec_ok, longest_other _ _ _ (by simp; omega), if_pos this, hn]
    have big : 16 ≤ kind.val := by scalar_tac
    step as ⟨i, hi⟩
    replace hi : kind.val = i.val + 16 := by omega
    revert hi
    split <;> intro hi
    · rw [show kind.val = 17 from hi]
      step as ⟨a1, h1⟩; step as ⟨r, hr⟩; rw [hr, h1, k1, k6, hn]; rfl
    · rw [show kind.val = 18 from hi]
      step with front as ⟨a1, h1⟩
      step with lots_spec hw h hx as ⟨a2, h2⟩
      step with listed_at_spec hw h hx a2 (by omega) (by omega) as ⟨a3, h3⟩
      rw [h2] at h3
      step as ⟨r, hr⟩; rw [hr, h3, h1]; rfl
    · rw [show kind.val = 20 from hi]
      step as ⟨a1, h1⟩; step as ⟨a2, h2⟩
      have := mul_lt (show a1.val ≤ 43 by omega) (show a2.val ≤ 2 ^ 29 by omega)
      step as ⟨a3, h3⟩; step as ⟨r, hr⟩
      rw [hr, h3, h2, show a1.val = g.s.f by omega, ep, hn]; rfl
    · rw [show kind.val = 22 from hi]
      step with Refine.Freshet.Prepare.opened_spec hw h hx as ⟨a1, h1⟩
      step as ⟨a2, h2⟩
      have := mul_lt (show grp.setting.n.val ≤ 128 by omega) (show a2.val ≤ 2 ^ 21 by omega)
      step as ⟨a3, h3⟩
      step with packed_spec hw a3 (by omega) as ⟨r, hr⟩
      rw [hr, h3, h2, h1, k4, hn]; rfl
    · rw [show kind.val = 23 from hi]
      step with showing_len_spec hw h hx as ⟨a1, h1⟩
      have := mul_lt (show grp.setting.n.val ≤ 128 by omega) (show a1.val ≤ 2 ^ 28 by omega)
      step as ⟨r, hr⟩; rw [hr, h1, hn]; rfl
    · rw [show kind.val = 25 from hi]
      step with keys as ⟨a1, h1⟩
      have := mul_lt (show d.val ≤ 43 by omega) (show a1.val ≤ 16 by omega)
      step as ⟨a2, h2⟩; step as ⟨a3, h3⟩
      have := mul_lt (show freshet.prepare.shape.SEED.val ≤ 17 by omega) (show a3.val ≤ 2 ^ 11 by omega)
      step as ⟨a4, h4⟩
      step with packed_spec hw a4 (by omega) as ⟨r, hr⟩
      rw [hr, h4, h3, h2, h1, hd, hf, hn, k2]; rfl
    · rename_i d1 d2 d4 d6 d7 d9
      have m1 : i.val ≠ 1 := ne d1; have m2 : i.val ≠ 2 := ne d2; have m4 : i.val ≠ 4 := ne d4
      have m6 : i.val ≠ 6 := ne d6; have m7 : i.val ≠ 7 := ne d7; have m9 : i.val ≠ 9 := ne d9
      rw [longest_other _ _ _ (by simp; omega), if_neg (by omega)]
      step as ⟨a1, h1⟩; step as ⟨r, hr⟩
      scalar_tac

end Refine.ChainLocked
