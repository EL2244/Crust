import Refine.RimeEarned.Proof.Params
import Refine.RimeEarned.Proof.Spectrum.Words
/-! # Gains and scores -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
open Basics
namespace Offsets
theorem push {ty} {k} {l : List (UScalar ty)} {f} (h : NatsAre k l f) {z : UScalar ty} (hz : z.val = f k) :
    NatsAre (k + 1) (l ++ [z]) f := by
  unfold NatsAre at *
  rw [nats_append, h, List.range_succ, List.map_append]
  simp [nats, hz]
theorem step_range : ∀ ρ ∈ rows, 11904 ≤ ρ.dA ∧ ρ.dA ≤ 32736 := by decide +kernel
theorem gain_le (g : Group) (base o p) : g.gain base o p ≤ g.ρ.L := (min_le_right _ _).trans (Nat.sub_le _ _)

theorem gains_spec (h : IsRow x g.ρ) (base : Slice U16) (o : Slice U32) {O} (hb : base.length = g.ρ.nP) (ho : IsImage g.ρ o.val O) :
    view.gains x base o ⦃ v => NatsAre (g.ρ.nP - 256) v.val fun i => g.gain (nats base.val) O (256 + i) ⦄ := by
  have := usize_big
  have hq : q = 8380417 := rfl
  have zL := h.sizes.L
  have zd := step_range _ h.1
  have eL := h.l
  have zP := h.sizes.nP
  have hb : base.val.length = g.ρ.nP := hb
  obtain ⟨lo, vo⟩ := natsAre_iff.1 ho.1
  unfold view.gains
  step with coarse_step_spec h as ⟨d, ed⟩
  step with row_places_spec h as ⟨n1, e1⟩
  step as ⟨n0, e0⟩
  step with row_places_spec h as ⟨n2, e2⟩
  unfold view.gains_loop
  refine index_loop _ (fun k (v : alloc.vec.Vec U8) => 256 ≤ k ∧ NatsAre (k - 256) v.val fun i => g.gain (nats base.val) O (256 + i))
    _ _ _ _ (by simp; omega) ⟨by simp, rfl⟩ ?_ ?_
  · rintro p it it' v hp n ⟨h0, hv⟩
    have hp : p.val < g.ρ.nP := e2 ▸ hp
    have lv := (natsAre_iff.1 hv).1
    unfold nextOf at n
    simp only [view.gains_loop.body, n, bind_tc_ok, lift]
    step with slice_index base p (by omega) as ⟨b, eb⟩
    step with slice_index o p (by omega) as ⟨y, ey⟩
    have ey' : y.val = O p.val := ey ▸ vo _ hp
    have := ho.2 _ hp
    have bb : b.val < 65536 := by scalar_tac
    have fb : (core.convert.num.FromU32U16.from b).val = b.val := by simp
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    have : i5.val ≤ i4.val := e5 ▸ Nat.div_le_self _ _
    step as ⟨i6, e6⟩
    step as ⟨r, er⟩
    have : r.val < x.l.val := er ▸ Nat.mod_lt _ (by omega)
    step as ⟨i7, e7⟩
    step as ⟨i8, e8⟩
    have e8' : i8.val = min r.val i7.val := by rw [e8]; simp
    have c9 : (UScalar.cast .U8 i8).val = i8.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
    step as ⟨v', ev'⟩
    refine ⟨_, rfl, by omega, ?_⟩
    rw [ev', show p.val + 1 - 256 = p.val - 256 + 1 by omega]
    refine push hv ?_
    have nb : (nats base.val)[p.val]! = b.val := by
      rw [eb, getElem!_pos (nats base.val) _ (by simp; omega), getElem!_pos base.val _ (by omega)]; simp [nats]
    rw [c9, e8', e7, er, e6, fb, e5, e4, e3, ey', ed, eL, show 256 + (p.val - 256) = p.val by omega, Group.gain, nb]
  · rintro it it' v n ⟨-, hv⟩
    unfold nextOf at n
    simp only [view.gains_loop.body, n, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, e2 ▸ hv⟩

theorem score_spec (h : IsRow x ρ) (v : Slice U8) (hv : v.length ≤ 2048) :
    view.score x v ⦃ s => s.val = ((nats v.val).map fun e => min ((e - ρ.d0) ^ 3) ρ.cap).sum ⦄ := by
  have zd := h.sizes.score
  have e0 := h.d0
  have ec := h.cap
  have hv : v.val.length ≤ 2048 := hv
  unfold view.score view.score_loop
  refine index_loop _ (fun k (s : U32) => s.val = (((nats v.val).take k).map fun e => min ((e - ρ.d0) ^ 3) ρ.cap).sum ∧ s.val ≤ 550 * k)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro p it it' s hp n ⟨hs, bs⟩
    have hp : p.val < v.val.length := by simpa using hp
    unfold nextOf at n
    simp only [view.score_loop.body, n, bind_tc_ok, lift]
    step with slice_index v p hp as ⟨b, eb⟩
    have bb : b.val < 256 := by scalar_tac
    have ey : (core.num.U32.saturating_sub (core.convert.num.FromU32U8.from b) x.d0).val = b.val - ρ.d0 := by
      rw [← e0]; simp only [core.num.U32.saturating_sub, UScalar.saturating_sub]
      refine (u32_mk_val _ (by simp; omega)).trans (by simp)
    generalize core.num.U32.saturating_sub _ _ = y at ey
    have m1 : y.val * y.val ≤ 255 * 255 := Nat.mul_le_mul (by omega) (by omega)
    step as ⟨i2, e2⟩
    have m2 : i2.val * y.val ≤ 255 * 255 * 255 := Nat.mul_le_mul (by omega) (by omega)
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    have e4' : i4.val = min i3.val ρ.cap := by rw [e4, ← ec]; simp
    step as ⟨s', es'⟩
    refine ⟨_, rfl, ?_, by omega⟩
    have nb : (nats v.val)[p.val]! = b.val := by
      rw [eb, getElem!_pos (nats v.val) _ (by simp; omega), getElem!_pos v.val _ (by omega)]; simp [nats]
    rw [take_succ_get _ _ (by simpa using hp), List.map_append, List.sum_append, ← hs, nb, es', e4', e3, e2, ey]
    simp [pow_succ]
  · rintro it it' s n ⟨hs, -⟩
    unfold nextOf at n
    simp only [view.score_loop.body, n, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hs, List.take_of_length_le (by simp)]
theorem score_eq (g : Group) (base O) :
    (((List.range (g.ρ.nP - 256)).map fun i => g.gain base O (256 + i)).map fun e => min ((e - g.ρ.d0) ^ 3) g.ρ.cap).sum = g.score base O := by
  rw [List.map_map, Group.score, sum_Ico_eq_sum_range, ← List.sum_toFinset _ List.nodup_range,
    List.toFinset_range]
  rfl
end Offsets
end Refine.RimeEarned
