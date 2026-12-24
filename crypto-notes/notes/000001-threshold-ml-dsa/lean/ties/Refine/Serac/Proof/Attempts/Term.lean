import Refine.Serac.Proof.Attempts.Mild
/-! # The term of one attempt -/
noncomputable section
namespace Refine.Serac.Proof.Step
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Classical
open seed_engine (Abort run.Run store.Data keys.Keys)
open seed_engine.program (Plan Wire Public Place)
open Refine.SeedEngine.Batch (listed lanesOf Planes)
open Refine.NunatakCores (Cores block chain lines runs pairs placesIn groupsIn inSlot size keeps deg lists slotF place byPlace)
open Refine.NunatakCores.Proof hiding bind_ok
open Refine.NunatakCores.Prep (Mat times plus minus scaled asQ sixteenth toSlot fromSlot placed weighed lineSums HoldsQ HoldsN HoldPlanes chunk
  rankOf polysAt At Left BitOf nats_get red_get map_res_get mulA)
open nunatak_cores.layout (Origin Fresh Slot)
open Turn Attempts
open Refine.NunatakCores.Prep (sixteenth_eq)
open Refine.Mldsa (IsMatrix AllRed vq)

/-- What signer number j adds at each place. -/
def leanOf (p : profile.Profile) (j : ℕ) : ℤ :=
  if j = 0 then ((T p % 2 : ℕ) - if kept p < p.cores.cell_bits.val then 1 else 0) * ((q - 1) / 2 ^ (p.cores.cell_bits.val + 1) : ℕ) else 0
theorem centre_spec {p : profile.Profile} (hp : Row p) (j : Usize) : attempts.centre p j ⦃ x => x.val < q ∧ res x = leanOf p j.val ⦄ := by
  have f := hp.fields
  have big := @usize_big
  unfold attempts.centre
  have hq : (UScalar.hcast .I32 mldsa.ring.Q).val = 8380417 := by unfold mldsa.ring.Q; decide
  simp only [lift, bind_tc_ok]
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  step as ⟨half, eh⟩
  step as ⟨i3, e3⟩
  step as ⟨i5, e5⟩
  have h3 : (UScalar.hcast .I32 i3).val = (T p % 2 : ℕ) := by
    rw [← e3]; rw [UScalar.hcast_val_eq]; exact Int.bmod_eq_of_le (by simp) (by simp; omega)
  have h6 : (IScalar.cast_fromBool .I32 (i5 < p.cores.cell_bits)).val = if kept p < p.cores.cell_bits.val then 1 else 0 := by
    by_cases c : i5.val < p.cores.cell_bits.val <;> simp [c, kept, ← e5]
  have h8 : (IScalar.cast_fromBool .I32 (j = 0#usize)).val = if j.val = 0 then 1 else 0 := by
    by_cases c : j.val = 0
    · simp [show j = 0#usize by scalar_tac]
    · simp [c, show j ≠ 0#usize by scalar_tac]
  have hh : half.val = ((q - 1) / 2 ^ (p.cores.cell_bits.val + 1) : ℕ) := by
    rw [eh, e1, e2, hq, Int.shiftRight_eq_div_pow]; norm_cast
  have hb : (q - 1) / 2 ^ (p.cores.cell_bits.val + 1) ≤ 8380416 := Nat.div_le_self ..
  have l1 : -1 ≤ (UScalar.hcast .I32 i3).val - (IScalar.cast_fromBool .I32 (i5 < p.cores.cell_bits)).val ∧
      (UScalar.hcast .I32 i3).val - (IScalar.cast_fromBool .I32 (i5 < p.cores.cell_bits)).val ≤ 1 := by rw [h3, h6]; split <;> omega
  step as ⟨lean, el⟩
  have l2 : |half.val * lean.val| ≤ 8380416 := by
    rw [abs_mul, hh, Nat.abs_cast]
    exact (mul_le_of_le_one_right (by positivity) (abs_le.2 (by omega))).trans (by exact_mod_cast hb)
  rw [abs_le] at l2
  step as ⟨i7, e7⟩
  have l3 : i7.val * (IScalar.cast_fromBool .I32 (j = 0#usize)).val = if j.val = 0 then i7.val else 0 := by rw [h8]; split <;> simp
  have l4 : -8380416 ≤ i7.val * (IScalar.cast_fromBool .I32 (j = 0#usize)).val ∧
      i7.val * (IScalar.cast_fromBool .I32 (j = 0#usize)).val ≤ 8380416 := by rw [l3]; split <;> omega
  step as ⟨i9, e9⟩
  refine spec_mono (Mldsa.from_signed_spec i9 (by show _ < 8380417; omega)) fun x hx => ?_
  have pos : (0 : ℤ) < (q : ℕ) := by decide
  refine ⟨by have := Int.emod_lt_of_pos i9.val pos; exact_mod_cast hx ▸ this, ?_⟩
  rw [res, ← Int.cast_natCast, hx, ZMod.intCast_mod, e9, l3, leanOf, e7, el, h3, h6, hh, mul_comm]

theorem term_spec (W : Words64) {A : Mat} (a : mldsa.ring.Matrix) (y low core out : Slice U32) (weight centre : U32) {f g h : ℕ → Fq}
    (ha : IsMatrix a A) (ly : y.val.length = 1280) (ry : Red y.val) (hl : At low.val 1536 f) (hc : At core.val 1536 g) (ho : At out.val 1536 h)
    (hw : weight.val < q) (hx : centre.val < q) : attempts.term a y low core weight centre out ⦃ r => At r.val 1536 fun i =>
      place (mulA A (polysAt 5 (y.val.map res) 0)) i + f i + sixteenth * (h i - res weight * g i) + res centre ⦄ := by
  unfold attempts.term
  simp only [lift, bind_tc_ok, Array.to_slice_mut]
  refine spec_bind (flat_mut W _ 5 (by simp) (by simp)) ?_
  rintro ⟨x, back⟩ ⟨x1, x2⟩
  have : x.length = y.length := by simp only [Slice.length]; rw [ly]; exact x1
  step as ⟨s2, e2⟩
  subst e2
  obtain ⟨b1, b2, b3⟩ := x2 s2 ly ry
  generalize hv : (Array.repeat 5#usize (Array.repeat 256#usize 0#u32)).from_slice (back s2) = v
  have ev : v.val = (back s2).val := by rw [← hv, Array.from_slice_val _ _ b1]
  refine spec_bind (Mldsa.times_spec a A _ _ ha (by rw [to_slice_val, ev]; exact b2) (by simp)) fun s ⟨s1, s2', s3⟩ => ?_
  have hs : s.val.length = 6 := by simpa using s3.1
  generalize hw' : (Array.repeat 6#usize (Array.repeat 256#usize 0#u32)).from_slice s = w
  have ew : w.val = s.val := by rw [← hw', Array.from_slice_val _ _ hs]
  rw [to_slice_val, ev, b3] at s2'
  refine spec_bind (Pₘ := fun r : Slice U32 => At r.val 1536 fun i =>
      place (mulA A (polysAt 5 (s2.val.map res) 0)) i + f i + sixteenth * (h i - res weight * g i) + res centre) ?_ fun r hr =>
    spec_bind (Mldsa.zeroize_polys_spec _) fun _ _ => spec_bind (Mldsa.zeroize_polys_spec _) fun _ _ => (spec_ok _).2 hr
  unfold attempts.term_loop
  refine index_loop _ (fun k (r : Slice U32) => At r.val 1536 fun i => if i < k then
    place (mulA A (polysAt 5 (s2.val.map res) 0)) i + f i + sixteenth * (h i - res weight * g i) + res centre else h i) _ _ _ _
    (by simp) (ho.congr (by simp)) ?_ ?_
  · intro l it it' z hl' e k
    rw [core_val] at hl'
    have := k.1; have := hl.1; have := hc.1
    simp only [attempts.term_loop.body, e, bind_tc_ok]
    step as ⟨i, ei⟩
    step as ⟨i1, e1⟩
    obtain ⟨y1, y2⟩ := k.get (i := l.val) (hi := by omega)
    obtain ⟨c1, c2⟩ := hc.get (i := l.val) (hi := by omega)
    obtain ⟨f1, f2⟩ := hl.get (i := l.val) (hi := by omega)
    rw [if_neg (by omega)] at y2
    refine spec_bind (Mldsa.mul_spec _ _ hw (e1 ▸ c1)) fun i2 ⟨a1, a2⟩ => ?_
    refine spec_bind (Mldsa.sub_spec _ _ (ei ▸ y1) a1) fun i3 ⟨a3, a4⟩ => ?_
    have six : attempts.SIXTEENTH.val = 7856641 := by unfold attempts.SIXTEENTH; rfl
    refine spec_bind (Mldsa.mul_spec _ _ a3 (by rw [six]; decide)) fun part ⟨a5, a6⟩ => ?_
    step as ⟨i4, e4⟩
    refine spec_bind (Mldsa.add_spec _ _ a5 (e4 ▸ f1)) fun i5 ⟨a7, a8⟩ => ?_
    refine read_place w l (by simpa using hl') fun t ht => ?_
    have t1 : t.val < q := by rw [ht, ew]; exact (allUnder_iff.1 s1).2 _ hl'
    refine spec_bind (Mldsa.add_spec _ _ t1 hx) fun i9 ⟨a9, a10⟩ => ?_
    refine spec_bind (Mldsa.add_spec _ _ a7 a9) fun u ⟨u1, u2⟩ => ?_
    step as ⟨x', hx'⟩
    refine ⟨_, rfl, ?_⟩
    rw [hx', Slice.set_val_eq]
    refine (k.set u1 u2).congr fun n _ => ?_
    by_cases c : n = l.val
    · rw [if_pos c, if_pos (by omega), a8, a10, a6, a4, a2, ei, e1, e4, y2, c2, f2, six, ← sixteenth_eq, ht, ew, ← place_vq _ (n := 6) hl', s2', c]
      simp only [mulA, res]; ring
    · rw [if_neg c]; split_ifs <;> first | rfl | omega
  · intro it it' z e k
    simp only [attempts.term_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, k.congr fun i hi => if_pos (core_val ▸ hi)⟩

end Refine.Serac.Proof.Step
