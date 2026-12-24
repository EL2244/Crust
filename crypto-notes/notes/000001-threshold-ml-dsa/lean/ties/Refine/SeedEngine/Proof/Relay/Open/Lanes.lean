import Refine.SeedEngine.Proof.Relay.Base
import Refine.SeedEngine.Proof.Bundle.Lay
/-! # The coordinator: the lanes of a slot -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Relay
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof.Codes
open Common (Bytes)

theorem in_run {a d l points : ℕ} (h1 : d ≤ l) (h2 : (a + d) % points + (l - d) < points) :
    (a + l) / points = (a + d) / points ∧ (a + l) % points = (a + d) % points + (l - d) := by
  have hp : 0 < points := by omega
  have e : a + l = (a + d) % points + (l - d) + points * ((a + d) / points) := by
    have := Nat.mod_add_div (a + d) points
    omega
  rw [e, Nat.add_mul_div_left _ _ hp, Nat.add_mul_mod_self_left, Nat.div_eq_of_lt h2, Nat.mod_eq_of_lt h2]
  omega
theorem lanes_of_spec (W : Words64) (planes : Slice U64) (a count points : Usize) {m : ℕ} (h8 : m ≤ 8) (hp : points.val < 2 ^ 40)
    (hc : 0 < count.val) (hl : planes.val.length = m * ((points.val + 63) / 64)) (h : a.val + count.val ≤ m * points.val) :
    bundle.lanes_of planes a count points ⦃ r => r.val.length = (count.val + 63) / 64 ∧ ∀ l, bit r.val l = (decide (l < count.val) &&
      bit planes.val (64 * ((a.val + l) / points.val * ((points.val + 63) / 64)) + (a.val + l) % points.val)) ⦄ := by
  have M := umax W
  have b1 : m * points.val ≤ 8 * points.val := Nat.mul_le_mul_right _ h8
  have p0 : 0 < points.val := Nat.pos_of_ne_zero fun c => by rw [c] at h; omega
  unfold bundle.lanes_of
  step with runs_spec a count points (.inl p0) (by omega) as ⟨parts, hr⟩
  obtain ⟨d, d0, d1, hd⟩ := hr
  step as ⟨w, hw⟩
  have hw : w.val = (points.val + 63) / 64 := hw
  step as ⟨n, hn⟩
  have hn : n.val = (count.val + 63) / 64 := hn
  step with fromElem_spec core.clone.CloneU64 0#u64 rfl n as ⟨words, hz⟩
  rw [← hw] at hl ⊢
  have b2 : m * w.val ≤ 8 * w.val := Nat.mul_le_mul_right _ h8
  unfold bundle.lanes_of_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec U64) => r.val.length = (count.val + 63) / 64 ∧ ∀ l, bit r.val l = (decide (l < d k) &&
      bit planes.val (64 * ((a.val + l) / points.val * w.val) + (a.val + l) % points.val))) _ _ _ _ (by simp)
    ⟨by simp [hz, hn], fun l => by rw [bit_all_zero (by simp [hz])]; simp [d0]⟩ ?_ ?_
  · rintro k it it' v hk e ⟨g1, g2⟩
    have hk : k.val < parts.val.length := by simpa using hk
    obtain ⟨r1, r2, r3, r4⟩ := hd k.val hk
    have lt : (a.val + d k.val) / points.val < m := by rw [Nat.div_lt_iff_lt_mul p0]; omega
    have c1 : ((a.val + d k.val) / points.val + 1) * w.val ≤ m * w.val := Nat.mul_le_mul_right _ lt
    have c2 : ((a.val + d k.val) / points.val + 1) * w.val = (a.val + d k.val) / points.val * w.val + w.val := by rw [Nat.add_mul, one_mul]
    simp only [bundle.lanes_of_loop.body, e, bind_tc_ok]
    step as ⟨part, hpart⟩
    rw [← hpart] at r4
    simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
    step with part_at part 2#usize r4 (by simp) as ⟨i, e2⟩
    have e2 : i.val = d k.val := e2
    step with part_at part 0#usize r4 (by simp) as ⟨i1, e1⟩
    have e1 : i1.val = (a.val + d k.val) / points.val := e1
    have : i1.val * w.val = (a.val + d k.val) / points.val * w.val := by rw [e1]
    step as ⟨i2, f2⟩
    step with part_at part 0#usize r4 (by simp) as ⟨i3, e3⟩
    have e3 : i3.val = (a.val + d k.val) / points.val := e3
    step as ⟨i4, f4⟩
    have : i4.val * w.val = ((a.val + d k.val) / points.val + 1) * w.val := by rw [f4, e3]
    step as ⟨i5, f5⟩
    step as ⟨u, u1, u2⟩
    have u2 : u.val.length = i5.val - i2.val := u2
    step with part_at part 1#usize r4 (by simp) as ⟨i6, e6⟩
    have e6 : i6.val = (a.val + d k.val) % points.val := e6
    step with part_at part 3#usize r4 (by simp) as ⟨i7, e7⟩
    have e7 : i7.val = d (k.val + 1) - d k.val := e7
    step with copy_bits_spec W v.slice u i i6 i7 (by show v.val.length < _; omega) (by omega) (by show _ ≤ 64 * v.val.length; omega) (by omega)
      (fun t _ => by show bit v.val _ = false; rw [g2]; simp; omega) as ⟨y, y1, y2⟩
    refine ⟨_, rfl, y1.trans g1, fun l => ?_⟩
    show bit y.val l = _
    rw [y2]
    split
    · rename_i c
      obtain ⟨q1, q2⟩ := in_run (a := a.val) (d := d k.val) (l := l) (points := points.val) (by omega) (by omega)
      rw [u1, bit_slice _ (by omega), q1, q2, decide_eq_true (by omega), Bool.true_and, f2, e6, e2, e1]
    · show bit v.val l = _
      rw [g2]
      congr 1
      simp; omega
  · rintro it it' v e ⟨g1, g2⟩
    simp only [bundle.lanes_of_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨v, rfl, g1, by simpa [d1] using g2⟩

end Refine.SeedEngine.Batch.Proof.Relay
