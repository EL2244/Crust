import Refine.LargeEngine.Proof.Side.Stars.Runs
/-! # Moving Z to the coin -/
noncomputable section
namespace Refine.LargeEngine.Sides.Fold
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.program
open large_engine.check.rows (Read)
open Calls Proof
variable {Self L T S G U R : Type} {ty : UScalarTy} (C : check.ring.Check Self L T S G U R (UScalar ty)) {ρ : Ring}
  {I : Sight ρ L T S G U R} [K : CheckLaws C ρ I]
include K
variable {P : Plan} {d : Slice base.Data} {pts : List Vector} {me test : ℕ} {x : check.side.Side Self L T S G U R (UScalar ty)} {Z : Sided ρ}

theorem read_at (p : Planes Self (UScalar ty)) {g : Grid} (hp : Holds ρ p g) (h1 : g.planes = 1) (a : Usize) (ha : a.val + degreeOf ρ ≤ g.count) :
    C.read p.data.deref a ⦃ r => I.one r (ofCoefs ρ fun k => g.val 0 (a.val + k)) ⦄ := by
  have len := hp.length
  have caps := hp.caps
  have le := le_wordsFor ρ g.count
  rw [h1, Nat.one_mul] at len
  refine spec_mono (Check.read_spec C _ a (by rw [deref_val, len]; omega) (by omega) (by rw [deref_val]; exact hp.reduced)) fun r hr => ?_
  rwa [ofCoefs_congr K.computes (g := fun k => g.val 0 (a.val + k)) fun i hi => ?_] at hr
  have := hp.see (c := 0) (i := a.val + i) (by omega) (by omega)
  rw [Nat.zero_mul, Nat.zero_add, if_pos (by omega)] at this
  rw [deref_val, Int.cast_natCast]
  exact this

theorem move_claim_spec (v : Valid P.terms) (h : IsSide I P me test x Z) (b : Usize) (p : Planes Self (UScalar ty)) {g : Grid} (a : Slice L)
    {w : List (Chk ρ)} (hb : 2 ≤ b.val ∧ b.val ≤ 8) (hk : Z.kept.length = 2 * b.val - 2) (hp : Holds ρ p g) (h1 : g.planes = 1)
    (hg : g.count = degreeOf ρ * (2 * b.val - 2)) (hw : List.Forall₂ I.one a.val w) (lw : w.length = 2 * b.val - 1) :
    check.side.Side.move_claim C x b p a ⦃ x' => IsSide I P me test x' { Z with claim := Z.moved P me b.val g w } ⦄ := by
  have hw := Are.of_forall hw 0
  have kept := Are.of_forall h.kept 0
  have deg := degree_le ρ
  obtain ⟨minus, -, embed, -⟩ := onRings_holds C ρ I
  let full := fun i => Z.kept.getD i 0 + applied ρ (rootOf ρ ^ ·) (coord ρ (ownWeight P me ρ 0)) * ofCoefs ρ fun k => g.val 0 (degreeOf ρ * i + k)
  unfold check.side.Side.move_claim check.side.Side.move_claim_loop
  refine spec_bind ((Are.of_map h.own).at v.slots.1) fun o ho => spec_bind ((embed _ _ h.z).1 o _ (values_of_elem K.computes ho)) fun t ht =>
    spec_bind (Check.ZERO_spec C) fun z hz => spec_bind (mul_ok (by simp; omega)) fun i hi => ?_
  have hi : i.val = 2 * b.val := hi
  refine spec_bind (sub_ok (by simp; omega)) fun n hn => ?_
  have hn : n.val = 2 * b.val - 2 := hi ▸ hn
  refine spec_bind (Pₘ := fun r : L × L => I.one r.1 (∑ i ∈ range (2 * b.val - 2), w.getD (i + 1) 0 * full i) ∧
    I.one r.2 (Z.claim - ∑ i ∈ range (b.val - 1), full i)) (index_loop _ (fun j (r : L × L) =>
      I.one r.1 (∑ i ∈ range j, w.getD (i + 1) 0 * full i) ∧ I.one r.2 (Z.claim - ∑ i ∈ range (min j (b.val - 1)), full i)) _ _ _ _ (by simp)
      ⟨by simpa using hz, by simpa using h.claim⟩ ?_ ?_) ?_
  · rintro k it it' ⟨c, u⟩ hk' nx ⟨q1, q2⟩
    have room := succ_mul_le (n := degreeOf ρ) (show k.val < 2 * b.val - 2 by omega)
    have : degreeOf ρ * k.val ≤ 256 * 16 := Nat.mul_le_mul deg (by omega)
    simp only [check.side.Side.move_claim_loop.body, nx, K.ring, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (Ring.degree_spec ρ) fun i1 e1 => spec_bind (mul_ok (by rw [e1]; omega)) fun i2 e2 => ?_
    rw [e1] at e2
    refine spec_bind (read_at C p hp h1 i2 (by rw [e2, hg, Nat.mul_comm, Nat.mul_comm (degreeOf ρ)]; exact room)) fun s hs =>
      spec_bind (kept.at (by omega)) fun y hy => spec_bind (Check.times_spec C _ _ _ _ ht hs) fun t1 e3 =>
      spec_bind (Check.plus_spec C _ _ _ _ hy e3) fun f hf => spec_bind (add_ok (by simp; omega)) fun i3 e4 => ?_
    have e4 : i3.val = k.val + 1 := e4
    rw [e2] at hf
    refine spec_bind (hw.index (by omega)) fun t2 e5 => spec_bind (Check.times_spec C _ _ _ _ e5 hf) fun t3 e6 =>
      spec_bind (Check.plus_spec C _ _ _ _ q1 e6) fun c1 e7 => spec_bind (add_ok (by simp; omega)) fun i4 e8 => ?_
    have e8 : i4.val = k.val + 1 := e8
    rw [e4] at e7
    simp only [UScalar.lt_equiv, e8]
    split
    · refine spec_bind (minus _ _ _ _ q2 hf) fun u1 e9 => (spec_ok _).2 ⟨_, rfl, by rwa [sum_range_succ], ?_⟩
      rw [min_eq_left (by omega)] at e9 ⊢
      rwa [sum_range_succ, ← sub_sub]
    · refine (spec_ok _).2 ⟨_, rfl, by rwa [sum_range_succ], ?_⟩
      rwa [min_eq_right (by omega)] at q2 ⊢
  · rintro it it' ⟨c, u⟩ nx ⟨q1, q2⟩
    simp only [check.side.Side.move_claim_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hn ▸ q1, by rwa [min_eq_right (by omega)] at q2⟩
  · rintro ⟨c, u⟩ ⟨q1, q2⟩
    exact spec_bind (hw.index (by simp; omega)) fun t0 e0 => spec_bind (Check.times_spec C _ _ _ _ e0 q2) fun t1 e1 =>
      spec_bind (Check.plus_spec C _ _ _ _ q1 e1) fun t2 e2 => (spec_ok _).2 { h with claim := e2 }

end Refine.LargeEngine.Sides.Fold
