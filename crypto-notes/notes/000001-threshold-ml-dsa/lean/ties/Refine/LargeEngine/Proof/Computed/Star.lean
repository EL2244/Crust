import Refine.LargeEngine.Proof.Computed.Kit
/-! The points of a star. -/
noncomputable section
namespace Refine.LargeEngine.Proof.Places
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.program (Plan Step To Form Star Op Wire)
open large_engine.places (Stage)
open Refine.LargeEngine.Calls Refine.LargeEngine.Proof.Supply
variable {Self : Type} {ty : UScalarTy} {ρ : Ring}
variable (H : base.Held Self (UScalar ty)) [K : HeldLaws H ρ] {w : Usize} (hw : w.val = coords ρ) (st : Star)
include K hw

theorem star_left {left twice : Planes Self (UScalar ty)} {T : ℕ → ℕ → ℤ} (hl : Holds ρ left ⟨coords ρ, st.period.val, fun _ _ => 0⟩)
    (ht : Holds ρ twice ⟨coords ρ, 2 * st.period.val, T⟩) (i : Usize) (hi : i.val < st.period.val) :
    places.star_loop0_loop0_loop0_loop0 H st ⟨0#usize, w⟩ left twice i ⦃ r => Holds ρ r ⟨coords ρ, st.period.val, fun c j => T c (i.val + j)⟩ ⦄ := by
  have L := K.toLaws
  have : 2 * st.period.val < 2 ^ 44 := ht.caps.2
  unfold places.star_loop0_loop0_loop0_loop0
  refine index_loop _ (fun k (y : Planes Self (UScalar ty)) => Holds ρ y ⟨coords ρ, st.period.val, fun c =>
    if c < k then fun j => T c (i.val + j) else fun _ => 0⟩) _ _ _ _ (by simp) (by simpa using hl) ?_ ?_
  · rintro c it it' y hc nx hy
    simp only [places.star_loop0_loop0_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact spec_bind (Planes.plane_mut_spec _ _ _ hy c (hw ▸ hc)) fun ⟨u, back⟩ ⟨hu, hb⟩ => spec_bind (Planes.plane_spec _ _ _ ht c (hw ▸ hc))
      fun v hv => spec_bind (add_lanes_plane _ u v 0#usize i st.period hu hv (by simp) (by dsimp only; omega) (by dsimp only; omega)
        (by dsimp only; omega)) fun r hr => (spec_ok _).2 ⟨_, rfl, plane_loop (g := ⟨_, _, fun _ _ => 0⟩) _ _ _
          (hb _ _ (plane_congr hr fun j hj => by simp [show j < st.period.val from hj]))⟩
  · rintro it it' y nx hy
    simp only [places.star_loop0_loop0_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, holds_eq hy rfl rfl fun c hc j _ => by simp only [if_pos (hw ▸ hc : c < w.val)]⟩
omit st in
theorem star_times {long left : Planes Self (UScalar ty)} {n : ℕ} {G A : ℕ → ℕ → ℤ} (hg : Holds ρ long ⟨2 * coords ρ - 1, n, G⟩)
    (hl : Holds ρ left ⟨coords ρ, n, A⟩) (v : alloc.vec.Vec (UScalar ty)) {e : ℤ} (hv : Plane ρ n v.val fun _ => e) (d : Usize)
    (hd : d.val < coords ρ) : places.star_loop0_loop0_loop0_loop1_loop0 H ⟨0#usize, w⟩ long left v d ⦃ r =>
      Holds ρ r ⟨2 * coords ρ - 1, n, fun k j => G k j + ∑ c ∈ range (coords ρ), if k = c + d.val then A c j * e else 0⟩ ⦄ := by
  have L := K.toLaws
  have := coords_le ρ
  unfold places.star_loop0_loop0_loop0_loop1_loop0
  refine index_loop _ (fun m (y : Planes Self (UScalar ty)) => Holds ρ y ⟨2 * coords ρ - 1, n, fun k j =>
    G k j + ∑ c ∈ range m, if k = c + d.val then A c j * e else 0⟩) _ _ _ _ (by simp) (by simpa using hg) ?_ ?_
  · rintro c it it' y hc nx hy
    simp only [places.star_loop0_loop0_loop0_loop1_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact spec_bind (add_ok _ _ (by omega)) fun k hk => spec_bind (Planes.plane_mut_spec _ _ _ hy k (by dsimp only; omega)) fun ⟨u, back⟩ ⟨hu, hb⟩ =>
      spec_bind (Planes.plane_spec _ _ _ hl c (hw ▸ hc)) fun a ha => spec_bind (add_product_plane _ u a _ hu ha (plane_deref v hv)) fun r hr =>
      (spec_ok _).2 ⟨_, rfl, by simpa only [sum_range_succ, hk, add_assoc] using bump (hb _ _ hr)⟩
  · rintro it it' y nx hy
    simp only [places.star_loop0_loop0_loop0_loop1_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hw ▸ hy⟩
variable (ne : ρ ≠ .Huge) {s : Planes Self (UScalar ty)} {b : ℕ} {S : ℕ → ℕ → ℤ} (hs : Holds ρ s ⟨coords ρ, b, S⟩) (pos : 1 ≤ b)
include ne hs pos
theorem star_lane {long left right : Planes Self (UScalar ty)} {G A : ℕ → ℕ → ℤ} (hg : Holds ρ long ⟨2 * coords ρ - 1, st.period.val, G⟩)
    (hl : Holds ρ left ⟨coords ρ, st.period.val, A⟩) (hr : right.data.val.length = wordsFor ρ st.period.val) (a i : Usize)
    (ha : a.val + i.val < 2 ^ 63) : places.star_loop0_loop0_loop0_loop1 H st ⟨0#usize, w⟩ s w long left right a i ⦃ s' y z => s' = s ∧
      Holds ρ y ⟨2 * coords ρ - 1, st.period.val, fun k j => G k j + longAt ρ (A · j) (S · ((a.val + i.val) % b)) k⟩ ∧
      z.data.val.length = wordsFor ρ st.period.val ⦄ := by
  have L := K.toLaws
  have eb : s.count.val = b := hs.count
  unfold places.star_loop0_loop0_loop0_loop1
  refine index_loop _ (fun m (y : Planes Self (UScalar ty) × Planes Self (UScalar ty)) => Holds ρ y.1 ⟨2 * coords ρ - 1, st.period.val, fun k j =>
    G k j + ∑ d ∈ range m, ∑ c ∈ range (coords ρ), if k = c + d then A c j * S d ((a.val + i.val) % b) else 0⟩ ∧
    y.2.data.val.length = wordsFor ρ st.period.val) _ _ _ _ (by simp) ⟨by simpa using hg, hr⟩ ?_ ?_
  · rintro d it it' ⟨y, z⟩ hd nx ⟨hy, hz⟩
    simp only [places.star_loop0_loop0_loop0_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair, lift, alloc.vec.Vec.deref_mut]
    refine spec_bind (Planes.plane_spec _ _ _ hs d (hw ▸ hd)) fun u hu => spec_bind (add_ok _ _ ha) fun k hk =>
      spec_bind (rem_ok _ _ (by omega)) fun j hj => ?_
    rw [hk, eb] at hj
    refine spec_bind (get_plane _ ne u j hu (hj ▸ Nat.mod_lt _ pos)) fun e he => spec_bind (L.fill _ _ e _ hz (he.scalar ne)) fun v hv => ?_
    have hv' := plane_congr (g := fun _ => S d.val j.val) hv fun _ _ => by simpa using he.2
    exact spec_bind (star_times H hw hy hl ⟨v⟩ hv' d (hw ▸ hd)) fun r hr =>
      (spec_ok _).2 ⟨_, rfl, by simpa only [sum_range_succ, hj, add_assoc] using hr, hv.length⟩
  · rintro it it' ⟨y, z⟩ nx ⟨hy, hz⟩
    simp only [places.star_loop0_loop0_loop0_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, rfl, holds_eq hy rfl rfl fun k _ j _ => by dsimp only; rw [hw, sum_comm, longAt], hz⟩
/-- The state of the loops of a star. -/
abbrev Four (Self : Type) (ty : UScalarTy) :=
  Planes Self (UScalar ty) × Planes Self (UScalar ty) × Planes Self (UScalar ty) × Planes Self (UScalar ty)
def Running (ρ : Ring) (p : ℕ) (s : Planes Self (UScalar ty)) (G : ℕ → ℕ → ℤ) (y : Four Self ty) : Prop :=
  y.1 = s ∧ Holds ρ y.2.1 ⟨2 * coords ρ - 1, p, G⟩ ∧ (∃ A, Holds ρ y.2.2.1 ⟨coords ρ, p, A⟩) ∧ y.2.2.2.data.val.length = wordsFor ρ p
theorem star_run {long left right twice : Planes Self (UScalar ty)} {G T : ℕ → ℕ → ℤ} (h : Running ρ st.period.val s G (s, long, left, right))
    (ht : Holds ρ twice ⟨coords ρ, 2 * st.period.val, T⟩) (a : Usize) (ha : a.val < 2 ^ 62) :
    places.star_loop0_loop0_loop0 H st ⟨0#usize, st.period⟩ s w long left right a twice ⦃ y => Running ρ st.period.val s
      (fun k j => G k j + ∑ i ∈ range st.period.val, longAt ρ (T · (i + j)) (S · ((a.val + i) % b)) k) y ⦄ := by
  have L := K.toLaws
  have : 2 * st.period.val < 2 ^ 44 := ht.caps.2
  unfold places.star_loop0_loop0_loop0
  refine index_loop _ (fun m (y : Four Self ty) => Running ρ st.period.val s
    (fun k j => G k j + ∑ i ∈ range m, longAt ρ (T · (i + j)) (S · ((a.val + i) % b)) k) y) _ _ _ _ (by simp) (by simpa using h) ?_ ?_
  · rintro i it it' ⟨s', y, u, z⟩ hi nx ⟨rfl, hy, ⟨A, hu⟩, hz⟩
    simp only [places.star_loop0_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair, lift, alloc.vec.Vec.deref_mut]
    exact spec_bind L.zero fun t h0 => spec_bind (clear_planes _ hu h0) fun v hv => spec_bind (star_left H hw st hv ht i hi) fun u' hu' =>
      spec_bind (star_lane H hw st ne hs pos hy hu' hz a i (by omega)) fun ⟨_, _, _⟩ ⟨e, hy', hz'⟩ =>
      (spec_ok _).2 ⟨_, rfl, e, by simpa only [sum_range_succ, add_assoc] using hy', ⟨_, hu'⟩, hz'⟩
  · rintro it it' ⟨s', y, u, z⟩ nx h
    simp only [places.star_loop0_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
/-- Run l of a set, before it is lowered. -/
def runAt (ρ : Ring) (p b first : ℕ) (X S : ℕ → ℕ → ℤ) (k j : ℕ) : ℤ :=
  ∑ i ∈ range p, longAt ρ (fun c => (if i + j < p then 1 else -1) * X c (first + (i + j) % p)) (S · ((first + i) % b)) k
variable {x : Planes Self (UScalar ty)} {a : ℕ} {X : ℕ → ℕ → ℤ} (hx : Holds ρ x ⟨coords ρ, a, X⟩) (p1 : 1 ≤ st.period.val) (p2 : st.period.val ≤ 256)
include hx p1 p2
theorem star_set {long left right : Planes Self (UScalar ty)} (h : Running ρ st.period.val s (fun _ _ => 0) (s, long, left, right)) (set : Usize)
    (fit : (set.val + 1) * st.runs.val * st.period.val ≤ a) :
    places.star_loop0_loop0 H st ⟨0#usize, st.runs⟩ st.runs x s w long left right set ⦃ y => Running ρ st.period.val s
      (fun k j => ∑ l ∈ range st.runs.val, runAt ρ st.period.val b ((set.val * st.runs.val + l) * st.period.val) X S k j) y ⦄ := by
  have L := K.toLaws
  have : a < 2 ^ 44 := hx.caps.2
  have := coords_le ρ
  unfold places.star_loop0_loop0
  refine index_loop _ (fun m (y : Four Self ty) => Running ρ st.period.val s
    (fun k j => ∑ l ∈ range m, runAt ρ st.period.val b ((set.val * st.runs.val + l) * st.period.val) X S k j) y) _ _ _ _ (by simp)
    (by simpa using h) ?_ ?_
  · rintro l it it' ⟨s', y, u, z⟩ hl nx hy
    obtain rfl : s' = s := hy.1
    have up : (set.val * st.runs.val + l.val + 1) * st.period.val ≤ a :=
      (Nat.mul_le_mul_right _ (by rw [Nat.succ_mul]; omega)).trans fit
    have := Nat.le_mul_of_pos_right (set.val * st.runs.val + l.val) p1
    rw [Nat.succ_mul] at up
    simp only [places.star_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (mul_ok _ _ (by omega)) fun i1 h1 => spec_bind (add_ok _ _ (by omega)) fun i2 h2 => ?_
    rw [h1] at h2
    refine spec_bind (mul_ok _ _ (by rw [h2]; omega)) fun f hf => spec_bind (mul_ok _ _ (by simp; omega)) fun n hn => ?_
    rw [h2] at hf
    simp only [UScalar.ofNatCore_val_eq] at hn
    refine spec_bind (Planes.new_spec _ _ _ (by omega) (by omega)) fun t0 k0 => spec_bind (Planes.part_spec _ _ _ hx f st.period (by dsimp only; omega))
      fun run hrun => spec_bind (Planes.new_spec _ _ _ (by omega) (by omega)) fun m0 hm0 => spec_bind L.minus fun e he =>
      spec_bind (Calls.Planes.add_scaled_spec _ _ _ hm0 _ _ hrun _ _ he rfl hw.le) fun m1 hm1 =>
      spec_bind (Planes.add_at_spec _ _ _ k0 _ _ hrun _ hw.le (by simp; omega)) fun t1 k1 =>
      spec_bind (Planes.add_at_spec _ _ _ k1 _ _ hm1 _ le_rfl (by simp; omega)) fun t2 k2 => ?_
    have k3 : Holds ρ t2 ⟨coords ρ, 2 * st.period.val, fun c j => (if j < st.period.val then 1 else -1) * X c (f.val + j % st.period.val)⟩ :=
      holds_eq k2 hw.symm hn.symm fun c _ j hj => by
        have hj : j < n.val := hj
        by_cases e : j < st.period.val
        · simp [e, Nat.mod_eq_of_lt e, Nat.not_le.2 e]
        · simp [e, Nat.not_lt.1 e, show j < st.period.val + st.period.val by omega, Nat.mod_eq_sub_mod (Nat.not_lt.1 e),
            Nat.mod_eq_of_lt (show j - st.period.val < st.period.val by omega)]
    exact spec_bind (star_run H hw st ne hs pos hy k3 f (by omega)) fun ⟨_, _, _, _⟩ h' =>
      (spec_ok _).2 ⟨_, rfl, by simpa only [sum_range_succ, runAt, hf] using h'⟩
  · rintro it it' ⟨s', y, u, z⟩ nx h
    simp only [places.star_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

end Refine.LargeEngine.Proof.Places
