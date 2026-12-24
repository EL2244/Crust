import Refine.LargeEngine.Proof.Computed.Star
/-! The points of a form. -/
noncomputable section
namespace Refine.LargeEngine.Proof.Places
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.program (Plan Step To Form Star Op Wire)
open large_engine.places (Stage)
open Refine.LargeEngine.Calls Refine.LargeEngine.Proof.Supply
variable {Self : Type} {ty : UScalarTy} {ρ : Ring}
theorem lowered_run (p b first j : ℕ) (X S : Grid) : lowered ρ (runAt ρ p b first X.val S.val · j) = ∑ k ∈ range p,
    (if k + j < p then 1 else -1) * X.point ρ 0 (first + (k + j) % p) * S.point ρ 0 ((first + k) % b) := by
  simp only [runAt, lowered_sum, lowered_long, elem_scale, point_zero]
  exact sum_congr rfl fun k _ => by split <;> simp

variable (H : base.Held Self (UScalar ty)) [K : HeldLaws H ρ]
include K
theorem star_spec (ne : ρ ≠ .Huge) (d : Slice base.Data) (x : List Vector) (st : Star) (count : Usize) (hd : AreData d.val x)
    (hc : count.val < 2 ^ 44) (p1 : 1 ≤ st.period.val) (p2 : st.period.val ≤ 256) (dv : st.period.val ∣ count.val) {a b : ℕ}
    (ha : StandsAt x st.x.val ρ a) (hb : StandsAt x st.s.val ρ b) (fit : count.val * st.runs.val ≤ a) (pos : 1 ≤ b) :
    places.star H d st count ⦃ r => Holds ρ r (.ofPoints ρ count.val (starPoint ρ x st)) ⦄ := by
  have L := K.toLaws
  have := coords_le ρ
  obtain ⟨e1, X, i1, s1, hX⟩ := wire_ok H hd ha
  obtain ⟨e2, S, i2, s2, hS⟩ := wire_ok H hd hb
  unfold places.star
  simp only [i1, s1, i2, s2, L.ring, bind_tc_ok]
  refine spec_bind (Ring.planes_spec ρ) fun w hw => ?_
  obtain ⟨u, v, eu, ev, hv⟩ := long_planes w hw
  simp only [eu, ev, bind_tc_ok]
  refine spec_bind (Planes.new_spec _ _ _ (by omega) hc) fun out ho => spec_bind (Planes.new_spec _ _ _ (by omega) (by omega)) fun long hl =>
    spec_bind (Planes.new_spec _ _ _ (by omega) (by omega)) fun left hleft => spec_bind (Planes.new_spec _ _ _ (by simp) (by omega)) fun right hr =>
    spec_bind (div_ok _ _ p1) fun n hn => ?_
  rw [hw] at ho hleft
  rw [hv] at hl
  have en : n.val * st.period.val = count.val := by rw [hn, Nat.div_mul_cancel dv]
  unfold places.star_loop0
  refine index_loop _ (fun m (y : Planes Self (UScalar ty) × Four Self ty) => (∃ G, Running ρ st.period.val S G (y.1, y.2.2)) ∧
    Holds ρ y.2.1 ⟨coords ρ, count.val, fun c j => if j < m * st.period.val then coord ρ (starPoint ρ x st j) c else 0⟩) _ _ _ _ (by simp)
    ⟨⟨_, rfl, hl, ⟨_, hleft⟩, by simpa using hr.length⟩, holds_eq ho rfl rfl (by simp)⟩ ?_ ?_
  · rintro set it it' ⟨s', out, long, left, right⟩ hs nx ⟨⟨G, rfl, hl, hleft, hr⟩, ho⟩
    have up : (set.val + 1) * st.period.val ≤ count.val := en ▸ Nat.mul_le_mul_right _ hs
    have up' := (Nat.mul_right_comm ..).trans_le ((Nat.mul_le_mul_right st.runs.val up).trans fit)
    rw [Nat.succ_mul] at up
    simp only [places.star_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair, lift, alloc.vec.Vec.deref_mut]
    refine spec_bind L.zero fun t h0 => spec_bind (clear_planes _ hl h0) fun z hz =>
      spec_bind (star_set H hw st ne hS pos hX p1 p2 (long := { long with data := ⟨z⟩ }) ⟨rfl, hz, hleft, hr⟩ set up') fun ⟨_, _, _, _⟩ h' => ?_
    refine spec_bind (mul_ok _ _ (by omega)) fun f hf => spec_bind (points.lower_spec _ _ _ h'.2.1 rfl) fun o k =>
      spec_bind (Planes.add_at_spec _ _ _ ho _ _ k _ le_rfl (by rw [hf]; exact up)) fun r hr =>
      (spec_ok _).2 ⟨_, rfl, ⟨_, h'⟩, holds_eq hr rfl rfl fun c _ j _ => ?_⟩
    change ((if j < _ then _ else _) + if f.val ≤ j ∧ j < f.val + st.period.val then coord ρ (lowered ρ _) c else 0) = if j < _ then _ else _
    rw [hf, Nat.succ_mul set.val]
    dsimp only
    by_cases e : j < set.val * st.period.val
    · rw [if_pos e, if_neg (show ¬ (_ ∧ _) by omega), if_pos (by omega), add_zero]
    by_cases e' : j < set.val * st.period.val + st.period.val
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 e)
      have hi : i < st.period.val := by omega
      rw [if_neg e, if_pos ⟨by omega, e'⟩, if_pos e', zero_add, Nat.add_sub_cancel_left, lowered_sum]
      simp only [lowered_run, starPoint, block_div _ hi, block_mod _ hi, hb.wire.2.2]
    · rw [if_neg e, if_neg (show ¬ (_ ∧ _) by omega), if_neg e', add_zero]
  · rintro it it' ⟨s', out, long, left, right⟩ nx h
    simp only [places.star_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, holds_eq h.2 rfl rfl fun c _ j hj => if_pos (en ▸ hj)⟩
theorem form_pair {w : Usize} (hw : w.val = coords ρ) {long x y : Planes Self (UScalar ty)} {n : ℕ} {G A B : ℕ → ℕ → ℤ}
    (hg : Holds ρ long ⟨2 * coords ρ - 1, n, G⟩) (hx : Holds ρ x ⟨coords ρ, n, A⟩) (hy : Holds ρ y ⟨coords ρ, n, B⟩) :
    places.form_loop0_loop0 H ⟨0#usize, w⟩ w long x y ⦃ r =>
      Holds ρ r ⟨2 * coords ρ - 1, n, fun k j => G k j + longAt ρ (A · j) (B · j) k⟩ ⦄ := by
  have L := K.toLaws
  have := coords_le ρ
  unfold places.form_loop0_loop0
  refine index_loop _ (fun m (z : Planes Self (UScalar ty)) => Holds ρ z ⟨2 * coords ρ - 1, n, fun k j =>
    G k j + ∑ c ∈ range m, ∑ d ∈ range (coords ρ), if k = c + d then A c j * B d j else 0⟩) _ _ _ _ (by simp) (by simpa using hg) ?_ ?_
  · rintro c it it' z hc nx hz
    simp only [places.form_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (Pₘ := fun r => Holds ρ r ⟨2 * coords ρ - 1, n, fun k j =>
      G k j + ∑ c ∈ range (c.val + 1), ∑ d ∈ range (coords ρ), if k = c + d then A c j * B d j else 0⟩) ?_ fun r hr => (spec_ok _).2 ⟨_, rfl, hr⟩
    unfold places.form_loop0_loop0_loop0
    refine index_loop _ (fun m (z : Planes Self (UScalar ty)) => Holds ρ z ⟨2 * coords ρ - 1, n, fun k j =>
      (G k j + ∑ c ∈ range c.val, ∑ d ∈ range (coords ρ), if k = c + d then A c j * B d j else 0) +
        ∑ d ∈ range m, if k = c.val + d then A c.val j * B d j else 0⟩) _ _ _ _ (by simp) (by simpa using hz) ?_ ?_
    · rintro d it it' z hd nx hz
      simp only [places.form_loop0_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
      exact spec_bind (add_ok _ _ (by omega)) fun k hk => spec_bind (Planes.plane_mut_spec _ _ _ hz k (by dsimp only; omega))
        fun ⟨u, back⟩ ⟨hu, hb⟩ => spec_bind (Planes.plane_spec _ _ _ hx c (hw ▸ hc)) fun a ha => spec_bind (Planes.plane_spec _ _ _ hy d (hw ▸ hd))
        fun b hb' => spec_bind (add_product_plane _ u a b hu ha hb') fun r hr =>
        (spec_ok _).2 ⟨_, rfl, by simpa only [sum_range_succ, hk, add_assoc] using bump (hb _ _ hr)⟩
    · rintro it it' z nx hz
      simp only [places.form_loop0_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, by simpa only [sum_range_succ, hw, add_assoc] using hz⟩
  · rintro it it' z nx hz
    simp only [places.form_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa only [hw, longAt] using hz⟩
theorem form_spec (ne : ρ ≠ .Huge) (d : Slice base.Data) (x : List Vector) (f : Form) (count : Usize) (hd : AreData d.val x)
    (h : Feeds ρ x f count.val) : places.form H d f count ⦃ r => Holds ρ r (form ρ x f count.val) ⦄ := by
  have L := K.toLaws
  have := coords_le ρ
  obtain ⟨ps, lin, _ | st⟩ := f
  swap
  · obtain ⟨hc, p1, p2, dv, a, b, ha, hb, fit, pos⟩ := h
    exact star_spec H ne d x st count hd hc p1 p2 dv ha hb fit pos
  obtain ⟨hc, h⟩ := h
  simp only [formWires, Option.toList_none, List.flatMap_nil, List.append_nil, List.mem_append, List.mem_flatMap] at h
  unfold places.form form
  simp only [L.ring, bind_tc_ok]
  refine spec_bind (Ring.planes_spec ρ) fun w hw => ?_
  obtain ⟨u, v, eu, ev, hv⟩ := long_planes w hw
  simp only [eu, ev, bind_tc_ok]
  refine spec_bind (Planes.new_spec _ _ _ (by omega) hc) fun long hl => ?_
  rw [hv] at hl
  let G (l : List (Wire × Wire)) : Grid := ⟨2 * coords ρ - 1, count.val, fun k j =>
    (l.map fun y => longAt ρ ((wireAt x y.1).val · j) ((wireAt x y.2).val · j) k).sum⟩
  refine spec_bind (Pₘ := fun r => Holds ρ r (G ps.val)) ?_ fun r hr => spec_bind (points.lower_spec _ _ _ hr rfl) fun o ho => ?_
  · unfold places.form_loop0
    refine index_loop _ (fun m (z : Planes Self (UScalar ty)) => Holds ρ z (G (ps.val.take m))) _ _ _ _ (by simp) hl ?_ ?_
    · rintro i it it' z hi nx hz
      have hi : i.val < ps.val.length := by simpa using hi
      obtain ⟨e1, X, i1, s1, hX⟩ := wire_ok H hd (h ps.val[i.val].1 (.inl ⟨_, List.getElem_mem hi, by simp⟩))
      obtain ⟨e2, Y, i2, s2, hY⟩ := wire_ok H hd (h ps.val[i.val].2 (.inl ⟨_, List.getElem_mem hi, by simp⟩))
      simp only [places.form_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair, Build.idx _ _ hi, Build.unc, i1, s1, i2, s2]
      exact spec_bind (form_pair H hw hz hX hY) fun r hr => (spec_ok _).2 ⟨_, rfl, by
        simpa only [G, List.take_succ_eq_append_getElem hi, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] using hr⟩
    · rintro it it' z nx hz
      simp only [places.form_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, by simpa using hz⟩
  simp only [G, lower_eq, lowered_list, lowered_long, ← point_zero] at ho
  cases lin with
  | none => exact (spec_ok _).2 ho
  | some l =>
    have hl := h l (.inr (by simp))
    obtain ⟨e1, X, i1, s1, hX⟩ := wire_ok H hd hl
    simp only [i1, s1, bind_tc_ok]
    exact Calls.Planes.add_scaled_spec _ _ _ ho _ _ hX _ _ (one_scalar ρ) rfl le_rfl

end Refine.LargeEngine.Proof.Places
