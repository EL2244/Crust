import Refine.LargeEngine.Proof.Points.Single
import Refine.LargeEngine.Proof.Calls.Planes
/-! # Products of vectors of points -/
noncomputable section
namespace Refine.LargeEngine.Proof.Points
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Refine.SeedEngine Refine.SeedEngine.Proof
open large_engine.base (Ring Planes)
open Gr (aget)
variable {Self : Type} {ty : UScalarTy} {B : base.Base Self (UScalar ty)} {ρ : Ring}

theorem lanes_le (ρ : Ring) (n : ℕ) : n ≤ per ρ * wordsFor ρ n := by cases ρ <;> simp only [per, wordsFor] <;> omega
theorem lane_past {l : List (UScalar ty)} {i : ℕ} (h : per ρ * l.length ≤ i) : lane ρ l i = 0 := by
  have (j : ℕ) (hj : l.length ≤ j) : (nats l).getD j 0 = 0 := List.getD_eq_default _ _ (by simpa using hj)
  cases ρ <;> simp only [per] at h <;> simp only [lane]
  · rw [this _ (by omega)]; simp
  all_goals exact this _ (by omega)
theorem plane_became {n : ℕ} {l r : List (UScalar ty)} {f g : ℕ → ℤ} {F : ℕ → ZMod (size ρ)} (hl : Plane ρ n l f) (hb : Became ρ l r F)
    (inside : ∀ i < n, F i = g i) (outside : ∀ i, n ≤ i → F i = 0) : Plane ρ n r g := by
  refine ⟨hb.1.trans hl.length, hb.2.1, fun i hi => ?_, fun i hi => ?_⟩
  · rw [hb.2.2 i (hl.length ▸ hi.trans_le (lanes_le ρ n)), inside i hi]
  · by_cases c : i < per ρ * l.length
    · have := (hb.2.2 i c).trans (outside i hi)
      exact Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ _).1 this) (hb.2.1 i)
    · exact lane_past (by rw [hb.1]; omega)
theorem see_outside {n : ℕ} {l : List (UScalar ty)} {f : ℕ → ℤ} (hl : Plane ρ n l f) {i : ℕ} (h : n ≤ i) : see ρ l i = 0 := by
  rw [see, hl.outside i h, Nat.cast_zero]
theorem holds_congr {x : Planes Self (UScalar ty)} {p n : ℕ} {f g : ℕ → ℕ → ℤ} (h : Holds ρ x ⟨p, n, f⟩)
    (e : ∀ c < p, ∀ i < n, (f c i : ZMod (size ρ)) = g c i) : Holds ρ x ⟨p, n, g⟩ :=
  { h with plane := fun c hc => { h.plane c hc with inside := fun i hi => ((h.plane c hc).inside i hi).trans (e c hc i hi) } }

variable [L : Laws B ρ]
theorem lower_row {x out : Planes Self (UScalar ty)} {g : Grid} {G : ℕ → ℕ → ℤ} (hx : Holds ρ x g) (ho : Holds ρ out ⟨coords ρ, g.count, G⟩)
    (w k : Usize) (hw : w.val = coords ρ) (hk : k.val < g.planes) {a : Element} {f : ℕ → ℤ} (ha : IsRow ρ a.val f) :
    points.lower_loop0_loop0 B ⟨0#usize, w⟩ x.planes x.count x.data a out k ⦃ r =>
      Holds ρ r ⟨coords ρ, g.count, fun c i => G c i + f c * g.val k.val i⟩ ⦄ := by
  have le := coords_le ρ
  unfold points.lower_loop0_loop0
  refine index_loop _ (fun d s => Holds ρ s ⟨coords ρ, g.count, fun c i => G c i + if c < d then f c * g.val k.val i else 0⟩) _ _ _ _ (by simp)
    (holds_congr ho (by simp)) ?_ ?_
  · rintro c it it' s hc nx p
    have hf := row_eight.1 ha c.val (by omega)
    simp only [points.lower_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair, aget a c (show _ < 8 by omega)]
    split
    · refine spec_bind (Calls.Planes.plane_mut_spec B s _ p c (by show _ < coords ρ; omega)) ?_
      rintro ⟨u, back⟩ ⟨hu, hback⟩
      refine spec_bind (Calls.Planes.plane_spec B x g hx k hk) fun v hv =>
        spec_bind (L.add_scaled u v _ _ (hu.length.trans hv.length.symm).le hu.reduced hv.reduced hf) fun u1 h1 => (spec_ok _).2 ⟨_, rfl, ?_⟩
      refine holds_congr (hback u1 (fun i => G c.val i + f c.val * g.val k.val i) (plane_became hu h1 (fun i hi => ?_) fun i hi => ?_)) fun d _ i _ => ?_
      · rw [hu.inside i hi, hv.inside i hi]; simp
      · rw [see_outside hu hi, see_outside hv hi]; simp
      · by_cases e : d = c.val
        · simp [e]
        · simp only [Function.update_of_ne e, show d < c.val + 1 ↔ d < c.val by omega]
    · rename_i z
      have z := to_size ((zero_of_scalar hf (not_not.1 (mt (Roots.bne_val _ 0#u64).2 z))).trans Int.cast_zero.symm)
      refine (spec_ok _).2 ⟨_, rfl, holds_congr p fun d _ i _ => ?_⟩
      by_cases e : d = c.val
      · simp [e, z]
      · simp only [show d < c.val + 1 ↔ d < c.val by omega]
  · rintro it it' s nx p
    simp only [points.lower_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, holds_congr p fun c hc i _ => by rw [if_pos (by omega)]⟩
theorem lower_spec {x : Planes Self (UScalar ty)} {g : Grid} (hx : Holds ρ x g) (hg : g.planes = 2 * coords ρ - 1) :
    points.lower B x ⦃ r => Holds ρ r (lower ρ g) ⦄ := by
  obtain ⟨w, ew, hw⟩ := planes_ok ρ
  have le := coords_le ρ
  have pos := coords_pos ρ
  unfold points.lower points.lower_loop0
  simp only [L.ring, ew, bind_tc_ok]
  refine spec_bind (constant_row (scalar_one ρ)) fun a ha =>
    spec_bind (Calls.Planes.new_spec B w x.count (by omega) (hx.count ▸ hx.caps.2)) fun out ho => ?_
  rw [hw, hx.count] at ho
  step as ⟨i, hi⟩
  step as ⟨n, hn⟩
  refine index_loop _ (fun k (s : Element × Planes Self (UScalar ty)) => IsRow ρ s.1.val (powerAt k) ∧
    Holds ρ s.2 ⟨coords ρ, g.count, fun c i => ∑ j ∈ range k, powerAt j c * g.val j i⟩) _ _ _ _ (by simp) ⟨ha, ho⟩ ?_ ?_
  · rintro k it it' ⟨power, s⟩ hk nx ⟨p, p'⟩
    simp only [points.lower_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact spec_bind (lower_row hx p' w k hw (by omega) p) fun s1 h1 => spec_bind (double_power p fun _ => by omega) fun a1 h2 =>
      (spec_ok _).2 ⟨_, rfl, h2, by simpa only [sum_range_succ] using h1⟩
  · rintro it it' ⟨power, s⟩ nx ⟨-, p⟩
    simp only [points.lower_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, holds_congr p fun c hc i _ => ?_⟩
    rw [coord_sum, show n.val = 2 * coords ρ - 1 by omega, Int.cast_sum]
    refine sum_congr rfl fun j hj => ?_
    have hj := mem_range.1 hj
    rw [coord_scale, ← elem_powerAt j fun e => by subst e; rw [coords_Q] at hj; omega, coord_elem_mod _ hc, Int.cast_mul, mul_comm]

theorem product_row {x y long : Planes Self (UScalar ty)} {g₁ g₂ : Grid} {G : ℕ → ℕ → ℤ} (hx : Holds ρ x g₁) (hy : Holds ρ y g₂)
    (p₁ : g₁.planes = coords ρ) (p₂ : g₂.planes = coords ρ) (e : g₂.count = g₁.count) (ho : Holds ρ long ⟨2 * coords ρ - 1, g₁.count, G⟩)
    (w c : Usize) (hw : w.val = coords ρ) (hc : c.val < coords ρ) :
    points.add_product_loop0_loop0 B ⟨0#usize, w⟩ x.planes x.count x.data y long c ⦃ r => Holds ρ r ⟨2 * coords ρ - 1, g₁.count,
      fun k i => G k i + ∑ d ∈ range (coords ρ), if k = c.val + d then g₁.val c.val i * g₂.val d i else 0⟩ ⦄ := by
  have le := coords_le ρ
  unfold points.add_product_loop0_loop0
  refine index_loop _ (fun n s => Holds ρ s ⟨2 * coords ρ - 1, g₁.count,
    fun k i => G k i + ∑ d ∈ range n, if k = c.val + d then g₁.val c.val i * g₂.val d i else 0⟩) _ _ _ _ (by simp) (holds_congr ho (by simp)) ?_ ?_
  · rintro d it it' s hd nx p
    simp only [points.add_product_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (Usize.add_spec (by have := @usize_big; omega)) fun k hk =>
      spec_bind (Calls.Planes.plane_mut_spec B s _ p k (by show _ < 2 * coords ρ - 1; omega)) ?_
    rintro ⟨u, back⟩ ⟨hu, hback⟩
    refine spec_bind (Calls.Planes.plane_spec B x g₁ hx c (by omega)) fun v hv => spec_bind (Calls.Planes.plane_spec B y g₂ hy d (by omega)) fun v' hv' => ?_
    rw [e] at hv'
    refine spec_bind (L.add_product u v v' (hu.length.trans hv.length.symm).le (hu.length.trans hv'.length.symm).le hu.reduced hv.reduced hv'.reduced)
      fun u1 h1 => (spec_ok _).2 ⟨_, rfl, ?_⟩
    refine holds_congr (hback u1 (fun i => (G k.val i + ∑ j ∈ range d.val, if k.val = c.val + j then g₁.val c.val i * g₂.val j i else 0) +
      g₁.val c.val i * g₂.val d.val i) (plane_became hu h1 (fun i hi => ?_) fun i hi => ?_)) fun j _ i _ => ?_
    · simp only [hu.inside i hi, hv.inside i hi, hv'.inside i hi, Int.cast_add, Int.cast_mul]
    · rw [see_outside hu hi, see_outside hv hi]; simp
    · rw [sum_range_succ, ← hk]
      by_cases t : j = k.val
      · rw [t, Function.update_self, if_pos rfl, add_assoc]
      · rw [Function.update_of_ne t, if_neg t, add_zero]
  · rintro it it' s nx p
    simp only [points.add_product_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hw ▸ p⟩
omit L in
theorem long_product (f g : ℕ → ℤ) : ∑ k ∈ range (2 * coords ρ - 1),
    ((∑ c ∈ range (coords ρ), ∑ d ∈ range (coords ρ), if k = c + d then f c * g d else 0 : ℤ) : Pt ρ) * zed ρ ^ k = elem ρ f * elem ρ g := by
  simp only [Int.cast_sum, sum_mul]
  rw [elem, elem, sum_mul_sum, sum_comm]
  refine sum_congr rfl fun c hc => ?_
  rw [sum_comm]
  refine sum_congr rfl fun d hd => ?_
  have := mem_range.1 hc
  have := mem_range.1 hd
  rw [sum_eq_single (c + d) (fun k _ ne => by simp [ne]) fun h => absurd (mem_range.2 (by omega)) h, if_pos rfl, pow_add]
  push_cast; ring
theorem add_product_spec {out x y : Planes Self (UScalar ty)} {g g₁ g₂ : Grid} (ho : Holds ρ out g) (hx : Holds ρ x g₁) (hy : Holds ρ y g₂)
    (p : g.planes = coords ρ) (p₁ : g₁.planes = coords ρ) (p₂ : g₂.planes = coords ρ) (c₁ : g₁.count = g.count) (c₂ : g₂.count = g.count) :
    points.add_product B out x y ⦃ r => Holds ρ r (g.addScaled (.ofPoints ρ g.count fun i => g₁.point ρ 0 i * g₂.point ρ 0 i) 1) ⦄ := by
  obtain ⟨w, ew, hw⟩ := planes_ok ρ
  have le := coords_le ρ
  have pos := coords_pos ρ
  unfold points.add_product points.add_product_loop0
  simp only [L.ring, ew, bind_tc_ok]
  step as ⟨i, hi⟩
  step as ⟨n, hn⟩
  refine spec_bind (Calls.Planes.new_spec B n x.count (by omega) (hx.count ▸ hx.caps.2)) fun long hl => ?_
  rw [show n.val = 2 * coords ρ - 1 by omega, hx.count] at hl
  refine spec_bind (index_loop _ (fun m s => Holds ρ s ⟨2 * coords ρ - 1, g₁.count,
      fun k i => ∑ c ∈ range m, ∑ d ∈ range (coords ρ), if k = c + d then g₁.val c i * g₂.val d i else 0⟩)
    (fun s => Holds ρ s ⟨2 * coords ρ - 1, g₁.count,
      fun k i => ∑ c ∈ range (coords ρ), ∑ d ∈ range (coords ρ), if k = c + d then g₁.val c i * g₂.val d i else 0⟩) _ _ _ (by simp) hl ?_ ?_)
    fun l1 h1 => spec_bind (lower_spec h1 rfl) fun l2 h2 => ?_
  · rintro c it it' s hc nx t
    simp only [points.add_product_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact spec_bind (product_row hx hy p₁ p₂ (c₂.trans c₁.symm) t w c hw (by omega)) fun s1 h1 =>
      (spec_ok _).2 ⟨_, rfl, by simpa only [sum_range_succ] using h1⟩
  · rintro it it' s nx t
    simp only [points.add_product_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [hw] at t⟩
  simp only [lower, long_product, c₁] at h2
  simp only [Grid.point, zero_mul, zero_add]
  exact Calls.Planes.add_scaled_spec B out g ho l2 _ h2 _ _ (scalar_one ρ) rfl p.le

end Refine.LargeEngine.Proof.Points
