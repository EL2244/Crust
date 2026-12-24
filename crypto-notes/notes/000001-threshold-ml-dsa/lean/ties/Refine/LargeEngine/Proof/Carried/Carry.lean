import Refine.LargeEngine.Proof.Carried.Image
/-! Values between a place and its new wires. -/
noncomputable section
namespace Refine.LargeEngine.Proof.Places
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.program (Plan Step To Form Star Op Wire)
open large_engine.places (Stage)
open Refine.LargeEngine.Calls Refine.LargeEngine.Proof.Supply
variable {Self : Type} {ty : UScalarTy} {ρ : Ring}

theorem sum_run (f : ℕ → ℤ) (plane a n c j : ℕ) : (∑ i ∈ range n, if (plane, a + i) = (c, j) then f i else 0) =
    if c = plane ∧ a ≤ j ∧ j < a + n then f (j - a) else 0 := by
  split
  · rename_i h
    rw [sum_eq_single (j - a) (fun i _ ne => if_neg (by simp; omega)) (fun e => absurd (mem_range.2 (by omega)) e), if_pos (by simp; omega)]
  · rename_i h
    exact sum_eq_zero fun i hi => if_neg (by have := mem_range.1 hi; simp; omega)
theorem first_spec [Fact Words64] (aimAt : To) (w count v : Usize) (hw : w.val = lanes ρ) (hc : count.val < 2 ^ 44) (hv : v.val < 2 ^ 16) :
    places.first aimAt w count v ⦃ a b => b.val < 2 ^ 60 ∧
      ∀ i, spot ρ aimAt count.val v.val i = if aimAt = .Rows then (i % 4, (b.val + i) / 4) else (a.val, b.val + i) ⦄ := by
  have pos : 0 < lanes ρ := by cases ρ <;> simp [lanes]
  have m (a : ℕ) (h : a ≤ v.val) : a * count.val < 2 ^ 60 := (Nat.mul_lt_mul'' (show a < 2 ^ 16 by omega) hc).trans_eq (by norm_num)
  have := m _ le_rfl
  have := m _ (Nat.div_le_self v.val (lanes ρ))
  simp only [places.first, Build.toEq, bind_tc_ok, decide_eq_true_eq]
  split
  · subst_vars
    exact spec_bind (rem_ok _ _ (by omega)) fun a ha => spec_bind (div_ok _ _ (by omega)) fun b hb =>
      spec_bind (mul_ok _ _ (by rw [hb, hw]; omega)) fun c hc => (spec_ok _).2 ⟨by rw [hc, hb, hw]; omega, fun i => by simp [spot, *]⟩
  · rename_i ne
    exact spec_bind (mul_ok _ _ (by omega)) fun c hc => (spec_ok _).2 ⟨by omega, fun i => by cases aimAt <;> simp_all [spot]⟩

variable (B : base.Base Self (UScalar ty)) [L : Laws B ρ] (ne : ρ ≠ .Huge)
include L ne
theorem rows_in {y : Planes Self (UScalar ty)} {h : Grid} (hy : Holds ρ y h) (v : alloc.vec.Vec (UScalar ty)) (a n : Usize) {f : ℕ → ℤ}
    (hv : Plane ρ n.val v.val f) (ha : a.val < 2 ^ 60) (hn : n.val < 2 ^ 44) (fit : ∀ i < n.val, i % 4 < h.planes ∧ (a.val + i) / 4 < h.count) :
    places.to_wires_loop0_loop0 B ⟨0#usize, n⟩ y v a ⦃ r => Holds ρ r ⟨h.planes, h.count, fun c j =>
      h.val c j + ∑ i ∈ range n.val, if (i % 4, (a.val + i) / 4) = (c, j) then f i else 0⟩ ⦄ := by
  unfold places.to_wires_loop0_loop0
  refine index_loop _ (fun k (s : Planes Self (UScalar ty)) => Holds ρ s ⟨h.planes, h.count, fun c j =>
    h.val c j + ∑ i ∈ range k, if (i % 4, (a.val + i) / 4) = (c, j) then f i else 0⟩) _ _ _ _ (by simp) (holds_eq hy rfl rfl (by simp)) ?_ ?_
  · rintro t it it' s ht nx hs
    simp only [places.to_wires_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (rem_ok _ _ (by simp)) fun c hc => spec_bind (Planes.plane_mut_spec B _ _ hs c (hc ▸ (fit _ ht).1)) fun ⟨u, back⟩ ⟨hu, hb⟩ =>
      spec_bind (add_ok _ _ (by omega)) fun b eb => spec_bind (div_ok _ _ (by simp)) fun d ed =>
      spec_bind (get_plane B ne _ t (plane_deref v hv) ht) fun w hw => ?_
    simp only [UScalar.ofNatCore_val_eq, eb] at hc ed
    refine spec_bind (put_plane B u d hu (ed ▸ (fit _ ht).2) hw) fun r hr => (spec_ok _).2 ⟨_, rfl, holds_eq (hb _ _ hr) rfl rfl fun k _ j _ => ?_⟩
    simp only [setPlane_val, sum_range_succ, ← hc, ← ed, Prod.mk.injEq]
    by_cases e : k = c.val
    · simp [e, add_assoc, eq_comm]
    · simp [e, Ne.symm e]
  · rintro it it' s nx hs
    simp only [places.to_wires_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hs⟩
theorem to_wires_spec (aimAt : To) {x y : Planes Self (UScalar ty)} {g h : Grid} {a : U64} {s : ℤ} (hx : Holds ρ x g) (hy : Holds ρ y h)
    (ha : IsScalar ρ a s) (fit : ∀ v < g.planes, ∀ i < g.count, (spot ρ aimAt g.count v i).1 < h.planes ∧ (spot ρ aimAt g.count v i).2 < h.count)
    (pos : 1 ≤ g.count) : places.to_wires B aimAt x y a ⦃ r => Holds ρ r (toWires ρ aimAt g h s) ⦄ := by
  have := hx.caps
  have := hy.caps
  obtain ⟨p, n, G⟩ := g
  obtain rfl : x.planes.val = p := hx.planes
  obtain rfl : x.count.val = n := hx.count
  dsimp only at *
  unfold places.to_wires places.to_wires_loop0
  simp only [L.ring, bind_tc_ok]
  refine spec_bind (Ring.lanes_spec ρ) fun w hw => spec_bind (Planes.new_spec B _ _ (by simp) (by omega)) fun row hrow => ?_
  refine index_loop _ (fun k (z : Planes Self (UScalar ty) × Planes Self (UScalar ty)) => z.2.data.val.length = wordsFor ρ x.count.val ∧
    Holds ρ z.1 ⟨h.planes, h.count, fun c j => h.val c j + ∑ v ∈ range k, ∑ i ∈ range x.count.val,
      if spot ρ aimAt x.count.val v i = (c, j) then s * G v i else 0⟩) _ _ _ _ (by simp)
    ⟨by simpa using hrow.length, holds_eq hy rfl rfl (by simp)⟩ ?_ ?_
  · rintro v it it' ⟨z, row⟩ hv nx ⟨hl, hz⟩
    simp only [places.to_wires_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair, lift, alloc.vec.Vec.deref_mut, Build.toEq, decide_eq_true_eq]
    refine spec_bind (first_spec aimAt w _ v hw (by omega) (by omega)) fun ⟨c, b⟩ ⟨hb, sp⟩ => spec_bind L.zero fun t ht =>
      spec_bind (clear_plane B _ ht hl) fun u hu => spec_bind (Planes.plane_spec B x _ hx v hv) fun u1 h1 =>
      spec_bind (add_scaled_plane B u u1 hu h1 ha) fun u2 h2 => ?_
    have fit := fit v.val hv
    split
    · rename_i e
      simp only [sp, if_pos e] at fit
      refine spec_bind (rows_in B ne hz ⟨u2⟩ b _ h2 hb (by omega) fit) fun r hr => (spec_ok _).2 ⟨_, rfl, h2.length, holds_eq hr rfl rfl ?_⟩
      simp only [sum_range_succ, sp, if_pos e, add_assoc, zero_add, implies_true]
    · rename_i e
      simp only [sp, if_neg e] at fit
      have := (fit (x.count.val - 1) (by omega)).2
      refine spec_bind (Planes.plane_mut_spec B _ _ hz c (fit 0 pos).1) fun ⟨u3, back⟩ ⟨h3, hk⟩ =>
        spec_bind (add_lanes_plane B u3 _ b 0#usize x.count h3 (plane_deref ⟨u2⟩ h2) (by dsimp only; omega) (by simp) (by dsimp only; omega)
        (by omega)) fun r hr => (spec_ok _).2 ⟨_, rfl, h2.length, holds_eq (hk _ _ hr) rfl rfl fun k _ j _ => ?_⟩
      simp only [setPlane_val, sum_range_succ, sp, if_neg e, sum_run]
      by_cases e : k = c.val <;> simp [e, add_assoc]
  · rintro it it' ⟨z, row⟩ nx hs
    simp only [places.to_wires_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hs.2⟩
theorem rows_out {y : Planes Self (UScalar ty)} {h : Grid} (hy : Holds ρ y h) (v : alloc.vec.Vec (UScalar ty)) (a n : Usize)
    (hv : Plane ρ n.val v.val fun _ => 0) (ha : a.val < 2 ^ 60) (hn : n.val < 2 ^ 44)
    (fit : ∀ i < n.val, i % 4 < h.planes ∧ (a.val + i) / 4 < h.count) :
    places.from_wires_loop0_loop0 B ⟨0#usize, n⟩ y v a ⦃ r => Plane ρ n.val r.val fun i => h.val (i % 4) ((a.val + i) / 4) ⦄ := by
  unfold places.from_wires_loop0_loop0
  refine index_loop _ (fun k (s : alloc.vec.Vec (UScalar ty)) => Plane ρ n.val s.val fun i => if i < k then h.val (i % 4) ((a.val + i) / 4) else 0)
    _ _ _ _ (by simp) (plane_congr hv (by simp)) ?_ ?_
  · rintro t it it' s ht nx hs
    simp only [places.from_wires_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair, lift, alloc.vec.Vec.deref_mut]
    refine spec_bind (rem_ok _ _ (by simp)) fun c hc => spec_bind (Planes.plane_spec B _ _ hy c (hc ▸ (fit _ ht).1)) fun u hu =>
      spec_bind (add_ok _ _ (by omega)) fun b eb => spec_bind (div_ok _ _ (by simp)) fun d ed => ?_
    simp only [UScalar.ofNatCore_val_eq, eb] at hc ed
    refine spec_bind (get_plane B ne _ d hu (ed ▸ (fit _ ht).2)) fun w hw => spec_bind (put_plane B _ t hs ht hw) fun r hr =>
      (spec_ok _).2 ⟨_, rfl, plane_congr hr fun j _ => ?_⟩
    by_cases e : j = t.val
    · simp [e, hc, ed]
    · simp [e, show j < t.val + 1 ↔ j < t.val by omega]
  · rintro it it' s nx hs
    simp only [places.from_wires_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, plane_congr hs fun i hi => by rw [if_pos hi]⟩
theorem from_wires_spec (aimAt : To) {x y : Planes Self (UScalar ty)} {g h : Grid} {a : U64} {s : ℤ} (hx : Holds ρ x g) (hy : Holds ρ y h)
    (ha : IsScalar ρ a s) (fit : ∀ v < g.planes, ∀ i < g.count, (spot ρ aimAt g.count v i).1 < h.planes ∧ (spot ρ aimAt g.count v i).2 < h.count)
    (pos : 1 ≤ g.count) : places.from_wires B aimAt x y a ⦃ r => Holds ρ r (fromWires ρ aimAt g h s) ⦄ := by
  have := hx.caps
  have := hy.caps
  have ep := hx.planes
  have ec := hx.count
  unfold places.from_wires places.from_wires_loop0
  simp only [L.ring, bind_tc_ok]
  refine spec_bind (Ring.lanes_spec ρ) fun w hw => spec_bind (Planes.new_spec B _ _ (by simp) (by omega)) fun row hrow => ?_
  refine index_loop _ (fun k (z : Planes Self (UScalar ty) × Planes Self (UScalar ty)) => z.2.data.val.length = wordsFor ρ x.count.val ∧
    Holds ρ z.1 ⟨g.planes, g.count, fun c => if c < k then (fromWires ρ aimAt g h s).val c else g.val c⟩) _ _ _ _ (by simp)
    ⟨by simpa using hrow.length, holds_eq hx rfl rfl (by simp)⟩ ?_ ?_
  · rintro v it it' ⟨z, row⟩ hv nx ⟨hl, hz⟩
    simp only [places.from_wires_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair, lift, alloc.vec.Vec.deref_mut, Build.toEq, decide_eq_true_eq]
    refine spec_bind (first_spec aimAt w _ v hw (by omega) (by omega)) fun ⟨c, b⟩ ⟨hb, sp⟩ => spec_bind L.zero fun t ht =>
      spec_bind (clear_plane B _ ht hl) fun u hu => ?_
    have fit := fit v.val (by omega)
    rw [← ec] at fit
    have fin (o : alloc.vec.Vec (UScalar ty)) (ho : Plane ρ x.count.val o.val fun i =>
        h.val (spot ρ aimAt x.count.val v.val i).1 (spot ρ aimAt x.count.val v.val i).2) : (do
          let (s2, back) ← Planes.plane_mut B z v
          let s4 ← B.add_scaled s2 o.deref a
          ok (cont (it', back s4, ({ row with data := o } : Planes Self (UScalar ty)))) : Result (ControlFlow _ (Planes Self (UScalar ty))))
          ⦃ r => ∃ s', r = cont (it', s') ∧
          s'.2.data.val.length = wordsFor ρ x.count.val ∧
          Holds ρ s'.1 ⟨g.planes, g.count, fun c => if c < v.val + 1 then (fromWires ρ aimAt g h s).val c else g.val c⟩ ⦄ := by
      rw [ec] at ho
      exact spec_bind (Planes.plane_mut_spec B _ _ hz v (show _ < g.planes by omega)) fun ⟨u3, back⟩ ⟨h3, hk⟩ =>
        spec_bind (add_scaled_plane B u3 _ h3 (plane_deref o ho) ha) fun r hr => (spec_ok _).2 ⟨_, rfl, ec ▸ ho.length,
          plane_loop _ _ _ (hk _ _ (plane_congr hr fun i _ => by simp [fromWires]))⟩
    split
    · rename_i e
      simp only [sp, if_pos e] at fit fin
      exact spec_bind (rows_out B ne hy ⟨u⟩ b _ hu hb (by omega) fit) fin
    · rename_i e
      simp only [sp, if_neg e] at fit fin
      have := (fit (x.count.val - 1) (by omega)).2
      refine spec_bind (Planes.plane_spec B _ _ hy c (fit 0 (by omega)).1) fun u1 h1 =>
        spec_bind (add_lanes_plane B u _ 0#usize b x.count hu h1 (by simp) (by omega) (by omega) (by omega)) fun r hr =>
        fin ⟨r⟩ (plane_congr hr fun i hi => by simp [hi])
  · rintro it it' ⟨z, row⟩ nx hs
    simp only [places.from_wires_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, holds_eq hs.2 rfl rfl fun c hc i _ => by simp only [if_pos (ep ▸ hc : c < x.planes.val)]⟩
theorem carry_spec (aimAt : To) (x y : Planes Self (UScalar ty)) (g h : Grid) (a : U64) (s : ℤ) (into : Bool) (hx : Holds ρ x g)
    (hy : Holds ρ y h) (ha : IsScalar ρ a s)
    (fit : ∀ v < g.planes, ∀ i < g.count, (spot ρ aimAt g.count v i).1 < h.planes ∧ (spot ρ aimAt g.count v i).2 < h.count) (pos : 1 ≤ g.count) :
    places.carry B aimAt x y into a ⦃ x' y' => if into then x' = x ∧ Holds ρ y' (toWires ρ aimAt g h s) else
      y' = y ∧ Holds ρ x' (fromWires ρ aimAt g h s) ⦄ := by
  unfold places.carry
  cases into
  · exact spec_bind (from_wires_spec B ne aimAt hx hy ha fit pos) fun r hr => (spec_ok _).2 ⟨rfl, hr⟩
  · exact spec_bind (to_wires_spec B ne aimAt hx hy ha fit pos) fun r hr => (spec_ok _).2 ⟨rfl, hr⟩

end Refine.LargeEngine.Proof.Places
