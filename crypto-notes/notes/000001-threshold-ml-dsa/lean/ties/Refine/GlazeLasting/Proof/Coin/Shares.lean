import Refine.GlazeLasting.Proof.Coin.Formulas
/-! # Cells of width one, rows of cells, and the spare sums -/
noncomputable section
namespace Refine.GlazeLasting.Coin
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting
open Glaze (F)
open MoulinUnaided (Word)
open MoulinUnaided.Wire (Holding)

theorem vec_setSlice {α : Type} (v : alloc.vec.Vec α) (i s) : (v.setSlice! i s).val = v.val.setSlice! i s := Slice.setSlice!_val ..
/-- A value as a cell of width one. -/
def flat : F →ₗ[F] (ℕ → F) := LinearMap.pi fun _ => LinearMap.id
@[simp] theorem flat_apply (x : F) (j) : flat x j = x := rfl
theorem join_flat (A) (a c : ℕ → F) : join A (flat ∘ a) (flat ∘ c) = flat ∘ join A a c := by funext i; unfold join; dsimp; split <;> rfl
theorem Has.one {l n f} (h : Has l n f) : Grid l 1 n (flat ∘ f) := ⟨by simp [h.1], fun i hi j hj => by
  obtain rfl : j = 0 := by omega
  simpa using h.2 i hi⟩
theorem Grid.one {l n f} (h : Grid l 1 n (flat ∘ f)) : Has l n f := ⟨by simp [h.1], fun i hi => by simpa using h.2 i hi 0 (by omega)⟩
theorem rows_get (n w : ℕ) (g : ℕ → ℕ → F) : ((List.range n).flatMap fun k => (List.range w).map (g k)) = (List.range (n * w)).map fun x => g (x / w) (x % w) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, ih, Nat.succ_mul, List.range_add, List.map_append, List.flatMap_singleton, List.map_map]
    congr 1
    refine List.map_congr_left fun j hj => ?_
    have hj := List.mem_range.1 hj
    simp only [Function.comp]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.add_mul_mod_self_right, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj, Nat.zero_add]
theorem join_rows (A) (a c : ℕ → F) : (List.range A).map a ++ (List.range 55).map c = (List.range (A + 55)).map (join A a c) := by
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  · exact List.map_congr_left fun i hi => (join_atom a c (List.mem_range.1 hi)).symm
  · exact List.map_congr_left fun i _ => (join_cell A i a c).symm
theorem Grid.holding {l w n g} (h : Grid l w n g) : Holding l ((List.range n).flatMap fun k => (List.range w).map (g k)) := by
  rw [rows_get]; exact h.has.holding_map
theorem Grid.of_holding {l w n g} (h : Holding l ((List.range n).flatMap fun k => (List.range w).map (g k))) : Grid l w n g := by
  rw [rows_get] at h
  have := Has.of h
  simp only [List.length_map, List.length_range] at this
  refine (Grid.of this).congr fun i hi j hj => ?_
  rw [getElem!_pos _ _ (by simpa using cell_lt hi hj), List.getElem_map, List.getElem_range,
    Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.add_mul_mod_self_right, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj, Nat.zero_add]

theorem spare_sums_spec {l L} (h : LayoutIs l L) {slots squares : Slice U64} {a b : List F} (ha : Holding slots.val a) (hb : Holding squares.val b)
    (ha' : L.used ≤ a.length) (hb' : L.used ≤ b.length) : program.spare_sums l slots squares ⦃ v => Has v.val (5 * L.groups) fun x =>
      ∑ i ∈ Finset.range L.squares, L.weight i * b[L.spare (x / 5) (x % 5) i]! - a[L.spare (x / 5) (x % 5) L.squares]! ⦄ := by
  unfold program.spare_sums program.spare_sums_loop0
  have := lanes_val; have := h.groups; have := h.fits.2.2.2.1; have := h.fits.used_le
  have A := Has.of ha; have B := Has.of hb; have := A.1; have := B.1
  step as ⟨n, hn⟩; step with zeros_spec as ⟨z, hz⟩
  have hn : n.val = 5 * L.groups := by simp_all
  rw [hn] at hz
  simp only [secret_new, secret_deref, bind_tc_ok]
  generalize hf : (fun x => ∑ i ∈ Finset.range L.squares, L.weight i * b[L.spare (x / 5) (x % 5) i]! - a[L.spare (x / 5) (x % 5) L.squares]!) = f
  refine index_loop _ (fun k (y : alloc.vec.Vec U64) => Has y.val (5 * L.groups) fun x => if x < k then f x else 0) _ _ _ _ (by simp) (hz.congr (by simp)) ?_ ?_
  · intro x it it' y hx e hy
    have hx : x.val < 5 * L.groups := by simpa [hz.1] using hx
    have := hy.1
    simp only [program.spare_sums_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, secret_deref_mut]
    step as ⟨g, hg⟩; step as ⟨c, hc⟩
    have hg : g.val = x.val / 5 := by simp_all
    have hc : c.val = x.val % 5 := by simp_all
    have lt := fun i (hi : i ≤ L.squares) => Layout.spare_lt (show g.val < L.groups by omega) (show c.val < 5 by omega) hi
    step with spare_plain_spec h g c (by omega) (by omega) as ⟨p, hp⟩
    have := lt _ le_rfl
    step as ⟨u, hu⟩
    step with MoulinUnaided.fp_neg (hu ▸ A.get (i := p.val) (by omega)) as ⟨m, hm⟩
    step as ⟨_, back, _, hback⟩; step with squares_spec h as ⟨s, hs⟩
    unfold program.spare_sums_loop0_loop0
    refine spec_bind (index_loop _ (fun k (y : alloc.vec.Vec U64) => Has y.val (5 * L.groups) (Function.update (fun j => if j < x.val then f j else 0) x.val
      (∑ i ∈ Finset.range k, L.weight i * b[L.spare g.val c.val i]! - a[p.val]!))) (fun y => Has y.val (5 * L.groups) fun j => if j < x.val + 1 then f j else 0)
      _ _ _ (by simp) ?_ ?_ ?_) fun y' hy' => (spec_ok _).2 ⟨y', rfl, hy'⟩
    · rw [hback, alloc.vec.Vec.set_val_eq]; simpa using hy.set x.val hm
    · intro i it it' y hi e hy
      have := hy.1; have := lt i.val (by omega)
      simp only [program.spare_sums_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, secret_deref, secret_deref_mut]
      step as ⟨u, hu⟩; step with weight_spec h as ⟨v, hv⟩; step with spare_spec h g c i (by omega) as ⟨q, hq⟩
      step as ⟨r, hr⟩
      step with MoulinUnaided.fp_mul hv (hr ▸ B.get (i := q.val) (by omega)) as ⟨r1, h1⟩
      step with MoulinUnaided.fp_add (hu ▸ hy.get (i := x.val) (by omega)) h1 as ⟨r2, h2⟩
      step as ⟨_, back, _, hback⟩
      refine ⟨_, rfl, ?_⟩
      rw [hback, alloc.vec.Vec.set_val_eq]
      have := hy.set x.val h2
      rw [Function.update_idem, Function.update_self, hq] at this
      exact this.congr fun j _ => by rw [Finset.sum_range_succ]; congr 1; ring
    · intro it it' y e hy
      simp only [program.spare_sums_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
      refine ⟨_, rfl, hy.congr fun j _ => ?_⟩
      by_cases q : j = x.val
      · rw [q, Function.update_self, if_pos (by omega), ← hf, hs, hp, hg, hc]
      · rw [Function.update_of_ne q]; split <;> split <;> first | rfl | omega
  · intro it it' y e hy
    simp only [program.spare_sums_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, hy.congr fun j hj => if_pos (by simpa [hz.1] using hj)⟩

end Refine.GlazeLasting.Coin
