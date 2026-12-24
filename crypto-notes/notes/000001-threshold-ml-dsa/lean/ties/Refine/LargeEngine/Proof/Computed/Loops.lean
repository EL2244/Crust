import Refine.LargeEngine.Proof.Computed.Kit
/-! Sums, joins and picks. -/
noncomputable section
namespace Refine.LargeEngine.Proof.Places
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.program (Plan Step To Form Star Op Wire)
open large_engine.places (Stage)
open Refine.LargeEngine.Calls Refine.LargeEngine.Proof.Supply
variable {Self : Type} {ty : UScalarTy} {ρ : Ring}
variable (H : base.Held Self (UScalar ty)) [K : HeldLaws H ρ] {d : Slice base.Data} {x : List Vector} (hd : AreData d.val x)
include K hd

theorem sum_loop (ne : ρ ≠ .Huge) (l : alloc.vec.Vec (Wire × U64)) {n : ℕ} (hl : ∀ y ∈ l.val, StandsAt x y.1.val ρ n ∧ Factor ρ y.2)
    {out : Planes Self (UScalar ty)} {G : ℕ → ℕ → ℤ} (ho : Holds ρ out ⟨coords ρ, n, G⟩) :
    places.derive_on_loop0 H ⟨0#usize, l.len⟩ d l out ⦃ r =>
      Holds ρ r ⟨coords ρ, n, fun c k => G c k + (l.val.map fun y => y.2.val * (wireAt x y.1).val c k).sum⟩ ⦄ := by
  have L := K.toLaws
  unfold places.derive_on_loop0
  refine index_loop _ (fun m (z : Planes Self (UScalar ty)) => Holds ρ z ⟨coords ρ, n, fun c k =>
    G c k + ((l.val.take m).map fun y => y.2.val * (wireAt x y.1).val c k).sum⟩) _ _ _ _ (by simp) (by simpa using ho) ?_ ?_
  · rintro i it it' z hi nx hz
    have hi : i.val < l.val.length := by simpa using hi
    obtain ⟨h1, h2⟩ := hl _ (List.getElem_mem hi)
    obtain ⟨e, X, i1, s1, hX⟩ := wire_ok H hd h1
    simp only [places.derive_on_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair, Build.idx _ _ hi, Build.unc, i1, s1]
    refine spec_bind (L.of _ h2) fun a ha => spec_bind (Calls.Planes.add_scaled_spec _ _ _ hz _ _ hX _ _ ha rfl le_rfl) fun r hr =>
      (spec_ok _).2 ⟨_, rfl, holds_eq hr rfl rfl fun c _ k _ => ?_⟩
    simp only [addScaled_val, scalar_of_ne ne, List.take_succ_eq_append_getElem hi, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, add_assoc]
  · rintro it it' z nx hz
    simp only [places.derive_on_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hz⟩
omit K hd in
theorem join_shape (P : Plan) (l : List Wire) (g : Grid) (a : ℕ) :
    let y := l.foldl (init := (g, a)) fun y w => (y.1.addAt y.2 (wireAt x w), y.2 + countAt P w)
    y.1.planes = g.planes ∧ y.1.count = g.count ∧ y.2 = a + (l.map (countAt P)).sum := by
  induction l generalizing g a with
  | nil => simp
  | cons w l ih => simpa [add_assoc] using ih (g.addAt a (wireAt x w)) (a + countAt P w)
theorem join_loop (P : Plan) (l : alloc.vec.Vec Wire) (hl : ∀ w ∈ l.val, w.val < P.nodes.val.length ∧ StandsAt x w.val ρ (countAt P w))
    {out : Planes Self (UScalar ty)} {g : Grid} (ho : Holds ρ out g) (hp : g.planes = coords ρ) (hc : (l.val.map (countAt P)).sum ≤ g.count) :
    places.derive_on_loop1 H ⟨0#usize, l.len⟩ P.nodes d l out 0#usize ⦃ r =>
      Holds ρ r (l.val.foldl (init := (g, 0)) fun y w => (y.1.addAt y.2 (wireAt x w), y.2 + countAt P w)).1 ⦄ := by
  have L := K.toLaws
  have := ho.caps.2
  unfold places.derive_on_loop1
  refine index_loop _ (fun m (z : Planes Self (UScalar ty) × Usize) =>
    let y := (l.val.take m).foldl (init := (g, 0)) fun y w => (y.1.addAt y.2 (wireAt x w), y.2 + countAt P w)
    Holds ρ z.1 y.1 ∧ z.2.val = y.2) _ _ _ _ (by simp) ⟨ho, rfl⟩ ?_ ?_
  · rintro i it it' ⟨z, a⟩ hi nx ⟨hz, ha⟩
    have hi : i.val < l.val.length := by simpa using hi
    obtain ⟨h1, h2⟩ := hl _ (List.getElem_mem hi)
    obtain ⟨e, X, i1, s1, hX⟩ := wire_ok H hd h2
    obtain ⟨-, wp, wc⟩ := h2.wire
    obtain ⟨k1, k2, k3⟩ := join_shape (x := x) P (l.val.take i.val) g 0
    have up := (((List.take_sublist (i.val + 1) l.val).map (countAt P)).sum_le_sum fun _ _ => Nat.zero_le _).trans hc
    simp only [List.take_succ_eq_append_getElem hi, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      List.foldl_append, List.foldl_cons, List.foldl_nil] at up ⊢
    dsimp only at hz ha
    rw [← wp, ← wc] at hX
    simp only [places.derive_on_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair, Build.idx _ _ hi, i1, s1, node_ok P _ h1]
    refine spec_bind (Planes.add_at_spec _ _ _ hz _ _ hX a (by rw [k1, hp]; exact wp.ge) (by rw [k2, ha, k3]; dsimp only; omega)) fun r hr =>
      spec_bind (add_ok _ _ (by change a.val + countAt P _ < _; omega)) fun b hb => (spec_ok _).2 ⟨_, rfl, ha ▸ hr, by rw [hb, ha]; rfl⟩
  · rintro it it' ⟨z, a⟩ nx hz
    simp only [places.derive_on_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hz.1⟩
omit hd in
theorem pick_loop (ne : ρ ≠ .Huge) (l : alloc.vec.Vec (Usize × Bool)) (n count : Usize) {X out : Planes Self (UScalar ty)} {a : ℕ}
    {A : ℕ → ℕ → ℤ} (hX : Holds ρ X ⟨coords ρ, a, A⟩) (ho : Holds ρ out (.zero (coords ρ) count.val)) (hn : n.val = coords ρ * count.val)
    (len : l.val.length = count.val) (hl : ∀ y ∈ l.val, y.1.val < a) : places.derive_on_loop2 H ⟨0#usize, n⟩ count l X out ⦃ r =>
      Holds ρ r ⟨coords ρ, count.val, fun c k => let y := l.val.getD k (0#usize, false); (if y.2 then -1 else 1) * A c y.1.val⟩ ⦄ := by
  have L := K.toLaws
  unfold places.derive_on_loop2
  generalize hF : (fun c k => let y := l.val.getD k (0#usize, false); (if y.2 then -1 else 1) * A c y.1.val : ℕ → ℕ → ℤ) = F
  refine index_loop _ (fun m (z : Planes Self (UScalar ty)) => Holds ρ z ⟨coords ρ, count.val, fun c k =>
    if c * count.val + k < m then F c k else 0⟩) _ _ _ _ (by simp) (holds_eq ho rfl rfl (by simp)) ?_ ?_
  · rintro i it it' z hi nx hz
    have pos : 0 < count.val := Nat.pos_of_ne_zero fun e => by simp [hn, e] at hi
    obtain ⟨c, ec, hc⟩ := spec_imp_exists (div_ok i count pos)
    obtain ⟨k, ek, hk⟩ := spec_imp_exists (rem_ok i count pos)
    have c1 : c.val < coords ρ := hc ▸ Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
    have k1 : k.val < count.val := hk ▸ Nat.mod_lt _ pos
    have k2 : k.val < l.val.length := by omega
    have ei : c.val * count.val + k.val = i.val := by rw [hc, hk, Nat.div_add_mod']
    have fin (u : Slice (UScalar ty)) (back : Slice (UScalar ty) → Planes Self (UScalar ty)) (v : U64) (hv : Word ρ v (F c.val k.val))
        (hu : Plane ρ count.val u.val fun j => if c.val * count.val + j < i.val then F c.val j else 0)
        (hb : ∀ y f, Plane ρ count.val y.val f → Holds ρ (back y) ((⟨coords ρ, count.val, fun c k =>
          if c * count.val + k < i.val then F c k else 0⟩ : Grid).setPlane c.val f)) : H.BaseInst.put u k v ⦃ r =>
          Holds ρ (back r) ⟨coords ρ, count.val, fun c k => if c * count.val + k < i.val + 1 then F c k else 0⟩ ⦄ :=
      spec_mono (put_plane _ u k hu k1 hv) fun r hr => holds_eq (bump (hb _ _ hr)) rfl rfl fun c' _ j hj => by
        have hj : j < count.val := hj
        by_cases e : c' * count.val + j = i.val
        · obtain rfl : c' = c.val := by rw [hc, ← e, block_div _ hj]
          obtain rfl : j = k.val := by omega
          simp [e]
        · have : ¬ (c' = c.val ∧ j = k.val) := fun h => e (by rw [h.1, h.2, ei])
          dsimp only
          split_ifs <;> first | omega | simp
    simp only [places.derive_on_loop2.body, nx, bind_tc_ok, Std.uncurry_apply_pair, ec, ek, Build.idx _ _ k2, Build.unc]
    refine spec_bind (Planes.plane_spec _ _ _ hX c c1) fun s hs => spec_bind (get_plane _ ne s _ hs (hl _ (List.getElem_mem k2))) fun v hv =>
      spec_bind (Planes.plane_mut_spec _ _ _ hz c c1) fun ⟨u, back⟩ ⟨hu, hb⟩ => ?_
    have e : F c.val k.val = (if l.val[k.val].2 then -1 else 1) * A c.val l.val[k.val].1.val := by
      simp only [← hF, List.getD_eq_getElem _ _ k2]
    split
    · rename_i t
      exact spec_bind (neg_word _ ne hv) fun v' hv' => spec_bind (fin u back v' (by simpa [e, t] using hv') hu hb) fun r hr =>
        (spec_ok _).2 ⟨_, rfl, hr⟩
    · rename_i t
      exact spec_bind (fin u back v (by simpa [e, t] using hv) hu hb) fun r hr => (spec_ok _).2 ⟨_, rfl, hr⟩
  · rintro it it' z nx hz
    simp only [places.derive_on_loop2.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, holds_eq hz rfl rfl fun c hc k hk => if_pos (hn ▸ index_lt hc hk)⟩

end Refine.LargeEngine.Proof.Places
