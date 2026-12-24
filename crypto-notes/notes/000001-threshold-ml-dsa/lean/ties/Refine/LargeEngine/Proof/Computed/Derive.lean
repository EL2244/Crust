import Refine.LargeEngine.Proof.Computed.Loops
/-! Derived wires. -/
noncomputable section
namespace Refine.LargeEngine.Proof.Places
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.program (Plan Step To Form Star Op Wire)
open large_engine.places (Stage)
open Refine.LargeEngine.Calls Refine.LargeEngine.Proof.Supply
variable {Self : Type} {ty : UScalarTy} {ρ : Ring}
/-- The vectors before vector i stand. -/
def Ready (P : Plan) (x : List Vector) (i : ℕ) : Prop := ∀ w : Wire, Before P w i → StandsAt x w.val (nodeAt P w.val).ring (countAt P w)
theorem Ready.has {P : Plan} {x : List Vector} {i n : ℕ} {w : Wire} {s : program.Shape} (h : Ready P x i) (b : Before P w i) (k : Has P w ρ n s) :
    StandsAt x w.val ρ n := k.2.1 ▸ k.2.2.1 ▸ h w b
theorem not_huge {slots : ℕ} {s : program.Shape} (h : Admits slots ρ s ∨ s = .Level ∧ ρ ≠ .Bit ∧ ρ ≠ .Q) (l : Laned' s) : ρ ≠ .Huge := by
  rintro rfl
  rcases l with rfl | rfl <;> simp [Admits] at h
theorem derived_shape {P : Plan} {x : List Vector} {i : ℕ} (h : NodeOk P i) (hx : Ready P x i) (hd : Derived (nodeAt P i).op) :
    ∃ g, derived P x i = some ((nodeAt P i).ring, g) ∧ g.planes = coords (nodeAt P i).ring ∧ g.count = (nodeAt P i).count.val := by
  obtain ⟨-, -, -, h⟩ := h
  unfold derived
  generalize nodeAt P i = N at *
  obtain ⟨ρ, count, shape, op, ready⟩ := N
  cases op <;> first | exact hd.elim | dsimp only at h ⊢
  case Sum => exact ⟨_, rfl, rfl, rfl⟩
  case Pick => exact ⟨_, rfl, rfl, rfl⟩
  case Parity w =>
    obtain ⟨b, rfl, -, σ, e, k⟩ := h
    obtain ⟨-, p, c⟩ := (hx.has b k).wire
    exact ⟨_, rfl, by rcases e with rfl | rfl <;> exact p, c⟩
  case Cast w =>
    obtain ⟨b, -, σ, e, k⟩ := h
    obtain ⟨v, p, c⟩ := (hx.has b k).wire
    rw [v]
    cases ρ <;> cases e <;> exact ⟨_, rfl, p, c⟩
  case Part w a => exact ⟨_, rfl, (hx.has h.1 h.2.2).wire.2.1, rfl⟩
  case Join l => exact ⟨_, rfl, (join_shape ..).1, (join_shape ..).2.1⟩
theorem held (H : base.Held Self (UScalar ty)) [K : HeldLaws H ρ] {y : Planes Self (UScalar ty)} {g : Grid} (h : Holds ρ y g) :
    H.hold y ⦃ d => IsData d (some (ρ, g)) ⦄ := spec_mono (K.hold y) fun _ k => (k.2 g).2 h
theorem derive_on_spec (H : base.Held Self (UScalar ty)) [K : HeldLaws H ρ] (P : Plan) (hP : Formed P) {d : Slice base.Data} {x : List Vector}
    (hd : AreData d.val x) (i : Usize) (hi : i.val < P.nodes.val.length) (e : (nodeAt P i.val).ring = ρ) (hx : Ready P x i.val) :
    places.derive_on H P d i ⦃ r => IsData r (derived P x i.val) ⦄ := by
  have L := K.toLaws
  have le := coords_le ρ
  have pos := coords_pos ρ
  have mass := hP.mass
  have c := Build.count_le P i.val
  obtain ⟨-, -, adm, h⟩ := hP.nodes i.val hi
  unfold places.derive_on derived
  simp only [node_ok P i hi, L.ring, bind_tc_ok]
  refine spec_bind (Ring.planes_spec ρ) fun w hw => ?_
  generalize nodeAt P i.val = N at *
  obtain ⟨σ, count, shape, op, ready⟩ := N
  obtain rfl : ρ = σ := e.symm
  cases op <;> dsimp only at h adm c ⊢
  case Sum l a =>
    have ne := not_huge adm h.2.1
    refine spec_bind (Planes.new_spec _ _ _ (by omega) (by omega)) fun out ho => spec_bind (Planes.plane_mut_spec _ _ _ ho 0#usize (by simpa [hw]))
      fun ⟨u, back⟩ ⟨hu, hb⟩ => spec_bind (L.of a h.2.2.1) fun s hs => spec_bind (L.fill u count s _ hu.length hs) fun v hv =>
      spec_bind (sum_loop H hd ne l (G := fun c _ => if c = 0 then a.val else 0) (fun y hy => ?_) (holds_eq (hb _ _ hv) hw.symm rfl fun c _ k _ => ?_))
      fun r hr => held H hr
    · obtain ⟨b, f, s, -, -, k⟩ := h.2.2.2 y hy
      exact ⟨hx.has b k, f⟩
    · rw [setPlane_val]
      split <;> simp_all [scalar_of_ne ne]
  case Parity v =>
    obtain ⟨b, rfl, -, σ, e, k⟩ := h
    have s := hx.has b k
    obtain ⟨-, p, c⟩ := s.wire
    simp only [node_ok P v k.1, bind_tc_ok, k.2.1]
    rcases e with rfl | rfl
    · obtain ⟨e, X, i1, s1, hX⟩ := wire_ok onSmall hd s
      simp only [i1, s1, bind_tc_ok]
      exact spec_bind (parity_spec _ _ _ hX) fun r hr => (spec_ok _).2 (holds_eq hr p c fun _ _ _ _ => rfl)
    · obtain ⟨e, X, i1, s1, hX⟩ := wire_ok onWide hd s
      simp only [i1, s1, bind_tc_ok]
      exact spec_bind (parity_spec _ _ _ hX) fun r hr => (spec_ok _).2 (holds_eq hr p c fun _ _ _ _ => rfl)
  case Cast v =>
    obtain ⟨b, -, σ, -, k⟩ := h
    have lt : v.val < d.val.length := hd.length_eq ▸ (hx.has b k).lt
    simp only [Build.sidx d v lt, bind_tc_ok]
    exact image_spec _ _ (data_at hd lt)
  case Part v a =>
    have s := hx.has h.1 h.2.2
    obtain ⟨e, X, i1, s1, hX⟩ := wire_ok H hd s
    simp only [i1, s1, bind_tc_ok]
    exact spec_bind (Planes.part_spec _ _ _ hX a count h.2.1) fun r hr => held H (holds_eq hr s.wire.2.1 rfl fun _ _ _ _ => rfl)
  case Join l =>
    refine spec_bind (Planes.new_spec _ _ _ (by omega) (by omega)) fun out ho => ?_
    rw [hw] at ho
    exact spec_bind (join_loop H hd P l (fun v hv => ⟨(h.2.2 v hv).2.1, hx.has (h.2.2 v hv).1 (h.2.2 v hv).2⟩) ho rfl h.2.1.ge) fun r hr => held H hr
  case Pick v l =>
    obtain ⟨e, X, i1, s1, hX⟩ := wire_ok H hd (hx.has h.1 h.2.2.1)
    have := Nat.mul_le_mul_right count.val (show w.val ≤ 8 by omega)
    simp only [i1, s1, bind_tc_ok]
    refine spec_bind (Planes.new_spec _ _ _ (by omega) (by omega)) fun out ho => spec_bind (mul_ok _ _ (by omega)) fun n hn => ?_
    rw [hw] at ho hn
    exact spec_bind (pick_loop H (not_huge adm h.2.1) l n count hX ho hn h.2.2.2.1 h.2.2.2.2) fun r hr => held H hr
  all_goals exact (spec_ok _).2 trivial
theorem data_set {d : List base.Data} {x : List Vector} (h : AreData d x) {e : base.Data} {v : Vector} (k : IsData e v) (i : ℕ) :
    AreData (d.set i e) (x.set i v) := by
  induction h generalizing i with
  | nil => exact .nil
  | cons a t ih => cases i; exacts [.cons k t, .cons a (ih _)]

variable [W : Fact Words64]
theorem derived_spec (P : Plan) (hP : Formed P) {d : Slice base.Data} {x : List Vector} (hd : AreData d.val x) (i : Usize)
    (hi : i.val < P.nodes.val.length) (hx : Ready P x i.val) : places.derived P d i ⦃ r => IsData r (derived P x i.val) ⦄ := by
  unfold places.derived
  simp only [node_ok P i hi, Ring.eq_eq, bind_tc_ok, decide_eq_true_eq]
  split
  · exact derive_on_spec onHuge P hP hd i hi ‹_› hx
  split
  · exact derive_on_spec onBit P hP hd i hi ‹_› hx
  · exact derive_on_spec onSmall P hP hd i hi ‹_› hx
  · exact derive_on_spec onWide P hP hd i hi ‹_› hx
  · exact derive_on_spec onQ P hP hd i hi ‹_› hx
  · contradiction
theorem derive_spec (P : Plan) (d : Slice base.Data) (x : List Vector) (r : Usize) (hP : Formed P) (hd : AreData d.val x)
    (hf : Filled P x fun i => (nodeAt P i).ready.val ≤ r.val ∧ ¬ Derived (nodeAt P i).op) :
    places.derive P d r ⦃ d' => AreData d'.val (derive P x r.val) ∧ Filled P (derive P x r.val) fun i => (nodeAt P i).ready.val ≤ r.val ⦄ := by
  unfold places.derive places.derive_loop
  refine index_loop _ (fun k (z : Slice base.Data) =>
    let y := (List.range k).foldl (init := x) fun x i =>
      if (nodeAt P i).ready.val ≤ r.val ∧ x.getD i none = none then x.set i (derived P x i) else x
    AreData z.val y ∧ Filled P y fun i => (nodeAt P i).ready.val ≤ r.val ∧ (¬ Derived (nodeAt P i).op ∨ i < k)) _ _ _ _ (by simp)
    ⟨hd, by simpa using hf⟩ ?_ ?_
  · rintro i it it' z hi nx ⟨hz, hl, hy⟩
    have hi : i.val < P.nodes.val.length := by simpa using hi
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize (List.range i.val).foldl _ x = y at *
    have lt : i.val < z.val.length := by rw [hz.length_eq, hl]; exact hi
    have here := data_at hz lt
    have same (c : ¬ ((nodeAt P i.val).ready.val ≤ r.val ∧ y.getD i.val none = none)) : AreData z.val y ∧
        Filled P y fun j => (nodeAt P j).ready.val ≤ r.val ∧ (¬ Derived (nodeAt P j).op ∨ j < i.val + 1) :=
      ⟨hz, hl, fun j hj => (hy j hj).imp_left fun ⟨e, n⟩ => ⟨e, fun ⟨a, b⟩ => by
        by_cases t : j = i.val
        · exact c (t ▸ ⟨a, e⟩)
        · exact n ⟨a, b.imp_right fun _ => by omega⟩⟩⟩
    simp only [places.derive_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, node_ok P i hi, UScalar.le_equiv, Build.sidx z i lt]
    split
    swap
    · rename_i c
      rw [if_neg fun k => c k.1]
      exact (spec_ok _).2 ⟨_, rfl, same fun k => c k.1⟩
    rename_i c
    refine spec_bind (Pₘ := fun b : Bool => b = true ↔ y.getD i.val none = none) ?_ fun b hb => ?_
    · generalize y.getD i.val none = v at here
      generalize z.val[i.val] = e at here
      rcases v with _ | v <;> cases e <;> simp_all [IsData]
    split
    swap
    · rename_i c'
      rw [if_neg fun k => c' (hb.2 k.2)]
      exact (spec_ok _).2 ⟨_, rfl, same fun k => c' (hb.2 k.2)⟩
    rename_i c'
    have none := hb.1 c'
    have ready : Ready P y i.val := fun w b => (hy w.val (by have := b.1; omega)).resolve_left fun k => k.2 ⟨b.2.trans c, .inr b.1⟩
    have der : Derived (nodeAt P i.val).op := by
      rcases hy i.val (hl ▸ hi) with ⟨-, k⟩ | ⟨g, k, -⟩
      · exact not_not.1 fun n => k ⟨c, .inl n⟩
      · cases none.symm.trans k
    rw [if_pos ⟨c, none⟩]
    refine spec_bind (derived_spec P hP hz i hi ready) fun e he => spec_bind (Slice.index_mut_usize_spec z i lt) fun ⟨o, back⟩ ⟨_, hk⟩ => ?_
    subst hk
    refine spec_bind (Slice.update_spec _ i e (by simpa using lt)) fun s hs => (spec_ok _).2 ⟨_, rfl, by simpa [hs] using data_set hz he i.val,
      by simpa using hl, fun j hj => ?_⟩
    rw [List.length_set] at hj
    by_cases t : j = i.val
    · obtain ⟨g, k⟩ := derived_shape (hP.nodes _ hi) ready der
      subst t
      exact .inr ⟨g, by rw [← k.1]; simp [hj], k.2⟩
    · have e : (y.set i.val (derived P y i.val)).getD j .none = y.getD j .none := by simp [List.getD_eq_getElem?_getD, Ne.symm t]
      simp only [StandsAt, e]
      exact (hy j hj).imp_left fun ⟨e, n⟩ => ⟨e, fun ⟨a, b⟩ => n ⟨a, b.imp_right fun _ => by omega⟩⟩
  · rintro it it' z nx ⟨hz, hl, hy⟩
    simp only [places.derive_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at hz hl hy
    exact (spec_ok _).2 ⟨_, rfl, hz, hl, fun j hj => (hy j hj).imp_left fun ⟨e, n⟩ => ⟨e, fun a => n ⟨a, .inr (hl ▸ hj)⟩⟩⟩

end Refine.LargeEngine.Proof.Places
