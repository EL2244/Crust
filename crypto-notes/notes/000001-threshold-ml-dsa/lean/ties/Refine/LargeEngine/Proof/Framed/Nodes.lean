import Refine.LargeEngine.Proof.Framed.Rows
import Refine.LargeEngine.Proof.Informs.Frames
/-! # Nodes, rows and columns of a frame -/
noncomputable section
namespace Refine.LargeEngine.Proof.Frames
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine Refine.SeedEngine.Proof Calls
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.program (Shape Code)
open large_engine.supply (Kind)
open seed_engine (Abort)
open Roots (set_same set_other sget vget vmut vget' vmut' push_last push_before bne_val eq_val)
open Gauss (aget aput bang_set)


variable {Self : Type} {ty : UScalarTy} {B : base.Base Self (UScalar ty)} {ρ σ : Ring} {F : Frame} {x : supply.Frame}

/-- The points of the others. -/
def restOf (F : Frame) (ρ : Ring) : List (Pt ρ) := (List.range F.others).map fun r => pointAt F.t ρ (F.holder (F.free + r))
def Head (x : supply.Frame) (F : Frame) : Prop := x.kind = F.κ ∧ x.start.val = F.start ∧ x.free.val = F.free
theorem rest_length : (restOf F ρ).length = F.others := by simp [restOf]
theorem rest_at {r : ℕ} (h : r < F.others) : (restOf F ρ).getD r 0 = pointAt F.t ρ (F.holder (F.free + r)) := getD_map_range _ h 0
theorem sizes (v : Valid F.t) : 1 ≤ F.free ∧ 1 ≤ F.others ∧ F.free + F.others = F.t.n.val ∧ slotsOf F.t F.κ + F.free ≤ F.t.n.val ∧
    F.t.n.val ≤ 254 ∧ 1 ≤ slotsOf F.t F.κ := by
  have := free_lt v
  have := Informs.counts v
  have := n_le v
  have := slots_pos v F.κ
  omega
theorem holder_head (h : Head x F) (v : Valid F.t) (hs : F.start < F.t.n.val) (place : Usize) (hp : place.val < 2 ^ 31) :
    supply.Frame.holder x F.t place ⦃ r => r.val = F.holder place.val ⦄ := by
  have := n_le v
  have e := h.2.1
  exact spec_mono (Frame.holder_spec x F.t place (by omega) (by omega)) fun r hr => by rw [hr, e, Frame.holder]
theorem nodes_of (h : Head x F) (v : Valid F.t) (hs : F.start < F.t.n.val)
    (slot : ∀ s : Usize, s.val < 256 → Terms.slot B F.t s ⦃ r => IsElem σ r (slotAt σ s.val) ⦄)
    (point : ∀ j : Usize, j.val < F.t.n.val → Terms.point B F.t j ⦃ r => IsElem σ r (pointAt F.t σ j.val) ⦄) :
    supply.Frame.nodes B x F.t ⦃ a b => AreElems σ a.val (F.nodes σ) ∧ AreElems σ b.val (restOf F σ) ⦄ := by
  obtain ⟨s, es, e⟩ := slots_ok F.κ F.t
  have := sizes v
  have big := @usize_big
  unfold supply.Frame.nodes
  simp only [h.1, es, bind_tc_ok]
  refine spec_bind (Pₘ := fun r => AreElems σ r.val (slotsAt σ s.val)) ?_ fun a ha => ?_
  · unfold supply.Frame.nodes_loop0
    refine map_loop _ _ _ _ _ [] .nil (by simp; omega) (fun c it it' x hc nx hx => ?_) fun it it' x nx => ?_
    all_goals simp only [supply.Frame.nodes_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exacts [spec_bind (slot c (by omega)) fun a ha => pushed hx ha, (spec_ok _).2 rfl]
  rw [e] at ha
  unfold supply.Frame.nodes_loop1
  refine index_loop _ (fun k (s : alloc.vec.Vec Element × alloc.vec.Vec Element) =>
    AreElems σ s.1.val (slotsAt σ (slotsOf F.t F.κ) ++ (List.range (min k F.free)).map fun i => pointAt F.t σ (F.holder i)) ∧
    AreElems σ s.2.val ((List.range (k - F.free)).map fun r => pointAt F.t σ (F.holder (F.free + r)))) _ _ _ _ (by simp)
    ⟨by simpa using ha, by simpa using .nil⟩ ?_ ?_
  · rintro i it it' ⟨a, b⟩ hi nx ⟨p1, p2⟩
    dsimp only at p1 p2
    have l1 := elems_length p1
    have l2 := elems_length p2
    simp only [List.length_append, List.length_map, List.length_range, slotsAt] at l1 l2
    simp only [supply.Frame.nodes_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (holder_head (x := ⟨F.κ, x.start, x.free, x.extra, x.left⟩) ⟨rfl, h.2⟩ v hs i (by omega)) fun j hj =>
      spec_bind (point j (hj ▸ holder_lt v _)) fun p hp => ?_
    rw [hj] at hp
    split
    · rename_i c
      have c : i.val < F.free := h.2.2 ▸ (UScalar.lt_equiv ..).1 c
      refine spec_bind (alloc.vec.Vec.push_spec a p (by omega)) fun a' e => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩ <;> dsimp only
      · rw [e, min_eq_left c, List.range_succ, List.map_append, ← List.append_assoc]
        exact List.rel_append (min_eq_left c.le ▸ p1) (.cons hp .nil)
      · rwa [show i.val + 1 - F.free = i.val - F.free by omega]
    · rename_i c
      have c : F.free ≤ i.val := h.2.2 ▸ Nat.le_of_not_lt (mt (UScalar.lt_equiv ..).2 c)
      refine spec_bind (alloc.vec.Vec.push_spec b p (by omega)) fun b' e => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩ <;> dsimp only
      · rwa [show min (i.val + 1) F.free = min i.val F.free by omega]
      · rw [e, show i.val + 1 - F.free = i.val - F.free + 1 by omega, List.range_succ, List.map_append]
        exact List.rel_append p2 (.cons (by beta_reduce; rwa [Nat.add_sub_cancel' c]) .nil)
  · rintro it it' ⟨a, b⟩ nx ⟨p1, p2⟩
    simp only [supply.Frame.nodes_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    rw [min_eq_right (by omega)] at p1
    exact (spec_ok _).2 ⟨_, rfl, p1, p2⟩
theorem nodes_spec [Laws B ρ] (h : Head x F) (v : Valid F.t) (hs : F.start < F.t.n.val) :
    supply.Frame.nodes B x F.t ⦃ a b => AreElems ρ a.val (F.nodes ρ) ∧ AreElems ρ b.val (restOf F ρ) ⦄ :=
  nodes_of h v hs (Terms.slot_spec B F.t) fun j hj => Terms.point_spec B F.t j (number_lt v hj)
theorem digits_lift (h : σ ≠ .Q) {a : Element} {n : ℕ} (hn : n < 256) (ha : IsElem .Bit a (byt n)) : IsElem σ a (digits (zed σ) n) :=
  row_eight.2 fun c hc => by
    have := elem_at ha hc
    rw [coord_digits bit_ne hn hc] at this
    rw [coord_digits h hn hc]
    exact this.of_bit (by cases n.testBit c <;> simp) σ
/-- The ring of bits computes the nodes for the widest ring. -/
theorem nodes_huge [Laws B .Bit] (h : Head x F) (v : Valid F.t) (hs : F.start < F.t.n.val) :
    supply.Frame.nodes B x F.t ⦃ a b => AreElems .Huge a.val (F.nodes .Huge) ∧ AreElems .Huge b.val (restOf F .Huge) ⦄ :=
  nodes_of h v hs (fun s hs => spec_mono (Terms.slot_spec B F.t s hs) fun _ e => digits_lift (by simp) hs e) fun j hj =>
    spec_mono (Terms.point_spec B F.t j (number_lt v hj)) fun _ e => digits_lift (by simp) (number_lt v hj) e

/-! ## Unknowns, rows and columns of a frame -/
theorem unknowns_le {t : Terms} {κ : Kind} (v : Valid t) (h : Tame t ρ κ) (last : List (Pt ρ)) : (unknowns t ρ κ last).length ≤ 2048 := by
  have := coords_le ρ
  have := slot_lt v
  have := Nat.mul_le_mul (show slotsOf t κ ≤ 256 by have := slots_pos v κ; omega) (basis_length ρ κ)
  unfold unknowns
  split <;> simp only [List.length_map, List.length_range, List.length_cons, List.length_nil, Informs.length_blocks] <;> try omega
  have := h.2.2 _ rfl
  omega
theorem unknowns_slot {t : Terms} {κ : Kind} (h : Tame t ρ κ) (last : List (Pt σ)) : ∀ u ∈ unknowns t σ κ last, ∀ e ∈ u, e.1 < slotsOf t κ := by
  refine fun u hu e he => (Informs.below_reach t κ last u hu e he).trans_le ?_
  unfold Informs.reach
  split
  · simpa [slotsOf, Single] using h.2.2 _ rfl
  · rfl
theorem row_eq {r c u : ℕ} (hc : c < coords ρ) : F.row ρ (r, c) u = if F.Cover r then if u = c then 1 else 0 else
    coord ρ (((F.unknown ρ).getD u []).map fun e => F.weight ρ r e.1 * e.2).sum c := by
  simp only [Frame.row, Frame.onColumns, block_div _ hc, block_mod _ hc]
theorem mem_extra {y : ℕ × ℕ} (h : y ∈ F.extra ρ) : y.1 < F.others ∧ y.2 < coords ρ := by
  have := (Informs.independentOf_sublist _).subset h
  simp only [Frame.columns, List.mem_flatMap, List.mem_map, List.mem_range] at this
  obtain ⟨r, hr, c, hc, rfl⟩ := this
  exact ⟨hr, hc⟩
theorem take_fold {α : Type} (d : ℕ) (l : List α) : l.foldl (fun T y => if T.length < d then T ++ [y] else T) [] = l.take d := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l y ih =>
    rw [List.foldl_concat, ih, List.length_take]
    split
    · rw [List.take_of_length_le (by omega), List.take_of_length_le (by simp; omega)]
    · rw [List.take_append_of_le_length (by omega)]
theorem spread_nodes (v : Valid F.t) {r : ℕ} (hr : r < F.others) :
    Spread (F.nodes .Bit) (slotsOf F.t F.κ) (pointAt F.t .Bit (F.holder (F.free + r))) := by
  have := sizes v
  have := slot_lt v
  have := slots_pos v F.κ
  have := v.slots.2.1
  have len := Informs.nodes_length (σ := .Bit) (F := F)
  have mixed {i : ℕ} (hi : i < slotsOf F.t F.κ) (a : ℕ) := unit_slot_point .Bit v (s := i) (by omega) (holder_lt v a)
  refine ⟨by omega, fun s hs => by rw [Informs.nodes_at (by omega), if_pos hs]; rfl, fun s hs i hi ne => ?_, fun i hi => ?_⟩
  · rw [Informs.nodes_at (by omega), Informs.nodes_at hi, if_pos hs]
    split
    · exact unit_slots .Bit (by omega) (by omega) ne.symm
    · exact mixed hs _
  · rw [Informs.nodes_at hi]
    split
    · exact neg_sub (slotAt .Bit i) _ ▸ (mixed ‹_› _).neg
    · exact unit_points .Bit v (holder_lt v _) (holder_lt v _) (Informs.holder_ne (by omega) (by omega) (by omega))

end Refine.LargeEngine.Proof.Frames
