import Refine.SeedEngineFirm.Proof.Dispute.RowResidues
import Refine.SeedEngine.Proof.Lam
/-! # The points of the rows of a line modulo 2^n, and in all rings -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T} {u : sums.View} {v : View R} {b : Seen} {cache : sums.Cache}

variable {P : Plan} {s : store.Store} {x : Mem} {L : Line} {m c : ℕ}
/-- The point in lane i of m planes of c words, in 22 bits. -/
def pointOf (m c : ℕ) (l : List U64) (i : ℕ) : Lam 22 := along (zetaL m 22) m fun d => (nats l)[d * c + i]!
theorem lifted_vec (hm : Degree m) {p n d y} (h : IsVec m p (.Z n) c d y) (t : y.There) (hp : p ≤ m) :
    (wideOf d).length = p * c ∧ (lifted m 22 y).length = c ∧ ∀ i < c, (lifted m 22 y).getD i 0 = pointOf m c (wideOf d) i := by
  obtain ⟨l, k, rfl, rfl, ⟨k1, kh, -⟩, ll, u⟩ := h.z t
  refine ⟨ll, by simp [lifted], fun i hi => ?_⟩
  simp only [lifted, pointsZ, List.map_map, getD_range_map, if_pos hi, Function.comp, pointOf, wideOf]
  refine along_congr _ fun e he => congrArg _ ?_
  rw [along_pad _ hp, coordsZ_along hm (by omega) _ he]
  split
  · exact Nat.mod_eq_of_lt (under_get u _)
  · have : p * c ≤ e * c := Nat.mul_le_mul_right _ (by omega)
    rw [getElem!_neg _ _ (by rw [nats_length]; omega)]; rfl
theorem lifted_points (hm : Degree m) (l : List U64) {i} (hi : i < c) : (lifted m 22 (.two 22 (pointsZ m 22 m c l))).getD i 0 = pointOf m c l i := by
  simp only [lifted, pointsZ, List.map_map, getD_range_map, if_pos hi, Function.comp, pointOf]
  refine along_congr _ fun e he => ?_
  rw [coordsZ_along hm (show 1 ≤ 22 by omega) _ he, cast_mod_pow (two_pow_L le_rfl)]
theorem point_move {r a e : List U64} (σ : Lam 22) (h : ∀ j : ℕ, (((nats r)[j]! : ℕ) : Lam 22) = (nats a)[j]! + σ * (nats e)[j]!) (i : ℕ) :
    pointOf m c r i = pointOf m c a i + σ * pointOf m c e i := by
  simp only [pointOf, along, h, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring
/-- A loop that joins two lists of words by op. -/
theorem word_move (op : U64 → U64 → U64) (σ : Lam 22) (h : ∀ a e, (((op a e).val : ℕ) : Lam 22) = a.val + σ * e.val) (o y : Slice U64)
    (hl : y.val.length ≤ o.val.length) : loop (fun (it, o) => do
      let (e, it') ← nextOf it
      match e with
      | none => ok (done o)
      | some i =>
        let i1 ← Slice.index_usize o i
        let i2 ← Slice.index_usize y i
        let i3 ← lift (op i1 i2)
        let s ← Slice.update o i i3
        ok (cont (it', s))) (⟨0#usize, y.len⟩, o) ⦃ r => r.val.length = o.val.length ∧
      ∀ j : ℕ, (((nats r.val)[j]! : ℕ) : Lam 22) = (nats o.val)[j]! + σ * (nats y.val)[j]! ⦄ := by
  refine spec_mono (Proof.set_loop (·.val) _ (fun j w => ((w.val : ℕ) : Lam 22) = (o.val[j]!).val + σ * (y.val[j]!).val) (fun _ => True) _ _ o
    (by simp) (by simpa) trivial ?_ ?_) fun r ⟨g1, _, g2, g3⟩ => ⟨g1, fun j => ?_⟩
  · intro i it it' r _ hi e l _ eq
    have hi : i.val < y.val.length := by simpa using hi
    simp only [e, bind_tc_ok, lift]
    refine spec_bind (Residue.slice_at_spec r i (by omega)) fun a ea => spec_bind (Residue.slice_at_spec y i hi) fun w ew => ?_
    refine spec_bind (Slice.update_spec r i _ (by show _ < r.val.length; omega)) fun z ez => (spec_ok _).2 ?_
    exact ⟨z, op a w, rfl, by rw [ez, Slice.set_val_eq], by rw [h, ea, ew, eq], trivial⟩
  · intro it it' r e
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 rfl
  · simp only [Residue.nats_get]
    by_cases k : j < y.val.length
    · exact g2 j (by simp) (by simpa using k)
    · rw [g3 j (.inr (by simpa using k)), getElem!_neg y.val _ k, show (default : U64).val = 0 from rfl]; simp
theorem wrap_add (a e : U64) : (((core.num.U64.wrapping_add a e).val : ℕ) : Lam 22) = a.val + 1 * e.val := by
  rw [core.num.U64.wrapping_add, UScalar.wrapping_add_val_eq, Refine.Mldsa.size64, one_mul, ← Nat.cast_add]
  exact cast_mod_pow (two_pow_L (w := 64) (by norm_num)) _
theorem wrap_sub (a e : U64) : (((core.num.U64.wrapping_sub a e).val : ℕ) : Lam 22) = a.val + -1 * e.val := by
  have hb : e.val < 2 ^ 64 := e.hBounds
  have k : (((core.num.U64.wrapping_sub a e).val + e.val : ℕ) : Lam 22) = a.val := cast_of_modEq (two_pow_L (w := 64) (by norm_num)) (by
    rw [core.num.U64.wrapping_sub, UScalar.wrapping_sub_val_eq, Refine.Mldsa.size64]; omega)
  rw [← k]; push_cast; ring

theorem wide_points_spec (W : Words64) (hs : Stands P s x) (h : RowThere P x L) {n} (r : L.ring = .Z n) (w0 : L.wire = none) (base : field.Base)
    (he : IsSmall base.e (deg P)) : rows.wide_points s base L n ⦃ o => o.val.length = deg P * L.count.val ∧
      ∀ i < L.count.val, pointOf (deg P) L.count.val o.val i = ownBy (lifted (deg P) 22) x L i ⦄ := by
  have cnt := h.count
  obtain ⟨d2, d8⟩ := h.plan.deg_bounds
  rw [cap_eq] at cnt
  have hm := he.2.1
  have d0 : L.dot = none := Option.eq_none_iff_forall_ne_some.2 fun d e => by rcases (h.ok.2.1 d e).1.1 with c | c <;> rw [r] at c <;> cases c
  have get {β} {k : Slice U64 → Result β} {post y p} {g : Result store.Data} (hg : g ⦃ d => IsVec (deg P) p L.ring L.count.val d y ⦄) (t : y.There)
      (hp : p ≤ deg P) (hk : ∀ l : Slice U64, l.val.length = p * L.count.val → (∀ i < L.count.val, (lifted (deg P) 22 y).getD i 0 =
        pointOf (deg P) L.count.val l.val i) → k l ⦃ post ⦄) : (do let d ← g; let l ← store.Data.wide d; k l) ⦃ post ⦄ := by
    refine spec_bind hg fun d hd => spec_bind (wide_spec d) fun l hl => ?_
    obtain ⟨g1, -, g2⟩ := lifted_vec he.1 (r ▸ hd) t hp
    exact hk l (hl ▸ g1) (hl ▸ g2)
  unfold rows.wide_points
  refine spec_bind (mul_ok W _ _ (by rw [hm]; nlinarith)) fun k hk => spec_bind (fromElem_spec _ _ rfl k) fun o ho => ?_
  refine spec_bind (Batch.Proof.list_loop L.form.products.val _ (fun l (o : alloc.vec.Vec U64) => o.val.length = deg P * L.count.val ∧
    ∀ i < L.count.val, pointOf (deg P) L.count.val o.val i = (l.map fun p => (lifted (deg P) 22 (x.points p.1.val)).getD i 0 *
      (lifted (deg P) 22 (x.points p.2.val)).getD i 0).sum) (fun o => o.val.length = deg P * L.count.val ∧
    ∀ i < L.count.val, pointOf (deg P) L.count.val o.val i = (L.form.products.val.map fun p => (lifted (deg P) 22 (x.points p.1.val)).getD i 0 *
      (lifted (deg P) 22 (x.points p.2.val)).getD i 0).sum) _ o (by simp) ⟨by simp [ho, hk, hm], fun i _ => ?_⟩ ?_ ?_) fun o1 ⟨l1, g1⟩ => ?_
  · rw [List.map_nil, List.sum_nil, pointOf, along]
    refine sum_eq_zero fun d _ => ?_
    simp only [ho, nats, List.map_replicate, List.getElem!_eq_getElem?_getD, List.getElem?_replicate]
    split <;> simp
  · rintro j it it' y hj e ⟨l1, g1⟩ -
    simp only [rows.wide_points_loop.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index, lift, alloc.vec.Vec.deref_mut]
    refine spec_bind (alloc.vec.Vec.index_usize_spec _ j hj) ?_
    rintro ⟨a, a'⟩ ea
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := h.products _ (ea ▸ List.getElem_mem hj)
    refine get (h.point hs a1) a2 le_rfl fun z z1 z2 => get (h.point hs a3) a4 le_rfl fun z' z3 z4 => ?_
    refine spec_bind ((products_holds W base.e _ he n).1 y.slice z z' _ l1 z1 z3) fun o' ho' => (spec_ok _).2 ⟨_, rfl, ho'.1, fun i hi => ?_⟩
    have := congrArg (embedL he.1 (show 1 ≤ 22 by omega)) (ho'.2 22 (by unfold wordBits; split <;> omega) i hi)
    simp only [map_add, map_mul, laneG, embedL_along] at this
    rw [List.map_append, List.sum_append, ← g1 i hi, ← ea, List.map_singleton, List.sum_singleton, z2 i hi, z4 i hi]
    exact this
  · intro it it' y e hy
    simp only [rows.wide_points_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hy⟩
  refine spec_bind (Pₘ := fun o2 : alloc.vec.Vec U64 => o2.val.length = deg P * L.count.val ∧ ∀ i < L.count.val, pointOf (deg P) L.count.val o2.val i =
    pointOf (deg P) L.count.val o1.val i + L.form.linear.elim 0 fun a => (lifted (deg P) 22 (x.points a.val)).getD i 0) ?_ fun o2 ⟨l2, g2⟩ => ?_
  · cases e : L.form.linear with
    | none => exact (spec_ok _).2 ⟨l1, by simp⟩
    | some a =>
      simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
      refine get (h.point hs (h.linear a e).1) (h.linear a e).2 le_rfl fun z z1 z2 => ?_
      refine spec_bind (word_move _ 1 wrap_add o1.slice z (z1.trans l1.symm).le) fun y ⟨y1, y2⟩ => (spec_ok _).2 ⟨y1.trans l1, fun i hi => ?_⟩
      rw [Option.elim_some, z2 i hi, ← one_mul (pointOf _ _ z.val i)]
      exact point_move 1 y2 i
  refine spec_mono (P₀ := fun o3 : alloc.vec.Vec U64 => o3.val.length = deg P * L.count.val ∧ ∀ i < L.count.val, pointOf (deg P) L.count.val o3.val i =
    pointOf (deg P) L.count.val o2.val i + -1 * L.public.elim 0 fun a => (lifted (deg P) 22 (x.publics a.val)).getD i 0) ?_
    fun o3 ⟨l3, g3⟩ => ⟨l3, fun i hi => by rw [g3 i hi, g2 i hi, g1 i hi, ownBy, d0, w0]; simp only [Option.elim_none]; ring⟩
  cases e : L.public with
  | none => exact (spec_ok _).2 ⟨l2, by simp⟩
  | some a =>
    simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
    refine get (h.public hs e) (h.shown a e) (by omega) fun z z1 z2 => ?_
    have : z.val.length ≤ o2.val.length := by rw [z1, l2]; exact Nat.mul_le_mul_right _ (by omega)
    refine spec_bind (word_move _ (-1) wrap_sub o2.slice z this) fun y ⟨y1, y2⟩ => (spec_ok _).2 ⟨y1.trans l2, fun i hi => ?_⟩
    rw [Option.elim_some, z2 i hi]
    exact point_move (-1) y2 i

/-! ## All rings -/
/-- d holds count points y of small values. -/
def Pointed (C : Dead R T) (P : Plan) (count : ℕ) (d : store.Data) (y : ℕ → R) : Prop := ∃ v, (∀ i < count, (C.lanes v).getD i 0 = y i) ∧
  ((∃ ring, C.narrow ring ∧ IsVec (deg P) (deg P) ring count d v ∧ v.There) ∨ C.Wide ∧ IsPoints (deg P) (zRing 22) count d v)
theorem bits22 : (⟨.ofNat _ 22⟩ : Usize).val = 22 := usize_mk_val 22 (le_trans (by norm_num) usize_big)
theorem row_points_spec (W : Words64) (A : Known P C) (hs : Stands P s x) (h : RowThere P x L) (r : C.narrow L.ring) (w0 : ∀ n, L.ring = .Z n → L.wire = none)
    {base} (hb : IsBase C P base) : rows.points s base L ⦃ d => Pointed C P L.count.val d (ownBy C.lanes x L) ⦄ := by
  unfold rows.points
  cases A with
  | k =>
    have r : L.ring = .Bit := r
    simp only [r]
    refine spec_bind (bit_points_spec W hs h r base hb.2) fun o g => (spec_ok _).2 ⟨.k _, fun i hi => ?_, .inl ⟨.Bit, rfl, ⟨rfl, g⟩, nofun⟩⟩
    exact (getD_range_map ..).trans (if_pos hi)
  | f =>
    have r : L.ring = .Residue := r
    simp only [r]
    refine spec_bind (residue_points_q hs h r hb.1) fun o g => (spec_ok _).2 ⟨.q _, fun i hi => ?_, .inl ⟨.Residue, rfl, ⟨rfl, g.1, g.2.1, rfl⟩, nofun⟩⟩
    exact (getD_map0 (AdjoinRoot.of _) _ i).trans ((congrArg _ (g.2.2 i hi)).trans (ownBy_map (AdjoinRoot.of _) Vec.qs i).symm)
  | p =>
    have r : L.ring = .Short := r
    simp only [r]
    refine spec_bind (residue_points_s W hs h r hb.1) fun o g => (spec_ok _).2 ⟨.ten _, fun i hi => ?_, .inl ⟨.Short, rfl, ⟨rfl, g.1, g.2.1, rfl⟩, nofun⟩⟩
    exact (getD_map0 (AdjoinRoot.of _) _ i).trans ((congrArg _ (g.2.2 i hi)).trans (ownBy_map (AdjoinRoot.of _) Vec.ss i).symm)
  | l =>
    obtain ⟨n, r, -⟩ := r
    simp only [r]
    refine spec_bind (wide_points_spec W hs h r (w0 n r) base hb.2) fun o g => (spec_ok _).2 ⟨.two 22 _, fun i hi =>
      (lifted_points hb.2.1 o.val hi).trans (g.2 i hi), .inr ⟨rfl, o, rfl, g.1, ?_⟩⟩
    rw [bits22]
/-- A vector of small values that is there has all its lanes. -/
theorem lanes_length (A : Known P C) (hm : Degree (deg P)) {ring d y} (r : C.narrow ring) (h : IsVec (deg P) (deg P) ring c d y) (t : y.There) :
    (C.lanes y).length = c := by
  cases A with
  | k => obtain rfl : ring = .Bit := r; exact (h.has t).2.2
  | f => obtain rfl : ring = .Residue := r; exact (List.length_map _).trans (h.has t).2.2
  | p => obtain rfl : ring = .Short := r; exact (List.length_map _).trans (h.has t).2.2
  | l => obtain ⟨n, rfl, -⟩ := r; exact (lifted_vec hm h t le_rfl).2.1

end Refine.SeedEngineFirm.Dispute
