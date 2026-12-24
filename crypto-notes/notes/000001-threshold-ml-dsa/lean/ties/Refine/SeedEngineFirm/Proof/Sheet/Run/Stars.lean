import Refine.SeedEngineFirm.Proof.Sheet.Run.Carry
import Refine.SeedEngineFirm.Proof.Prove.Star.Lay
import Refine.SeedEngineFirm.Proof.Fit.Others
/-! # The stars of a bundle modulo 2^17 -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Proof.Sheet.Run
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit members
open Common (Bytes)
open Prove (Rows Book IsRows IsBook)
open seed_engine.firm.account.sheet (Sheet)
open Vectors (triples)
open Fit (slice_at vec_at slice_put Cells cells_loop nats_bang take_next at_mem)
open Prove (Star IsStar Points)
open Fit (getD_range)
open seed_engine.firm.account (rows.star_linear rows.star_right rows.star_left rows.star_lefts rows.run_of rows.position)
variable {c : Scene} {st : store.Store} {l : Load} {s : Sheet} {m n : ℕ} {e : small.Small} {x : List U64}

theorem pt_along (m n : ℕ) (z : Lam 17) (x : List U64) (i : ℕ) : Gr.pt m n z x i = along z m fun c => (nats x)[c * n + i]! := by simp only [Gr.pt, along, nats_bang]
theorem points_of {u} (h : Fit.Spots m 17 n x u) : Points m x ((List.range n).map u) :=
  ⟨by simp [h.1], by rw [List.length_map, List.length_range]; exact List.map_congr_left fun i hi => (pt_along ..).symm.trans (h.2 i (List.mem_range.1 hi))⟩
theorem points_all {y : List (Lam 17)} (hy : y.length = n) (h : Fit.Spots m 17 n x (y.getD · 0)) : Points m x y := by
  convert points_of h using 1
  exact List.ext_getElem (by simp [hy]) fun i a b => by simp [List.getD_eq_getElem?_getD, a]
theorem spots_of (h : x.length = m * n) : Fit.Spots m 17 n x ((pointsZ m 17 m n x).getD · 0) := ⟨h, fun i hi => by
  simp only [pointsZ, getD_range, if_pos hi, pt_along]⟩
theorem root17 (hm : Degree m) : Gr.Root m (zetaL m 17) := ⟨two_pow_L (by decide), (zetaL_spec hm (by decide)).1⟩
/-- A factor times points. -/
theorem scaled_spec (he : IsSmall e m) (z x : Slice U64) (hz : z.val = List.replicate (m * n) 0#u64) {u} (hx : Fit.Spots m 17 n x.val u) (f : Array U64 8#usize) {g}
    (hf : IsWideFactor m f g) : gr.add_scaled e z x f 17#usize ⦃ r => Fit.Spots m 17 n r.val fun i => g.l 17 * u i ⦄ :=
  spec_mono (Gr.add_scaled_spec (root17 he.1) he n z x f 17#usize (fun _ => two_pow_L (by decide)) (by simp [hz]) hx.1) fun r hr => ⟨hr.1, fun i hi => by
    rw [hr.2 i hi, hx.2 i hi, ← Gr.along_el, show along _ _ _ = g.l 17 from hf.2 17 (by decide) (by decide)]
    simp only [Gr.pt, hz, Residue.replicate_zero (z := 0#u64) rfl]; simp⟩
theorem star_left_spec (he : IsSmall e m) (x : Slice U64) (all len k : Usize) {y : List (Lam 17)} (hy : y.length = all.val)
    (hx : Fit.Spots m 17 all.val x.val (y.getD · 0)) (hk : k.val * len.val + len.val ≤ all.val) (f : Array U64 8#usize) {g} (hf : IsWideFactor m f g) :
    rows.star_left e x (all, len) k f ⦃ r => Points m r.val (((y.drop (k.val * len.val)).take len.val).map (g.l 17 * ·)) ⦄ := by
  have := x.property
  have lx := hx.1
  have hm := he.2.1
  have le := Nat.mul_le_mul_left m (show len.val ≤ all.val by omega)
  have m2 := Nat.mul_le_mul_right all.val he.1.bounds.1
  simp only [rows.star_left, uncurry_apply_pair, rows.run_of, firm.account.rows.run_of_loop, bind_assoc_eq]
  step as ⟨a, ha⟩
  step as ⟨_, _⟩
  refine spec_bind (index_loop _ (fun j (v : alloc.vec.Vec U64) => v.val.length = j * len.val ∧ ∀ q < j, ∀ i < len.val, v.val[q * len.val + i]! =
    x.val[q * all.val + (a.val + i)]!) (fun v => Fit.Spots m 17 len.val v.val fun i => y.getD (a.val + i) 0) _ _ _ (by simp) (by simp) ?_ ?_) fun v hv => ?_
  · rintro j it it' v hj nx ⟨k1, k2⟩
    have := Gr.plane_le (count := all.val) (hm ▸ hj)
    have := Gr.plane_le (count := len.val) (hm ▸ hj)
    simp only [firm.account.rows.run_of_loop.body, nx, bind_tc_ok, uncurry_apply_pair]
    step as ⟨i0, e0⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨u, eu, lu⟩
    step with extend_spec' core.clone.CloneU64 (fun _ => rfl) v u (by simp at lu; omega) as ⟨v', hv⟩
    refine ⟨_, rfl, by simp at lu; simp [hv, k1, Nat.succ_mul]; omega, fun q hq i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hq with hq | rfl
    · have := Gr.plane_le (count := len.val) hq
      rw [← k2 q hq i hi, hv]; simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (show q * len.val + i < v.val.length by omega)]
    · simp [hv, List.getElem!_eq_getElem?_getD, List.getElem?_append_right (show v.val.length ≤ j.val * len.val + i by omega), k1, eu, List.slice,
        show i < i4.val - (j.val * all.val + a.val) by omega, e1, e0, ← Nat.add_assoc]
  · rintro it it' v nx ⟨k1, k2⟩
    simp only [firm.account.rows.run_of_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hm ▸ k1, fun i hi => (Finset.sum_congr rfl fun q hq => by rw [k2 q (hm ▸ Finset.mem_range.1 hq) i hi]).trans (hx.2 _ (by omega))⟩
  · step as ⟨n, hn⟩
    step with fromElem_spec core.clone.CloneU64 0#u64 rfl n as ⟨z, hz⟩
    simp only [Std.lift, alloc.vec.Vec.deref_mut, bind_tc_ok, uncurry_apply_pair]
    step with scaled_spec he z.slice v.deref (by rw [← hm, ← hn]; exact hz) (by rw [deref_val]; exact hv) f hf as ⟨r, hr⟩
    step with Account.wipe_words U64.Insts.ZeroizeDefaultIsZeroes ⟨_, rfl⟩ v as ⟨_⟩
    rw [show ((y.drop (k.val * len.val)).take len.val).map (g.l 17 * ·) = (List.range len.val).map fun i => g.l 17 * y.getD (a.val + i) 0 from
      List.ext_getElem (by simp; omega) fun i a b => by simp [ha, List.getD_eq_getElem?_getD, show k.val * len.val + i < y.length by simp at b; omega]]
    exact points_of hr

/-! ## The star of the places so far -/
def ptsOf (c : Scene) (w : Wire) : List (Lam 17) := (c.x.points w.val).ls 17
def starsIn (c : Scene) (L : List (ℕ × ℕ × ℕ)) : List ((ℕ × ℕ × ℕ) × Wire × Wire) := L.filterMap fun a => ((step c.P a.1).form.bind (·.star)).map (a, ·)
def rightsIn (c : Scene) (L : List (ℕ × ℕ × ℕ)) : List Wire := ((starsIn c L).map (·.2.2)).eraseDups
def linAt (c : Scene) (l : Load) (i : ℕ) (a : ℕ × ℕ × ℕ) : Lam 17 := ((step c.P a.1).form.bind (·.linear)).elim 0 fun w =>
  ∑ k ∈ Finset.range (step c.P a.1).count.val with (a.2.2 + k) % l.count = i, zetaL (deg c.P) 17 ^ ((a.2.2 + k) / l.count) * ((c.factor l a.2.1).l 17 * (ptsOf c w).getD k 0)
def leftsOf (c : Scene) (l : Load) (R : List Wire) (y : (ℕ × ℕ × ℕ) × Wire × Wire) : List (ℕ × ℕ × List (Lam 17)) := let len := (node c.P y.2.2.val).count.val
  (List.range ((node c.P y.2.1.val).count.val / len)).map fun n =>
    (y.1.2.2 + 256 * n, R.idxOf y.2.2, (((ptsOf c y.2.1).drop (n * len)).take len).map ((c.factor l y.1.2.1).l 17 * ·))
theorem star_eq (c : Scene) (l : Load) (lin) : c.star l lin = ⟨deg c.P, (List.range l.count).map fun i => lin.getD i 0 + ((l.places c.P).map (linAt c l i)).sum,
    (starsIn c (l.places c.P)).flatMap (leftsOf c l (rightsIn c (l.places c.P))), (rightsIn c (l.places c.P)).map (ptsOf c)⟩ := rfl
abbrev AreLefts (m : ℕ) (v : List (Usize × Usize × alloc.vec.Vec U64)) (L : List (ℕ × ℕ × List (Lam 17))) : Prop :=
  List.Forall₂ (fun a b => a.1.val = b.1 ∧ a.2.1.val = b.2.1 ∧ Points m a.2.2.val b.2.2) v L
/-- The star of the code after the places L, where R holds all right sides. -/
structure Starred (c : Scene) (l : Load) (lin : List (Lam 17)) (R : List Wire) (out : check.prove.Star) (wires : List Wire) (L : List (ℕ × ℕ × ℕ)) : Prop where
  small : IsSmall out.e (deg c.P)
  lin : Fit.Spots (deg c.P) 17 l.count out.lin.val fun i => lin.getD i 0 + (L.map (linAt c l i)).sum
  lefts : AreLefts (deg c.P) out.lefts.val ((starsIn c L).flatMap (leftsOf c l R))
  rights : wires = rightsIn c L ∧ List.Forall₂ (fun (a : alloc.vec.Vec U64) b => Points (deg c.P) a.val b) out.rights.val ((rightsIn c L).map (ptsOf c))
theorem dups_next (L : List Wire) (w : Wire) : (L ++ [w]).eraseDups = if w ∈ L.eraseDups then L.eraseDups else L.eraseDups ++ [w] := by
  rw [List.eraseDups_append]
  by_cases k : w ∈ L <;> simp [k, List.removeAll, List.eraseDups_cons]
theorem dups_le (L : List Wire) : L.eraseDups.length ≤ L.length := by
  induction L using List.reverseRecOn with
  | nil => simp
  | append_singleton L w ih => rw [dups_next]; split <;> simp <;> omega
variable (W : Words64) (h : Carries c st l)
include h
/-- The words of a wire modulo 2^17 that is there. -/
theorem wide_at {β : Type} (w : Wire) {k : Usize} (hw : IsWire c.P w.val (.Z k) n) (h17 : k.val = 17) (t : (c.x.points w.val).There) (f : Slice U64 → Result β) (post)
    (hf : ∀ x : Slice U64, (ptsOf c w).length = n → Fit.Spots (deg c.P) 17 n x.val ((ptsOf c w).getD · 0) → f x ⦃ post ⦄) :
    (do let d ← store.Store.point st w; let x ← store.Data.wide d; f x) ⦃ post ⦄ := by
  obtain ⟨a, b, e1, e2, k1, k2, -⟩ := (hw.2.1 ▸ hw.2.2 ▸ h.store.point hw.1).z t
  have e : ptsOf c w = pointsZ (deg c.P) 17 (deg c.P) n a.val := by
    rw [ptsOf, e2]; exact map_pointsZ (degree_of h.plan.laid.terms).1 (by decide) (h17 ▸ k1.2.1) ..
  simp only [point_at h.store _ hw.1, e1, store.Data.wide, bind_tc_ok]
  exact hf _ (by simp [e, pointsZ]) (by rw [deref_val, e]; exact spots_of k2)
theorem star_right_spec (w : Wire) {k : Usize} (hw : IsWire c.P w.val (.Z k) n) (h17 : k.val = 17) (t : (c.x.points w.val).There) (wires : alloc.vec.Vec Wire)
    (rights : alloc.vec.Vec (alloc.vec.Vec U64)) (few : wires.val.length < Usize.max)
    (hr : List.Forall₂ (fun (a : alloc.vec.Vec U64) b => Points (deg c.P) a.val b) rights.val (wires.val.map (ptsOf c))) :
    rows.star_right st w wires rights ⦃ i v r => v.val = (if w ∈ wires.val then wires.val else wires.val ++ [w]) ∧ i.val = v.val.idxOf w ∧
      List.Forall₂ (fun (a : alloc.vec.Vec U64) b => Points (deg c.P) a.val b) r.val (v.val.map (ptsOf c)) ⦄ := by
  have find (v : alloc.vec.Vec Wire) (m : w ∈ v.val) : rows.position v.deref w ⦃ i => i.val = v.val.idxOf w ⦄ := by
    unfold rows.position firm.account.rows.position_loop
    have lt := List.idxOf_lt_length_of_mem m
    have := v.property
    refine loop.spec_decr_nat (fun i : Usize => v.val.idxOf w - i.val) (fun i : Usize => i.val ≤ v.val.idxOf w) _ _ _ (fun i hi => ?_) (by simp)
    simp only [firm.account.rows.position_loop.body, slice_at v.deref i (by simp; omega), deref_val, bind_tc_ok,
      ne_of_eq Wire.Insts.CoreCmpPartialEqWire (wireEq_eq _ w), getElem!_pos v.val i.val (by omega)]
    split <;> rename_i k
    · have : i.val ≠ v.val.idxOf w := fun e => by simp [e] at k
      step as ⟨j, hj⟩
      omega
    · refine (spec_ok _).2 (le_antisymm hi ?_)
      have e : v.val[i.val] = w := UScalar.eq_of_val_eq (by simpa using k)
      exact not_lt.1 fun lt => by simpa [e] using List.not_of_lt_findIdx (p := (· == w)) lt
  unfold rows.star_right
  simp only [contains_eq Wire.Insts.CoreCmpPartialEqWire wireEq_eq, bind_tc_ok, deref_val, decide_eq_true_eq]
  split <;> rename_i k
  · simp only [bind_tc_ok, uncurry_apply_pair]
    step with find wires k as ⟨i, hi⟩
    exact ⟨hi, hr⟩
  · simp only [bind_assoc_eq]
    step with alloc.vec.Vec.push_spec wires w (by omega) as ⟨v, hv⟩
    refine wide_at h w hw h17 t _ _ fun x l1 hx => ?_
    step with toVec_spec core.clone.CloneU64 (fun _ => rfl) x as ⟨u, hu⟩
    step with alloc.vec.Vec.push_spec rights u (by rw [hr.length_eq, List.length_map]; omega) as ⟨r, er⟩
    step with find v (by simp [hv]) as ⟨i, hi⟩
    exact ⟨hv, hi, by rw [er, hv, List.map_append]; exact List.rel_append hr (.cons (hu ▸ points_all l1 hx) .nil)⟩
include W
theorem star_at_spec (hs : s.terms = c.P.terms ∧ s.j.val = c.j) {k : Usize} (hr : l.ring = .Z k) (σ : Usize × Usize) (hσ : (σ.1.val, σ.2.val) = l.slots)
    (t : Usize × Usize × Usize) (ht : (t.1.val, t.2.1.val, t.2.2.val) ∈ l.places c.P) {lin R L} (out) (wires : alloc.vec.Vec Wire) (S : Starred c l lin R out wires.val L)
    (few : L.length < cap) (pre : rightsIn c (L ++ [(t.1.val, t.2.1.val, t.2.2.val)]) <+: R)
    (b : ((starsIn c (L ++ [(t.1.val, t.2.1.val, t.2.2.val)])).flatMap (leftsOf c l R)).length < 2 ^ 40) : Sheet.star_at s (c.P, st) σ t wires out ⦃ r v o =>
      r = .Ok () ∧ Starred c l lin R o v.val (L ++ [(t.1.val, t.2.1.val, t.2.2.val)]) ⦄ := by
  obtain ⟨q, sl, at'⟩ := t
  obtain ⟨a1, a2⟩ := σ
  obtain ⟨k1, k2, k3, k4⟩ := h.places _ ht
  have there := h.there _ ht
  obtain ⟨-, -, c2, -, -, -, -, -, -, -, -, -, -, -, -, form, packed, -⟩ := h.plan.laid.toFramed.steps _ k1
  have R' := (h.plan.ruled k1).2
  simp only [hr, program.Ring.Z.injEq, exists_eq', or_true, if_true] at k1 k2 k3 k4 there form packed R' pre b c2 hσ
  obtain ⟨w1, w2, w3, w4⟩ := R'.wide k k2
  obtain ⟨_, ep⟩ := Option.isSome_iff_exists.1 w1
  obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 (packed _ ep).2.2.2.1
  obtain ⟨⟨f1, -, f2⟩, -⟩ := form f ef
  have := cap_eq
  have := umax W
  have small := h.count
  have he := S.small
  have m8 := he.1.bounds
  simp only [ef, Option.toList_some, List.flatMap_singleton, List.mem_append, reads, formWires, starWires, R'.plain f ef, List.flatMap_nil, List.nil_append, k2] at there f1 f2
  simp only [Sheet.star_at, uncurry_apply_pair]
  step with step_at (P := c.P) q k1 as ⟨u, eu⟩
  subst eu
  step with ((factors s.terms s.j a1 a2 0#u32 (hs.1 ▸ h.plan.laid.terms) (hs.1 ▸ hs.2 ▸ h.holder) (by have := h.slots.1; rw [← hσ] at this; exact hs.1 ▸ this)
    (by simp)).2.2 sl (hs.1 ▸ k3)).2.1 as ⟨g, hg⟩
  replace hg : IsWideFactor (deg c.P) g (c.factor l sl.val) := by rw [Scene.factor, if_pos (h.wide k hr), ← hσ, ← hs.2, deg, ← hs.1]; exact hg
  simp only [ef, alloc.vec.Vec.is_empty, R'.plain f ef, w3, w4, List.isEmpty_nil, bind_tc_ok, if_true, Option.isSome_none,
    Bool.false_eq_true, if_false]
  have linear : rows.star_linear st f.linear (step c.P q.val).count g at' out ⦃ o => o = { out with lin := o.lin } ∧ Fit.Spots (deg c.P) 17 l.count o.lin.val
      fun i => lin.getD i 0 + ((L ++ [(q.val, sl.val, at'.val)]).map (linAt c l i)).sum ⦄ := by
    simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, linAt, ef, Option.bind_some, ← add_assoc]
    cases e : f.linear with
    | none => exact (spec_ok _).2 ⟨rfl, by simpa only [Option.elim_none, add_zero, linAt] using S.lin⟩
    | some w =>
      have := Nat.mul_le_mul m8.2.1 c2.le
      have hm := he.2.1
      simp only [rows.star_linear, Option.elim_some]
      step with Usize.mul_spec (x := out.e.m) (y := (step c.P q.val).count) (by rw [hm]; omega) as ⟨i, hi⟩
      step with fromElem_spec core.clone.CloneU64 0#u64 rfl i as ⟨z, hz⟩
      simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
        alloc.vec.Vec.deref_mut, Std.lift, bind_tc_ok, uncurry_apply_pair]
      refine wide_at h w (f2 _ (by simp [e])) w2 (there _ (by simp [e])) _ _ fun x _ hx => ?_
      step with scaled_spec he z.slice x (by rw [← hm, ← hi]; exact hz) hx g hg as ⟨y, hy⟩
      step with Prove.Stars.lay_spec (root17 he.1) he out.lin.slice (alloc.vec.Vec.deref ⟨y⟩) at' small.1 S.lin.1 (by rw [deref_val]; exact hy.1) k4 as ⟨r, r1, r2⟩
      have same (n x i) : Polys.laneAt (zetaL (deg c.P) 17) (deg c.P) n x i = Gr.pt (deg c.P) n (zetaL (deg c.P) 17) x i := by
        simp only [pt_along, Polys.laneAt, Polys.sm, Polys.rd_w64, along]
      refine ⟨r1, fun p hp => ?_⟩
      simp only [same, deref_val, vec_mk_val] at r2 ⊢
      rw [r2 p hp, show Gr.pt _ _ _ out.lin.slice.val p = _ from S.lin.2 p hp]
      exact congrArg₂ _ rfl (Finset.sum_congr rfl fun j hj => by rw [hy.2 j (Finset.mem_range.1 (Finset.mem_filter.1 hj).1)])
  step with linear as ⟨o, o1, o2⟩
  simp only [rightsIn, starsIn, List.filterMap_append, List.filterMap_cons, ef, Option.bind_some, List.filterMap_nil] at pre b
  have goal {o : check.prove.Star} {v} (e : o.e = out.e) (h1 : Fit.Spots (deg c.P) 17 l.count o.lin.val fun i =>
      lin.getD i 0 + ((L ++ [(q.val, sl.val, at'.val)]).map (linAt c l i)).sum) (h2 h3) : Starred c l lin R o v (L ++ [(q.val, sl.val, at'.val)]) := ⟨e ▸ he, h1, h2, h3⟩
  cases e : f.star with
  | none =>
    refine (spec_ok _).2 ⟨rfl, goal (by rw [o1]) o2 ?_ ?_⟩ <;> rw [o1] <;> simp only [rightsIn, starsIn, List.filterMap_append, List.filterMap_cons, ef,
      Option.bind_some, e, Option.map_none, List.filterMap_nil, List.append_nil]
    exacts [S.lefts, S.rights]
  | some y =>
    obtain ⟨left, right⟩ := y
    obtain ⟨n, s1, ⟨-, s2, s3⟩ | ⟨s2, -⟩⟩ := f1 _ e
    swap
    · simp at s2
    have pos := (h.plan.laid.toFramed.nodes _ s1.1).2.1
    have n0 : 0 < n := by have := s1.2.2; omega
    simp only [e, Option.map_some, List.map_append, List.map_singleton, dups_next, List.flatMap_append, List.flatMap_singleton, List.length_append] at pre b ⊢
    step with count_spec c.P right s1.1 as ⟨len, el⟩
    step with count_spec c.P left s3.1 as ⟨all, ea⟩
    step with star_right_spec h right s1 w2 (there _ (by simp [e])) wires o.rights (by
      have : (rightsIn c L).length ≤ L.length := (dups_le _).trans (by simpa [starsIn] using List.length_filterMap_le ..)
      rw [S.rights.1]; omega)
      (by rw [o1, S.rights.1]; exact S.rights.2) as ⟨i, v, r, r1, r2, r3⟩
    rw [S.rights.1] at r1
    have num : i.val = R.idxOf right := by
      obtain ⟨T, eT⟩ := pre
      rw [r2, ← eT, r1]
      refine (List.idxOf_append_of_mem ?_).symm
      split
      exacts [‹_›, List.mem_append_right _ (List.mem_singleton_self _)]
    refine wide_at h left s3 w2 (there _ (by simp [e])) _ _ fun x lx hx => ?_
    simp only [rows.star_lefts, firm.account.rows.star_lefts_loop, uncurry_apply_pair, bind_assoc_eq]
    step as ⟨top, et⟩
    rw [← show all.val = n * (step c.P q.val).count.val from ea ▸ s3.2.2] at lx hx
    have bl := S.lefts.length_eq
    simp only [leftsOf, ← el, ← ea, ← et, List.length_map, List.length_range] at b
    refine spec_bind (index_loop _ (fun j (z : check.prove.Star) => z = { o with rights := r, lefts := z.lefts } ∧ AreLefts (deg c.P) z.lefts.val
      ((starsIn c L).flatMap (leftsOf c l R) ++ (List.range j).map fun n => (at'.val + 256 * n, R.idxOf right,
        (((ptsOf c left).drop (n * len.val)).take len.val).map ((c.factor l sl.val).l 17 * ·))))
      (fun z => z = { o with rights := r, lefts := z.lefts } ∧ AreLefts (deg c.P) z.lefts.val
      ((starsIn c L).flatMap (leftsOf c l R) ++ (List.range top.val).map fun n => (at'.val + 256 * n, R.idxOf right,
        (((ptsOf c left).drop (n * len.val)).take len.val).map ((c.factor l sl.val).l 17 * ·)))) _ _ _ (by simp) ⟨rfl, by rw [o1]; simpa using S.lefts⟩ ?_ ?_)
      fun z hz => (spec_ok _).2 ⟨rfl, goal (by rw [hz.1, o1]) (by rw [hz.1]; exact o2) ?_ ?_⟩
    · rintro j it it' z hj nx ⟨z1, z2⟩
      have lz := z2.length_eq
      have up := Nat.mul_le_mul_right len.val (Nat.succ_le_of_lt hj)
      rw [Nat.succ_mul] at up
      have := Nat.div_mul_le_self all.val len.val
      have := Nat.mul_le_mul m8.2.1 small.2.1.le
      have : 256 * top.val ≤ (step c.P q.val).count.val := by
        rw [et, ea, el, s3.2.2, s1.2.2, mul_comm 256 n, Nat.mul_div_mul_left _ _ n0]; exact Nat.mul_div_le ..
      simp only [List.length_append, List.length_map, List.length_range, starsIn] at lz
      simp only [firm.account.rows.star_lefts_loop.body, nx, bind_tc_ok, uncurry_apply_pair]
      step with star_left_spec (e := z.e) (by rw [z1, o1]; exact he) x all len j lx hx (by rw [et] at up; omega) g hg as ⟨u, hu⟩
      step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      step with alloc.vec.Vec.push_spec z.lefts _ (by omega) as ⟨u', hu'⟩
      exact ⟨_, rfl, by rw [z1], by rw [hu', List.range_succ, List.map_append, ← List.append_assoc]; exact List.rel_append z2 (.cons ⟨by simp [e2, e1], num, hu⟩ .nil)⟩
    · rintro it it' z nx k
      simp only [firm.account.rows.star_lefts_loop.body, nx, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, k⟩
    · simpa only [starsIn, List.filterMap_append, List.filterMap_cons, ef, Option.bind_some, e, Option.map_some, List.filterMap_nil, List.flatMap_append,
        List.flatMap_singleton, leftsOf, ← el, ← ea, ← et] using hz.2
    · rw [hz.1]
      simp only [rightsIn, starsIn, List.filterMap_append, List.filterMap_cons, ef, Option.bind_some, e, Option.map_some, List.filterMap_nil, List.map_append,
        List.map_singleton, dups_next] at r1 ⊢
      exact ⟨r1, r1 ▸ r3⟩

end Refine.SeedEngineFirm.Proof.Sheet.Run
