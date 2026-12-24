import Refine.GlazeJoined.Proof.Commit.Spread
import Refine.GlazeJoined.Proof.Commit.Matrix
/-! # The polynomials that the prover sends -/
noncomputable section
namespace Refine.GlazeJoined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open Glaze.Argument (Rows After At InterpIs Fps used eval)
open glaze_proof.field (Fp)
open Glaze.Argument (push_loop getD_map_range map_range_getD)
open ControlFlow
open Glaze.Argument (Sized)
open scoped Polynomial

/-- The polynomial of row r of the witness. -/
def rowPoly (S : Sizes) (x : Sealed) (off : ℕ → F) (r : ℕ) : F[X] :=
  poly (x.rows.getD (1 + r) []) + through S.layer ((List.range 17).map fun c => off (17 * r + c))
theorem rowPoly_degree {S : Sizes} (fs : S.Facts) {x : Sealed} (hx : x.Sized S) (off r) : (rowPoly S x off r).natDegree ≤ 22 := by
  have := fs.layer; have := fs.points
  have l : (x.rows.getD (1 + r) []).length ≤ 23 := by
    by_cases q : 1 + r < x.rows.length
    · rw [List.getD_eq_getElem _ _ q, hx.rows.2 _ (List.getElem_mem _)]; omega
    · rw [List.getD_eq_default _ _ (by omega)]; simp
  exact Polynomial.natDegree_add_le_of_degree_le (natDegree_le_of ((degree_poly _).trans_le (by exact_mod_cast l)))
    (natDegree_le_of ((degree_through (by omega) _).trans_le (by exact_mod_cast (by omega : S.layer ≤ 22 + 1))))
/-- The loop that adds weight times row r to acc. -/
theorem add_times (body : Span × Z Fps → Result (ControlFlow (Span × Z Fps) (Z Fps))) (i : zeroize.Zeroize Fps) (rows : Slice Fps) (r : Usize)
    (weight : Fps) {m G W A} (hr : Grid rows.val m 64 G) (lt : r.val < m) (hw : Fn weight.val 64 W) (acc : Z Fps) (ha : Fn acc.val.val 64 A)
    (e : ∀ it a, body (it, a) = do
      let (o, it') ← nextOf it
      match o with
      | none => ok (done a)
      | some x => do
        let (v, back) ← zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut i a
        let (f, back') ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Fp) v x
        let f1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Fp) weight x
        let v1 ← Slice.index_usize rows r
        let f2 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Fp) v1 x
        let f3 ← Fp.Insts.CoreOpsArithMulFpFp.mul f1 f2
        let f4 ← Fp.Insts.CoreOpsArithAddAssignFp.add_assign f f3
        ok (cont (it', back (back' f4)))) :
    loop body (⟨0#usize, acc.val.len⟩, acc) ⦃ y => Fn y.val.val 64 fun x => A x + W x * G r.val x ⦄ := by
  have la := ha.length
  have := hr.1
  have := hw.length
  refine index_loop _ (fun k (y : Z Fps) => Fn y.val.val 64 fun x => if x < k then A x + W x * G r.val x else A x) _ _ _ _ (by simp)
    (ha.congr fun _ _ => by simp) ?_ ?_
  · rintro k it it' ⟨y⟩ hk n hy
    have hk : k.val < 64 := by simpa [la] using hk
    have := hy.length
    dsimp only at *
    simp only [e, n, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    step as ⟨u, back, eu, eb⟩
    step as ⟨f1, e1⟩
    step as ⟨v1, ev⟩
    have fv := hr.2 r.val (by omega)
    rw [← ev] at fv
    have := fv.length
    step as ⟨f2, e2⟩
    obtain ⟨c0, d0⟩ := hy.get (i := k.val) (by omega)
    obtain ⟨c1, d1⟩ := hw.get (i := k.val) (by omega)
    obtain ⟨c2, d2⟩ := fv.get (i := k.val) (by omega)
    rw [← eu] at c0 d0
    rw [← e1] at c1 d1
    rw [← e2] at c2 d2
    step as ⟨f3, c3, d3⟩
    step as ⟨f4, c4, d4⟩
    refine ⟨_, rfl, ?_⟩
    simp only [eb, alloc.vec.Vec.set_val_eq]
    refine (hy.set k.val c4 rfl).congr fun x _ => ?_
    by_cases q : x = k.val
    · rw [q, Function.update_self, if_pos (by omega), d4, d3, d0, d1, d2, if_neg (by omega)]
    · rw [Function.update_of_ne q]; exact if_congr (by omega) rfl rfl
  · intro it it' y n hy
    simp only [e, n, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hy.congr fun x hx => if_pos (by simpa [la] using hx)⟩

variable {su S pairs} (h : SetupIs su S pairs) (w : Fp) (hw : Canon w ∧ IsPrimitiveRoot (fp w) (2 ^ 6))
include h hw
theorem witness_rows_spec (c : argument.Committed) (y : Held) (hc : HeldIs c S y) (offsets : Slice Fp) (off : ℕ → F) (ho : Fn offsets.val (17 * S.rows) off) :
    argument.witness_rows su c offsets w ⦃ r => Grid r.val.val S.rows 64 fun i x => (rowPoly S y.sealed off i).eval (fp w ^ x) ⦄ := by
  unfold argument.witness_rows argument.witness_rows_loop0
  have fs := h.fine.facts
  have := usize_big
  have := fs.layer; have := fs.points; have := fs.rows
  have vw := h.p.width; have vr := h.p.rows
  have hp := Polys.of hc.polys ⟨hc.sized.rows, hc.sized.masks⟩
  have lp := List.Forall₂.length_eq hp.rows
  have := hp.count
  have := ho.length
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  refine index_loop _ (fun k (x : argument.Committed × Z Mat) => x.1 = c ∧ Grid x.2.val.val k 64 fun i x => (rowPoly S y.sealed off i).eval (fp w ^ x))
    _ _ _ _ (by simp) ⟨rfl, Grid.nil⟩ ?_ ?_
  · rintro r it it' ⟨c', ⟨out⟩⟩ hr e ⟨hc', hx⟩
    have := hx.1
    dsimp only at *
    subst c'
    simp only [argument.witness_rows_loop0.body, e, bind_tc_ok, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    step as ⟨i, ei⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    rw [vw] at ei e2
    step as ⟨s, es, _⟩
    have hs : Fn s.val 17 fun c => off (17 * r.val + c) := by
      rw [es, List.slice, show i2.val - i.val = 17 by omega, show i.val = 17 * r.val by omega]; exact ho.slice _ _ (by omega)
    step with coeffs_spec su.row S.layer (by omega) h.row h.bases.1 s _ hs (by simp; omega) as ⟨p, hp'⟩
    have fa : Fn c.polys.val.val[1 + r.val].val S.layer ((y.sealed.rows.getD (1 + r.val) []).getD · 0) := by
      have := Fn.holds' (Rows.at hp.rows (i := 1 + r.val) (by omega)) (hp.row _ (by omega))
      rwa [List.getD_append _ _ _ _ (by have := hc.sized.rows.1; omega)] at this
    have := fa.length
    have lp' : p.len.val = S.layer := by simpa [coeffs] using hp'.length
    let T := through S.layer ((List.range 17).map fun c => off (17 * r.val + c))
    refine spec_bind (Pₘ := fun x : argument.Committed × Z Fps => x.1 = c ∧ Fn x.2.val.val S.layer (rowPoly S y.sealed off r.val).coeff) ?_ ?_
    · unfold argument.witness_rows_loop0_loop0
      refine index_loop _ (fun k (x : Z Fps) => Fn x.val.val S.layer fun i => if i < k then (rowPoly S y.sealed off r.val).coeff i else T.coeff i)
        _ _ _ _ (by simp) (Fn.congr hp' fun _ _ => by simp [T]) ?_ ?_
      · rintro k it it' ⟨x⟩ hk e hx
        have := hx.length
        dsimp only at *
        simp only [argument.witness_rows_loop0_loop0.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
        step as ⟨u, back, eu, eb⟩
        step as ⟨j, ej⟩
        step as ⟨v2, ev⟩
        simp only [ej] at ev
        subst ev
        step as ⟨f1, e1⟩
        obtain ⟨c0, d0⟩ := hx.get (i := k.val) (by omega)
        obtain ⟨c1, d1⟩ := fa.get (i := k.val) (by omega)
        rw [← eu] at c0 d0
        rw [← e1] at c1 d1
        step as ⟨f2, c2, d2⟩
        refine ⟨_, rfl, ?_⟩
        simp only [eb, alloc.vec.Vec.set_val_eq]
        refine (hx.set k.val c2 rfl).congr fun x _ => ?_
        by_cases q : x = k.val
        · rw [q, Function.update_self, if_pos (by omega), d2, d0, d1, if_neg (by omega), rowPoly, Polynomial.coeff_add, coeff_poly, add_comm]
        · rw [Function.update_of_ne q]; exact if_congr (by omega) rfl rfl
      · intro it it' x e hx
        simp only [argument.witness_rows_loop0_loop0.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, rfl, hx.congr fun i hi => if_pos (by omega)⟩
    · rintro ⟨c', ⟨p1⟩⟩ ⟨hc', h1⟩
      dsimp only at h1 hc' ⊢
      subst c'
      step with spread_fn h w hw p1.deref _ (by rw [deref_val]; exact h1) (by simp; omega) as ⟨z, hz⟩
      step as ⟨o, eo⟩
      refine ⟨(_, ⟨o⟩), rfl, rfl, eo ▸ hx.push (hz.congr fun x _ => ?_)⟩
      rw [eval_range, eval_sum]
      have a := natDegree_le_of (n := S.layer - 1) ((degree_poly (y.sealed.rows.getD (1 + r.val) [])).trans_le (by
        have := hp.row (1 + r.val) (by omega)
        rw [List.getD_append _ _ _ _ (by have := hc.sized.rows.1; omega)] at this
        exact_mod_cast (by omega)))
      have b := natDegree_le_of (n := S.layer - 1) ((degree_through (n := S.layer) (by omega) ((List.range 17).map fun c => off (17 * r.val + c))).trans_le
        (by exact_mod_cast (by omega)))
      exact (Polynomial.natDegree_add_le_of_degree_le a b).trans_lt (by omega)
  · rintro it it' ⟨_, out⟩ e ⟨rfl, hx⟩
    simp only [argument.witness_rows_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, vr ▸ hx⟩
theorem sent_poly_spec (R : ℕ → F[X]) (hR : ∀ r, (R r).natDegree ≤ 22) (rows products : Slice Fps) (hr : Grid rows.val S.rows 64 fun i x => (R i).eval (fp w ^ x))
    (hp : Grid products.val pairs.length 64 fun p x => (R (pairs.getD p (0, 0)).1 * R (pairs.getD p (0, 0)).2).eval (fp w ^ x))
    (sum : argument.Sum) (g : Law) (hs : SumIs sum g S.rows pairs) (mask : Slice Fp) (m : List F) (hm : Holds mask.val m ∧ m.length = S.degree + 1) :
    argument.sent_poly su rows products sum mask w ⦃ q => Holds q.val (coeffs (S.degree + 1) (poly m + g.spread S.rows pairs (unit 17) R)).tail ⦄ := by
  unfold argument.sent_poly
  have fs := h.fine.facts
  have := usize_big
  have := fs.degree; have := fs.points; have := fs.rows; have := h.inside.1
  have lq : su.pairs.len.val = pairs.length := by rw [← h.listed]; simp [pairsOf]
  step with domain_64 h as ⟨n, en⟩
  step with alloc.vec.from_elem_spec glaze_proof.field.Fp.Insts.CoreCloneClone Fp.ZERO n rfl as ⟨a, ea, _⟩
  simp only [zeroize.Zeroizing.new, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, alloc.vec.Vec.deref_mut, lift]
  let A (k x : ℕ) := (∑ r ∈ range k, weigh (fun c => g.1 (17 * r + c)) * R r).eval (fp w ^ x)
  let B (k x : ℕ) := A S.rows x + (∑ p ∈ range k, let z := pairs.getD p (0, 0)
    weigh (fun c => g.2.1 (17 * z.1 + c, 17 * z.2 + c)) * (R z.1 * R z.2)).eval (fp w ^ x)
  refine spec_bind (Pₘ := fun x : argument.Sum × Z Fps => x.1 = sum ∧ Fn x.2.val.val 64 (A S.rows)) ?_ ?_
  · unfold argument.sent_poly_loop0
    refine index_loop _ (fun k (x : Z Fps) => Fn x.val.val 64 (A k)) _ _ _ _ (by simp)
      (by dsimp only; rw [ea, en]; exact (Fn.zero _).congr fun _ _ => by simp [A]) ?_ ?_
    · intro r it it' x hk e hx
      have hk : r.val < S.rows := h.p.rows ▸ hk
      simp only [argument.sent_poly_loop0.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
      refine weight_fn h w hw sum.lin S.rows (by omega) g.1 (by rw [mul_comm]; exact hs.lin) r hk _ _ fun y hy => ?_
      refine spec_bind (add_times _ _ rows r y hr hk hy x hx fun _ _ => rfl) fun z hz => (spec_ok _).2 ⟨z, rfl, hz.congr fun x _ => ?_⟩
      simp only [A, sum_range_succ, Polynomial.eval_add, Polynomial.eval_mul]
    · intro it it' x e hx
      simp only [argument.sent_poly_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, rfl, h.p.rows ▸ hx⟩
  rintro ⟨_, acc1⟩ ⟨rfl, h1⟩
  refine spec_bind (Pₘ := fun x : Z Fps => Fn x.val.val 64 (B pairs.length)) ?_ fun acc2 h2 => ?_
  · unfold argument.sent_poly_loop1
    have hq := hs.quad
    rw [← list_range pairs (0, 0), List.flatMap_map, flat_list] at hq
    refine index_loop _ (fun k (x : Z Fps) => Fn x.val.val 64 (B k)) _ _ _ _ (by simp) (h1.congr fun _ _ => by simp [B]) ?_ ?_
    · intro r it it' x hk e hx
      simp only [argument.sent_poly_loop1.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
      refine weight_fn h w hw _ pairs.length (by omega) _ hq r (by omega) _ _ fun y hy => ?_
      refine spec_bind (add_times _ _ products r y hp (by omega) hy x hx fun _ _ => rfl) fun z hz => (spec_ok _).2 ⟨z, rfl, hz.congr fun x _ => ?_⟩
      simp only [B, sum_range_succ, Polynomial.eval_add, add_assoc, weigh]
      rw [Polynomial.eval_mul (p := through _ _), List.map_congr_left fun c hc => by
        have := List.mem_range.1 hc
        rw [show (17 * r.val + c) / 17 = r.val by omega, show (17 * r.val + c) % 17 = c by omega]]
    · intro it it' x e hx
      simp only [argument.sent_poly_loop1.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, lq ▸ hx⟩
  generalize hΦ : g.spread S.rows pairs (unit 17) R = Φ
  have dΦ : Φ.natDegree < 2 ^ 6 := hΦ ▸ spread_degree g S.rows pairs R hR
  step with intt_fn acc2.val.slice Φ.coeff 6 (by omega) w hw.1 hw.2 (Fn.congr h2 fun x _ => by
    rw [eval_sum dΦ, ← hΦ, spread_eq, Polynomial.eval_add]) as ⟨s1, h3⟩
  have := h3.length
  step with degree_spec h.fine h.p as ⟨d, _⟩
  step with degree_spec h.fine h.p as ⟨d', ed⟩
  step with new_to 1#usize d' (by simp; omega) as ⟨it, hc⟩
  unfold argument.sent_poly_loop2
  have fm := Fn.holds' hm.1 hm.2
  have := fm.length
  refine hc.spec _ (fun k (q : Fps) => Fn q.val (k - 1) fun i => (poly m + Φ).coeff (i + 1)) _ _ Fn.nil ?_ ?_
  · intro k it it' q h1 hk e hq
    have hk : 1 ≤ k.val ∧ k.val ≤ S.degree := by omega
    have := hq.length
    simp only [argument.sent_poly_loop2.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    step as ⟨f, ef⟩
    · show k.val < s1.val.length; omega
    step as ⟨f1, e1⟩
    obtain ⟨c0, d0⟩ := h3.get (i := k.val) (by omega)
    obtain ⟨c1, d1⟩ := fm.get (i := k.val) (by omega)
    simp only [vec_mk_val] at ef
    rw [← ef] at c0 d0
    rw [← e1] at c1 d1
    step as ⟨f2, c2, d2⟩
    step as ⟨q1, eq⟩
    refine ⟨q1, rfl, ?_⟩
    rw [eq, show k.val + 1 - 1 = k.val - 1 + 1 by omega]
    exact hq.push c2 (by rw [d2, d0, d1, show k.val - 1 + 1 = k.val by omega, Polynomial.coeff_add, coeff_poly, add_comm])
  · intro it it' q e hq
    simp only [argument.sent_poly_loop2.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [coeffs, List.range_succ_eq_map, List.map_cons, List.tail_cons, List.map_map]
    rwa [show 1 + (d'.val - 1 + 1) - 1 = S.degree by omega] at hq

end Refine.GlazeJoined
