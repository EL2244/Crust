import Refine.GlazeJoined.Proof.Commit.Cells
import Refine.GlazeJoined.Proof.Ntt
import Refine.GlazeJoined.Proof.Sizes
/-! # The polynomials of a block -/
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
open Glaze.Argument (Reads many sample part Sized sample_fp_runs sample_fps_runs Rows.push reads_map)
attribute [local irreducible] Glaze.Runs
attribute [local simp] zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut

abbrev Z := zeroize.Zeroizing
theorem Runs.last {α β : Type} {x : Result α} {s : Option β} {Q : α → β → Prop} {γ : Type} {f : α → Result γ} {R : γ → β → Prop}
    (h : Runs x s Q) (h' : ∀ a, ∀ y ∈ s, Q a y → f a ⦃ r => R r y ⦄) : Runs (x >>= f) s R := by
  simpa using Glaze.Runs.map (g := id) h h'
theorem extend_fps (v : Fps) (s : Slice Fp) (h : v.val.length + s.val.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice glaze_proof.field.Fp.Insts.CoreCloneClone v s ⦃ r => r.val = v.val ++ s.val ⦄ := extend_spec' _ fp_clone v s h
theorem Runs.one {α β : Type} {x : Result α} {s : Option β} {Q : α → β → Prop} (h : Runs x (s >>= some) Q) : Runs x s Q := by simpa using h
/-- A loop that pushes one draw in each turn. -/
theorem push_draws {f j} (body : Span × mldsa.keccak.Stream × Z Fps → Result (ControlFlow (Span × mldsa.keccak.Stream × Z Fps) (mldsa.keccak.Stream × Z Fps)))
    (i : zeroize.Zeroize Fps) (n : Usize) (s : mldsa.keccak.Stream) (hs : Gives s f j) (v : Z Fps) (V : List F) (hv : Holds v.val.val V)
    (hl : V.length + n.val ≤ 4096)
    (e : ∀ it s v, body (it, s, v) = do
      let (o, it') ← nextOf it
      match o with
      | none => ok (done (s, v))
      | some _ => do
        let (v1, back) ← zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut i v
        let (x, s') ← glaze_proof.hash.sample_fp s
        let v2 ← alloc.vec.Vec.push v1 x
        ok (cont (it', s', back v2))) :
    Runs (loop body (⟨0#usize, n⟩, s, v)) (many n.val (sample f) j) fun r y => Gives r.1 f y.2 ∧ Holds r.2.val.val (V ++ y.1) := by
  have := usize_big
  refine (counts_range 0#usize n (by simp)).many _ _ (fun xs j (x : mldsa.keccak.Stream × Z Fps) => Gives x.1 f j ∧ Holds x.2.val.val (V ++ xs))
    _ _ _ ⟨hs, by simpa using hv⟩ ?_ ?_
  · rintro k it it' ⟨s, v⟩ xs j - hk n' ⟨h1, h2⟩
    simp only [e, n', bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    refine Runs.last (sample_fp_runs s h1) ?_
    rintro ⟨x, s'⟩ y - ⟨c, ex, g⟩
    have := h2.length
    simp only [List.length_append] at this
    step as ⟨w, hw⟩
    exact ⟨(s', ⟨w⟩), rfl, g, by rw [← List.append_assoc]; exact hw ▸ h2.push c ex⟩
  · rintro it it' ⟨s, v⟩ xs j n' - h
    simp only [e, n', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

variable {su S pairs} (h : SetupIs su S pairs)
include h
theorem mask_runs {f j} (s : mldsa.keccak.Stream) (hs : Gives s f j) :
    Runs (argument.mask su s) (maskDraw S f j) fun r y => Holds r.1.val y.1 ∧ Gives r.2 f y.2 := by
  unfold argument.mask argument.mask_loop
  have fs := h.fine.facts
  have := usize_big
  have := fs.degree; have := fs.points
  refine Glaze.Runs.step (spec_mono (degree_spec h.fine h.p) fun i hi => Glaze.Runs.step ?_)
  step as ⟨i1, e1⟩
  rw [maskDraw, reads_map, ← hi, ← e1]
  refine Glaze.Runs.map (sample_fps_runs s hs i1) ?_
  rintro ⟨m, s'⟩ y hy ⟨h1, h2⟩
  have ly := many_length hy
  have lm := h1.length
  have pts : Fn su.places.points.val 17 fun i => ((i + 1 : ℕ) : F) := h.places.points
  have := pts.length
  have w := h.p.width
  dsimp only at h1 lm ⊢
  refine spec_bind (Pₘ := fun x => Canon x ∧ fp x = ∑ h ∈ range 17, eval y.1 (h + 1 : ℕ)) ?_ ?_
  · refine index_loop _ (fun k x => Canon x ∧ fp x = ∑ h ∈ range k, eval y.1 (h + 1 : ℕ)) _ _ _ _ (by simp) ⟨Glaze.zero_canon, by simp [Glaze.zero_fp]⟩ ?_ ?_
    · rintro c it it' x hc e ⟨c1, d1⟩
      simp only [argument.mask_loop.body, e, bind_tc_ok]
      step as ⟨p, ep⟩
      obtain ⟨c2, d2⟩ := pts.get (i := c.val) (by omega)
      rw [← ep] at c2 d2
      step with Glaze.Argument.eval_spec m.deref p y.1 (by simpa using h1) c2 as ⟨v, c3, d3⟩
      step as ⟨x', c4, d4⟩
      exact ⟨_, rfl, c4, by rw [d4, d1, d3, d2, sum_range_succ]⟩
    · rintro it it' x e hx
      simp only [argument.mask_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, w ▸ hx⟩
  · rintro x ⟨c1, d1⟩
    step as ⟨m0, back, e0, eb⟩
    have c0 : Canon m0 := e0 ▸ h1.canon (by omega)
    have d0 : fp m0 = y.1.getD 0 0 := e0 ▸ h1.get (i := 0) (by omega)
    step as ⟨i2, e2⟩
    step as ⟨a, ca, da⟩
    step as ⟨b, cb, db⟩
    step as ⟨c, cc, dc⟩
    step as ⟨d, cd, dd⟩
    refine ⟨?_, h2⟩
    rw [eb, alloc.vec.Vec.set_val_eq]
    exact h1.set 0 cd (by rw [dd, dc, db, da, d0, d1, e2, usize_cast_u64, w, div_eq_mul_inv]; rfl)
theorem polynomials_runs (values : Slice Fp) (w : List F) (hw : Holds values.val w ∧ w.length = 17 * S.rows) {f j} (s : mldsa.keccak.Stream)
    (hs : Gives s f j) : Runs (argument.polynomials su values s) (polyDraw S w f j) fun r y =>
      Rows r.1.val.val (y.1.1 ++ y.1.2) ∧ Gives r.2 f y.2 := by
  unfold argument.polynomials polyDraw
  have fs := h.fine.facts
  have := usize_big
  have := fs.layer; have := fs.points; have := fs.rows; have := fs.mixes
  have lw := hw.1.length
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok]
  refine Glaze.Runs.step (spec_mono (layer_spec h.fine h.p) fun i hi => ?_)
  rw [← hi]
  refine Glaze.Runs.bind (sample_fps_runs s hs i) ?_
  rintro ⟨b, s1⟩ ⟨blind, j1⟩ - ⟨hb, g1⟩
  refine Glaze.Runs.step ?_
  step as ⟨v3, e3⟩
  · simp; omega
  refine Glaze.Runs.bind (Q := fun (r : mldsa.keccak.Stream × Z (alloc.vec.Vec Fps)) (y : List (List F) × ℕ) =>
    Gives r.1 f y.2 ∧ Rows r.2.val.val (blind :: y.1) ∧ y.1.length = S.rows) ?_ ?_
  · unfold argument.polynomials_loop0
    refine Runs.one <| (counts_range 0#usize su.p.rows (n := S.rows) (by simp [h.p.rows])).draws _ _ some
      (fun xs j (x : mldsa.keccak.Stream × Z (alloc.vec.Vec Fps)) => Gives x.1 f j ∧ Rows x.2.val.val (blind :: xs)) _ _ _
      ⟨g1, by dsimp only; rw [e3]; exact .cons hb .nil⟩ ?_ ?_
    · rintro k it it' ⟨s, v⟩ xs j hk hx e ⟨h1, h2⟩
      have lv := List.Forall₂.length_eq h2
      simp only [List.length_cons] at lv
      have hk : k.val = xs.length := by simpa using hk
      have wd := h.p.width
      simp only [argument.polynomials_loop0.body, e, bind_tc_ok, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
      refine Glaze.Runs.step (spec_mono (layer_spec h.fine h.p) fun _ _ => Glaze.Runs.step ?_)
      step as ⟨i1, e1⟩
      refine Glaze.Runs.step ?_
      step as ⟨i2, e2⟩
      refine Glaze.Runs.step ?_
      step as ⟨i3, e3⟩
      have v3 : i3.val = 17 * xs.length + 17 := by rw [e3, e2, wd, hk]; ring
      have v1 : i1.val = 17 * xs.length := by rw [e1, wd, hk]; ring
      refine Glaze.Runs.step ?_
      step as ⟨t, et, lt⟩
      refine Glaze.Runs.step (spec_mono (extend_spec' _ fp_clone _ t (by simp at lt ⊢ <;> omega)) fun u eu => ?_)
      have hu : Holds u.val (part w (17 * xs.length) 17) := by
        rw [eu, et, v1, v3, List.slice, Nat.add_sub_cancel_left]; simpa [part] using (hw.1.drop _).take 17
      have lu : (part w (17 * xs.length) 17).length = 17 := by simp [part]; omega
      rw [rowDraw, reads_map, ← h.p.points]
      refine Glaze.Runs.map (push_draws _ _ su.p.points s h1 ⟨u⟩ _ hu (by rw [h.p.points]; omega) fun _ _ _ => rfl) ?_
      rintro ⟨s', x⟩ y hy ⟨g, hx'⟩
      have := many_length hy
      rw [h.p.points] at this
      step as ⟨x1, ex⟩
      step with coeffs_spec su.row S.layer (by omega) h.row h.bases.1 x1.deref _ (by simpa [ex] using hx') (by simp [lu]; omega) as ⟨c, hc⟩
      step as ⟨v', ev⟩
      exact ⟨(s', ⟨v'⟩), rfl, g, by dsimp only; rw [ev]; exact Rows.push h2 hc⟩
    · rintro it it' ⟨s, v⟩ xs j e hx ⟨h1, h2⟩
      simp only [argument.polynomials_loop0.body, e, bind_tc_ok]
      exact Glaze.Runs.ok ⟨_, rfl, h1, h2, hx⟩
  · rintro ⟨s2, v⟩ ⟨rows, j2⟩ - ⟨g2, hr, lr⟩
    unfold argument.polynomials_loop1
    rw [← each_const]
    refine (counts_range 0#usize su.p.combinations (n := S.mixes) (by simp [h.p.mixes])).draws _ _ _
      (fun xs j (x : mldsa.keccak.Stream × Z (alloc.vec.Vec Fps)) => Gives x.1 f j ∧ Rows x.2.val.val (blind :: rows ++ xs)) _ _ _
      ⟨g2, by simpa using hr⟩ ?_ ?_
    · rintro k it it' ⟨s, v⟩ xs j - hx e ⟨h1, h2⟩
      have lv := List.Forall₂.length_eq h2
      simp only [List.length_cons, List.length_append] at lv lr
      simp only [argument.polynomials_loop1.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
      refine Runs.last (mask_runs h s h1) ?_
      rintro ⟨m, s'⟩ y - ⟨hm, g⟩
      step as ⟨v', ev⟩
      exact ⟨(s', ⟨v'⟩), rfl, g, by dsimp only; rw [ev, ← List.append_assoc]; exact Rows.push h2 hm⟩
    · rintro it it' ⟨s, v⟩ xs j e hx ⟨h1, h2⟩
      simp only [argument.polynomials_loop1.body, e, bind_tc_ok]
      exact Glaze.Runs.ok ⟨_, rfl, h2, h1⟩

end Refine.GlazeJoined
