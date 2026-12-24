import Refine.MoulinHelped.Core.Proof.Fips.Intt
open Common Refine.Moulin Refine.Moulin.Fips
/-! # Entries of A and the product A v -/
namespace Refine.Helped
open Rust moulin_core
open Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games Shared.Games.Rust moulin_core Finset

namespace Fips
variable {m : fips.Matrix} {rho : Fin 32 → Fin 256} {A : Mat} {n : ℕ}

theorem elt_one (x : Fin 256 → Fq) (e : Fin 1) : Ntt.elt (n := 1) x e = x := funext fun k =>
  congrArg x (Fin.ext (by simp [finProdFinEquiv]))
theorem mod_one (c : Fin (1 * 256)) : c.modNat = c := Fin.ext (Nat.mod_eq_of_lt c.isLt)
theorem ntt_one {w : Slice U32} {x : Fin 256 → Fq} (h : Below q w.val x) : fips.ntt w ⦃ r => Below q r.val (Ntt.ntt x) ⦄ :=
  spec_mono (ntt_spec (n := 1) h) fun r hr => by
    rwa [show nttVec (n := 1) x = Ntt.ntt x from funext fun c => by rw [nttVec, elt_one, mod_one]] at hr
theorem inverse_ntt_one {w : Slice U32} {x : Fin 256 → Fq} (h : Below q w.val x) :
    fips.inverse_ntt w ⦃ r => Below q r.val (Ntt.intt x) ⦄ :=
  spec_mono (inverse_ntt_spec (n := 1) h) fun r hr => by
    rwa [show inttVec (n := 1) x = Ntt.intt x from funext fun c => by rw [inttVec, elt_one, mod_one]] at hr

theorem elt_flat (A : Mat) (e : Fin (6 * 5)) : Ntt.elt (flat A) e = A e.divNat e.modNat :=
  elt_of (fun e : Fin (6 * 5) => A e.divNat e.modNat) e
/-- entry reads one value of the transform of A. -/
theorem entry_spec (h : MatrixIs m rho A) (c j : Usize) (c' : Fin (6 * 256)) (j' : Fin 5) (hc : c.val = c') (hj : j.val = j') :
    fips.Matrix.entry m c j ⦃ x => x.val = (Ntt.ntt (A c'.divNat j') c'.modNat).val ⦄ := by
  have cs := consts
  have b1 := c'.isLt
  have b2 := j'.isLt
  unfold fips.Matrix.entry
  step as ⟨i0, e0⟩
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  step as ⟨i5, e5⟩
  simp only [n_val, l_val] at e0 e1 e3 e4
  have lt : i5.val < 6 * 5 * 256 := by omega
  have hm := below_iff.1 h.2
  refine spec_mono (alloc.vec.Vec.index_usize_spec _ i5 (lt.trans_eq hm.1.symm)) fun x e => ?_
  rw [e, hm.get, wide_lt _ lt, nttVec, elt_flat]
  refine congrArg _ (congr (congrArg _ (congr (congrArg A ?_) ?_)) ?_) <;> refine Fin.ext ?_ <;>
    simp only [Fin.coe_divNat, Fin.coe_modNat] <;> omega
theorem entries_out {w : Slice U32} (i : Fin 6) (j : Fin 5) (h : Below q w.val (Ntt.ntt (A i j))) :
    fips.inverse_ntt w ⦃ r => Below q r.val (A i j) ⦄ := by
  simpa only [Ntt.intt_ntt] using inverse_ntt_one h

theorem row_spec (h : MatrixIs m rho A) {v : Slice U32} {x : Vec 5 Fq} (hv : Below q v.val x) (c : Usize) (c' : Fin (6 * 256))
    (hc : c.val = c') : fips.Matrix.row m v c ⦃ r => r.val = (∑ j, Ntt.elt x j c'.modNat * Ntt.ntt (A c'.divNat j) c'.modNat).val ⦄ := by
  have cs := consts
  unfold fips.Matrix.row fips.Matrix.row_loop
  refine range_loop _ 5 (fun k s => s.val = (∑ j ∈ range k,
    wide (fun j => Ntt.elt x j c'.modNat * Ntt.ntt (A c'.divNat j) c'.modNat) j).val) _ _ _ l_val (by simp) zero_val ?_ ?_
  · rintro j it it' s hj e hs
    simp only [fips.Matrix.row_loop.body, e, bind_tc_ok]
    step as ⟨i0, e0⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    simp only [n_val] at e0 e1
    refine spec_bind (read_spec (below_iff.1 hv) i2 (by omega)) fun a ha => ?_
    refine spec_bind (entry_spec h c j c' ⟨j, hj⟩ hc rfl) fun b hb => spec_bind (mul_spec ha hb) fun t ht => ?_
    refine spec_bind (add_spec hs ht) fun s1 h1 => (spec_ok _).2 ⟨s1, rfl, ?_⟩
    rw [h1, sum_range_succ, wide_lt _ hj, ← part_wide, Moulin.Fips.part, e2, e0, e1, hc]
    rfl
  · rintro it s e hs
    simp only [fips.Matrix.row_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨s, rfl, ?_⟩
    rw [hs, sum_range]
    simp only [wide_val]

theorem rows_spec (h : MatrixIs m rho A) {v p : Slice U32} {x : Vec 5 Fq} (hv : Below q v.val x) {f : ℕ → Fq} (hp : Holds p.val 1536 f) :
    fips.Matrix.rows m v p ⦃ r => Below q r.val fun c : Fin (6 * 256) =>
      ∑ j, Ntt.elt x j c.modNat * Ntt.ntt (A c.divNat j) c.modNat ⦄ := by
  unfold fips.Matrix.rows
  step as ⟨e, he⟩
  unfold fips.Matrix.rows_loop
  refine range_loop _ 1536 (fun k p => Holds p.val 1536 (upTo k (wide fun c : Fin (6 * 256) =>
    ∑ j, Ntt.elt x j c.modNat * Ntt.ntt (A c.divNat j) c.modNat) f)) _ _ _ he (by simp) ((upTo_zero _ f).symm ▸ hp) ?_ ?_
  · rintro c it it' p hc e hp
    simp only [fips.Matrix.rows_loop.body, e, bind_tc_ok]
    refine spec_bind (row_spec h hv c ⟨c, hc⟩ rfl) fun t ht => spec_bind (write_spec hp c hc ht) fun p1 h1 => ?_
    refine (spec_ok _).2 ⟨p1, rfl, ?_⟩
    rwa [← upTo_succ, wide_lt (m := 6 * 256) _ hc]
  · rintro it p e hp
    simp only [fips.Matrix.rows_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨p, rfl, below_iff.2 hp.upTo'⟩

theorem to_vec_spec (v : Slice U32) : alloc.slice.Slice.to_vec field.Fq.Insts.CoreCloneClone v = ok ⟨v⟩ := by
  obtain ⟨r, e, h⟩ := spec_imp_exists (alloc.slice.Slice.to_vec_spec field.Fq.Insts.CoreCloneClone v fun _ _ => rfl)
  rw [e, h]
theorem deref_val {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := Slice.from_val ..
theorem zeros_spec (k : Usize) : alloc.vec.from_elem field.Fq.Insts.CoreCloneClone field.Fq.ZERO k ⦃ r => Holds r.slice.val k.val 0 ⦄ :=
  spec_mono (alloc.vec.from_elem_spec _ _ k rfl) fun r h => ⟨h.2, fun x hx => by
    rw [show r.slice.val = _ from h.1, getElem!_pos _ _ (by simpa using hx), List.getElem_replicate]; exact zero_val⟩

/-- apply gives A v. -/
theorem apply_spec (h : MatrixIs m rho A) {v : Slice U32} {x : Vec 5 Fq} (hv : Below q v.val x) :
    fips.Matrix.apply m v ⦃ r => Below q r.val (A.app x) ⦄ := by
  unfold fips.Matrix.apply
  simp only [to_vec_spec, secret.Secret.new, secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut,
    secret.Secret.Insts.CoreOpsDerefDeref.deref, alloc.vec.Vec.deref_mut, Std.lift, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (ntt_spec hv) fun s1 h1 => ?_
  step as ⟨k, hk⟩
  refine spec_bind (zeros_spec k) fun z hz => ?_
  refine spec_bind (rows_spec h (by rw [deref_val]; exact h1) (hk ▸ hz)) fun s4 h4 => ?_
  refine spec_bind (inverse_ntt_spec h4) fun s6 h6 => (spec_ok _).2 ?_
  rwa [app_eq] at h6
/-- times gives A v. -/
theorem times_spec (h : MatrixIs m rho A) {v : Slice U32} {x : Vec 5 Fq} (hv : Below q v.val x) :
    fips.Matrix.times m v ⦃ r => Below q r.val (A.app x) ⦄ := apply_spec h hv
theorem matrix_clone (m : fips.Matrix) : fips.Matrix.Insts.CoreCloneClone.clone m = ok m := by
  obtain ⟨a, e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU8 m.rho fun _ _ => rfl)
  obtain ⟨v, e', h⟩ := spec_imp_exists (Slice.clone_spec (clone := field.Fq.Insts.CoreCloneClone.clone) (s := m.entries.slice) fun _ _ => rfl)
  simp only [fips.Matrix.Insts.CoreCloneClone.clone, alloc.vec.CloneVec.clone, e, e', bind_tc_ok, ← h]
end Fips
end Refine.Helped
