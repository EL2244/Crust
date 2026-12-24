import Refine.GlazeJoined.Proof.Steer.Offset
/-! # Lines 1 to 4 of SteerJ -/
noncomputable section
namespace Refine.GlazeJoined.Steers
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical ControlFlow Finset
open Common (Bytes Fq q modpm)
open Fips204 (R Rq real decompose w1Encode)
open Mldsa (par ri rq vi used Red AllRed AllUnder IsMatrix ballLoop Poly intProduct read_spec set_get Gives Took)
open Glaze (Vec Ints Small ip setOf cellsOf Q_val N_val)
open Glaze.Steering (Key File FileIs grid sign turn product centring centredScore near commitment challenge Admits keyOf spreadOf)
open Glaze.Steer (lay Has u32 i64 k_le FirstIs slice_read rows_spec clone_array)
open Glaze.Ans (q_eq get_set)
open Glaze.Comb (vec_read format_set)

variable {T : steer.Table} {S : Key} {Φ : File} {n : ℕ} {W : ℕ → ℕ → ℤ}
theorem summed_spec (h : Frame T S Φ n) (x : Slice (Std.Array U16 256#usize)) :
    steer.summed T x ⦃ w => Has u32 w.val x.val.length (Glaze.Steering.image S (cellsOf x.val) n) ⦄ := by
  have hQ := Q_val
  obtain ⟨n1, n2⟩ := h.signers
  obtain ⟨c1, c2⟩ := h.cell
  unfold steer.summed
  step with rows_spec core.clone.CloneU32 (fun _ => rfl) 0#u32 x.len as ⟨out, lo, _⟩
  simp only [lift, bind_tc_ok]
  have en : (UScalar.hcast .I64 T.signers).val = n := by
    rw [UScalar.hcast_val_eq, n1]; exact Int.bmod_eq_of_le (by simp [IScalarTy.numBits]) (by simp only [IScalarTy.numBits]; omega)
  generalize UScalar.hcast .I64 T.signers = t at en
  step as ⟨i2, e2⟩
  have e2' : i2.val = 2046 := by rw [e2, c1]; rfl
  have : t.val * i2.val = n * 2046 := by rw [en, e2']
  step as ⟨half, eh⟩
  let P (r i : ℕ) (y : U32) : Prop := u32 y = Glaze.Steering.image S (cellsOf x.val) n r i
  unfold steer.summed_loop0
  refine index_loop _ (fun k (v : Vec Poly) => Stage (fun _ _ _ => True) P x.val.length k 0 v.val) _ _ _ _ (by simp)
    (.start (by simpa using lo) fun _ _ _ _ => trivial) ?_ ?_
  · rintro k it it' v hk e a
    have hk : k.val < x.val.length := by simpa using hk
    simp only [steer.summed_loop0.body, e, bind_tc_ok]
    unfold steer.summed_loop0_loop0
    refine spec_bind (index_loop _ (fun i (u : Vec Poly) => Stage (fun _ _ _ => True) P x.val.length k.val i u.val)
      (fun u => Stage (fun _ _ _ => True) P x.val.length k.val 256 u.val) _ _ _ (by simp) a ?_ ?_) fun u' b => (spec_ok _).2 ⟨_, rfl, b.next⟩
    · intro i it it' u hi e a
      have hi : i.val < 256 := hi
      have lu := a.1
      simp only [steer.summed_loop0_loop0.body, e, bind_tc_ok, lift]
      step with slice_read x k hk as ⟨a1, e1⟩
      step with read_spec a1 i hi as ⟨c, ec⟩
      have cb : c.val < 2 ^ 16 := c.hBounds
      have d1 : (UScalar.hcast IScalarTy.I64 c).val = c.val := by
        rw [UScalar.hcast_val_eq]
        exact Int.bmod_eq_of_le (by simp [IScalarTy.numBits]) (by simp only [IScalarTy.numBits]; omega)
      generalize UScalar.hcast IScalarTy.I64 c = c' at d1 ⊢
      have : c'.val * T.cell.val = c.val * 4092 := by rw [d1, c1]
      step as ⟨i4, e4⟩
      step as ⟨i5, e5⟩
      step as ⟨i6, e6⟩
      have e6' : i6.val = i5.val % 8380417 := by rw [e6, hQ]; exact Int.tmod_eq_emod_of_nonneg (by omega)
      step as ⟨a2, back, ea, eb⟩
      step as ⟨a3, e9⟩
      refine ⟨_, rfl, ?_⟩
      rw [eb, e9, ea, alloc.vec.Vec.set_val_eq]
      refine a.set _ hi ?_
      have : ((IScalar.hcast UScalarTy.U32 i6).val : ℤ) = i6.val := by rw [IScalar.hcast_val_eq]; simp only [UScalarTy.numBits]; omega
      simp only [P]
      rw [u32, this, e6', Glaze.Steering.image, Glaze.Steer.cells_get _ _ _ hk hi, ← e1, ← ec, c2, q_eq]
      congr 1; omega
    · intro it it' u e a
      simp only [steer.summed_loop0_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, a⟩
  · rintro it it' v e a
    simp only [steer.summed_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, (by simpa using a : Stage _ P x.val.length x.val.length 0 v.val).done⟩

theorem offset_spec (h : Frame T S Φ n) (w : Slice Poly) (hw : Has u32 w.val S.P.k W) (hW : ∀ r i, W r i < q) :
    T.offset w ⦃ u v => u.val.map ip = (placedAt S Φ W).1 ∧ Has u32 v.val S.P.k (placedAt S Φ W).2 ⦄ := by
  have k6 := h.k.1
  unfold steer.Table.offset
  step with alloc.slice.Slice.to_vec_spec _ w (fun x _ => clone_array core.clone.CloneU32 (fun _ => rfl) x) as ⟨v, ev⟩
  step with rows_spec core.clone.CloneU16 (fun _ => rfl) 0#u16 w.len as ⟨c, lc, _⟩
  have lw : w.len.val = S.P.k := by simpa using hw.1
  step with best_spec h w hw hW w.len lw _ _ v (by rw [← hw.1, ev]; rfl) c (lc.trans lw) as ⟨b, e, y, base, b1, b2, b3, b4, b5⟩
  simp only [glaze.centred.File.impl.v0, bind_tc_ok]
  step as ⟨l, el⟩
  rw [← h.format.1] at el
  have l5 : 5 ≤ S.P.l := by rw [h.format.1]; cases T.format <;> decide
  step with rows_spec core.clone.CloneI64 (fun _ => rfl) 0#i64 l as ⟨u, lu, zu⟩
  let U (i : ℕ) := modpm (centring S W Φ b.val i + sign e.val * turn Φ.v0 (e.val % 256) i) q
  unfold steer.Table.offset_loop1
  refine spec_bind (index_loop _ (fun i (x : Vec Ints) => Stage (fun _ _ (z : I64) => z.val = 0) (fun _ i z => z.val = U i) S.P.l 0 i x.val)
    (fun x => Stage (fun _ _ (z : I64) => z.val = 0) (fun _ i z => z.val = U i) S.P.l 0 256 x.val) _ _ _ (by simp)
    (.start (lu.trans el) fun k hk i hi => by rw [zu k (el ▸ hk) i hi]; rfl) ?_ ?_) fun u1 h1 => ?_
  · intro i it it' x hi e' a
    have hi : i.val < 256 := hi
    have lx := a.1
    simp only [steer.Table.offset_loop1.body, e', bind_tc_ok, lift]
    step with start_spec e b3 as ⟨i1, e1⟩
    step as ⟨j, ej⟩
    step as ⟨i2, e2⟩
    have jl : j.val % 256 < 256 := Nat.mod_lt _ (by decide)
    have vb := abs_le.1 (h.file.2 _ jl)
    refine spec_bind (?_ : WP.spec _ fun s : I32 => s.val = sign e.val * turn Φ.v0 (e.val % 256) i.val ∧ |s.val| ≤ 2 ^ 23) fun s hs => ?_
    · rw [← lay_start _ _ _ b3 hi, ← e1, ← ej, lay_mod _ _ (by omega), ← e2]
      split
      · rename_i c
        step as ⟨i3, e3⟩
        step with read_spec T.file.v0 i3 (e3 ▸ jl) as ⟨z, ez⟩
        rw [if_pos (by rw [c]; rfl), ez, e3, h.file.1.v0 _ jl]; exact ⟨rfl, abs_le.2 vb⟩
      · rename_i c
        step as ⟨i3, e3⟩
        step with read_spec T.file.v0 i3 (e3 ▸ jl) as ⟨z, ez⟩
        have : z.val = Φ.v0 (j.val % 256) := by rw [ez, e3, h.file.1.v0 _ jl]
        step as ⟨t, et⟩
        rw [if_neg (fun d => c (by scalar_tac)), et, this, abs_neg]; exact ⟨rfl, abs_le.2 vb⟩
    step with read_spec y i hi as ⟨i3, e3⟩
    have yr := Glaze.Steer.centre_range Φ (fun i => (W 0 i + turn (S.col 1 0) b.val i) % q) i.val
    have y3 : i3.val = centring S W Φ b.val i.val := by rw [e3, b4 _ hi]
    have sb := abs_le.1 hs.2
    have c3 : (IScalar.cast .I64 i3).val = i3.val := by scalar_tac
    have c4 : (IScalar.cast .I64 s).val = s.val := by scalar_tac
    change _ ≤ centring S W Φ b.val i.val ∧ centring S W Φ b.val i.val < _ at yr
    step as ⟨i6, e6⟩
    step with Mldsa.reduce_signed_spec i6 (by omega) as ⟨i7, e7⟩
    step with Mldsa.centre_spec i7 (of_residue e7).1 as ⟨i8, e8⟩
    step as ⟨a1, back, ea, eb⟩
    step as ⟨a2, e9⟩
    refine ⟨_, rfl, ?_⟩
    rw [eb, e9, ea, alloc.vec.Vec.set_val_eq]
    refine a.set _ hi ?_
    have : (IScalar.cast .I64 i8).val = i8.val := by scalar_tac
    simp only [U]
    rw [this, e8, e7, e6, c3, c4, y3, hs.1, modpm, modpm, Int.emod_emod_of_dvd _ dvd_rfl]
  · intro it it' x e' a
    simp only [steer.Table.offset_loop1.body, e', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, a⟩
  have l1 := h1.1
  step as ⟨a2, back, ea, eb⟩
  step as ⟨a3, e3⟩
  let V (r i : ℕ) := (W r i + product (S.col 0 r) U i + turn (S.col 1 r) b.val i) % q
  let old (r i : ℕ) (z : U32) : Prop := u32 z = centred S Φ W b.val r i
  let new (r i : ℕ) (z : U32) : Prop := u32 z = V r i
  unfold steer.Table.offset_loop2
  refine spec_bind (index_loop _ (fun r (x : Vec Poly) => Stage old new S.P.k r 0 x.val) (fun x => Has u32 x.val S.P.k V) _ _ _ (by simp)
    (.start b5.1 b5.2) ?_ ?_) fun v1 hv1 => (spec_ok _).2 ?_
  · intro r it it' x hr e' a
    rw [lw] at hr
    simp only [steer.Table.offset_loop2.body, e', bind_tc_ok]
    unfold steer.Table.offset_loop2_loop0
    refine spec_bind (index_loop _ (fun i (x : Vec Poly) => Stage old new S.P.k r.val i x.val) (fun x => Stage old new S.P.k r.val 256 x.val)
      _ _ _ (by simp) a ?_ ?_) fun u' b => (spec_ok _).2 ⟨_, rfl, b.next⟩
    · intro i it it' x hi e' a
      have hi : i.val < 256 := hi
      have lx := a.1
      simp only [steer.Table.offset_loop2_loop0.body, e', bind_tc_ok]
      step with vec_read x r (by omega) as ⟨z, ez⟩
      step with read_spec z i hi as ⟨i1, e1⟩
      step with vec_read T.moved r (h.moved.1 ▸ hr) as ⟨m, em⟩
      step with start_spec e b3 as ⟨i2, e2⟩
      step as ⟨i3, e3⟩
      step with read_spec m i3 (by omega : i3.val < 768) as ⟨i4, e4⟩
      have g1 : u32 i1 = centred S Φ W b.val r.val i.val := by rw [e1, ez]; exact a.here hr hi
      have g4 : u32 i4 = sign e.val * turn (product (S.col 0 r.val) Φ.v0) (e.val % 256) i.val % q := by
        rw [e4, em, h.moved.2 _ hr _ (by omega), e3, e2, lay_start _ _ _ b3 hi]
      step with Mldsa.add_spec i1 i4 (of_residue g1).1 (of_residue g4).1 as ⟨i5, r5, e5⟩
      step as ⟨a2, back, ea, eb⟩
      step as ⟨a3, e6⟩
      refine ⟨_, rfl, ?_⟩
      rw [eb, e6, ea, alloc.vec.Vec.set_val_eq]
      refine a.set _ hi (residue r5 ?_)
      have ts := (ZMod.intCast_eq_intCast_iff' _ _ q).2 (Glaze.Steer.times_shift (S.col 0 r.val) (centring S W Φ b.val) Φ.v0 (sign e.val)
        (e.val % 256) i.val (Nat.mod_lt _ (by decide)) hi)
      rw [e5, (of_residue g1).2, (of_residue g4).2]
      have ts' : ((product (S.col 0 r.val) U i.val : ℤ) : Fq) = _ := ts
      simp only [Int.cast_add, ts', Int.cast_mul, ZMod.intCast_mod]
      ring
    · intro it it' x e' a
      simp only [steer.Table.offset_loop2_loop0.body, e', bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, a⟩
  · intro it it' x e' a
    simp only [steer.Table.offset_loop2.body, e', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, (lw ▸ a : Stage old new S.P.k S.P.k 0 x.val).done⟩
  simp only [placedAt, ← b1]
  refine ⟨List.ext_getElem (by rw [List.length_map, eb, alloc.vec.Vec.set_val_eq, List.length_set, l1, List.length_map, List.length_range]) fun j j1 j2 => ?_, hv1⟩
  rw [List.getElem_map, List.getElem_map, List.getElem_range]
  refine Glaze.ip_ext fun i hi => ?_
  have jl : j < S.P.l := by rwa [List.length_map, List.length_range] at j2
  have g := h1.2 j jl i hi
  rw [Vector.getElem_ofFn, ← getElem!_pos _ j, eb, alloc.vec.Vec.set_val_eq, get_set _ _ _ _ (by simp; omega)]
  by_cases c0 : j = 0
  · rw [if_pos (.inr ⟨c0, hi⟩)] at g
    rw [if_neg (by simp; omega), if_pos c0, g]
  · rw [if_neg (by omega)] at g
    rw [if_neg c0]
    by_cases c1 : j = 1
    · subst c1
      rw [if_pos (by simp), e3, set_get _ _ _ _ (by omega : b.val < 256), ea, ← getElem!_pos u1.val _ (by show 1 < _; omega)]
      by_cases d : i = b.val
      · rw [if_pos d, if_pos ⟨rfl, d⟩]; rfl
      · rw [if_neg d, if_neg (fun x => d x.2)]; exact g
    · rw [if_neg (by simpa using c1), if_neg (fun x => c1 x.1), g]

end Refine.GlazeJoined.Steers
