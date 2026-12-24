import Refine.MoulinMajorityFull.Proof.SteerBase
/-! # The table of offsets in pick.rs, and the score of one offset -/
open Common Moulin.Proof
open Rust moulin_majority_full.pick
namespace Refine.MoulinMajorityFull.Steer
open Aeneas Aeneas.Std Result Aeneas.Std.WP Shared.Games Finset moulin_majority_full

def Phased (l : List U16) (P : Digits) : Prop :=
  Filled (fun k (x : U16) => ∀ h : k < 6 * 256, (x.val : ZMod (2 ^ 14)) = P ⟨k, h⟩) 1536 l
theorem Phased.at {l : List U16} {P : Digits} (h : Phased l P) (m : Fin (6 * 256)) :
    ((l[m.val]!).val : ZMod (2 ^ 14)) = P m := h.2 m m.isLt m.isLt
theorem phased_of_below {l : List U16} {P : Digits} (h : Rust.Below (2 ^ 14) l P) : Phased l P := by
  have := (map_ofFn (fun x : U16 => x.val) l _).1 h
  exact ⟨this.1, fun k _ hk => by rw [this.2 ⟨k, hk⟩, ZMod.natCast_zmod_val]⟩
/-- The table holds 12 rows, for the columns 0 and 1 of A. The row at the place 6 j + i holds the entry a of row i and
column j as -a, a and -a, each coefficient scaled to 14 bits. -/
def TableIs (t : OffsetTable) (A : Mat) : Prop :=
  Filled (fun k (r : Array U16 768#usize) => ∀ n < 768,
    (r.val[n]!).val = (row (A (.ofNat 6 k) (.ofNat 5 (k / 6))) n).val) 12 t.rows.val
variable {t : OffsetTable} {A : Mat}

theorem added_spec (ht : TableIs t A) (w : Slice U16) {P : Digits} (hw : Phased w.val P) (j e : Usize) (jj : Fin 5)
    (hj : j.val = jj.val) (h2 : j.val < 2) (he : e.val < 512) :
    t.added w j e ⦃ r => Phased r.val (P + enc' 14 (rot (e.val : ZMod 512) (column A jj))) ⦄ := by
  unfold OffsetTable.added OffsetTable.added_loop
  refine spec_bind (start_spec e he) fun s hs => ?_
  simp only [LEN_K_eq, bind_tc_ok]
  have hs' : s.val ≤ 512 := hs ▸ start_le he
  refine push_loop _ 1536#usize 0 _ _ (filled_nil _) ?_ ?_
  · intro m it it' v hm e' hl
    have hm' : m.val < 1536 := hm
    unfold OffsetTable.added_loop.body
    dsimp only; rw [e', ROWS_eq]; simp only [bind_tc_ok]
    refine spec_bind (slice_get w m (hw.1 ▸ hm')) fun x hx => ?_
    have hN := N_val
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    refine spec_bind (vec_get t.rows i4 (by rw [ht.1]; scalar_tac)) fun a ha => ?_
    step as ⟨i5, h5⟩
    step as ⟨i6, h6⟩
    refine spec_bind (array_get a i6 (by scalar_tac)) fun y hy => ?_
    simp only [Std.lift, bind_tc_ok]
    step as ⟨v', hv⟩
    refine ⟨_, _, rfl, hv, fun h => ?_⟩
    have e4 : i4.val = 6 * jj.val + m.val / 256 := by scalar_tac
    have e6 : i6.val = start e.val + m.val % 256 := by scalar_tac
    rw [core.num.U16.wrapping_add_val_eq, size16, cast_add, Pi.add_apply, turned_eq A jj he, hx, hy, ha,
      ht.2 _ (by omega) _ (by omega), ZMod.natCast_zmod_val, e4, e6]
    simp only [Nat.zero_add] at h ⊢
    rw [hw.at ⟨m, h⟩]
    congr 3
    · exact Fin.ext (by simp [Fin.divNat]; omega)
    · exact Fin.ext (by simp; omega)
  · intro it v e'
    unfold OffsetTable.added_loop.body
    dsimp only; rw [e']; simp only [bind_tc_ok]; rfl
theorem phases_spec (ht : TableIs t A) (w : Slice U16) {P : Digits} (hw : Phased w.val P) (k : Usize) (kk : Fin 8192)
    (hk : k.val = kk.val) : phases t w k ⦃ r => Rust.Below (2 ^ 14) r.val (moved A P kk) ⦄ := by
  unfold phases phases_loop
  have := kk.isLt
  step as ⟨i, hi⟩
  refine spec_bind (added_spec ht w hw 0#usize i 0 rfl (by simp) (by omega)) fun v hv => ?_
  step as ⟨i1, h1⟩
  refine spec_bind (added_spec ht v.deref ((deref_val v).symm ▸ hv) 1#usize i1 1 rfl (by simp) (by omega)) fun p hp => ?_
  rw [hi, h1, hk, ZMod.natCast_mod] at hp
  change Phased p.val (moved A P kk) at hp
  generalize moved A P kk = Q at *
  simp only [LEN_K_eq, bind_tc_ok]
  refine span_all _ 1536 (fun m (s : alloc.vec.Vec U16) => Phased s.val Q ∧ ∀ n < m, (s.val[n]!).val < 2 ^ 14) _ _ _ rfl (by simp)
    ⟨hp, fun _ h => absurd h (Nat.not_lt_zero _)⟩ ?_ ?_
  · rintro m it it' s hm e ⟨a, b⟩
    have lm : m.val < s.val.length := a.1 ▸ hm
    unfold phases_loop.body
    dsimp only; rw [e, MASK_eq]; simp only [bind_tc_ok, alloc.vec.Vec.index_mut_slice_index]
    refine spec_bind (alloc.vec.Vec.index_mut_usize_spec s m lm) ?_
    rintro ⟨x, back⟩ ⟨hx, rfl⟩
    have ex : (x &&& 16383#u16).val = (s.val[m.val]!).val % 2 ^ 14 := by
      rw [UScalar.val_and, getElem!_pos s.val m.val lm, ← show x = _ from hx]; exact and_mask _ 14
    simp only [Std.lift, bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, ⟨by simpa using a.1, fun n hn h => ?_⟩, fun n hn => ?_⟩ <;>
      rw [alloc.vec.Vec.set_val_eq, set_get _ _ _ _ lm] <;> split
    · subst n; rw [ex, ZMod.natCast_mod]; exact a.2 _ hn h
    · exact a.2 _ hn h
    · rw [ex]; exact Nat.mod_lt _ (by decide)
    · exact b n (by omega)
  · rintro it s e ⟨a, b⟩
    unfold phases_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, (map_ofFn _ _ _).2 ⟨a.1, fun m => by
      rw [← a.at m, ZMod.val_natCast_of_lt (b m m.isLt)]⟩⟩

theorem row_score_spec (base turned : Slice U16) {shift : I32} (hf : shift.val = -390) (hb : base.val.length = 256) (hu : turned.val.length = 256) :
    row_score base turned shift ⦃ r =>
      r.val = ∑ n ∈ range 256, cost (((base.val[n]!).val + (turned.val[n]!).val) % 2 ^ 16) ⦄ := by
  unfold row_score row_score_loop
  refine span_all _ 256 (fun i (s : U32) => s.val = ∑ n ∈ range i, cost (((base.val[n]!).val + (turned.val[n]!).val) % 2 ^ 16))
    _ _ _ N_val (by simp) rfl ?_ ?_
  · intro i it it' s hi e h
    unfold row_score_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    refine spec_bind (slice_get base i (by omega)) fun x hx => ?_
    refine spec_bind (slice_get turned i (by omega)) fun y hy => ?_
    simp only [Std.lift, bind_tc_ok]
    refine spec_bind (cost_spec _ hf) fun c hc => (spec_ok _).2 ⟨_, rfl, ?_⟩
    have b := costs_le (fun n => ((base.val[n]!).val + (turned.val[n]!).val) % 2 ^ 16) (i.val + 1)
    rw [core.num.U16.wrapping_add_val_eq, size16, hx, hy] at hc
    rw [core.num.U32.wrapping_add_val_eq, size32, h, hc, ← sum_range_succ]
    exact Nat.mod_eq_of_lt (by omega)
  · intro it s e h
    unfold row_score_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]; exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem total_spec (ht : TableIs t A) (base : Slice U16) {P : Digits} (hw : Phased base.val P) (e : Usize)
    (he : e.val < 512) {shift : I32} (hf : shift.val = -390) : t.total base e shift ⦃ r => r.val = score (P + enc' 14 (rot (e.val : ZMod 512) (column A 0))) ⦄ := by
  unfold OffsetTable.total OffsetTable.total_loop
  refine spec_bind (start_spec e he) fun s hs => ?_
  simp only [ROWS_eq, bind_tc_ok]
  have hs' : s.val ≤ 512 := hs ▸ start_le he
  let p (l n : ℕ) : ℕ := ((base.val[256 * l + n]!).val + ((t.rows.val[l]!).val[s.val + n]!).val) % 2 ^ 16
  refine span_all _ 6 (fun i (x : U32) => x.val = ∑ l ∈ range i, ∑ n ∈ range 256, cost (p l n)) _ _ _ rfl (by simp) rfl ?_ ?_
  · intro i it it' x hi e' h
    unfold OffsetTable.total_loop.body
    dsimp only; rw [e']; simp only [bind_tc_ok]
    have hN := N_val
    have hl := hw.1
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step as ⟨a, ha, ha'⟩
    refine spec_bind (vec_get t.rows i (by rw [ht.1]; omega)) fun r hr => ?_
    step as ⟨i4, h4⟩
    step as ⟨b, hb, hb'⟩
    refine spec_bind (row_score_spec a b hf (by scalar_tac) (by scalar_tac)) fun c hc => ?_
    have hc' : c.val = ∑ n ∈ range 256, cost (p i.val n) := by
      refine hc.trans (sum_congr rfl fun n hn => ?_)
      have := mem_range.1 hn
      rw [ha, hb, List.getElem!_slice _ _ _ _ (by scalar_tac), List.getElem!_slice _ _ _ _ (by scalar_tac), h1, hN, hr]
      simp only [p, Array.val_to_slice]
    have b := rows_le p (i.val + 1)
    rw [sum_range_succ, ← h, ← hc'] at b
    step as ⟨y, hy⟩
    exact ⟨_, rfl, by rw [hy, sum_range_succ, h, hc']⟩
  · intro it x e' h
    unfold OffsetTable.total_loop.body
    dsimp only; rw [e']; simp only [bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h.trans (score_rows _ p fun m => ?_)⟩
    have := m.modNat.isLt
    have := m.divNat.isLt
    have em : 256 * m.divNat.val + m.modNat.val = m.val := Nat.div_add_mod ..
    rw [cast_add, Pi.add_apply, turned_eq A 0 he, em, hw.at m, ht.2 _ (by omega) _ (by omega), ZMod.natCast_zmod_val, hs]
    congr 3
    · exact Fin.ext (Nat.mod_eq_of_lt m.divNat.isLt)
    · exact Fin.ext (by simp; omega)
end Refine.MoulinMajorityFull.Steer
