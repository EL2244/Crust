import Refine.SeedEngineFirm.Proof.Fit.Through
/-! # The same sums modulo the large prime and modulo 2^n -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Fit
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Finset Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.firm.fit (At)
variable {t : keys.Terms} {far : Prop} {a : At} {H : ℕ} {U : U32} (S : Setting t far a H U.val) (all : Slice Usize) (ha : nats all.val = listed H) (d : Slice store.Data)
  (h0 : 0 < (listed H).length)
include S ha h0

theorem through_large_spec {len : ℕ} (hl : len ≤ Usize.max) (x : U64) {y} (hx : Large.IsP x y) {v : ℕ → ℕ → Large.Fp}
    (hd : List.Forall₂ (fun x l => Cells Large.IsP (rowOf x) len (v l)) d.val (listed H)) :
    firm.fit.through_large all d U x ⦃ r => Cells Large.IsP r.val len fun i => lagr Large.pointP (members U.val) y (v · i) ⦄ := by
  unfold firm.fit.through_large firm.fit.through_large_loop
  have q0 := (along_at hd h0).1
  simp only [slice_at d 0#usize (hd.length_eq ▸ h0), bind_tc_ok, show (0#usize : Usize).val = 0 from rfl]
  step with row_spec d.val[0]! (by omega) as ⟨p0, hp0⟩
  step with fromElem_spec core.clone.CloneU64 0#u64 rfl p0.len as ⟨s, hs⟩
  rw [vec_len_val, hp0, q0] at hs
  refine sum_loop (fun (x : alloc.vec.Vec U64) => Cells Large.IsP x.val len) _ v _ ha S.panel _ (by simp) s
    (hs ▸ Cells.fill Large.isP_zero _) ?_ fun it it' x e => by simp [firm.fit.through_large_loop.body, e]
  intro i it it' z u h1 h2 h3 m nx hz
  have q := along_at hd h3
  simp only [firm.fit.through_large_loop.body, nx, bind_tc_ok, uncurry_apply_pair, slice_at all i h1, slice_at d i (hd.length_eq ▸ h3),
    alloc.vec.Vec.deref_mut, lift.eq_1 (_ : Slice _ × _)]
  generalize all.val[i.val]! = l at h2 m ⊢
  refine part_turn U _ (mem_members.1 m).1 fun _ => ?_
  step with weight_large_spec U l x hx (mem_members.1 m).1 as ⟨w, hw⟩
  step with row_spec d.val[i.val]! (by rw [q.1]; exact hl) as ⟨p, hp⟩
  step as ⟨p1, hp1⟩
  step as ⟨p2, hp2⟩
  rw [← hp, ← h2, ← hp1, ← hp2, ← deref_val] at q
  have add : firm.fit.add_large z.slice p2.deref w ⦃ r => Cells Large.IsP r.val len
      fun j => u j + share Large.pointP (members U.val) y l.val * v l.val j ⦄ := by
    unfold firm.fit.add_large firm.fit.add_large_loop
    refine cells_loop _ (·.val) (fun _ _ => True) _ _ _ _ hz.1 hz trivial ?_ fun it it' x e h _ => by simpa [firm.fit.add_large_loop.body, e] using h
    intro j it it' z hj e lz hz _
    simp only [firm.fit.add_large_loop.body, e, bind_tc_ok, uncurry_apply_pair, slice_at z j (by omega), slice_at p2.deref j (by rw [q.1]; omega)]
    step with Large.mulP _ _ hw (q.2 _ hj) as ⟨b, hb⟩
    step with Large.addP _ _ hz hb as ⟨c, hc⟩
    simp only [slice_put z j c (by omega), bind_tc_ok]
    exact (spec_ok _).2 ⟨_, c, rfl, Slice.set_val_eq .., hc⟩
  step with add as ⟨r, hr⟩
  exact ⟨_, rfl, hr⟩

/-- m planes of count words whose points read as u in n bits. -/
def Spots (m n count : ℕ) (l : List U64) (u : ℕ → Lam n) : Prop := l.length = m * count ∧ ∀ i < count, Gr.pt m count (zetaL m n) l i = u i
variable {e : small.Small} (he : IsSmall e (degreeOf t)) (n : Usize) (h1 : 1 ≤ n.val) (hn : n.val < 64) (label : U8) (hl : label.val < 2 ^ degreeOf t)
  {count : ℕ} {v : ℕ → ℕ → Lam n.val}
include he h1 hn hl
theorem through_z_spec (hd : List.Forall₂ (fun x l => ∃ z, x = .Wide z ∧ Spots (degreeOf t) n.val count z.val (v l)) d.val (listed H)) :
    firm.fit.through_z e n all d U label ⦃ r => Under n.val r.val ∧ Spots (degreeOf t) n.val count r.val
      fun i => lagr (pointZ (degreeOf t) n.val) (members U.val) (digits (zetaL (degreeOf t) n.val) label.val) (v · i) ⦄ := by
  unfold firm.fit.through_z
  obtain ⟨z0, e0, q0, -⟩ := along_at hd h0
  have two := two_pow_L (n := n.val) le_rfl
  simp only [slice_at d 0#usize (hd.length_eq ▸ h0), bind_tc_ok, show (0#usize : Usize).val = 0 from rfl]
  step with row_spec d.val[0]! (by simp [e0, rowOf, wideOf, lsOf, largeOf]) as ⟨p0, hp0⟩
  step with fromElem_spec core.clone.CloneU64 0#u64 rfl p0.len as ⟨s, hs⟩
  rw [vec_len_val, hp0, show (rowOf d.val[0]!).length = degreeOf t * count by simpa [e0, rowOf, wideOf, lsOf, largeOf] using q0] at hs
  have main : firm.fit.through_z_loop ⟨0#usize, all.len⟩ e n all d U label s ⦃ r => Spots (degreeOf t) n.val count r.val
      fun i => lagr (pointZ (degreeOf t) n.val) (members U.val) (digits (zetaL (degreeOf t) n.val) label.val) (v · i) ⦄ := by
    unfold firm.fit.through_z_loop
    refine sum_loop (fun (x : alloc.vec.Vec U64) => Spots (degreeOf t) n.val count x.val) _ v _ ha S.panel _ (by simp) s
      ⟨by simp [hs], fun i _ => sum_eq_zero fun c _ => ?_⟩ ?_ fun it it' x e => by simp [firm.fit.through_z_loop.body, e]
    · rw [hs, Residue.replicate_zero rfl]; simp
    intro i it it' z u k1 k2 k3 m nx hz
    obtain ⟨y, ey, q⟩ := along_at hd k3
    simp only [firm.fit.through_z_loop.body, nx, bind_tc_ok, uncurry_apply_pair, slice_at all i k1, slice_at d i (hd.length_eq ▸ k3),
      alloc.vec.Vec.deref_mut, lift.eq_1 (_ : Slice _ × _), ey, store.Data.wide]
    generalize all.val[i.val]! = l at k2 m ⊢
    refine part_turn U _ (mem_members.1 m).1 fun _ => ?_
    step with lagrange_wide S.valid he h1 hn.le U l label hl S.lt (members_lt S.holders m) as ⟨w, hw⟩
    step with Gr.add_scaled_spec ⟨two_pow_L hn.le, (zetaL_spec he.1 h1).1⟩ he count z.slice y.deref w n two_pow_L hz.1 (by simpa using q.1) as ⟨r, r1, r2⟩
    rw [elG, intoL_along he.1 h1, Gr.along_el] at hw
    exact ⟨_, rfl, r1, fun j hj => by simp only [← hz.2 j hj, ← (k2 ▸ q).2 j hj, ← hw]; exact (r2 j hj).trans (by rw [deref_val]; rfl)⟩
  step with main as ⟨r, hr⟩
  simp only [alloc.vec.Vec.deref_mut, Std.lift, bind_tc_ok, uncurry_apply_pair]
  step with Gr.cut_spec r.slice n hn as ⟨c, hc⟩
  replace hc : nats c.val = (nats r.val).map (· % 2 ^ n.val) := hc
  refine ⟨fun x hx => ?_, by simpa [← hr.1] using congrArg List.length hc, fun i hi => (sum_congr rfl fun j hj => ?_).trans (hr.2 i hi)⟩
  · have : x.val ∈ nats c.val := List.mem_map_of_mem hx
    rw [hc] at this
    obtain ⟨y, -, ey⟩ := List.mem_map.1 this
    exact ey ▸ Nat.mod_lt _ (by positivity)
  · have := Gr.plane_le (count := count) (mem_range.1 hj)
    have lt : j * count + i < (nats r.val).length := by rw [nats_length, hr.1]; omega
    rw [vec_mk_val, nats_bang, nats_bang, hc, getElem!_pos _ _ (by simpa using lt), List.getElem_map, cast_mod_pow two, getElem!_pos (nats r.val) _ lt]
theorem through_l_spec (W : Words64) (hd : List.Forall₂ (fun x l => Cells (elL n.val · = ·) (lsOf x) count (v l)) d.val (listed H)) :
    firm.fit.through_l e n all d U label ⦃ r => Cells (IsL n.val) r.val count
      fun i => lagr (pointZ (degreeOf t) n.val) (members U.val) (digits (zetaL (degreeOf t) n.val) label.val) (v · i) ⦄ := by
  unfold firm.fit.through_l firm.fit.through_l_loop
  have q0 := (along_at hd h0).1
  simp only [slice_at d 0#usize (hd.length_eq ▸ h0), bind_tc_ok, show (0#usize : Usize).val = 0 from rfl]
  step as ⟨p0, hp0⟩
  step with fromElem_spec lam.Lam.Insts.CoreCloneClone lam.Lam.ZERO rfl p0.len as ⟨s, hs⟩
  rw [show p0.len.val = count by simpa [hp0] using q0] at hs
  step with Polys.lam_powers W e he n h1 hn as ⟨z, hz⟩
  refine sum_loop (fun (x : alloc.vec.Vec lam.Lam) => Cells (IsL n.val) x.val count) _ v _ ha S.panel _ (by simp) s
    (hs ▸ Cells.fill (Polys.lam_zero _) _) ?_ fun it it' x e => by simp [firm.fit.through_l_loop.body, e]
  intro i it it' x u k1 k2 k3 m nx hx
  have q := along_at hd k3
  simp only [firm.fit.through_l_loop.body, nx, bind_tc_ok, uncurry_apply_pair, slice_at all i k1, slice_at d i (hd.length_eq ▸ k3),
    alloc.vec.Vec.deref_mut, lift.eq_1 (_ : Slice _ × _)]
  generalize all.val[i.val]! = l at k2 m ⊢
  refine part_turn U _ (mem_members.1 m).1 fun _ => ?_
  step with lagrange_wide S.valid he h1 hn.le U l label hl S.lt (members_lt S.holders m) as ⟨g, hg⟩
  step with Polys.lam_embed he.1 z.deref g n h1 hn (by simpa using hz) as ⟨w, hw⟩
  step as ⟨p, hp⟩
  rw [← hp, ← k2] at q
  have add : firm.fit.add_whole x.slice p w n ⦃ r => Cells (IsL n.val) r.val count fun j => u j + elL n.val w * v l.val j ⦄ := by
    unfold firm.fit.add_whole firm.fit.add_whole_loop
    refine cells_loop _ (·.val) (fun _ _ => True) _ _ _ _ hx.1 hx trivial ?_ fun it it' x e h _ => by simpa [firm.fit.add_whole_loop.body, e] using h
    intro j it it' y hj e ly hy _
    simp only [firm.fit.add_whole_loop.body, e, bind_tc_ok, uncurry_apply_pair, slice_at y j (by omega), slice_at p j (by rw [q.1]; omega)]
    step with Polys.lam_times _ w n hn as ⟨b, hb⟩
    step with Polys.lam_plus _ b n hn as ⟨c, hc⟩
    simp only [slice_put y j c (by omega), bind_tc_ok]
    exact (spec_ok _).2 ⟨_, c, rfl, Slice.set_val_eq .., by rwa [hb.2, hy.2, q.2 _ hj, mul_comm] at hc⟩
  step with add as ⟨r, hr⟩
  exact ⟨_, rfl, by rwa [hw.2, hg] at hr⟩

end Refine.SeedEngineFirm.Proof.Fit
