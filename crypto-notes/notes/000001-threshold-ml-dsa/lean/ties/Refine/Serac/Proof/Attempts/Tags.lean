import Refine.Serac.Proof.Attempts.Forms
import Refine.Serac.Proof.Attempts.Base
/-! # The tags -/
noncomputable section
namespace Refine.Serac.Proof.Step
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Classical
open seed_engine (Abort run.Run store.Data keys.Keys)
open seed_engine.program (Plan Wire Public Place)
open Refine.SeedEngine.Batch (listed lanesOf Planes)
open Refine.NunatakCores (Cores block chain lines runs pairs placesIn groupsIn inSlot size keeps deg lists slotF place byPlace)
open Refine.NunatakCores.Proof hiding bind_ok
open Refine.NunatakCores.Prep (Mat times plus minus scaled asQ sixteenth toSlot fromSlot placed weighed lineSums HoldsQ HoldsN HoldPlanes chunk
  rankOf polysAt At Left BitOf nats_get red_get map_res_get mulA)
open nunatak_cores.layout (Origin Fresh Slot)
open Turn Attempts
open Refine.SeedEngine.Batch.Proof (members_spec)
open Fips204 (ntt)
variable {r r' : run.Run} {sh : key.Share} {y : State}

theorem mild_tagged (L ring count place form) : Mild (Attempts.tagged L ring count place form) := .forM fun _ => mild_hand _ _ _ _
/-- The signers and their keys in the first kind. -/
theorem first_facts {l L} (hs : FitShare sh) (hL : Shaped sh.group.profile l L) (h : L.tags.val ≠ []) {S : alloc.vec.Vec Usize}
    (hS : nats S.val = listed L.signers.val) : S.val.length = L.tags.val.length ∧ S.val.length ≤ 32 ∧ slots sh.group.profile = 1 ∧
      ∀ j ∈ S.val, 256 * (j.val + 1) ≤ sh.tags.1.val.length ∧ 24 * (j.val + 1) ≤ sh.tags.2.val.length := by
  have t := hL.tags
  have k : sh.group.profile.kind = .First := by by_contra c; simp [c, h] at t
  have z := hs.group.row.first k
  have e : S.val.length = T sh.group.profile := by rw [← hL.order.1.length, ← hS]; simp [nats]
  rw [if_pos k] at t
  refine ⟨e.trans t.symm, by omega, z.2.2.1, fun j hj => ?_⟩
  have := hL.order.1.lt (mem_listed.1 (show j.val ∈ _ from hS ▸ List.mem_map_of_mem (f := fun x : Usize => x.val) hj))
  obtain ⟨a, -, b⟩ := hs.tags
  simp only [Serac.tagged, if_pos k] at a b
  omega
theorem elsF_chunk (v : List seed_engine.fq.F) (n k : ℕ) : (chunk v n k).map elF = elsF (chunk v n k) := rfl

theorem tag_residues_spec (W : Words64) (b : attempts.Batch) {n : ℕ} {u} (hs : FitShare sh) (hL : Shaped sh.group.profile y.carried b.layout)
    (ht : b.layout.tags.val ≠ []) (hn : n ≤ 128) (hc : HoldsQ b.core.val.val y.core) (lc : y.core.length = n * 1536)
    (h : Attempts.tagged b.layout .F n (·.residues.1) (fun v => dataF ((List.range n).map fun k => dot (elsF (chunk sh.tags.1.val 256 v))
      ((List.range 256).map (slotF (polysAt 5 [] 0) ((polysAt 6 y.core k).map ntt))))) b.run = some (.ok u, r')) :
    attempts.Batch.tag_residues b sh ⦃ b' => b' = { b with run := r' } ⦄ := by
  unfold attempts.Batch.tag_residues
  simp only [unc, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  refine spec_bind (members_spec _) fun S hS => ?_
  obtain ⟨s1, s2, -, s3⟩ := first_facts hs hL ht hS
  refine spec_bind (residue_tags_spec W sh.tags.1.deref S.deref b.core.val.deref n (by rw [deref_val]; exact hs.tags.2.1)
    (by simp only [deref_val]; exact fun j hj => (s3 j hj).1) (by rwa [deref_val]) hn (by rw [deref_val, hc.length, lc])
    (by rw [deref_val]; exact hc.1)) fun forms ⟨f1, f2⟩ => ?_
  simp only [deref_val, hS, hc.2] at f1 f2
  have lS : (listed b.layout.signers.val).length = S.val.length := by rw [← hS]; simp [nats]
  refine spec_bind (Pₘ := fun x => x = r') ?_ fun x hx => by rw [hx]; exact (spec_ok _).2 rfl
  unfold attempts.Batch.tag_residues_loop
  refine loop_all _ _ _ (fun k x a => x.1 = a ∧ x.2.val.length = forms.val.length ∧ ∀ v (hv : v < forms.val.length), k ≤ v → x.2.val[v]? = some forms.val[v])
    _ _ _ (by simp; omega) h ⟨rfl, rfl, fun v hv _ => List.getElem?_eq_getElem hv⟩ ?_ ?_
  · rintro i hi it it' ⟨x, g⟩ _ a' nx ⟨rfl, g1, g2⟩ ea
    have hi' : i.val < S.val.length := by simp at hi; omega
    dsimp only at g1 g2
    simp only [attempts.Batch.tag_residues_loop.body, nx, bind_tc_ok, core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default]
    step as ⟨t, et⟩
    simp only [unc]
    step as ⟨z, back, ez, eb⟩
    have ez' : z = forms.val[i.val] := by rw [ez]; exact (List.getElem?_eq_some_iff.1 (g2 _ (by omega) le_rfl)).2
    obtain ⟨k1, k2⟩ := f2 i.val (by omega)
    rw [List.getElem_zip, ← et, ← getElem!_pos (listed _) _ (by omega)] at ea
    dsimp only at ea
    rw [← k2, ← ez'] at ea
    rw [hand_f_eq ea z (by simpa [elsF, ez'] using congrArg List.length k2) (ez' ▸ k1) rfl, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, rfl, by simp [eb, g1], fun v hv hk => ?_⟩
    simp only [eb, alloc.vec.Vec.set_val_eq]
    rw [List.getElem?_set_ne (by omega)]
    exact g2 v hv (by omega)
  · rintro it it' ⟨x, g⟩ nx ⟨h1, -⟩
    simp only [attempts.Batch.tag_residues_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1⟩

theorem tag_bits_spec (W : Words64) (b : attempts.Batch) {u} (hs : FitShare sh) (hL : Shaped sh.group.profile y.carried b.layout)
    (ht : b.layout.tags.val ≠ []) (h : bitTags sh b.layout y b.run = some (.ok u, r')) :
    attempts.Batch.tag_bits b sh ⦃ b' => b' = { b with run := r' } ⦄ := by
  have big := @usize_big
  have hp := hs.group.row
  obtain ⟨c1, -, c2, -⟩ := Att.Shaped.count hp hL
  obtain ⟨V, hV, h⟩ := (Reads.mapM fun w _ => (reads_point w).then (reads_planes _)).bind h
  obtain ⟨lV, h⟩ := need_bind h
  unfold attempts.Batch.tag_bits
  refine spec_bind (small_spec' hp.cores) fun e he => spec_bind (members_spec _) fun S hS => ?_
  obtain ⟨s1, s2, s4, s3⟩ := first_facts hs hL ht hS
  have l1 := hL.slots.1
  step as ⟨l, el⟩
  have w4 := (hL.slots.2 0 (by omega)).2.2.2.2.2.2.2
  rw [getElem!_pos b.layout.slots.val 0 (by omega)] at hV
  rw [← el] at hV w4
  have cn : b.layout.from.len.val = y.count sh.group.profile := by rw [vec_len_val]; exact c1
  refine spec_bind (packed_spec W e l.w.deref b.layout.from.len he (by rwa [deref_val]) (cn ▸ c2) (by rw [deref_val]; exact hV) (cn ▸ lV)) fun all ha => ?_
  rw [cn] at ha
  have lS : (listed b.layout.signers.val).length = S.val.length := by rw [← hS]; simp [nats]
  refine spec_bind (Pₘ := fun x => x = r') ?_ fun x hx => by rw [hx]; exact (spec_ok _).2 rfl
  unfold attempts.Batch.tag_bits_loop
  refine loop_all _ _ _ (fun _ x a => x = a) _ _ _ (by simp; omega) h rfl ?_ ?_
  · rintro i hi it it' x _ a' nx rfl ea
    have hi' : i.val < S.val.length := by simp at hi; omega
    simp only [attempts.Batch.tag_bits_loop.body, nx, bind_tc_ok, unc, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    step as ⟨j, ej⟩
    have hj := (s3 j (ej ▸ List.getElem_mem _)).2
    have := sh.tags.2.property
    step as ⟨a, ea'⟩
    step as ⟨s, es, ls⟩
    have : 24 ≤ s.val.length := by rw [es, List.length_drop]; omega
    step as ⟨k, ek, lk⟩
    have ek' : k.val = chunk sh.tags.2.val 24 j.val := by rw [ek, es, ea']; rfl
    refine spec_bind (bit_tags_spec k all.val.deref (by simpa using lk) c2 (by rw [deref_val]; exact ha)) fun z hz => ?_
    step as ⟨t, et⟩
    have ej' : (listed b.layout.signers.val)[i.val] = j.val := by simp only [← hS, nats, List.getElem_map, ej]
    rw [List.getElem_zip, ← et, ej'] at ea
    dsimp only at ea
    rw [← ek'] at ea
    rw [hand_k_eq ea z (by simpa [elsK, State.count] using congrArg List.length hz) hz, bind_tc_ok]
    simp
  · rintro it it' x nx h1
    simp only [attempts.Batch.tag_bits_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1⟩

end Refine.Serac.Proof.Step
