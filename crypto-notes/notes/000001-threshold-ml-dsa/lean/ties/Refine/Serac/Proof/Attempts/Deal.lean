import Refine.Serac.Proof.Attempts.Mild
/-! # Dealt bits -/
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
open Refine.NunatakCores.Prep (digits_of_spec)
open nunatak_cores (batch.deal batch.deal_loop batch.deal_loop.body batch.deal_one batch.deal_one_loop0 batch.deal_one_loop0.body batch.deal_one_loop1
  batch.deal_one_loop1.body)
variable {r r' : run.Run}

theorem enter_bit {w : Wire} {l : List ℕ} {b : ℕ} {u} (h : enter w (l.map (·.testBit b)) r = some (u, r')) (v : alloc.vec.Vec U64) (hv : BitOf v.val b l) :
    run.Run.enter_bits r w v = ok r' :=
  enter_bits_eq h v (by simpa using hv.1) fun i hi => by
    rw [hv.2, List.getElem_map, getElem!_pos l i (by simpa using hi)]
theorem inputs_loop (v : alloc.vec.Vec (alloc.vec.Vec Usize)) (i n : Usize) (d) {l : List ℕ} {u} (hi : i.val < v.val.length)
    (hv : v.val[i.val].val.length = n.val) (hn : 22 ≤ n.val ∧ n.val ≤ 31) (hd : Left d.val.val (n.val + 1) 0 l)
    (h : (v.val[i.val].val.zipIdx.forM fun w => enter w.1 (l.map (·.testBit (if 22 < w.2 then w.2 + 1 else w.2)))) r = some (.ok u, r')) :
    batch.deal_one_loop0 ⟨0#usize, n⟩ r v i d ⦃ s => s = r' ⦄ := by
  unfold batch.deal_one_loop0
  refine loop_each _ _ _ (fun e s a => s.1 = a ∧ Left s.2.val.val (n.val + 1) (if 22 < e then e + 1 else e) l) _ n _ hv.symm h ⟨rfl, hd⟩ ?_ ?_
  · rintro e he it it' ⟨s, d⟩ a a' nx ⟨rfl, h3⟩ ea
    have ld := h3.1
    simp only [batch.deal_one_loop0.body, nx, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, core.mem.take,
      alloc.vec.Vec.Insts.CoreDefaultDefault.default] at ld ⊢
    step as ⟨u, eu⟩
    subst eu
    step as ⟨w, ew⟩
    have hb : (UScalar.cast_fromBool .Usize (e > 22#usize)).val = if 22 < e.val then 1 else 0 := by
      by_cases t : 22 < e.val <;> simp [t]
    have : (UScalar.cast_fromBool .Usize (e > 22#usize)).val ≤ 1 := by rw [hb]; split <;> omega
    step as ⟨k, ek⟩
    have ek' : k.val = if 22 < e.val then e.val + 1 else e.val := by
      rw [ek, hb]; split <;> rfl
    have : k.val < d.val.val.length := by rw [ek']; split <;> omega
    step as ⟨z, back, ez, eb⟩
    dsimp only at ea
    rw [← ew, ← ek'] at ea
    rw [enter_bit ea z (ez ▸ h3.2 _ this (by omega)), bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, rfl, ?_⟩
    simp only [eb, alloc.vec.Vec.set_val_eq]
    exact (h3.set (by omega) _).mono (by rw [ek']; split <;> split <;> omega)
  · rintro it it' ⟨s, d⟩ nx ⟨h1, -⟩
    simp only [batch.deal_one_loop0.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1⟩
theorem set_loop (v : alloc.vec.Vec Usize) (g n : Usize) (d) {top : ℕ} {l : List ℕ} {u} (hv : v.val.length = n.val)
    (hn : n.val = g.val + top ∧ g.val ≤ 23 ∧ top ≤ 9) (hd : Left d.val.val (23 + top) 0 l)
    (h : (v.val.zipIdx.forM fun w => enter w.1 (l.map (·.testBit (23 - g.val + w.2)))) r = some (.ok u, r')) :
    batch.deal_one_loop1 ⟨0#usize, n⟩ r g v d ⦃ s => s = r' ⦄ := by
  unfold batch.deal_one_loop1
  refine loop_each _ _ _ (fun e s a => s.1 = a ∧ Left s.2.val.val (23 + top) (23 - g.val + e) l) _ n _ hv.symm h ⟨rfl, hd.mono (by omega)⟩ ?_ ?_
  · rintro e he it it' ⟨s, d⟩ a a' nx ⟨rfl, h3⟩ ea
    have ld := h3.1
    simp only [batch.deal_one_loop1.body, nx, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, core.mem.take,
      alloc.vec.Vec.Insts.CoreDefaultDefault.default] at ld ⊢
    step as ⟨w, ew⟩
    step as ⟨j, ej⟩
    step as ⟨k, ek⟩
    have : k.val < d.val.val.length := by omega
    step as ⟨z, back, ez, eb⟩
    dsimp only at ea
    rw [← ew, show 23 - g.val + e.val = k.val by omega] at ea
    rw [enter_bit ea z (ez ▸ h3.2 _ this (by omega)), bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, rfl, ?_⟩
    simp only [eb, alloc.vec.Vec.set_val_eq]
    exact (h3.set (by omega) _).mono (by omega)
  · rintro it it' ⟨s, d⟩ nx ⟨h1, -⟩
    simp only [batch.deal_one_loop1.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1⟩

/-- The step of deal for summand number i. -/
def dealOne (F : Fresh) (x : Wire × ℕ) : Turn Unit := do
  let known ← value x.1
  if ∃ v, known.1 = .Residues v then
    let words := (← residues known).map NunatakCores.Prep.word
    need (words ≠ [])
    if x.2 < F.inputs.val.length then
      (lists F.inputs.val)[x.2]!.zipIdx.forM fun w => enter w.1 (words.map (·.testBit (if 22 < w.2 then w.2 + 1 else w.2)))
    else F.set.val.zipIdx.forM fun w => enter w.1 (words.map (·.testBit (23 - F.digits.val + w.2)))
theorem deal_eq (F : Fresh) : deal F = F.xi.val.zipIdx.forM (dealOne F) := rfl
theorem mild_deal (F : Fresh) : Mild (deal F) := deal_eq F ▸ Mild.forM fun _ => Reads.mild (reads_value _) fun _ => .ite
  (Reads.mild (reads_residues _) fun _ => Reads.mild (reads_need _) fun _ => .ite (.forM fun _ => mild_enter _ _) (.forM fun _ => mild_enter _ _))
  (mild_pure _)
theorem deal_one_spec (W : Words64) (F : Fresh) (i : Usize) {u} (hl : i.val < F.xi.val.length) (h : dealOne F (F.xi.val[i.val], i.val) r = some (.ok u, r'))
    (ht : F.top.val = 4 ∧ F.digits.val ≤ 23) (hi : ∀ v ∈ F.inputs.val, v.val.length = 26)
    (hs : F.inputs.val.length < F.xi.val.length → F.set.val.length = F.digits.val + 4) : batch.deal_one r F i ⦃ s => s = r' ⦄ := by
  obtain ⟨x, hx, h⟩ := (reads_value _).bind h
  unfold batch.deal_one
  step as ⟨w, ew⟩
  subst ew
  split at h
  swap
  · obtain ⟨s, es, ls⟩ := known_residues_none hx ‹_›
    cases pure_some h
    simp [es, core.slice.Slice.is_empty, ls]
  obtain ⟨y, hy, h⟩ := (reads_residues _).bind h
  obtain ⟨v, ev, lv, lc, rv, rfl⟩ := residues_some hy
  obtain ⟨ne, h⟩ := need_bind h
  have es := known_residues_eq hx ev
  have : v.val ≠ [] := by simpa using ne
  simp only [es, core.slice.Slice.is_empty, bind_tc_ok]
  rw [if_neg (by simpa [deref_val] using this)]
  step as ⟨w, ew⟩
  subst ew
  simp only [es, bind_tc_ok]
  step as ⟨n, en⟩
  step with digits_of_spec W v.deref n (by rw [deref_val]; omega) (by rwa [deref_val]) (by omega) as ⟨d, d1, d2⟩
  have hd : Left d.val.val (23 + 4) 0 ((v.val.map res).map NunatakCores.Prep.word) := .of (by omega) (by simpa [deref_val] using d2)
  split
  · rename_i lt
    have lt : i.val < F.inputs.val.length := by scalar_tac
    step as ⟨m, em⟩
    rw [if_pos lt, getElem!_pos _ _ (by simpa [lists] using lt)] at h
    simp only [lists, List.getElem_map] at h
    exact inputs_loop _ i m d lt (by rw [hi _ (List.getElem_mem lt)]; omega) (by omega) (by rwa [show m.val + 1 = 23 + 4 by omega]) h
  · rename_i lt
    have lt : ¬ i.val < F.inputs.val.length := by scalar_tac
    step as ⟨m, em⟩
    rw [if_neg lt] at h
    exact set_loop _ _ m d (by rw [hs (by omega)]; omega) ⟨by omega, ht.2, by omega⟩ hd h
theorem deal_spec (W : Words64) (F : Fresh) {u} (h : deal F r = some (.ok u, r')) (ht : F.top.val = 4 ∧ F.digits.val ≤ 23)
    (hi : ∀ v ∈ F.inputs.val, v.val.length = 26) (hs : F.inputs.val.length < F.xi.val.length → F.set.val.length = F.digits.val + 4) :
    batch.deal r F ⦃ s => s = r' ⦄ := by
  unfold batch.deal batch.deal_loop
  refine loop_each _ _ _ (fun _ s a => s = a) _ F.xi.len _ (by simp) (deal_eq F ▸ h) rfl ?_ ?_
  · rintro i hi' it it' s _ a' nx rfl ea
    simp only [batch.deal_loop.body, nx, bind_tc_ok]
    exact spec_bind (deal_one_spec W F i hi' ea ht hi hs) fun s' a1 => (spec_ok _).2 ⟨_, rfl, a1⟩
  · rintro it it' s nx h
    simp only [batch.deal_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

end Refine.Serac.Proof.Step
