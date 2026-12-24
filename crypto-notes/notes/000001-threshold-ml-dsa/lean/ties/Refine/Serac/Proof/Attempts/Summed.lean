import Refine.Serac.Proof.Attempts.Mild
/-! # The points of new blocks -/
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
open _root_.nunatak_cores hiding Ext
open nunatak_cores.profile (Profile)
open Refine.NunatakCores (Adds.row)
open Refine.NunatakCores.Prep (sized_size groupsIn_fit)
open Refine.NunatakCores.Prep.Summed hiding line_loop
variable {r : run.Run}

/-- The run holds the points ξ of these wires, with this many lanes each. -/
def Points (r : run.Run) (l : List Wire) (lanes : ℕ) (ξ : List (List Fq)) : Prop :=
  ξ.length = l.length ∧ ∀ i (h : i < l.length), run.Run.residues r l[i] ⦃ s => HoldsQ s.val ξ[i]! ∧ s.val.length = lanes ⦄
theorem points_of {l : List Wire} {lanes ξ r'} (h : (l.mapM fun w => do residues (← point w)) r = some (.ok ξ, r')) (hl : ∀ v ∈ ξ, v.length = lanes) :
    Points r l lanes ξ := by
  have f := mapM_reads (fun w _ => (reads_point w).then reads_residues) h
  have e := f.length_eq
  refine ⟨e.symm, fun i hi => ?_⟩
  obtain ⟨x, hx, hy⟩ := (reads_point _).bind (List.forall₂_iff_get.1 f |>.2 i hi (by omega))
  obtain ⟨v, ev, -, -, rv, ey⟩ := residues_some hy
  have := hl _ (List.getElem_mem (show i < ξ.length by omega))
  simp only [List.get_eq_getElem] at hx ey
  rw [residues_eq hx ev, getElem!_pos ξ i (by omega), ey]
  exact (spec_ok _).2 ⟨⟨by rwa [deref_val], by rw [deref_val]⟩, by rw [deref_val, ← this, ey, List.length_map]⟩

/-- One line on all lanes. -/
theorem line_loop {ξ : List (List Fq)} (row : ℕ → List ℤ) (v : alloc.vec.Vec Usize) (m : alloc.vec.Vec (alloc.vec.Vec I32))
    (lanes k : Usize) (line : zeroize.Zeroizing (alloc.vec.Vec U32)) (h : Points r v.val lanes.val ξ)
    (hk : k.val < m.val.length) (hm : ints m.val[k.val].val = row k.val) (hl : v.val.length ≤ (row k.val).length)
    (h1 : ∀ a ∈ row k.val, |a| ≤ 1) (h0 : line.val.val = List.replicate lanes.val 0#u32) :
    batch.summed_loop0_loop0 ⟨0#usize, v.len⟩ r v m lanes k line ⦃ z => z.val.val.length = lanes.val ∧ Red z.val.val ∧
      ∀ l < lanes.val, res z.val.val[l]! = lineAt row ξ ξ.length k.val l ⦄ := by
  obtain ⟨e1, e2⟩ := h
  have lm : m.val[k.val].val.length = (row k.val).length := by rw [← hm]; simp [ints]
  unfold batch.summed_loop0_loop0
  refine index_loop _ (fun i (z : zeroize.Zeroizing (alloc.vec.Vec U32)) => z.val.val.length = lanes.val ∧ Red z.val.val ∧
    ∀ l < lanes.val, res z.val.val[l]! = lineAt row ξ i k.val l) _ _ _ _ (by simp) ⟨by simp [h0], ?_, fun l hl => ?_⟩ ?_ ?_
  · rw [h0]; intro a ha; rw [List.eq_of_mem_replicate ha]; decide
  · rw [h0, getElem!_pos _ l (by simpa using hl)]; simp [lineAt, res]
  · rintro i it it' z hi e ⟨a1, a2, a3⟩
    have hi' : i.val < v.val.length := by simpa using hi
    simp only [batch.summed_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨w, hw⟩
    refine spec_bind (hw ▸ e2 i.val hi') fun xi ⟨⟨x1, x2⟩, x3⟩ => ?_
    step as ⟨c, hc⟩
    subst hc
    step as ⟨sign, hs⟩
    have es : sign.val = (row k.val)[i.val]! := by
      rw [← hm, getElem!_pos _ _ (by simp [ints]; omega), hs]; simp [ints]
    have b1 := h1 _ (show (row k.val)[i.val]! ∈ row k.val by rw [getElem!_pos _ _ (by omega)]; exact List.getElem_mem _)
    have key : (if sign = 0#i32 then ok 0#usize else ok lanes : Result Usize) ⦃ n => n.val = if sign.val = 0 then 0 else lanes.val ⦄ := by
      split
      · rename_i s; subst s; simp
      · rename_i s
        have : sign.val ≠ 0 := fun t => s (by scalar_tac)
        simp [this]
    refine spec_bind key fun n hn => ?_
    have n1 : n.val ≤ lanes.val := by rw [hn]; split <;> omega
    refine spec_bind (sign_loop z xi sign n (by omega) (by omega) a2 x1) fun z' ⟨z1, z2, z3⟩ => ?_
    refine ⟨_, rfl, by omega, z2, fun l hl => ?_⟩
    rw [z3, a3 l hl, lineAt, lineAt, Finset.sum_range_succ, ← x2, res_at, ← es, hn]
    rw [← es, abs_le] at b1
    congr 1
    rcases show sign.val = -1 ∨ sign.val = 0 ∨ sign.val = 1 by omega with s | s | s <;> simp [s, hl]
  · rintro it it' z e ⟨a1, a2, a3⟩
    simp only [batch.summed_loop0_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, a1, a2, by rw [e1]; simpa using a3⟩

/-- summed under any chain whose matrix has one row for each run, with entries -1, 0 and 1. -/
theorem summed_of (W : Words64) (p : Profile) (F : Fresh) (v : alloc.vec.Vec (Usize × Usize)) (row : ℕ → List ℤ) {n : ℕ} {ξ : List (List Fq)}
    (hm : Profile.chain p ⦃ c => profile.Chain.matrix c ⦃ m _ => m.val.length = v.val.length ∧
      ∀ k (h : k < m.val.length), ints m.val[k].val = row k ⦄ ⦄)
    (hr : ∀ k < v.val.length, F.xi.val.length ≤ (row k).length ∧ ∀ a ∈ row k, |a| ≤ 1) (hx : 0 < F.xi.val.length)
    (hP : F.places.val = before (pairs v) (pairs v).length) (hG : 0 < F.groups.val ∧ ∀ a ∈ pairs v, a.2 ≤ F.groups.val)
    (hn : n * F.places.val < 2 ^ 32) (h : Points r F.xi.val (n * F.groups.val) ξ) :
    batch.summed r p F v ⦃ z => HoldsQ z.val.val (linesOf row (pairs v) n F.groups.val ξ) ∧ z.val.val.length = n * F.places.val ⦄ := by
  have M := SeedEngine.Proof.Copy.usize_max W
  obtain ⟨t1, t2⟩ := linesOf_at row (pairs v) n F.groups.val ξ
  rw [← hP] at t1 t2
  unfold batch.summed
  refine spec_bind hm fun c hc => spec_bind hc ?_
  rintro ⟨m, _⟩ ⟨m1, m2⟩
  dsimp only at m1 m2 ⊢
  step as ⟨w, hw⟩
  refine spec_bind (hw ▸ h.2 0 hx) fun s ⟨_, ls⟩ => ?_
  have hG1 := hG.1
  have el : s.len.val = n * F.groups.val := by simpa using ls
  step as ⟨i, hi⟩
  have ei : i.val = n := by rw [hi, el, Nat.mul_div_cancel _ hG1]
  step as ⟨i1, hi1⟩
  step as ⟨z, hz⟩
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  have lz : z.val.length = n * F.places.val := by rw [hz]; simp [hi1, ei]
  unfold batch.summed_loop0
  refine index_loop _ (fun k (a : Usize × zeroize.Zeroizing (alloc.vec.Vec U32)) => a.1.val = before (pairs v) k ∧
    a.2.val.val.length = n * F.places.val ∧ Red a.2.val.val ∧ ∀ j < n * F.places.val, j % F.places.val < before (pairs v) k →
      res a.2.val.val[j]! = (linesOf row (pairs v) n F.groups.val ξ)[j]!) _ _ _ _ (by simp) ⟨by simp [before], lz, ?_, by simp [before]⟩ ?_ ?_
  · rw [hz]; intro a ha; rw [List.eq_of_mem_replicate ha]; decide
  · rintro k it it' ⟨t, out⟩ hk e ⟨a1, a2, a3, a4⟩
    dsimp only at a1 a2 a3 a4
    have hk1 : k.val < m.val.length := by simpa using hk
    have hk2 : k.val < v.val.length := by omega
    have hk3 : k.val < (pairs v).length := by rwa [pairs_length]
    have bs := before_succ hk3
    have bl := before_le (pairs v) (k.val + 1)
    have bg := hG.2 _ (List.getElem_mem hk3)
    have t3 := fun a ha => t2 a ha k.val hk3
    rw [pairs_at _ _ hk2] at bs bg t3
    dsimp only at bs bg t3
    simp only [batch.summed_loop0.body, e, bind_tc_ok, zeroize.Zeroizing.new]
    step as ⟨u, hu⟩
    refine spec_bind (line_loop (ξ := ξ) row F.xi m s.len k ⟨u⟩ (by rwa [el]) hk1 (m2 _ hk1) (hr _ hk2).1 (hr _ hk2).2 hu) fun line ⟨l1, l2, l3⟩ => ?_
    step as ⟨c, hc⟩
    have ec : c.val = n := by rw [hc, el, Nat.mul_div_cancel _ hG1]
    refine spec_bind (copy_loop F.places F.groups t k c v out line hk2 (by omega) bg (by rw [ec, a2]) (by rw [ec, l1, el]))
      fun o ⟨o1, o2⟩ => ?_
    step as ⟨z1, z2, hz'⟩
    obtain rfl : z2 = v.val[k.val].2 := congrArg Prod.snd hz'
    have := F.places.hBounds
    step as ⟨t', ht'⟩
    refine ⟨_, rfl, by dsimp only; omega, by dsimp only; omega, red_of fun j hj => ?_, fun j hj hj' => ?_⟩
    · dsimp only at hj ⊢
      rw [o2 j (by omega)]; split
      · exact red_in l2 _
      · exact red_in a3 _
    · dsimp only
      rw [o2 j (by omega)]
      split
      · rename_i c1
        have dm := Nat.div_add_mod' j F.places.val
        have d1 : j / F.places.val < n := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
        have d2 : (j / F.places.val + 1) * F.groups.val ≤ n * F.groups.val := Nat.mul_le_mul_right _ d1
        rw [Nat.succ_mul] at d2
        rw [l3 _ (by omega), ← t3 _ d1 _ (by omega)]
        congr 1; omega
      · exact a4 j hj (by omega)
  · rintro it it' ⟨t, out⟩ e ⟨a1, a2, a3, a4⟩
    dsimp only at a1 a2 a3 a4
    simp only [batch.summed_loop0.body, e, bind_tc_ok]
    refine ⟨_, rfl, ⟨a3, List.ext_getElem (by simp [a2, t1]) fun j h1 h2 => ?_⟩, a2⟩
    have hj : j < n * F.places.val := by omega
    have hP0 : 0 < F.places.val := Nat.pos_of_ne_zero fun z => by rw [z] at hj; omega
    have := a4 j hj (by rw [vec_len_val, m1, ← pairs_length, ← hP]; exact Nat.mod_lt _ hP0)
    rwa [← res_at, getElem!_pos _ j h1, getElem!_pos _ j h2] at this

theorem summed_spec (W : Words64) (p : Profile) (F : Fresh) (v : alloc.vec.Vec (Usize × Usize)) {n side s : ℕ} {ξ : List (List Fq)} (hp : Cores p)
    (hs : side < 2 ∧ s < p.slots.val) (hn : 0 < n ∧ n ≤ 64 * 6) (hv : pairs v = runs p (size p side) s)
    (hF : F.places.val = placesIn p side s ∧ F.groups.val = groupsIn p side s ∧ F.xi.val.length = (chain p).D)
    (h : Points r F.xi.val (n * groupsIn p side s) ξ) :
    batch.summed r p F v ⦃ z => HoldsQ z.val.val (lineSums p (runs p (size p side) s) n (groupsIn p side s) ξ) ∧
      z.val.val.length = n * placesIn p side s ⦄ := by
  have lv : v.val.length = lines p := by rw [← pairs_length, hv, NunatakCores.Proof.runs_length]
  have eP : placesIn p side s = before (pairs v) (pairs v).length := by
    rw [placesIn, ← hp.spread_runs (sized_size p side) hs.2, spread_length, before, List.take_length, hv]
  have b1 := inSlot_length p (size p side) s
  have b2 : size p side ≤ 1536 := by have := hp.block_eq; unfold NunatakCores.size; split <;> omega
  have b3 : n * placesIn p side s ≤ 64 * 6 * 1536 := Nat.mul_le_mul hn.2 (by unfold placesIn; omega)
  have hD : 0 < (chain p).D := hp.onChain (P := fun _ _ c => 0 < c.D) (by decide) (by decide)
  have := summed_of W p F v (chain p).row (n := n) (ξ := ξ) (spec_mono (chain_spec' hp) fun c hc => spec_mono (matrix_spec' c hp hc) ?_)
    (fun k hk => ⟨by simp [Adds.row, hF.2.2], (hp.sums_le (lv ▸ hk)).2.2.2.2.2⟩) (by omega) (hF.1.trans eP)
    (by rw [hF.2.1, hv]; exact groupsIn_fit hp hs.2) (by rw [hF.1]; omega) (by rwa [hF.2.1])
  · rwa [hF.1, hF.2.1, hv] at this
  · rintro ⟨m, _⟩ ⟨m1, -⟩
    have lm : m.val.length = lines p := by simpa using congrArg List.length m1
    refine ⟨lm.trans lv.symm, fun k hk => ?_⟩
    have := congrArg (·[k]?) m1
    simpa [List.getElem?_eq_getElem hk, lm ▸ hk] using this


end Refine.Serac.Proof.Step
