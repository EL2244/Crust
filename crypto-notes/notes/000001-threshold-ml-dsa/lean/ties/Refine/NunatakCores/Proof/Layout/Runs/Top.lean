import Refine.NunatakCores.Proof.Layout.Runs.Attempts
import Refine.NunatakCores.Proof.Layout.Runs.Order
import Refine.NunatakCores.Proof.Circuit.Runs
/-! # Steps 6 and 7, and the round after W -/
noncomputable section
namespace Refine.NunatakCores.Proof.Lay
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust nunatak_cores Refine.SeedEngine Classical
open seed_engine.program (Plan Program Wire Public Place Family Form Factors Kind)
open Refine.SeedEngine.Batch (Ring listed)
open Refine.SeedEngine.Batch.Build (word word_val set_val word_eq set_eq word_of_val)
open nunatak_cores.profile (Profile Roles)
open nunatak_cores.layout (Origin Fresh Piece Masks Ties Slot Layout)
open Build
open Refine.SeedEngine.Batch.Build (vec)
variable {p : Profile} {o : items.Order} {c c' : circuit.Builder}

theorem publics_runs {lanes known n : Usize} {v : alloc.vec.Vec Public} {out} (hn : n.val < 2 ^ 16) (hv : v.val = [])
    (e : times n.val (call (Program.given_public · lanes known)) c = ok (out, c')) :
    layout.top_loop0 ⟨0#usize, n⟩ c.program v known lanes ⦃ q r => c' = { c with program := q } ∧ r.val = out ⦄ := by
  unfold layout.top_loop0
  refine sim_mapM stepsSize _ _ _ _ _ e (fun pre d s => ∃ q v, s = (q, v) ∧ d = { c with program := q } ∧ v.val = pre) (by simp)
    ⟨_, _, rfl, rfl, hv⟩ ?_ ?_
  · rintro i it it' _ _ hk _ y d - nx ⟨q, v, rfl, rfl, rfl⟩ e
    obtain ⟨x, e1, rfl⟩ := call_ok e
    dsimp only at e1
    simp only [layout.top_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair, e1]
    simp at hk
    step as ⟨v', hv'⟩
    exact ⟨_, rfl, _, _, rfl, rfl, hv'⟩
  · rintro it it' _ nx ⟨q, v, rfl, rfl, rfl⟩
    simp [layout.top_loop0.body, nx]

theorem core_runs {all₀} (hN : Numbered all₀) {«from» : Slice (alloc.vec.Vec Origin)} (hf : lists «from».val = all₀) {l : Slot} {a b : ℕ}
    (hc : nats l.counts.val = [a, b]) (hab : a ≤ 1536 ∧ b ≤ 1536) {n : Usize} (hn : n.val < 2 ^ 16) (j) {out}
    (e : (List.range n.val).mapM (ofParts all₀ l 1) c = ok (out, c')) :
    layout.top_loop1 ⟨0#usize, n⟩ c «from» l.runs l.counts l.nonces l.blocks l.carried l.dithers l.masks l.ties j l.w (alloc.vec.Vec.new _)
      ⦃ d r => d = c' ∧ r.val = out ⦄ := by
  unfold layout.top_loop1
  refine sim_mapM stepsSize _ _ _ _ _ e (fun pre d s => ∃ v, s = (d, v) ∧ v.val = pre) (by simp) ⟨_, rfl, rfl⟩ ?_ ?_
  · rintro i it it' _ _ hk c y d hi nx ⟨v, rfl, rfl⟩ e
    simp only [List.length_range] at hk
    rw [List.getElem_range, ← show i.val = v.val.length by simpa using hi] at e
    simp only [layout.top_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    step with of_parts_runs hN hf (l := { l with j := j }) (side := 1#usize) (i := i) hc hab (by simp) e as ⟨w, d', hw, hd⟩
    step as ⟨v', hv'⟩
    exact ⟨_, by rw [hd], _, rfl, by rw [hv', hw]⟩
  · rintro it it' _ nx ⟨v, rfl, rfl⟩
    simp [layout.top_loop1.body, nx]

theorem column_runs {v start : alloc.vec.Vec Wire} {e n : Usize} (hn : n.val ≤ 9) (_ : e.val < 4) (hs : start.val.length = 1) {out}
    (h : ((List.range n.val).mapM fun i => item v.val (4 * i + e.val) : Build _) c = ok (out, c')) :
    layout.top_loop2_loop0 ⟨0#usize, n⟩ v e start ⦃ r => r.val = start.val ++ out ⦄ := by
  unfold layout.top_loop2_loop0
  refine sim_mapM stepsSize _ _ _ _ _ h (fun pre _ s => s.val = start.val ++ pre) (by simp) (by simp) ?_ ?_
  · rintro i it it' s pre hk c y d hi nx hs' e
    simp only [List.length_range] at hk
    rw [List.getElem_range] at e
    obtain ⟨hl, rfl, -⟩ := item_get e
    have hi' : i.val = pre.length := by simpa using hi
    have : s.val.length = 1 + pre.length := by simp [hs', hs]
    simp only [layout.top_loop2_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    step as ⟨w, hw⟩
    step as ⟨s', h'⟩
    exact ⟨_, rfl, by simp [h', hs', hw, hy, hx, hi']⟩
  · rintro it it' s nx h
    simpa [layout.top_loop2_loop0.body, nx] using h

/-- The columns of step 7, with the carry x in column 0. -/
def columnOf (p : Profile) (v core : List Wire) (x : Wire) (e : ℕ) : Build (List Wire) := do
  pure ((← item core e) :: (← (List.range (T p)).mapM fun i => item v (4 * i + e)) ++ if e = 0 then [x] else [])
theorem columns_runs (hp : Cores p) {v core : alloc.vec.Vec Wire} {x out} (h : (List.range 4).mapM (columnOf p v.val core.val x) c = ok (out, c')) :
    layout.top_loop2 ⟨0#usize, 4#usize⟩ p.form p.n p.f p.stages p.nonce_digits p.block_digits p.middle p.cell_bits p.masks p.slots p.approvers p.sealed
      v core (alloc.vec.Vec.new _) ⦃ r => c' = c ∧ (∀ a ∈ r.val, a.val.length ≤ 10) ∧
        (lists r.val).mapIdx (fun e a => a ++ if e = 0 then [x] else []) = out ⦄ := by
  unfold layout.top_loop2
  have := hp.f_le
  refine sim_mapM stepsSize _ _ _ _ _ h (fun pre d s => d = c ∧ (∀ a ∈ s.val, a.val.length ≤ 10) ∧
    (lists s.val).mapIdx (fun e a => a ++ if e = 0 then [x] else []) = pre) (by simp) ⟨rfl, by simp, rfl⟩ ?_ ?_
  · rintro i it it' s _ hk _ y d hi nx ⟨rfl, h10, rfl⟩ e
    simp only [List.length_range] at hk
    rw [List.getElem_range, ← show i.val = ((lists s.val).mapIdx fun e a => a ++ if e = 0 then [x] else []).length by simpa using hi] at e
    obtain ⟨w, _, e1, e2⟩ := run_bind_ok e
    obtain ⟨t, _, e3, e4⟩ := run_bind_ok e2
    obtain ⟨hl, rfl, rfl⟩ := item_get e1
    obtain ⟨rfl, rfl⟩ := pure_ok e4
    obtain rfl := (mapM_same (fun _ _ _ _ e => (item_ok e).2) e3).1
    have hi' : i.val = s.val.length := by simpa [lists] using hi
    have ht := mapM_length e3
    simp only [List.length_mapIdx, lists, List.length_map] at hk
    simp only [layout.top_loop2.body, nx, bind_tc_ok, Std.uncurry_apply_pair, lift]
    step as ⟨w, hw⟩
    step with t_spec' hp as ⟨n, hn⟩
    rw [← hn] at e3 ht
    step with column_runs (start := alloc.slice.Slice.into_vec (Array.make 1#usize [w]).to_slice) (by simp [hn, T]; omega) (by omega) rfl e3
      as ⟨col, hcol⟩
    step as ⟨s', hs'⟩
    have hcol' : col.val = w :: t := hcol
    refine ⟨_, rfl, ?_, ?_⟩
    · rw [hs', List.forall_mem_append, List.forall_mem_singleton]
      exact ⟨h10, by simp [hcol', ht, hn, T]; omega⟩
    · simp [hs', lists, List.mapIdx_concat, hcol', hw, hi']
  · rintro it it' s nx h
    simpa [layout.top_loop2.body, nx] using h

theorem top_runs (W : Words64) (hp : Cores p) {all₀} (hN : Numbered all₀) {«from» : Slice (alloc.vec.Vec Origin)} (hf : lists «from».val = all₀)
    {l : Slot} {a b : ℕ} (hc : nats l.counts.val = [a, b]) (hab : a ≤ 1536 ∧ b ≤ 1536) (hj : l.j.val = []) {known n : Usize}
    {w0 j core x columns w c1 c2 c3 c4} (e0 : l.dithers.val[0]? = some w0) (e1 : Program.count c.program w0 = ok n)
    (e2 : times p.middle.val (call (Program.given_public · n known)) c = ok (j, c1))
    (e3 : (List.range (keeps p)).mapM (ofParts all₀ l 1) c1 = ok (core, c2))
    (e4 : Gate.carry gates ((core.drop 4).take p.middle.val) (core.drop (4 + p.middle.val)) j c2 = ok (x, c3))
    (e5 : (List.range 4).mapM (columnOf p l.dithers.val core x) c3 = ok (columns, c4)) (e6 : Gate.add gates columns c4 = ok (w, c')) :
    layout.top c p «from» l known ⦃ d y => d = c' ∧ y = { l with j := vec j, w := vec w } ∧ y.w.val = w ⦄ := by
  unfold layout.top
  have := hp.digits
  rw [(vec_at (i := 0#usize) e0).1, bind_tc_ok, e1, bind_tc_ok]
  step with publics_runs (by omega) hj e2 as ⟨q, v, hq, hv⟩
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨k, hk⟩
  have ek : k.val = keeps p := by rw [hk, hi, hi1, keeps]
  rw [← ek] at e3
  rw [← hq]
  step with core_runs hN hf hc hab (by omega) v e3 as ⟨d, u, hd, hu⟩
  have hl : u.val.length = k.val := by simpa [hu] using mapM_length e3
  step as ⟨i3, hi3⟩
  step as ⟨s, hs, hs'⟩
  step as ⟨i4, hi4⟩
  step as ⟨t, ht, ht'⟩
  subst hd hu hv
  have es : s.val = (u.val.drop 4).take p.middle.val := by rw [hs, hi3]; simp [List.slice]
  have et : t.val = u.val.drop (4 + p.middle.val) := by rw [ht, hi4]
  step with carry_runs W gates s t v.deref (by rw [es]; exact (List.length_take_le ..).trans_lt (by omega)) (by rw [es, et]; simpa [alloc.vec.Vec.deref] using e4) as ⟨y, d', hy, hd'⟩
  step with columns_runs hp e5 as ⟨cols, h4, h10, hcols⟩
  subst h4 hd' hy
  have hn : cols.val.length = 4 := by simpa [← hcols, lists] using mapM_length e5
  obtain ⟨x0, x1, x2, x3, ec⟩ := List.length_eq_four.1 hn
  have b (z) (h : z ∈ [x0, x1, x2, x3]) := h10 z (ec ▸ h)
  have b0 := b x0 (by simp); have b1 := b x1 (by simp); have b2 := b x2 (by simp); have b3 := b x3 (by simp)
  step as ⟨z, back, hz, hb⟩
  obtain rfl : x0 = z := by simp [hz, ec]
  step as ⟨z', hz'⟩
  have el : lists (back z').val = columns := by simp [hb, ec, ← hcols, lists, hz']
  step with add_runs W gates (back z') (by simp [hb, ec, lists, weight, hz']; omega) (el ▸ e6) as ⟨r, d, hr, hd⟩
  exact ⟨hd, by rw [vec_eq' hr, vec_eq' rfl], hr⟩

theorem above_loop_runs (W : Words64) {l : Slot} {out} (e : ((List.range 4).mapM fun e => do
      let x ← item l.w.val e
      act (Program.output · x)
      after (← Gate.ready gates x) : Build _) c = ok (out, c')) :
    layout.above_loop ⟨0#usize, 4#usize⟩ c l 0#usize ⦃ t d y => t.val = out.foldr max 0 ∧ d = c' ∧ y = l ⦄ := by
  unfold layout.above_loop
  have := Batch.Proof.umax W
  refine sim_mapM stepsSize _ _ _ _ _ e (fun pre d s => ∃ t, s = (d, t) ∧ t.val = pre.foldr max 0) (by simp) ⟨_, rfl, rfl⟩ ?_ ?_
  · rintro i it it' _ pre hk c y d hi nx ⟨t, rfl, ht⟩ e
    rw [List.getElem_range, ← show i.val = pre.length by simpa using hi] at e
    obtain ⟨w, _, e1, e2⟩ := run_bind_ok e
    obtain ⟨_, _, e3, e4⟩ := run_bind_ok e2
    obtain ⟨_, _, e5, e6⟩ := run_bind_ok e4
    obtain ⟨g1, rfl⟩ := item_ok e1
    obtain ⟨q, g2, rfl⟩ := act_ok e3
    obtain ⟨z, g3, g4⟩ := bind_ok e5
    obtain ⟨rfl, rfl⟩ := pure_ok g4
    obtain ⟨hz, rfl, rfl⟩ := after_ok e6
    simp only [layout.above_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, (vec_at g1).1, g2]
    rw [show circuit.Builder.Insts.Nunatak_coresCircuitGatesWirePublic.ready _ w = ok z from g3, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨m, hm⟩
    have := Batch.Build.most_append pre [z.val + 1]
    simp only [Batch.Build.most] at this
    exact ⟨_, rfl, _, rfl, by rw [this, hm, ht, ha]; simp⟩
  · rintro it it' _ nx ⟨t, rfl, ht⟩
    simp only [layout.above_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, ht, rfl, rfl⟩

/-- above, given what ties does. -/
theorem above_of_ties (W : Words64) {r : Roles} {s : ℕ} (hp : Row p) (ho : Short p o) {l x last} {«from» : Slice (alloc.vec.Vec Origin)}
    {round known : Usize} (hf : lists «from».val = origins o) (hl : Shape p o s l)
    (ht : ∀ m t d, l.masks = some m → ties p o r s l m c = ok (t, d) → layout.ties c r «from» l m round ⦃ y d' => y = t ∧ d' = d ⦄)
    (e : upper p o r known.val s l c = ok ((x, last), c')) :
    layout.above c p r «from» l round known ⦃ t d y => t.val = last ∧ d = c' ∧ y = x ⦄ := by
  unfold upper at e
  obtain ⟨t, c0, e0, a0⟩ := run_bind_ok e
  obtain ⟨w0, _, e1, a1⟩ := run_bind_ok a0
  obtain ⟨_, _, e2, a2⟩ := run_bind_ok a1
  obtain ⟨j, c1, e3, a3⟩ := run_bind_ok a2
  obtain ⟨core, c2, e4, a4⟩ := run_bind_ok a3
  obtain ⟨y, c3, e5, a5⟩ := run_bind_ok a4
  obtain ⟨columns, c4, e6, a6⟩ := run_bind_ok a5
  obtain ⟨w, c5, e7, a7⟩ := run_bind_ok a6
  obtain ⟨ready, c6, e8, a8⟩ := run_bind_ok a7
  clear e a0 a1 a2 a3 a4 a5 a6 a7
  have first : (match l.masks with
      | none => ok (c, none, none)
      | some made => do
        let (t, c2) ← layout.ties c r «from» l made round
        ok (c2, l.masks, some t) : Result (circuit.Builder × Option Masks × Option Ties)) ⦃ d a b => d = c0 ∧ a = l.masks ∧ b = t ⦄ := by
    cases em : l.masks with
    | none => rw [em] at e0; obtain ⟨rfl, rfl⟩ := pure_ok e0; simp
    | some m =>
      rw [em] at e0
      obtain ⟨u, g, rfl⟩ := map_ok e0
      dsimp only
      step with ht m u _ em g as ⟨y, d, hy, hd⟩
      exact ⟨hd, by rw [hy]⟩
  unfold layout.above
  step with first as ⟨d, a, b, hd, ha, hb⟩
  subst hd ha hb
  obtain ⟨g1, rfl⟩ := item_ok e1
  obtain ⟨n, g2, rfl, rfl⟩ := look_ok e2
  obtain ⟨g3, rfl⟩ := pure_ok a8
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj g3
  simp only [word_of_val] at e3
  step with top_runs W (.inl hp) (numbered hp ho) hf (l := { l with ties := b }) hl.counts ⟨placesIn_le hp .., placesIn_le hp ..⟩ hl.j g1 g2 e3 e4 e5 e6 e7
    as ⟨d', y', hd', hy', hw⟩
  rw [← hw, ← hd'] at e8
  rw [← hy']
  exact above_loop_runs W e8

end Refine.NunatakCores.Proof.Lay
