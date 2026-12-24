import Refine.Serac.Proof.Attempts.Lower
import Refine.Serac.Proof.Blank
/-! # The code of the layout runs the script -/
noncomputable section
namespace Refine.Serac.Proof.Att
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open seed_engine (Abort run.Run store.Data)
open seed_engine.program (Plan Program Wire Public Place)
open Refine.SeedEngine.Batch (listed lanesOf Planes)
open Refine.SeedEngine.Batch.Build (word vec word_val word_eq word_of_val)
open Refine.NunatakCores (lists keeps runs placesIn groupsIn block deg pairs spread Cores)
open Refine.NunatakCores.Proof (mem_listed listed_length inSlot_length inSlot_nodup mem_inSlot)
open Refine.NunatakCores.Prep (toSlot fromSlot placed originsOf HoldsQ HoldsN HoldPlanes chunk rankOf Void)
open nunatak_cores.layout (Origin Fresh Slot)
open serac.attempts (Layout)
open Refine.Serac.Attempts
open ControlFlow
open Refine.NunatakCores (Build Script Deals Numbered numberOf bare word32 setOf' panelIn Build.fresh Build.top Build.call Gate.add Gate.addFrom gates)
open Refine.NunatakCores.Proof (run_bind_ok bind_ok vec_val runsParts_holds panel_spec')
open Refine.NunatakCores.Proof.Lay
open nunatak_cores.profile (Roles)
variable {p : profile.Profile} {c c' : nunatak_cores.circuit.Builder} {r : Roles} {l : List Bool}

/-! ## Shapes -/
theorem addFrom_length {C B P : Type} {G : nunatak_cores.circuit.Gates C B P} : ∀ (rest : List (List B)) {col out} {c c' : C},
    Gate.addFrom G col rest c = ok (out, c') → out.length = rest.length + 1
  | [], _, _, _, _, e => by simp [Gate.addFrom] at e
  | [_], _, _, _, _, e => by
    rw [Gate.addFrom] at e
    obtain ⟨⟨_, _⟩, _, -, e⟩ := run_bind_ok e
    dsimp only at e
    split at e
    · rw [pure_bind] at e
      obtain ⟨_, _, -, e⟩ := run_bind_ok e; rw [← (pure_ok e).1]; rfl
    · obtain ⟨_, _, -, e⟩ := run_bind_ok e
      rw [pure_bind] at e
      obtain ⟨_, _, -, e⟩ := run_bind_ok e; rw [← (pure_ok e).1]; rfl
  | _ :: more :: rest, _, _, _, _, e => by
    rw [Gate.addFrom] at e
    obtain ⟨⟨_, _⟩, _, -, e⟩ := run_bind_ok e
    obtain ⟨_, _, -, e⟩ := run_bind_ok e
    obtain ⟨_, _, g, e⟩ := run_bind_ok e
    rw [← (pure_ok e).1, List.length_cons, addFrom_length (more :: rest) g]; rfl
theorem top_shape (h : Row p) {all known x y} (e : Build.top p.cores all known x c = ok (y, c')) :
    ∃ j w, y = { x with j, w } ∧ j.val.length = p.cores.middle.val ∧ w.val.length = 4 := by
  obtain ⟨_, _, -, e⟩ := run_bind_ok e
  obtain ⟨_, _, -, e⟩ := run_bind_ok e
  obtain ⟨j, _, e1, e⟩ := run_bind_ok e
  obtain ⟨_, _, -, e⟩ := run_bind_ok e
  obtain ⟨_, _, -, e⟩ := run_bind_ok e
  obtain ⟨cols, _, e2, e⟩ := run_bind_ok e
  obtain ⟨w, _, e3, e⟩ := run_bind_ok e
  have a := times_length e1
  have b : cols.length = 4 := by simpa using mapM_length e2
  have d := addFrom_length _ e3
  have := h.fields
  rw [List.length_tail, b] at d
  exact ⟨_, _, (pure_ok e).1.symm, by rw [vec_val (by omega), a], by rw [vec_val (by omega), d]⟩
theorem dealt_inputs {j xi b x} (e : NunatakCores.Build.dealt j xi b 4 c = ok (x, c')) : x.1.length = 26 := by
  unfold NunatakCores.Build.dealt at e
  obtain ⟨lanes, -, e⟩ := look_bind e
  obtain ⟨inputs, c1, x1, e⟩ := run_bind_ok e
  obtain ⟨h1, e⟩ := item_bind e
  obtain ⟨h2, e⟩ := item_bind e
  obtain ⟨_, _, -, e⟩ := run_bind_ok e
  obtain ⟨_, _, -, e⟩ := run_bind_ok e
  obtain ⟨_, _, -, e⟩ := call_bind e
  obtain ⟨_, -, e⟩ := act_bind e
  rw [← (pure_ok e).1]
  exact times_length x1
theorem fresh_makes (h : Row p) {n s x} (hs : s < slots p) (e : Build.fresh p.cores r n 1 s c = ok (x, c')) : Makes p.cores s x := by
  obtain ⟨xi, c1, dl, c2, set, c3, u, c4, sums, c5, digits, c6, kept, g, c7, e1, e2, e3, -, -, e6, e7, -, rfl⟩ := fresh_parts e
  obtain ⟨d1, d3, d4⟩ := dealers_most h.cores
  have z := h.fields; have dg := h.cores.digits; have ln := h.cores.lines_le; have bf := block_facts h; have pl := placesIn_le p s
  have hgr : groupsIn p.cores 1 s ≤ 1536 := by
    have h0 : 0 < (runs p.cores (block p.cores) s).length := by rw [NunatakCores.Proof.runs_length]; omega
    have := h.cores.within (sized_block _) hs _ (List.getElem_mem h0)
    show (runs p.cores (block p.cores) s)[0]!.2 ≤ _
    rw [getElem!_pos (runs p.cores (block p.cores) s) 0 h0]; omega
  have hb : NunatakCores.below p.cores 1 = p.cores.block_digits.val := rfl
  have l1 : xi.length = (NunatakCores.chain p.cores).D := by simpa using mapM_length e1
  have l2 : dl.length = NunatakCores.dealers p.cores := by rw [mapM_length e2]; simp; omega
  have l3 := times_length e3
  have l6 := mapM_length e6
  obtain ⟨pr, e8, rfl, -⟩ := (if_neg one_ne_zero).mp e7
  have l7 := mapM_length e8
  simp only [hb, one_ne_zero, if_false, List.length_range', List.length_range] at l3 l6 l7
  refine ⟨⟨word_val (by omega), word_val (by omega), word_val (by omega), word_val (by omega)⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only
  · rw [vec_val (by omega), l1]
  · rw [vec_val (by simp; omega), List.length_map, l2]
  · rw [vec_val (by simp; omega)]
    intro v hv
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hv
    obtain ⟨_, -, _, _, g⟩ := mapM_mem e2 y hy
    rw [vec_val (by rw [dealt_inputs g]; norm_num), dealt_inputs g]
  · rw [vec_val (by rw [l3]; split <;> omega), l3]
  · rw [vec_val (by simp; omega)]; simp [keeps]; omega
/-- What the lower part fixes. -/
def Low (p : profile.Profile) (l : List Bool) (s : ℕ) (x : Slot) : Prop :=
  x.runs = (bare p.cores s).runs ∧ x.counts = (bare p.cores s).counts ∧ x.j.val = [] ∧ (x.blocks.isSome ↔ 0 < l.count false) ∧
    (∀ y ∈ x.blocks, Makes p.cores s y) ∧ (lists x.carried.val)[1]!.length = (if 0 < l.count true then keeps p.cores else 0) ∧
    x.dithers.val.length = 4 * (f p + 1)
theorem lower_low (h : Row p) {s x} (hs : s < slots p) (e : lower p.cores r l s c = ok (x, c')) : Low p l s x := by
  obtain ⟨_, c0, -, e⟩ := run_bind_ok e
  obtain ⟨blocks, c1, e1, e⟩ := run_bind_ok e
  obtain ⟨carried, c2, e2, e⟩ := run_bind_ok e
  obtain ⟨dithers, c3, e3, e⟩ := run_bind_ok e
  obtain ⟨rfl, -⟩ := pure_ok e
  have a := times_length e2
  have b : dithers.length = 4 * (f p + 1) := by simpa using mapM_length e3
  have := h.sizes; have := keeps_facts h
  refine ⟨rfl, rfl, by simp [bare], ?_, ?_, ?_, ?_⟩ <;> dsimp only
  · split at e1
    · obtain ⟨F, -, rfl⟩ := map_ok e1; exact iff_of_true rfl ‹_›
    · obtain ⟨rfl, -⟩ := pure_ok e1; exact iff_of_false (by simp) ‹_›
  · split at e1
    · obtain ⟨F, g, rfl⟩ := map_ok e1
      rintro _ ⟨rfl⟩; exact fresh_makes h hs g
    · obtain ⟨rfl, -⟩ := pure_ok e1; simp
  · rw [← a]; simp [lists, vec_val (show carried.length < 2 ^ 32 by rw [a]; split <;> omega)]
  · rw [vec_val (by omega), b]
theorem bare_counts (h : Row p) (s : ℕ) : ∀ k ∈ (bare p.cores s).counts.val, k.val ≤ 1536 := by
  have a : placesIn p.cores 0 s ≤ 1280 := inSlot_length ..
  have b := placesIn_le p s
  have := block_facts h
  simp [bare, word_val (show placesIn p.cores 0 s < 2 ^ 32 by omega), word_val (show placesIn p.cores 1 s < 2 ^ 32 by omega)]; omega
theorem numbered (h : Row p) {n : ℕ} (hn : n ≤ 128) (hl : l.length = n * stages p) : Numbered (Attempts.parts p n l) := by
  have σ := h.stages
  have big : l.length ≤ 128 * 3 := hl ▸ Nat.mul_le_mul hn σ.2
  have := counts_add l
  refine ⟨by simp; omega, fun a ha => ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ha
  have := List.mem_range.1 hk
  refine ⟨by simp, by simp [chunk]; omega, List.forall_mem_cons.2 ⟨by simp [numberOf, word_val (show k < 2 ^ 32 by omega)]; omega, fun x hx => ?_⟩⟩
  have m := List.mem_of_mem_drop (List.mem_of_mem_take hx)
  cases x with
  | New x => have := new_lt (by omega) m; simp only [numberOf]; omega
  | Carried x a => have := carried_lt (by omega) m; simp only [numberOf]; omega

/-! ## The loops -/
theorem above_runs (W : Words64) (h : Row p) {«from» : Slice (alloc.vec.Vec Origin)} (hN : Numbered (lists «from».val)) {s : ℕ} {x y mid last}
    {known : Usize} (hx : Low p l s x) {c₁} (e₁ : Build.top p.cores (lists «from».val) known.val x c = ok (mid, c₁))
    (e : ((do
      let ready ← (List.range 4).mapM fun e => do
        let y ← NunatakCores.item mid.w.val e
        NunatakCores.Build.act (Program.output · y)
        NunatakCores.Build.after (← NunatakCores.Gate.ready gates y)
      pure (mid, ready.foldr max 0)) : Build _) c₁ = ok ((y, last), c')) :
    attempts.above c p.cores «from» x known ⦃ t d z => t.val = last ∧ d = c' ∧ z = y ⦄ := by
  obtain ⟨ready, _, e2, e⟩ := run_bind_ok e
  obtain ⟨rfl, rfl, rfl⟩ := pure_pair e
  unfold attempts.above
  step with (runsParts_holds W _ h.cores).2.2 «from» x known c mid c₁ hN (hx.2.1 ▸ bare_counts h s) hx.2.2.1 e₁ as ⟨d, z, hd, hz⟩
  subst hd hz
  exact above_loop_runs W e2
theorem lower_loop (W : Words64) (h : Row p) (hr : Deals p.cores r) (hS : Chosen p r.signers.val) {count new old : Usize} {low}
    (hl : l.length = count.val * stages p) (hc : count.val ≤ 128) (hn : new.val = l.count false) (ho : old.val = l.count true)
    (e : (List.range (slots p)).mapM (lower p.cores r l) c = ok (low, c')) :
    attempts.Layout.impl.new_loop0 ⟨0#usize, p.cores.slots⟩ p.cores.form p.cores.n p.cores.f p.cores.stages p.cores.nonce_digits
      p.cores.block_digits p.cores.middle p.cores.cell_bits p.cores.masks p.cores.slots p.cores.approvers p.cores.sealed count r new old c (alloc.vec.Vec.new _)
      ⦃ d v => d = c' ∧ v.val = low ⦄ := by
  unfold attempts.Layout.impl.new_loop0
  have := h.sizes
  refine sim_mapM stepsSize _ _ _ _ _ e (fun pre d s => ∃ v, s = (d, v) ∧ v.val = pre) (by simp) ⟨_, rfl, rfl⟩ ?_ ?_
  · rintro i it it' _ _ hk c y d hi nx ⟨v, rfl, rfl⟩ e
    simp only [List.length_range] at hk
    have hi' : i.val = v.val.length := by simpa using hi
    rw [List.getElem_range, ← hi'] at e
    simp only [attempts.Layout.impl.new_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    step with inputs_runs W h hr hS hl hc hn ho (by omega) e as ⟨x, d', hx, hd⟩
    step as ⟨v', hv'⟩
    exact ⟨_, by rw [hd], _, rfl, by rw [hv', hx]⟩
  · rintro it it' _ nx ⟨v, rfl, rfl⟩
    simp [attempts.Layout.impl.new_loop0.body, nx]
theorem upper_loop (W : Words64) (h : Row p) {high : List (Slot × ℕ)} {«from» : alloc.vec.Vec (alloc.vec.Vec Origin)} {round : Usize} (t₀ : Usize)
    (hN : Numbered (lists «from».val)) {v : alloc.vec.Vec Slot} (hl : v.val.length = slots p) (hs : ∀ s (g : s < v.val.length), Low p l s v.val[s])
    (e : (v.val.zipIdx.mapM (fun x => upper p.cores (lists «from».val) round.val x.2 x.1) : Build _) c = ok (high, c')) :
    attempts.Layout.impl.new_loop1 ⟨0#usize, p.cores.slots⟩ p.cores.form p.cores.n p.cores.f p.cores.stages p.cores.nonce_digits
      p.cores.block_digits p.cores.middle p.cores.cell_bits p.cores.masks p.cores.slots p.cores.approvers p.cores.sealed «from» c v round t₀
      ⦃ d w a => d = c' ∧ w.val = high.map (·.1) ∧ a.val = (high.map (·.2)).foldr max t₀.val ⦄ := by
  unfold attempts.Layout.impl.new_loop1
  refine sim_mapM stepsSize _ _ _ _ _ e (fun pre d s => ∃ w a, s = (d, w, a) ∧ w.val = pre.map (·.1) ++ v.val.drop (pre.map (·.1)).length ∧
    a.val = (pre.map (·.2)).foldr max t₀.val) (by simp [hl]) ⟨_, _, rfl, by simp⟩ ?_ ?_
  · rintro i it it' _ pre hk c ⟨y, t⟩ d hi nx ⟨w, a, rfl, hw, ha⟩ e
    simp only [List.length_zipIdx] at hk
    simp only [List.getElem_zipIdx, Nat.zero_add] at e
    obtain ⟨_, _, e1, e⟩ := run_bind_ok e
    obtain ⟨mid, _, e2, e3⟩ := run_bind_ok e
    have hi' : i.val = (pre.map (·.1)).length := by simpa using hi
    obtain ⟨q, f1, rfl⟩ := turn_ok' (show i.val = pre.length by simpa using hi) e1
    have hk' : (pre.map (·.1)).length < v.val.length := by simpa using hk
    obtain ⟨h', g⟩ := rest_get hk'
    have : w.val.length = v.val.length := by simp [hw]; omega
    simp only [attempts.Layout.impl.new_loop1.body, nx, f1, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨x, back, hx, hb⟩
    obtain rfl : x = v.val[pre.length] := by simp only [hx, hi', hw, g]; simp
    step with above_runs W h («from» := «from».deref) (by simpa [alloc.vec.Vec.deref] using hN) (hs _ hk)
      (by simpa [alloc.vec.Vec.deref] using e2) e3 as ⟨m, d', y, hm, hd, hy⟩
    step as ⟨a', ha'⟩
    refine ⟨_, rfl, _, _, by rw [hd], ?_, ?_⟩
    · rw [hb, alloc.vec.Vec.set_val_eq, hi', hw, rest_set hk', hy]; simp
    · rw [List.map_append, List.map_singleton, foldr_max_snoc, ha', ha, hm]
  · rintro it it' _ nx ⟨w, a, rfl, hw, ha⟩
    have := mapM_length e
    simp only [attempts.Layout.impl.new_loop1.body, nx, bind_tc_ok, spec_ok, Std.uncurry_apply_pair]
    exact ⟨_, rfl, rfl, by simpa [this] using hw, ha⟩
theorem tagged_runs {S : U32} (hS : Chosen p S.val) {count last : Usize} {tags}
    (e : ((if p.kind = .First then listed S.val else []).mapM (fun v => do
      let loose (ring : Batch.Ring) := Build.call (Program.loose · ring count (word v) c.wide last)
      pure (⟨← loose .F, ← loose .K⟩ : nunatak_cores.layout.Tags)) : Build _) c = ok (tags, c')) :
    attempts.tagged c p S count last ⦃ v d => v.val = tags ∧ d = c' ⦄ := by
  have l32 : (listed S.val).length ≤ 32 := (List.length_filter_le ..).trans (by simp)
  have lS := hS.length
  unfold attempts.tagged attempts.tagged_loop
  step as ⟨signers, hsg⟩
  have hl : signers.val.length = (listed S.val).length := by simp [← hsg, nats]
  refine spec_bind (show _ ⦃ b => (b = true ↔ p.kind = .First) ⦄ from kindEq_spec _ _) fun b hb => ?_
  refine spec_bind (show _ ⦃ n => n.val = (if p.kind = .First then listed S.val else []).length ⦄ by
    by_cases k : p.kind = .First
    · simp [hb.2 k, k, lS]
    · simp [Bool.eq_false_iff.2 (mt hb.1 k), k]) fun n hn => ?_
  refine sim_mapM stepsSize _ _ _ _ _ e (fun pre d s => ∃ v, s = (d, v) ∧ v.val = pre ∧ d.wide = c.wide) (by simp [hn]) ⟨_, rfl, rfl, rfl⟩ ?_ ?_
  · rintro i it it' _ _ hk c y d hi nx ⟨v, rfl, rfl, hw⟩ e
    obtain ⟨a, _, e1, e⟩ := run_bind_ok e
    obtain ⟨b, _, e2, e⟩ := run_bind_ok e
    obtain ⟨rfl, rfl⟩ := pure_ok e
    obtain ⟨q, f1, rfl⟩ := call_ok e1
    obtain ⟨q', f2, rfl⟩ := call_ok e2
    have hi' : i.val = v.val.length := by simpa using hi
    have k : p.kind = .First := by_contra fun k => by simp [k] at hk
    simp only [k, if_true] at hk f1 f2
    simp only [attempts.tagged_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨j, hj⟩
    have ej : word (listed S.val)[v.val.length] = j := by simp [← hsg, nats, hj, hi']
    rw [ej, ← hw] at f1 f2
    simp only [f1, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨j', hj'⟩
    obtain rfl : j = j' := by rw [hj, hj']
    simp only [f2, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨v', hv'⟩
    exact ⟨_, rfl, _, rfl, hv', hw⟩
  · rintro it it' _ nx ⟨v, rfl, rfl, -⟩
    simp [attempts.tagged_loop.body, nx]

/-! ## The claim -/
theorem order_facts (h : Row p) {S : ℕ} (hS : Chosen p S) (τ : ℕ) :
    (Serac.order p S τ).length = N p ∧ ∀ j ∈ Serac.order p S τ, j < N p := by
  have a : (helpers p S).length + (listed S).length = N p := by
    have e : listed S = (List.range (N p)).filter S.testBit := by
      refine List.Perm.eq_of_pairwise' (r := (· < ·)) (List.pairwise_lt_range.filter _) (List.pairwise_lt_range.filter _) ?_
      refine (List.perm_ext_iff_of_nodup (listed_nodup S) (List.nodup_range.filter _)).2 fun j => ?_
      rw [mem_listed, List.mem_filter, List.mem_range]
      have := h.sizes
      exact ⟨fun m => ⟨hS.lt m, (mem_members.1 m).2⟩, fun m => mem_members.2 ⟨by omega, m.2⟩⟩
    rw [e, helpers, Nat.add_comm, ← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
    simpa using (List.length_eq_countP_add_countP (l := List.range (N p)) (p := S.testBit)).symm
  refine ⟨by simpa [Serac.order] using a, fun j m => ?_⟩
  rcases List.mem_append.1 m with m | m
  · exact List.mem_range.1 (List.mem_filter.1 m).1
  · exact hS.lt (mem_listed.1 (List.mem_rotate.1 m))
theorem deals (h : Row p) (hl : r.order.val.length = N p) (hm : ∀ j ∈ r.order.val, j.val < N p) : Deals p.cores r := by
  refine ⟨fun s => ?_, hm⟩
  have a : NunatakCores.firstDealer p.cores s = 0 := by simp [NunatakCores.firstDealer, h.coarse.2.2.2]
  have b : NunatakCores.dealers p.cores ≤ N p := by
    rw [NunatakCores.dealers, NunatakCores.lines, h.wide.chain_eq]
    exact (by decide : ∀ l ∈ allRows, (if (NunatakCores.wideChain l[2]!).lines.length = 1 then l[2]! else (NunatakCores.wideChain l[2]!).D) ≤ l[1]!) _ h.mem
  omega
theorem laysOut [X : serac.Ext] : LaysOut := fun W p t S A τ names a h _ hs e => by
  unfold program at e
  unfold Layout.impl.new
  dsimp only
  step with Serac.Proof.roles_spec W S A τ h as ⟨o, ho⟩
  have refuse (g : ¬ (Chosen p S.val ∧ A.val = everyone p ∧ τ.val < T p ∧ NunatakCores.Serves t p.cores ∧ lists names.val ≠ [])) :
      (ok (.Err .Order) : Result (Answer (Layout × Plan))) ⦃ x => x = a ∧ ∀ y, x = .Ok y → Shaped p (carries (lists names.val)) y.1 ⦄ := by
    rw [if_neg g] at e
    exact .ret ⟨Result.ok_injective e, nofun⟩
  cases o with
  | none => exact refuse fun g => ho ⟨g.1, g.2.1, g.2.2.1⟩
  | some R =>
  obtain ⟨hS, hA, hτ, e1, e2, e3⟩ := ho
  dsimp only
  step with valid_spec W p as ⟨b, hb⟩
  rw [if_pos (hb.2 h)]
  step with Serac.Proof.fits_spec p t as ⟨b1, hb1⟩
  split
  swap; · exact refuse fun g => ‹¬ _› (hb1.2 g.2.2.2.1)
  have nl : names.len.val = names.val.length := by simp
  split
  · exact refuse fun g => g.2.2.2.2 (by simp only [lists, List.map_eq_nil_iff, ← List.length_eq_zero_iff]; scalar_tac)
  have n0 : 0 < names.val.length := by scalar_tac
  rw [if_pos ⟨hS, hA, hτ, hb1.1 ‹_›, by rw [lists, ne_eq, List.map_eq_nil_iff]; exact List.ne_nil_of_length_pos n0⟩] at e
  obtain ⟨ol, om⟩ := order_facts h hS τ.val
  have z := h.fields; have zs := h.sizes
  have lo : R.order.val.length = N p := by rw [← ol, ← e3, nats_length]
  have mo : ∀ j ∈ R.order.val, j.val < N p := fun j m => om _ (e3 ▸ List.mem_map_of_mem m)
  have eR : (⟨S, A, vec ((Serac.order p S.val τ.val).map word)⟩ : Roles) = R := by
    obtain ⟨S', A', v⟩ := R
    obtain rfl : S' = S := e1
    obtain rfl : A' = A := e2
    congr 1
    exact vec_eq' (by rw [← e3]; simp [nats, Function.comp_def])
  dsimp only at e
  obtain ⟨start, s1, e⟩ := bind_ok e
  obtain ⟨⟨L, cL⟩, b0, e⟩ := bind_ok e
  obtain ⟨plan, s2, a3⟩ := bind_ok e
  rw [eR, show (lists names.val).length = names.val.length by simp [lists]] at b0
  obtain ⟨ll, -⟩ := carries_at hs
  refine spec_bind (origins_spec h hs) ?_
  rintro ⟨«from», new, old⟩ ⟨hf, hn, hold⟩
  generalize carries (lists names.val) = l at *
  unfold calls at b0
  obtain ⟨low, c1, m0, b1⟩ := run_bind_ok b0
  obtain ⟨diff, c2, m1, b2⟩ := run_bind_ok b1
  obtain ⟨high, c3, m2, b3⟩ := run_bind_ok b2
  obtain ⟨_, c4, m3, b4⟩ := run_bind_ok b3
  obtain ⟨_, _, m4, b5⟩ := run_bind_ok b4
  obtain ⟨tags, c5, m5, b6⟩ := run_bind_ok b5
  obtain ⟨rfl, rfl⟩ := get_ok m4
  obtain ⟨rfl, rfl⟩ := pure_ok b6
  clear e b0 b1 b2 b3 b4 b5 b6 m4
  step as ⟨i, hi⟩
  step with panel_spec' W R i p.cores.f (by rw [e1, hS.1]; omega) (by rw [e1, hS.1, lo]; omega) (by omega) (fun j m => (mo j m).trans_le (by omega))
    (by omega) (by omega) as ⟨few, hfew⟩
  rw [e3, e1, hS.1, hi] at hfew
  rw [setOf_members few hfew] at s1
  rw [show decide (p.cores.slots = 1#usize) = decide (slots p = 1) by simp only [slots, decide_eq_decide]; scalar_tac, blank_code]
  simp only [s1, bind_tc_ok, Std.uncurry_apply_pair]
  step with lower_loop W h (deals h lo mo) (e1 ▸ hS) (nl ▸ ll) (nl ▸ hs.1) hn hold m0 as ⟨d1, v1, hd1, hv1⟩
  subst hd1 hv1
  have l1 : v1.val.length = slots p := by simpa using mapM_length m0
  have lows (s) (g : s < v1.val.length) : Low p l s v1.val[s] := by
    obtain ⟨_, _, x⟩ := mapM_get m0 s (by simpa [l1] using g) g
    rw [List.getElem_range] at x
    exact lower_low h (l1 ▸ g) x
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  have pw : 2 ^ i1.val ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2' : i2.val = 2 ^ (p.cores.cell_bits.val - 5) := by
    rw [h2, Nat.shiftLeft_eq, ← h1, Nat.one_mul]; exact Nat.mod_eq_of_lt (by simp [U32.size, U32.numBits]; omega)
  step as ⟨i3, h3⟩
  have h3' : i3.val = T p := by rw [h3, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
  step as ⟨i4, h4⟩
  rw [h1] at pw
  step as ⟨off, hoff⟩
  step as ⟨i5, h5⟩
  step as ⟨i6, h6⟩
  have h6' : 1 + i6.val = if 0 < l.count false then 2 else 1 := by rw [h6, ← hn]; by_cases g : 0 < new.val <;> simp [g]
  have : i6.val ≤ 1 := by split at h6' <;> omega
  step as ⟨round, hround⟩
  have := hs.1
  have cv := core_val
  step as ⟨i7, h7⟩
  obtain ⟨q, f1, rfl⟩ := call_ok m1
  rw [← word_eq (show i7.val = names.val.length * 1536 by rw [h7, nl, cv]), ← word_eq (hround.trans h6'), ← word_eq (show i5.val = kept p from h5),
    ← show off = word32 _ from Batch.Build.set_eq (show off.val = 2 ^ (p.cores.cell_bits.val - 5) + T p / 2 by rw [hoff, h2', h4, h3']), e1] at f1
  rw [show profile.CORE = 1536#usize by simp [profile.CORE]]
  simp only [f1, bind_tc_ok, Std.uncurry_apply_pair]
  rw [← hf, ← h6', ← hround] at m2
  step as ⟨t₀, ht₀⟩
  step with upper_loop W h t₀ (hf ▸ numbered h hs.1 ll) l1 lows m2 as ⟨d3, v3, last, hd3, hv3, hlast⟩
  rw [ht₀, hround, h6'] at hlast
  subst hd3
  obtain ⟨q', f3, rfl⟩ := turn_ok' (i := 0#usize) rfl m3
  simp only [f3, bind_tc_ok]
  rw [← word_eq hlast, ← word_eq nl, e1] at m5
  step with tagged_runs hS m5 as ⟨tg, d5, htg, hd5⟩
  subst hd5
  rw [s2, bind_tc_ok]
  have ef : Batch.Build.vec ((Attempts.parts p names.val.length l).map Batch.Build.vec) = «from» := hf ▸ vecs_eq rfl
  have shape : Shaped p l ⟨S, «from», new, v3, diff, tg⟩ := by
    have l2 : high.length = slots p := by simpa [l1] using mapM_length m2
    refine ⟨⟨hS, hn, _, n0, hs.1, ll, hf⟩, ⟨by simp [hv3, l2], fun s g => ?_⟩, ?_⟩
    · have g' : s < high.length := by simpa [hv3] using g
      obtain ⟨_, _, x⟩ := mapM_get m2 s (by simpa [l1, l2] using g') g'
      obtain ⟨_, _, -, x⟩ := run_bind_ok x
      obtain ⟨mid, _, x1, x⟩ := run_bind_ok x
      obtain ⟨_, _, -, x⟩ := run_bind_ok x
      obtain ⟨j, w, rfl, lj, lw⟩ := top_shape h x1
      obtain ⟨a1, a2, -, a4, a5, a6, a7⟩ := lows s (by omega)
      simp only [List.getElem_zipIdx, hv3, List.getElem_map, ← (pure_ok x).1] at x ⊢
      have pl := placesIn_le p s; have bf := block_facts h
      have wi := h.cores.within (sized_block _) (show s < slots p by omega)
      refine ⟨?_, by simp [a2, bare, nats, word_val (show placesIn p.cores 1 s < 2 ^ 32 by omega)], a4, a5, a6, a7, lj, lw⟩
      have lr := NunatakCores.Proof.runs_length p.cores (block p.cores) s
      have := h.cores.lines_le
      simp only [a1, bare, NunatakCores.size, one_ne_zero, if_false]
      show List.map _ (Batch.Build.vec _).val = _
      rw [vec_val (by simp [lr]; omega), List.map_map]
      refine (List.map_congr_left fun y hy => ?_).trans (List.map_id _)
      have := wi y hy
      simp [word_val (show y.1 < 2 ^ 32 by omega), word_val (show y.2 < 2 ^ 32 by omega)]
    · rw [htg, mapM_length m5]; split <;> simp [hS.length]
  rw [ef, ← word_eq hn, vec_eq' hv3, vec_eq' htg, e1] at a3
  cases plan <;> obtain rfl := Result.ok_injective a3
  · simpa [core.result.Result.Insts.CoreOpsTry.branch] using shape
  · simp [core.result.Result.Insts.CoreOpsTry.branch, core.convert.FromSame.from,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

end Refine.Serac.Proof.Att
