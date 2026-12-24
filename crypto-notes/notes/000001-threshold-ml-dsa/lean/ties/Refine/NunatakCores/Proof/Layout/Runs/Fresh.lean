import Refine.NunatakCores.Proof.Layout.Runs.Made
import Refine.NunatakCores.Proof.Layout.Runs.Dithered
import Refine.NunatakCores.Proof.Circuit.Runs
import Refine.SeedEngine.Proof.Plan.Calls
/-! # fresh runs Algorithm 2 -/
noncomputable section
namespace Refine.NunatakCores.Proof.Lay
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust nunatak_cores Refine.SeedEngine Classical
open seed_engine.program (Plan Program Wire Public Place Family Form Factors Kind)
open Refine.SeedEngine.Batch (Ring listed)
open Refine.SeedEngine.Batch.Build (word word_val set_val word_eq set_eq word_of_val)
open nunatak_cores.profile (Profile Roles)
open nunatak_cores.layout (Origin Fresh Piece Masks Ties Slot Layout)
open Build

variable {p : Profile} {r : Roles} {c c' : circuit.Builder}

theorem dealers_most (hp : Cores p) : 1 ≤ dealers p ∧ weight (chain p).inner + weight (chain p).lines ≤ 64 ∧
    (chain p).D = dealers p + if lines p = 1 then 1 else 0 :=
  hp.onChain (P := fun _ f c => 1 ≤ (if c.lines.length = 1 then f else c.D) ∧ weight c.inner + weight c.lines ≤ 64 ∧
    c.D = (if c.lines.length = 1 then f else c.D) + if c.lines.length = 1 then 1 else 0) (by decide) (by decide)
theorem dealers_le (hp : Row p) : 1 ≤ dealers p ∧ dealers p ≤ 2 * p.f.val + 1 ∧ weight (chain p).inner + weight (chain p).lines ≤ 32 ∧
    (chain p).D = dealers p + if lines p = 1 then 1 else 0 :=
  hp.onChain (P := fun _ f c => 1 ≤ (if c.lines.length = 1 then f else c.D) ∧ (if c.lines.length = 1 then f else c.D) ≤ 2 * f + 1 ∧
    weight c.inner + weight c.lines ≤ 32 ∧ c.D = (if c.lines.length = 1 then f else c.D) + if c.lines.length = 1 then 1 else 0) (by decide)
theorem first_le (hp : Row p) (s : ℕ) : firstDealer p s + dealers p ≤ preparing p := by
  have := dealers_le hp
  have := hp.slots
  unfold firstDealer preparing
  split_ifs <;> omega
theorem dealt_length {j xi b top x} (hb : b ≤ 23) (ht : 1 ≤ top) (e : dealt j xi b top c = ok (x, c')) : x.2.length = b + top := by
  unfold dealt at e
  obtain ⟨lanes, -, e⟩ := look_bind e
  obtain ⟨inputs, c1, x1, e⟩ := run_bind_ok e
  obtain ⟨h1, e⟩ := item_bind e
  obtain ⟨h2, e⟩ := item_bind e
  obtain ⟨_, _, -, e⟩ := run_bind_ok e
  obtain ⟨_, _, -, e⟩ := run_bind_ok e
  obtain ⟨_, _, -, e⟩ := call_bind e
  obtain ⟨_, -, e⟩ := act_bind e
  rw [← (pure_ok e).1]
  have := times_length x1
  simp; omega
theorem lines_length {a words more out} (e : Gate.lines gates a words more c = ok (out, c')) : out.length = a.lines.length := by
  obtain ⟨_, _, -, e⟩ := run_bind_ok e
  simpa using mapM_length e
theorem vecs_eq {α : Type} {v : alloc.vec.Vec (alloc.vec.Vec α)} {l : List (List α)} (h : lists v.val = l) :
    Batch.Build.vec (l.map Batch.Build.vec) = v := vec_eq' (by rw [← h, lists, List.map_map]; simp [Function.comp_def])

theorem dealers_runs {s : ℕ} {order : Slice Usize} {n digits top : Usize} {xi : alloc.vec.Vec Wire} {out} (h17 : n.val ≤ 20)
    (hx : n.val ≤ xi.val.length) (hd : digits.val ≤ 23) (ht : 1 ≤ top.val ∧ top.val ≤ 4)
    (ho : ∀ i < n.val, ∃ h : i < order.val.length, order.val[i].val = dealer p r s i ∧ dealer p r s i < 32)
    (e : (xi.val.take n.val).zipIdx.mapM (fun x => dealt (dealer p r s x.2) x.1 digits.val top.val) c = ok (out, c')) :
    layout.fresh_loop0 ⟨0#usize, n⟩ c order digits top xi (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) ⦃ x =>
      ∃ a b, x = (c', a, b) ∧ lists a.val = out.map (·.1) ∧ lists b.val = out.map (·.2) ⦄ := by
  unfold layout.fresh_loop0
  refine sim_mapM stepsSize _ _ _ _ _ e (fun pre c x => ∃ a b, x = (c, a, b) ∧ lists a.val = pre.map (·.1) ∧ lists b.val = pre.map (·.2))
    (by simp [hx]) ⟨_, _, rfl, rfl, rfl⟩ ?_ ?_
  · rintro i it it' _ pre hk c ⟨y, z⟩ d hi n ⟨a, b, rfl, ha, hb⟩ e
    have hi : i.val = pre.length := by simpa using hi
    simp only [List.length_zipIdx, List.length_take, min_eq_left hx] at hk
    obtain ⟨h1, h2, -⟩ := ho _ hk
    simp only [List.getElem_zipIdx, List.getElem_take, Nat.zero_add, ← h2] at e
    have la : a.val.length = pre.length := by simpa [lists] using congrArg List.length ha
    have lb : b.val.length = pre.length := by simpa [lists] using congrArg List.length hb
    simp only [layout.fresh_loop0.body, n, bind_tc_ok, unc]
    simp only [slice_index_eq order i hi h1, alloc.vec.Vec.index_slice_index, index_eq xi i hi (by omega), bind_tc_ok]
    refine spec_bind (dealer_runs hd ht e) ?_
    rintro ⟨⟨u, v⟩, _⟩ ⟨rfl, rfl, rfl⟩
    simp only [unc]
    step as ⟨a', ha'⟩
    step as ⟨b', hb'⟩
    exact ⟨_, rfl, _, _, rfl, by simpa [lists, ha'] using ha, by simpa [lists, hb'] using hb⟩
  · rintro it it' _ n ⟨a, b, rfl, h⟩
    simp only [layout.fresh_loop0.body, n, bind_tc_ok, unc, spec_ok]
    exact ⟨_, rfl, _, _, rfl, h⟩

/-- Step 5 of Algorithm 2. -/
def Ends (p : Profile) (r : Roles) (count side : ℕ) (runs : List (ℕ × ℕ)) (dithers : List (List Wire)) (digits : List Wire) (c : circuit.Builder)
    (kept : List Wire) (g : List Public) (c' : circuit.Builder) : Prop :=
  if side = 0 then ∃ d, (List.range 3).mapM (m := Build) (fun e => do «open» ⟨Batch.Build.vec [], some (← item digits e), none⟩ (if p.slots.val = 1 then
      setOf' (narrow r.signers.val r.preparers.val e) else r.preparers.val)) c = ok (g, d) ∧ dithers.mapM (byPlace count runs) d = ok (kept, c')
  else ∃ pairs, (List.range (p.middle.val / 2)).mapM (m := Build) (fun i => do
      Gate.keep gates [(← item digits (2 * i), ← item digits (2 * i + 1))] none) c = ok (pairs, c') ∧
    kept = digits.drop p.middle.val ++ digits.take p.middle.val ++ pairs ∧ g = []
theorem ends_runs (W : Words64) {side} (row : side = 0 → Row p ∧ IsRoles p r) {count : Usize} {runs : alloc.vec.Vec (Usize × Usize)} (hc : count.val < 2 ^ 16)
    (h4 : 1 ≤ runs.val.length ∧ runs.val.length ≤ 5) (hg : (pairs runs)[0]!.2 < 2 ^ 16) {placed : Slice Wire}
    {dithers : Slice (alloc.vec.Vec Wire)} {kept g} (h0 : dithers.val = [] ↔ side ≠ 0) (hs : ∀ x ∈ dithers.val, x.val.length = runs.val.length)
    (hb : dithers.val.length < 2 ^ 16) (hm : side ≠ 0 → p.middle.val ≤ placed.val.length) (hl : placed.val.length < 2 ^ 16)
    (e : Ends p r count.val side (pairs runs) (lists dithers.val) placed.val c kept g c') :
    layout.ends c p r placed dithers count runs ⦃ x d => x.1.val = kept ∧ x.2.val = g ∧ d = c' ⦄ := by
  unfold layout.ends
  step as ⟨b, hb'⟩
  unfold Ends at e
  split
  · have : side ≠ 0 := h0.1 (by simp_all)
    obtain ⟨pairs, e1, rfl, rfl⟩ := (if_neg this).mp e
    step with block_kept_runs (hm this) hl e1 as ⟨v, d, hv, hd⟩
    simp [hv, hd]
  · have : side = 0 := by_contra fun h => by simp_all
    obtain ⟨d, e1, e2⟩ := (if_pos this).mp e
    step with opened_runs (row this).1 (row this).2 e1 as ⟨v, d', hv, hd⟩
    subst hd
    step with nonce_kept_runs W hc h4 hg hs hb e2 as ⟨w, d', hw, hd⟩
    simp [hv, hw, hd]

/-- The parts of a run of the script. -/
theorem fresh_parts {count side s x} (e : fresh p r count side s c = ok (x, c')) : ∃ xi c1 dl c2 set c3 u c4 sums c5 digits c6 kept g c7,
    let n := count * groupsIn p side s
    let tops := List.range (if side = 0 then 3 else 0)
    let low := if side = 0 then below p side else below p side - p.middle.val
    (List.range (chain p).D).mapM (fun i => source (family p r s i) .Residue n) c = ok (xi, c1) ∧
    (xi.take (dealers p)).zipIdx.mapM (fun x => dealt (dealer p r s x.2) x.1 (below p side) (3 + side)) c1 = ok (dl, c2) ∧
    times (if lines p = 1 then below p side + (3 + side) else 0)
      (call (Program.of_set · (word32 (within p r s (dealers p))) (word n) 0#usize)) c2 = ok (set, c3) ∧
    (listed r.signers.val).mapM (fun j => times (lines p) (times tops.length (source (own j) .Bit n))) c3 = ok (u, c4) ∧
    Gate.lines gates (chain p) (dl.map (·.2) ++ if lines p = 1 then [set] else [])
      ((List.range (lines p)).map fun line => tops.map fun e => u.map fun x => (x[line]!)[e]!) c4 = ok (sums, c5) ∧
    (List.range' low (below p side + (3 + side) - low)).mapM (m := Build)
      (fun d => do byPlace count (runs p (size p side) s) (← sums.mapM (item · d))) c5 = ok (digits, c6) ∧
    Ends p r count side (runs p (size p side) s) (u.flatMap fun x => tops.map fun e => x.map (·[e]!)) digits c6 kept g c7 ∧
    kept.forM (fun w => act (Program.output · w)) c7 = ok ((), c') ∧
    x = ⟨word (placesIn p side s), word (groupsIn p side s), word (below p side), word (3 + side), Batch.Build.vec xi,
      Batch.Build.vec (dl.map (Batch.Build.vec ·.1)), Batch.Build.vec set, Batch.Build.vec kept, Batch.Build.vec g⟩ := by
  unfold fresh at e
  dsimp only at e
  obtain ⟨xi, c1, e1, e⟩ := run_bind_ok e
  obtain ⟨dl, c2, e2, e⟩ := run_bind_ok e
  obtain ⟨set, c3, e3, e⟩ := run_bind_ok e
  obtain ⟨u, c4, e4, e⟩ := run_bind_ok e
  obtain ⟨sums, c5, e5, e⟩ := run_bind_ok e
  obtain ⟨digits, c6, e6, e⟩ := run_bind_ok e
  refine ⟨xi, c1, dl, c2, set, c3, u, c4, sums, c5, digits, c6, ?_⟩
  by_cases h : side = 0
  · rw [if_pos h] at e
    obtain ⟨g, d, e7, e⟩ := run_bind_ok e
    obtain ⟨kept, c7, e8, e⟩ := run_bind_ok e
    have e := pure_bind' e
    obtain ⟨_, _, e9, e⟩ := run_bind_ok e
    obtain ⟨a, b⟩ := pure_ok e
    exact ⟨kept, g, c7, e1, e2, e3, e4, e5, e6, (if_pos h).mpr ⟨d, by simpa only [h, if_true] using e7, e8⟩, b ▸ e9, a.symm⟩
  · rw [if_neg h] at e
    obtain ⟨pairs, c7, e7, e⟩ := run_bind_ok e
    have e := pure_bind' e
    obtain ⟨_, _, e9, e⟩ := run_bind_ok e
    obtain ⟨a, b⟩ := pure_ok e
    exact ⟨_, _, c7, e1, e2, e3, e4, e5, e6, (if_neg h).mpr ⟨pairs, e7, rfl, rfl⟩, b ▸ e9, a.symm⟩

theorem fresh_runs' (W : Words64) {p : Profile} {r : Roles} {count s : Usize} {nonce : Bool} {side : ℕ} {c c' x} (hp : Cores p) (hr : Deals p r)
    (row : side = 0 → Row p ∧ IsRoles p r)
    (hside : side = if nonce then 0 else 1) (hs : s.val < p.slots.val) (hc : count.val < 2 ^ 16)
    (e : fresh p r count.val side s.val c = ok (x, c')) : layout.fresh c p r count nonce s ⦃ y d => y = x ∧ d = c' ⦄ := by
  obtain ⟨xi, c1, dl, c2, set, c3, u, c4, sums, c5, digits, c6, kept, g, c7, e1, e2, e3, e4, e5, e6, e7, e8, rfl⟩ := fresh_parts e
  clear e
  obtain ⟨d1, d3, d4⟩ := dealers_most hp
  have hf := hp.f_le; have hn := hp.n_le; have hL := hp.lines_le; have hb := hp.block_eq; have hdg := hp.digits
  have h01 : side = 0 ∨ side = 1 := by cases nonce <;> simp [hside]
  have sized : Sized p (size p side) := by unfold size Sized; split <;> simp
  have hsz : size p side ≤ 1536 := by unfold size; split <;> omega
  have hbl : below p side ≤ 23 ∧ (side ≠ 0 → p.middle.val ≤ below p side) := by unfold below; split <;> omega
  obtain ⟨t, hT, t32, t0⟩ : ∃ t, (listed r.signers.val).length = t ∧ t ≤ 32 ∧ (side = 0 → 0 < t) :=
    ⟨_, rfl, (List.length_filter_le ..).trans (by simp), fun h => by rw [listed_length, (row h).2.1.1, T]; omega⟩
  have hgr : groupsIn p side s.val ≤ 1536 := by
    have h0 : 0 < (runs p (size p side) s.val).length := by rw [runs_length]; omega
    have := hp.within sized hs _ (List.getElem_mem h0)
    rw [groupsIn, getElem!_pos (runs p (size p side) s.val) 0 h0]; omega
  unfold layout.fresh
  refine spec_bind (show _ ⦃ i => i.val = size p side ⦄ by
    cases nonce
    · simpa [hside, size] using block_spec' hp
    · simp [hside, size, profile.NONCE]) fun i hi => ?_
  step with runs_spec' W i s hp (hi ▸ sized) hs as ⟨rs, hrs⟩
  rw [hi] at hrs
  have lr : rs.val.length = lines p := by simpa [pairs, runs_length] using congrArg List.length hrs
  step as ⟨i1, hi1⟩
  have hfd := hr.1 s.val
  step as ⟨order, ho, ho'⟩
  have hord : ∀ k < dealers p, ∃ h : k < order.val.length, order.val[k].val = dealer p r s.val k ∧ dealer p r s.val k < 32 := fun k hk => by
    have a : firstDealer p s.val + k < r.order.val.length := by omega
    have b : dealer p r s.val k = r.order.val[firstDealer p s.val + k].val := by simp [dealer, nats, a]
    refine ⟨by rw [ho]; simp; omega, by simp [ho, hi1, b], ?_⟩
    have := hr.2 _ (List.getElem_mem a); omega
  refine spec_bind (show _ ⦃ x => x.1.val = below p side ∧ x.2.val = 3 + side ⦄ by cases nonce <;> simp [hside, below]) ?_
  rintro ⟨b, top⟩ ⟨hb1, htop⟩
  dsimp only at hb1 htop
  simp only [unc]
  refine spec_bind (show _ ⦃ x => x.1.val = (if side = 0 then below p side else below p side - p.middle.val) ∧
      x.2.val = if side = 0 then 3 else 0 ⦄ by
    cases nonce
    · have := hbl.2 (by simp [hside])
      simp only [Bool.false_eq_true, if_false, hside, one_ne_zero] at hb1 this ⊢
      step as ⟨k, hk⟩
      simp [hk, hb1]
    · simp [hside, hb1]) ?_
  rintro ⟨low, dither⟩ ⟨hlow, hdi⟩
  dsimp only at hlow hdi
  simp only [unc]
  have hsp : (spread (pairs rs)).length = placesIn p side s.val := by rw [hrs, hp.spread_runs sized hs, placesIn]
  step with count_spec W rs (by rw [hsp]; exact (inSlot_length ..).trans_lt (by omega)) as ⟨places, hpl⟩
  obtain ⟨a0, groups, h0⟩ : ∃ a0 g0, rs.val[0]'(by omega) = (a0, g0) := ⟨_, _, rfl⟩
  have hg : groups.val = groupsIn p side s.val := by
    rw [groupsIn, ← hrs]; simp [pairs, List.getElem?_eq_getElem (show 0 < rs.val.length by omega), h0]
  have hg' : (pairs rs)[0]!.2 < 2 ^ 16 := by rw [hrs]; exact hgr.trans_lt (by norm_num)
  simp only [alloc.vec.Vec.index_slice_index, index_eq rs 0#usize (k := 0) rfl (by omega), h0, bind_tc_ok, unc]
  step with chain_spec' hp as ⟨ch, hch⟩
  step with Batch.Proof.members_spec as ⟨signers, hsg⟩
  have : count.val * groups.val ≤ Usize.max := by have := Nat.mul_lt_mul'' hc (show groups.val < 2 ^ 16 by omega); scalar_tac
  step as ⟨lanes, hla⟩
  rw [hg] at hla
  have hbt : b.val + top.val ≤ 27 := by omega
  have hll : ch.lines.len.val = lines p := hch.lines_length
  have one : ch.lines.len = 1#usize ↔ lines p = 1 := by rw [← hll]; scalar_tac
  refine spec_bind (show _ ⦃ x => x.1.val = dealers p ∧ x.2.val = if lines p = 1 then below p side + (3 + side) else 0 ⦄ by
    split
    · have := one.1 ‹_›
      step as ⟨k, hk⟩
      simp [dealers, this, hk, hb1, htop]
    · have : lines p ≠ 1 := fun h => ‹¬ _› (one.2 h)
      simp [dealers, this, hch.1]) ?_
  rintro ⟨nd, shared⟩ ⟨hnd, hsh⟩
  dsimp only at hnd hsh
  simp only [unc]
  rw [← hla] at e1 e3 e4
  refine spec_bind (summands_runs hnd (by omega) (by simpa using one) d4 (hnd ▸ hord) e1) ?_
  rintro ⟨⟨xv, U⟩, _⟩ ⟨rfl, hU, rfl⟩
  dsimp only at hU e1 e2
  simp only [unc]
  have lx : xv.val.length = (chain p).D := by simpa using mapM_length e1
  rw [← hnd, ← hb1, ← htop] at e2
  refine spec_bind (dealers_runs (by omega) (by omega) (by omega) (by omega) (hnd ▸ hord) e2) ?_
  rintro _ ⟨inputs, words, rfl, hin, hwo⟩
  have ld : dl.length = dealers p := by rw [mapM_length e2]; simp; omega
  simp only [unc]
  rw [← hsh, ← hnd, ← hU, word_of_val] at e3
  step with of_set_runs (by rw [hsh]; split <;> omega) e3 as ⟨sv, d, hsv, hd⟩
  subst hsv hd
  have ls : sv.val.length = shared.val := times_length e3
  have lsg : signers.deref.val.length = t := by rw [deref_val, ← hT, ← hsg]; simp [nats]
  rw [List.length_range, ← hdi, ← hsg, ← deref_val signers, ← hll] at e4
  refine spec_bind (dithered_runs W (by rw [hdi]; split <;> omega) (by omega) (by omega) e4) ?_
  rintro ⟨⟨F, D⟩, _⟩ ⟨hF, hD, rfl⟩
  dsimp only at hF hD e4 e5
  rw [hll, hdi] at hF
  rw [hdi] at hD
  have lu : u.length = t := by rw [mapM_length e4, ← lsg]; simp [nats]
  simp only [unc]
  have lw : words.val.length = dealers p := by simpa [lists, ld] using congrArg List.length hwo
  step with joined_spec words sv.deref (by omega) as ⟨all, hall⟩
  have hall : lists all.val = dl.map (·.2) ++ if lines p = 1 then [sv.val] else [] := by
    rw [hall, hwo, deref_val]
    by_cases h : lines p = 1
    · rw [if_pos h, if_neg fun z => by rw [z, hsh, if_pos h] at ls; simp at ls]
    · rw [if_neg h, if_pos (List.length_eq_zero_iff.1 (by rw [ls, hsh, if_neg h]))]
  rw [← hall, ← hF, ← deref_val F] at e5
  have la : all.val.length ≤ 21 := by
    have := congrArg List.length hall
    simp only [lists, List.length_map, List.length_append, ld] at this
    split at this <;> simp at this <;> omega
  refine spec_bind (lines_runs W gates all F.deref hch (by omega) (fun w hw => ?_) e5) ?_
  · have a : (lists all.val)[0]? = some w.val := by simp [lists, Option.mem_def.1 hw]
    have h0 : 0 < dl.length := by omega
    rw [hall, List.getElem?_append_left (by simpa using h0), List.getElem?_map, List.getElem?_eq_getElem h0] at a
    obtain ⟨y, -, _, _, z⟩ := mapM_mem e2 _ (List.getElem_mem h0)
    have := dealt_length (by omega) (by omega) z
    have lw : w.val.length = b.val + top.val := by rw [← this]; exact congrArg List.length (Option.some.inj a).symm
    refine ⟨by omega, fun m hm => ?_⟩
    have : lists m.val ∈ F.val.map (lists ·.val) := List.mem_map_of_mem (deref_val F ▸ hm)
    rw [hF] at this
    obtain ⟨k, -, hk⟩ := List.mem_map.1 this
    have lm : m.val.length = if side = 0 then 3 else 0 := by simpa [lists] using (congrArg List.length hk).symm
    refine ⟨by rw [lm]; split <;> omega, ?_⟩
    rw [← hk, weight, List.map_map]
    simp only [Function.comp_def, List.length_map, lu, List.map_const', List.sum_replicate, List.length_range]
    split <;> simp; omega
  rintro ⟨sm, _⟩ ⟨hsm, rfl⟩
  have lsm : sm.val.length = lines p := by rw [lines, ← lines_length e5, ← hsm]; simp [lists]
  simp only [unc]
  step as ⟨i2, hi2⟩
  rw [← hlow, ← hb1, ← htop, ← hi2, ← hrs, ← hsm, ← deref_val sm] at e6
  step with placed_runs W hc (by omega) hg' (by rw [deref_val]; omega) (by omega) e6 as ⟨pv, d, hpv, hd⟩
  subst hpv hd
  have lp : pv.val.length = i2.val - low.val := by simpa using mapM_length e6
  rw [← hD, ← hrs, ← deref_val D, ← deref_val pv] at e7
  have lD : D.val.length = t * if side = 0 then 3 else 0 := by
    simpa [lists, List.length_flatMap, List.map_const', lu] using congrArg List.length hD
  refine spec_bind (ends_runs W row hc (by omega) hg' ?_ (fun y hy => ?_) (by rw [deref_val, lD]; split <;> omega)
    (fun h => by rw [deref_val, lp, hlow, if_neg h]; have := hbl.2 h; omega) (by rw [deref_val]; omega) e7) ?_
  · rw [deref_val, ← List.length_eq_zero_iff, lD]; split <;> rename_i h <;> simp [h]; have := t0 h; omega
  · have : y.val ∈ lists D.val := List.mem_map_of_mem (deref_val D ▸ hy)
    rw [hD] at this
    obtain ⟨z, hz, this⟩ := List.mem_flatMap.1 this
    obtain ⟨k, -, hk⟩ := List.mem_map.1 this
    obtain ⟨_, -, _, _, t⟩ := mapM_mem e4 z hz
    rw [← hk, List.length_map, times_length t, hll, lr]
  rintro ⟨⟨kv, gv⟩, _⟩ ⟨rfl, rfl, rfl⟩
  simp only [unc]
  step with outputs_runs e8 as ⟨d, hd⟩
  have : dl.map (Batch.Build.vec ·.1) = (dl.map (·.1)).map Batch.Build.vec := by rw [List.map_map]; rfl
  rw [this, vecs_eq hin, ← hsp, ← hpl, ← hg, ← hb1, ← htop]
  simp [hd]
theorem fresh_runs (W : Words64) {p : Profile} {r : Roles} {count s : Usize} {nonce : Bool} {side : ℕ} {c c' x} (hp : Row p) (hr : IsRoles p r)
    (hside : side = if nonce then 0 else 1) (hs : s.val < p.slots.val) (hc : count.val < 2 ^ 16)
    (e : fresh p r count.val side s.val c = ok (x, c')) : layout.fresh c p r count nonce s ⦃ y d => y = x ∧ d = c' ⦄ :=
  fresh_runs' W (.inl hp) ⟨fun s => hr.length ▸ first_le hp s, hr.lt⟩ (fun _ => ⟨hp, hr⟩) hside hs hc e
theorem fresh_g {p : Profile} {r : Roles} {count s : ℕ} {c c' x} (e : fresh p r count 0 s c = ok (x, c')) : x.g.val.length = 3 := by
  obtain ⟨xi, c1, dl, c2, set, c3, u, c4, sums, c5, digits, c6, kept, g, c7, -, -, -, -, -, -, e7, -, rfl⟩ := fresh_parts e
  obtain ⟨d, e7, -⟩ := (if_pos rfl).mp e7
  have : g.length = 3 := by simpa using mapM_length e7
  rw [Batch.Build.vec_val (by omega), this]

end Refine.NunatakCores.Proof.Lay
