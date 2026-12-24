import Refine.Serac.Proof.Attempts.Base
/-! # Origins, and the lower part of a slot -/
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
open Refine.NunatakCores (Build Deals Numbered bare signer own word32 Build.fresh Build.times Build.given Build.source)
open Refine.NunatakCores.Proof (run_bind_ok vec_val runsParts_holds)
open Refine.NunatakCores.Proof.Lay
open nunatak_cores.profile (Roles)
variable {p : profile.Profile} {c c' : nunatak_cores.circuit.Builder} {names : Slice (alloc.vec.Vec (Option order.Name))}

/-! ## Origins -/
theorem carries_at (hs : Sized p names) : (carries (lists names.val)).length = names.val.length * stages p ∧
    ∀ k j (hk : k < names.val.length), j < stages p → (carries (lists names.val))[k * stages p + j]! = (names.val[k].val[1 + j]!).isSome := by
  obtain ⟨a, b⟩ := NunatakCores.Prep.flat_place (fun a : List (Option order.Name) => a.tail.map (·.isSome)) (stages p) (lists names.val) fun a ha => by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 ha
    simp [hs.2 v hv]
  have ll : (lists names.val).length = names.val.length := by simp [lists]
  refine ⟨ll ▸ a, fun k j hk hj => ?_⟩
  have d : (k * stages p + j) / stages p = k := by rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, Nat.zero_add]
  have m : (k * stages p + j) % stages p = j := by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  have l := hs.2 _ (List.getElem_mem hk)
  rw [carries, b _ (by rw [d, ll]; exact hk) (by omega)]
  simp only [d, m, lists, List.getElem_map]
  rw [getElem!_pos _ j (by simp; omega), getElem!_pos _ (1 + j) (by omega)]
  simp [Nat.add_comm]
theorem count_succ {l : List Bool} {n : ℕ} (h : n < l.length) (b : Bool) : (l.take (n + 1)).count b = (l.take n).count b + if l[n] = b then 1 else 0 := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, List.count_append]
  cases l[n] <;> cases b <;> simp
theorem origins_inner (h : Row p) (hs : Sized p names) (k e new old : Usize) (v : alloc.vec.Vec Origin) (hk : k.val < names.val.length)
    (he : e.val = 1 + stages p) (hv : v.val.length = 1) (hn : new.val = ((carries (lists names.val)).take (k.val * stages p)).count false)
    (ho : old.val = ((carries (lists names.val)).take (k.val * stages p)).count true) :
    attempts.origins_loop0_loop0 ⟨1#usize, e⟩ names new old k v ⦃ a b u =>
      a.val = ((carries (lists names.val)).take ((k.val + 1) * stages p)).count false ∧
      b.val = ((carries (lists names.val)).take ((k.val + 1) * stages p)).count true ∧
      u.val = v.val ++ chunk (origins (carries (lists names.val))) (stages p) k.val ⦄ := by
  obtain ⟨ll, at'⟩ := carries_at hs
  generalize carries (lists names.val) = l at *
  have σ := h.stages
  have top : (k.val + 1) * stages p ≤ l.length := ll ▸ Nat.mul_le_mul_right _ hk
  have big : l.length ≤ 128 * 3 := ll ▸ Nat.mul_le_mul hs.1 σ.2
  rw [Nat.add_mul, Nat.one_mul] at top ⊢
  have lc : (chunk (origins l) (stages p) k.val).length = stages p := chunk_length (by rw [origins_length, Nat.mul_comm]; exact top)
  unfold attempts.origins_loop0_loop0
  refine index_loop _ (fun i (s : Usize × Usize × alloc.vec.Vec Origin) => 1 ≤ i ∧ s.1.val = (l.take (k.val * stages p + (i - 1))).count false ∧
    s.2.1.val = (l.take (k.val * stages p + (i - 1))).count true ∧ s.2.2.val = v.val ++ (chunk (origins l) (stages p) k.val).take (i - 1))
    _ _ _ _ (by simp; omega) ⟨by simp, by simpa, by simpa, by simp⟩ ?_ ?_
  · rintro i it it' ⟨a, b, u⟩ hi en ⟨h0, h1, h2, h3⟩
    dsimp only at h1 h2 h3
    obtain ⟨j, hj⟩ : ∃ j, i.val = 1 + j := ⟨i.val - 1, by omega⟩
    have lt : k.val * stages p + j < l.length := by omega
    have e1 := at' k.val j hk (by omega)
    have e2 := origins_get lt
    have c1 := count_succ lt false
    have c2 := count_succ lt true
    have b1 : (l.take (k.val * stages p + j)).count false ≤ 384 := List.count_le_length.trans ((List.length_take_le' ..).trans big)
    have b2 : (l.take (k.val * stages p + j)).count true ≤ 384 := List.count_le_length.trans ((List.length_take_le' ..).trans big)
    have lv := hs.2 _ (List.getElem_mem hk)
    have lu : u.val.length ≤ 4 := by rw [h3, List.length_append, List.length_take]; omega
    have et : (chunk (origins l) (stages p) k.val).take (j + 1) = (chunk (origins l) (stages p) k.val).take j ++ [(origins l)[k.val * stages p + j]!] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega), ← getElem!_pos _ j (by omega), chunk_get _ (by omega), Nat.mul_comm]; rfl
    rw [hj, Nat.add_sub_cancel_left] at h1 h2 h3
    rw [getElem!_pos l _ lt] at e1
    rw [show i.val + 1 - 1 = j + 1 by omega, ← Nat.add_assoc, c1, c2, et, e2, e1]
    simp only [attempts.origins_loop0_loop0.body, en, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨x, hx⟩
    subst hx
    step as ⟨y, hy⟩
    rw [show names.val[k.val].val[1 + j]! = y by rw [hy, ← hj, getElem!_pos _ i.val (by omega)]]
    cases y
    all_goals
      simp only [Option.isSome_none, Option.isSome_some, Bool.false_eq_true, if_true, if_false]
      step as ⟨u', hu⟩
      step as ⟨z, hz⟩
      refine ⟨_, rfl, by omega, by simp [*], by simp [*], ?_⟩
      simp only [hu, h3, List.append_assoc, ← h1, ← h2, word_of_val]
  · rintro it it' ⟨a, b, u⟩ en ⟨-, h⟩
    simp only [attempts.origins_loop0_loop0.body, en, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    rw [he, Nat.add_sub_cancel_left, List.take_of_length_le lc.le] at h
    exact ⟨_, rfl, h⟩
theorem origins_spec (h : Row p) (hs : Sized p names) : attempts.origins names p.cores.stages ⦃ v a b =>
    lists v.val = parts p names.val.length (carries (lists names.val)) ∧ a.val = (carries (lists names.val)).count false ∧
      b.val = (carries (lists names.val)).count true ⦄ := by
  have σ := h.stages
  have := hs.1
  unfold attempts.origins attempts.origins_loop0
  refine index_loop _ (fun k (s : alloc.vec.Vec (alloc.vec.Vec Origin) × Usize × Usize) => lists s.1.val = parts p k (carries (lists names.val)) ∧
    s.2.1.val = ((carries (lists names.val)).take (k * stages p)).count false ∧
    s.2.2.val = ((carries (lists names.val)).take (k * stages p)).count true) _ _ _ _ (by simp) ⟨rfl, by simp, by simp⟩ ?_ ?_
  · rintro k it it' ⟨v, a, b⟩ hk en ⟨h1, h2, h3⟩
    have hk' : k.val < names.val.length := by simpa using hk
    have lv : v.val.length = k.val := by simpa [lists] using congrArg List.length h1
    simp only [attempts.origins_loop0.body, en, bind_tc_ok, Std.uncurry_apply_pair, lift]
    step as ⟨e, he⟩
    step with origins_inner h hs k e a b (alloc.slice.Slice.into_vec (Array.make 1#usize [Origin.Carried k k]).to_slice) hk' he rfl h2 h3 as ⟨a', b', u, g1, g2, g3⟩
    step as ⟨v', hv⟩
    refine ⟨_, rfl, ?_, g1, g2⟩
    dsimp only at h1 ⊢
    rw [hv, lists, List.map_append, ← lists, h1, Attempts.parts, Attempts.parts, List.range_succ, List.map_append, List.map_singleton, List.map_singleton, g3, word_of_val]
    rfl
  · rintro it it' ⟨v, a, b⟩ en g
    simp only [attempts.origins_loop0.body, en, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    rw [show names.len.val = names.val.length by simp, ← (carries_at hs).1, List.take_length] at g
    exact ⟨_, rfl, g⟩

/-! ## Step 1 -/
theorem carried_runs {n old x y : Usize} {a : Array Usize 2#usize} {out} (hn : n.val ≤ 28) (hc : a.val = [x, y]) (hk : old.val * y.val < 2 ^ 32)
    (e : Build.times n.val (Build.given .Bit (old.val * y.val) 0 0) c = ok (out, c')) :
    attempts.inputs_loop0 ⟨0#usize, n⟩ c old a (.make 2#usize [vec [], vec []]) ⦃ d z => d = c' ∧ z = .make 2#usize [vec [], vec out] ⦄ := by
  unfold attempts.inputs_loop0
  refine sim_mapM stepsSize _ _ _ _ _ e (fun pre c s => s = (c, .make 2#usize [vec [], vec pre])) (by simp) rfl ?_ ?_
  · rintro i it it' _ pre hk c w d hi n rfl e
    obtain ⟨q, e1, rfl⟩ := call_ok e
    simp only [List.length_range] at hk
    have hp : (vec pre).val = pre := vec_val (by omega)
    simp only [attempts.inputs_loop0.body, n, bind_tc_ok, Std.uncurry_apply_pair, two_at hc]
    step as ⟨u, back, hu, hb⟩
    step as ⟨k, hk'⟩
    obtain rfl : k = word (old.val * y.val) := word_eq hk'
    have e0 : word 0 = 0#usize := word_of_val 0#usize
    have e0' : word32 0 = 0#u32 := set_of_val 0#u32
    simp only [bind_tc_ok, ← e0, ← e0', e1, Std.uncurry_apply_pair]
    obtain rfl : u = vec pre := by simpa using hu
    step as ⟨u', hu'⟩
    rw [hb, ← vec_eq' hu', hp]
    congr 2
  · rintro it it' _ n rfl
    simp [attempts.inputs_loop0.body, n]
theorem dithers_runs {r : Roles} {n σ count x y : Usize} {a : Array Usize 2#usize} {signers : alloc.vec.Vec Usize} {out}
    (hs : nats signers.val = listed r.signers.val) (hn : n.val ≤ 4 * signers.val.length) (hc : a.val = [x, y]) (h1 : count.val * σ.val < 2 ^ 32)
    (h2 : count.val * σ.val * y.val < 2 ^ 32)
    (e : (List.range n.val).mapM (fun i => Build.source (own (signer r (i / 4))) .Bit (count.val * σ.val * y.val)) c = ok (out, c')) :
    attempts.inputs_loop1 ⟨0#usize, n⟩ c σ count a (vec []) signers ⦃ d z => d = c' ∧ z.val = out ⦄ := by
  have h32 : signers.val.length ≤ 32 := by have := congrArg List.length hs; have := signers_le r; simp [nats] at *; omega
  unfold attempts.inputs_loop1
  refine sim_mapM stepsSize _ _ _ _ _ e (fun pre c s => ∃ v, s = (c, v) ∧ v.val = pre) (by simp) ⟨_, rfl, by simp⟩ ?_ ?_
  · rintro i it it' _ _ hk c w d hi n ⟨v, rfl, rfl⟩ e
    obtain ⟨q, e1, rfl⟩ := call_ok e
    have hi' : i.val = v.val.length := by simpa using hi
    simp only [List.length_range] at hk
    have h3 : i.val / 4 < (listed r.signers.val).length := by rw [← hs]; simp [nats]; omega
    obtain ⟨j, hj, ho⟩ := nats_at hs h3
    rw [List.getElem_range, ← hi', signer, getElem!_pos (listed r.signers.val) _ h3, ← ho] at e1
    simp only [own, word_of_val] at e1
    simp only [attempts.inputs_loop1.body, n, bind_tc_ok, Std.uncurry_apply_pair, two_at hc]
    step as ⟨m, hm⟩
    rw [← hm] at e1 h2
    step as ⟨k, hk'⟩
    rw [← hk', word_of_val] at e1
    step as ⟨t, ht⟩
    rw [← ht] at hj
    simp only [vec_at hj, bind_tc_ok, e1, Std.uncurry_apply_pair]
    step*
  · rintro it it' _ n ⟨v, rfl, rfl⟩
    simp [attempts.inputs_loop1.body, n]
theorem inputs_runs (W : Words64) (h : Row p) {r : Roles} (hr : Deals p.cores r) (hS : Chosen p r.signers.val) {l : List Bool}
    {count new old s : Usize} {x} (hl : l.length = count.val * stages p) (hc : count.val ≤ 128) (hn : new.val = l.count false)
    (ho : old.val = l.count true) (hs : s.val < slots p) (e : lower p.cores r l s.val c = ok (x, c')) :
    attempts.inputs c p.cores r count new old s ⦃ y d => y = x ∧ d = c' ⦄ := by
  obtain ⟨_, c0, e0, e⟩ := run_bind_ok e
  obtain ⟨blocks, c1, e1, e⟩ := run_bind_ok e
  obtain ⟨carried, c2, e2, e⟩ := run_bind_ok e
  obtain ⟨dithers, c3, e3, e⟩ := run_bind_ok e
  obtain ⟨rfl, rfl⟩ := pure_ok e
  obtain ⟨q, f0, rfl⟩ := turn_ok' rfl e0
  have z := h.fields; have kp := keeps_facts h; have bf := block_facts h; have pl := placesIn_le p s.val; have ca := counts_add l
  have big : l.length ≤ 128 * 3 := hl ▸ Nat.mul_le_mul hc h.stages.2
  have w1 : (word (placesIn p.cores 1 s.val)).val = placesIn p.cores 1 s.val := word_val (by omega)
  have b1 : l.count true * placesIn p.cores 1 s.val ≤ 384 * 1536 := Nat.mul_le_mul (by omega) (by omega)
  have b2 : l.length * placesIn p.cores 1 s.val ≤ 384 * 1536 := Nat.mul_le_mul (by omega) (by omega)
  have hcnt : (bare p.cores s.val).counts.val = [word (placesIn p.cores 0 s.val), word (placesIn p.cores 1 s.val)] := by simp [bare]
  unfold attempts.inputs
  step with (runsParts_holds W _ h.cores).1 s hs as ⟨sl, hsl⟩
  step as ⟨signers, hsig⟩
  have ls : signers.val.length = T p := by rw [← hS.length, ← hsig]; simp [nats]
  subst hsl
  have f1 : attempts.fresh { c with program := q } p.cores r new s = ok (blocks, c1) := by
    unfold attempts.fresh
    rw [← hn] at e1
    split at e1
    · obtain ⟨F, g, rfl⟩ := map_ok e1
      obtain ⟨⟨_, _⟩, g', rfl, rfl⟩ := spec_imp_exists ((runsParts_holds W _ h.cores).2.1 r new s _ _ _ hr hs (by omega) g)
      rw [if_pos (by scalar_tac), g', bind_tc_ok]; rfl
    · obtain ⟨rfl, rfl⟩ := pure_ok e1
      rw [if_neg (by scalar_tac)]
  have n1 : (if old > 0#usize then do
      let i4 ← 4#usize + p.cores.middle
      let i5 ← p.cores.middle / 2#usize
      let i6 ← i4 + i5
      ok (p.cores, i6) else ok (p.cores, 0#usize) : Result _) = ok (p.cores, word (if 0 < l.count true then keeps p.cores else 0)) := by
    refine eq_of_spec ?_
    rw [← ho]
    by_cases h1 : 0 < old.val <;> simp only [h1, show old > 0#usize ↔ 0 < old.val from Iff.rfl, if_true, if_false, spec_ok] <;> try rfl
    step as ⟨i4, h4⟩
    step as ⟨i5, h5⟩
    step as ⟨i6, h6⟩
    rw [word_eq (show i6.val = keeps p.cores by unfold keeps; omega)]
  have v1 : (word (if 0 < l.count true then keeps p.cores else 0)).val = if 0 < l.count true then keeps p.cores else 0 := word_val (by split <;> omega)
  simp only [f0, f1, n1, bind_tc_ok, Std.uncurry_apply_pair]
  rw [← v1, ← w1, ← ho] at e2
  rw [← ho] at v1 ⊢
  rw [show (bare p.cores s.val).carried = .make 2#usize [vec [], vec []] from rfl, show (bare p.cores s.val).dithers = Batch.Build.vec [] from rfl]
  step with carried_runs (by rw [v1]; split <;> omega) hcnt (by rw [ho, w1]; omega) e2 as ⟨d, a, hd, ha⟩
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  subst hd ha
  rw [← h1, ← h2, lanes, hl, ← w1] at e3
  step with dithers_runs hsig (by rw [ls, h2, h1]; simp only [T]; omega) hcnt (by rw [← hl]; omega) (by rw [← hl, w1]; omega) e3 as ⟨d, v, hd, hv⟩
  exact ⟨by rw [← vec_eq' hv], hd⟩

end Refine.Serac.Proof.Att
