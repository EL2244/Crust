import Refine.Serac.Statement.Kits
import Refine.Serac.Proof.Programs.Items
import Refine.SeedEngine.Proof.K.Signed
/-! # The program for kits -/
noncomputable section
namespace Refine.Serac.Proof.Scripts.OnKits
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust serac Refine.SeedEngine Classical
open Refine.NunatakCores (Script item lists weight Gate.xor Gate.and Gate.flip Gate.keep Gate.add Gate.addFrom)
open Refine.NunatakCores.Proof (bind_ok run_bind run_pure run_map run_bind_ok item_ok vec_val add_runs)
open Refine.NunatakCores.Proof.Lay
open Refine.NunatakCores.Proof.Sim (single_vec)
open seed_engine.program (Plan Program Wire Public Form)
open Refine.SeedEngine.Batch (Ring listed)
open Refine.SeedEngine.Batch.Build (word word_val set_val word_eq set_eq word_of_val)
open Refine.NunatakCores (Build Build.call Build.act Build.look Build.times Build.source Build.given Build.open Build.product Build.turn word32 Serves preparing gates)
open _root_.MoulinCores (Scale)
variable {c c' : nunatak_cores.circuit.Builder} {A : ℕ}

theorem squares_runs (lanes : Usize) (hA : c.wide.val = A) {out} (e : (List.range 41).mapM (m := Build) (fun i => do
      let x ← square A (41 - i) lanes.val
      pure (x, ← Build.call (Program.low · x.1))) c = ok (out, c')) :
    kits.squares c lanes ⦃ r d => r.1.val = out.map (·.1) ∧ r.2.val = out.map (·.2) ∧ d = c' ⦄ := by
  unfold kits.squares
  have : kits.squares_loop ⟨0#usize, 41#usize⟩ c lanes (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) ⦃ z =>
      z.1 = c' ∧ z.2.1.val = out.map (·.1) ∧ z.2.2.val = out.map (·.2) ⦄ := by
    unfold kits.squares_loop
    refine sim_mapM stepsSize _ _ _ _ _ e (fun pre c s => ∃ v w, s = (c, v, w) ∧ v.val = pre.map (·.1) ∧ w.val = pre.map (·.2) ∧ c.wide.val = A)
      (by simp) ⟨_, _, rfl, rfl, rfl, hA⟩ ?_ ?_
    · rintro i it it' _ pre hk c y d hi n ⟨v, w, rfl, hv, hw, hA⟩ u
      have hi : i.val = pre.length := by simpa using hi
      simp only [List.length_range] at hk
      simp only [List.getElem_range, ← hi] at u
      replace u := run_bind_ok u
      obtain ⟨⟨x1, x2⟩, d1, u1, u⟩ := u
      replace u := call_got u
      obtain ⟨b, q, u2, u⟩ := u
      obtain ⟨rfl, rfl⟩ := pure_ok u
      have same := same_square _ _ _ _ _ _ u1
      have lv : v.val.length = pre.length := by simp [hv]
      have lw : w.val.length = pre.length := by simp [hw]
      simp only [kits.squares_loop.body, n, bind_tc_ok, unc]
      step as ⟨j, hj⟩
      rw [← hj] at u1
      simp only [square_runs j lanes hA u1, bind_tc_ok, unc]
      step as ⟨v', hv'⟩
      simp only [u2, bind_tc_ok, unc]
      step as ⟨w', hw'⟩
      exact ⟨_, rfl, _, _, rfl, by simp [hv', hv], by simp [hw', hw], same ▸ hA⟩
    · rintro it it' _ n ⟨v, w, rfl, h1, h2, -⟩
      simp only [kits.squares_loop.body, n, bind_tc_ok, unc, spec_ok]
      exact ⟨_, rfl, rfl, h1, h2⟩
  refine spec_bind this ?_
  rintro ⟨_, v, w⟩ ⟨rfl, h1, h2⟩
  exact .ret ⟨h1, h2, rfl⟩
theorem publics_runs (lanes : Usize) {out} (e : Build.times 41 (Build.call (Program.given_public · lanes 2#usize)) c = ok (out, c')) :
    kits.slot_loop0 ⟨0#i32, 41#i32⟩ c.program lanes (alloc.vec.Vec.new _) ⦃ d r => r.val = out ∧ c' = { c with program := d } ⦄ := by
  have e' : (List.range 41).foldlM (gather fun _ => Build.call (Program.given_public · lanes 2#usize)) [] c = ok (out, c') := by
    rw [mapM_fold, run_map, show ((List.range 41).mapM _ : Build _) c = _ from e]; simp
  unfold kits.slot_loop0
  refine SeedEngine.Proof.signed_loop _ 41 (fun k s => s.2.val.length = k ∧ ((List.range 41).drop k).foldlM
    (gather fun _ => Build.call (Program.given_public · lanes 2#usize)) s.2.val { c with program := s.1 } = ok (out, c')) _ _ _ _ rfl rfl
    ⟨rfl, e'⟩ ?_ ?_
  · rintro k i it it' ⟨p, v⟩ - hk n ⟨hl, u⟩
    rw [List.drop_eq_getElem_cons (by simpa), List.foldlM_cons] at u
    replace u := run_bind_ok u
    obtain ⟨t, d, u1, u⟩ := u
    replace u1 := call_got u1
    obtain ⟨a, x, u2, u1⟩ := u1
    obtain ⟨rfl, rfl⟩ := pure_ok u1
    dsimp only at hl u2
    simp only [kits.slot_loop0.body, n, bind_tc_ok, unc, u2]
    step as ⟨v', hv'⟩
    exact ⟨_, rfl, by simp [hv', hl], hv' ▸ u⟩
  · rintro it it' ⟨p, v⟩ n ⟨-, u⟩
    obtain ⟨rfl, rfl⟩ := pure_ok (show (pure v.val : Build _) _ = _ from u)
    simp [kits.slot_loop0.body, n]
theorem outputs_runs (v : alloc.vec.Vec Wire) (hv : v.val.length = 64) {u} (e : v.val.tail.forM (fun w => Build.act (Program.output · w)) c = ok (u, c')) :
    kits.slot_loop1 ⟨1#usize, 64#usize⟩ c v ⦃ d => d = c' ⦄ := by
  replace e := forM_mapM e
  obtain ⟨out, e⟩ := e
  unfold kits.slot_loop1
  refine sim_mapM stepsSize _ _ _ _ _ e (fun _ c s => s = c) (by simp [hv]) rfl ?_ ?_
  · rintro i it it' _ pre hk c y d hi n rfl u
    have hi : i.val = pre.length + 1 := by rw [hi, Nat.add_comm]; rfl
    replace u := act_ok u
    obtain ⟨x, u, rfl⟩ := u
    have g := (vec_at (v := v) (i := i) (x := v.val.tail[pre.length]) (by rw [hi, ← List.getElem?_tail, List.getElem?_eq_getElem hk])).1
    simp only [kits.slot_loop1.body, n, bind_tc_ok, unc, g, u, spec_ok]
    exact ⟨_, rfl, rfl⟩
  · rintro it it' _ n rfl
    simp [kits.slot_loop1.body, n]
theorem slot_runs (W : Words64) (k lanes : Usize) (U : U32) (hk : Scale k.val) (hA : c.wide.val = A) {x}
    (e : Kits.slot k.val A U.val lanes.val c = ok (x, c')) : kits.slot c k U lanes ⦃ y d => y = x ∧ d = c' ∧ d.wide.val = A ∧
      x.lifted.val.length = 41 ∧ x.covered.2.2.val.length = 41 ∧ x.products.val.length = 64 ⦄ := by
  unfold Kits.slot at e
  replace e := call_got e
  obtain ⟨mask, p1, u1, e⟩ := e
  replace e := run_bind_ok e
  obtain ⟨fair, c1, u2, e⟩ := e
  replace e := run_bind_ok e
  obtain ⟨lifted, c2, u3, e⟩ := e
  replace e := given_got e lanes 1#usize rfl rfl
  obtain ⟨cov, p2, u4, e⟩ := e
  replace e := call_got e
  obtain ⟨rep, p3, u5, e⟩ := e
  replace e := run_bind_ok e
  obtain ⟨bits, c3, u6, e⟩ := e
  replace e := run_bind_ok e
  obtain ⟨coin, c4, u7, e⟩ := e
  replace e := run_bind_ok e
  obtain ⟨prods, c5, u8, e⟩ := e
  replace e := run_bind_ok e
  obtain ⟨_, c6, u9, e⟩ := e
  obtain ⟨rfl, rfl⟩ := pure_ok e
  have a1 : c1.wide.val = A := same_times _ (same_call _) _ _ _ u2 ▸ hA
  have a2 : c2.wide.val = A := same_mapM (fun _ => (same_square _ _ _).bind fun _ => (same_call _).bind fun _ => same_pure _) _ _ _ u3 ▸ a1
  have a6 : c6.wide.val = A := by
    rw [same_forM (fun _ => same_act _) _ _ _ u9, same_cells _ _ _ _ _ _ u8, same_coin _ _ _ _ _ u7, same_times _ (same_call _) _ _ _ u6]
    exact a2
  rw [word_of_val] at u1 u6
  rw [set_of_val] at u5
  unfold kits.slot kits.FAIR
  simp only [u1, bind_tc_ok, unc, bind_assoc]
  step as ⟨i0, h0⟩
  step as ⟨i, hi⟩
  have hi : i.val = 557 := by omega
  refine spec_bind (bits_runs i lanes (by omega) (hi ▸ u2)) ?_
  rintro ⟨fv, _⟩ ⟨rfl, rfl⟩
  simp only [unc]
  refine spec_bind (squares_runs lanes a1 u3) ?_
  rintro ⟨⟨lv, bv⟩, _⟩ ⟨hl, hb, rfl⟩
  dsimp only at hl hb u4
  simp only [unc, u4, linear_eq, u5, bind_tc_ok]
  refine spec_bind (publics_runs lanes u6) ?_
  rintro ⟨q, pv⟩ ⟨rfl, rfl⟩
  simp only [unc]
  rw [← deref_val fv] at u7
  refine spec_bind (coin_runs W sums copies k fv.deref hk (by rw [deref_val]; exact times_length u2) u7) ?_
  rintro ⟨cv, _⟩ ⟨rfl, rfl⟩
  simp only [unc]
  rw [← hb, ← deref_val pv, ← deref_val bv, ← deref_val cv] at u8
  refine spec_bind (cells_runs W sums _ _ _ u8) ?_
  rintro ⟨ov, _⟩ ⟨rfl, rfl, lo⟩
  simp only [unc]
  step with outputs_runs ov lo u9 as ⟨d, hd⟩
  simp only [vec_eq' hl, vec_eq' (v := pv) rfl, vec_eq' (v := ov) rfl, hd]
  exact ⟨trivial, trivial, a6, by rw [hl, List.length_map, mapM_length u3]; rfl, times_length u6, lo⟩
theorem further_runs (W : Words64) {p} (hp : Row p) (count : Usize) (hc : count.val ≤ 1024) {out} (e : Kits.first p count.val c = ok (out, c')) :
    kits.further c p count ⦃ r d => r.val = out ∧ d = c' ⦄ := by
  have z := hp.fields
  have mx := NunatakCores.Proof.Sim.max_eq W
  have : count.val * p.t.val ≤ 1024 * 17 := Nat.mul_le_mul hc (by omega)
  unfold kits.further
  simp only [kindEq_eq, bind_tc_ok, decide_eq_true_eq]
  refine spec_bind (Pₘ := fun i : Usize => i.val = if p.kind = .First then 3 else 0) (by split <;> simp) fun n hn => ?_
  unfold kits.further_loop
  refine sim_mapM stepsSize _ _ _ _ _ e (fun pre c s => ∃ v, s = (c, v) ∧ v.val = pre) (by rw [hn]; split <;> simp) ⟨_, rfl, rfl⟩ ?_ ?_
  · rintro i it it' _ _ hk c y d hi n ⟨v, rfl, rfl⟩ u
    have hi : i.val = v.val.length := by simpa using hi
    have f : p.kind = .First := by by_contra h; simp [h] at hk
    simp only [f, if_true] at hk u
    replace u := call_got u
    obtain ⟨a, x1, u1, u⟩ := u
    replace u := call_got u
    obtain ⟨b, x2, u2, u⟩ := u
    obtain ⟨rfl, rfl⟩ := pure_ok u
    simp only [kits.further_loop.body, n, bind_tc_ok, unc]
    step as ⟨j, hj⟩
    have hk : i.val < 3 := hi ▸ hk
    step as ⟨each, he⟩
    have he : each.val = [1, count.val, count.val * T p][v.val.length] := by
      have : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
      rcases this with h | h | h <;> simp [he, ← hi, h, hj]
    have : each.val ≤ 1024 * 17 := by
      have : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
      rcases this with h | h | h <;> simp [he, ← hi, h] <;> omega
    step as ⟨six, hs⟩
    rw [← he, ← word_eq hs] at u1
    rw [← he, word_of_val] at u2
    simp only [u1, u2, bind_tc_ok, unc]
    step as ⟨v', hv'⟩
    exact ⟨_, rfl, _, rfl, hv'⟩
  · rintro it it' _ n ⟨v, rfl, rfl⟩
    simp [kits.further_loop.body, n]
theorem new_runs (W : Words64) {p} (S A : U32) (count : Usize) (hp : Row p) (t r) (ht : Valid t) (e : Kits.program p t S A count = ok r) :
    kits.Layout.new p t S A count ⦃ x => x = r ∧ ∀ a, x = .Ok a → A.val = everyone p → Kits.Shaped p a.1 ⦄ := by
  have z := hp.fields
  unfold kits.Layout.new
  unfold Kits.program at e
  rw [takes_iff] at e
  step with builder_spec W hp t ht S A as ⟨b, hb⟩
  unfold Begun at hb
  split at hb
  swap
  · rw [if_neg fun a => ‹¬ _› a.1] at e
    obtain rfl := Result.ok_injective e
    simp [hb, core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]
  rename_i ad
  obtain ⟨start, es, rfl⟩ := hb
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, unc]
  have most : kits.MOST.val = 1024 := by simp [kits.MOST]
  split
  · rw [if_neg fun a => by have := a.2.1; scalar_tac] at e
    obtain rfl := Result.ok_injective e
    simp
  split
  · rw [if_neg fun a => by have := a.2.2; scalar_tac] at e
    obtain rfl := Result.ok_injective e
    simp
  have hc : 1 ≤ count.val ∧ count.val ≤ 1024 := by scalar_tac
  rw [if_pos ⟨ad, hc⟩] at e
  obtain ⟨names, d, a, u1, u2, rfl⟩ := planned_ok e es
  replace u1 := run_bind_ok u1
  obtain ⟨all, d1, u0, u1⟩ := u1
  replace u1 := run_bind_ok u1
  obtain ⟨more, d2, u3, u1⟩ := u1
  obtain ⟨rfl, rfl⟩ := pure_ok u1
  have ts : t.slots.val = slots p := by rw [ad.1.2.2]
  have sl : slots p = p.cores.slots.val := rfl
  have nd : (NunatakCores.order S.val A.val).Nodup := by
    refine List.nodup_append.2 ⟨(listed_nodup _).filter _, listed_nodup _, fun a ha b hb e => ?_⟩
    subst e
    simp [(Batch.Proof.mem_listed.1 hb).2] at ha
  have small : narrow p S.val A.val < 2 ^ 32 := sum_lt (nd.sublist (List.take_sublist ..)) fun x hx => by
    rcases List.mem_append.1 (List.mem_of_mem_take hx) with h | h
    exacts [(Batch.Proof.mem_listed.1 (List.mem_filter.1 h).1).1, (Batch.Proof.mem_listed.1 h).1]
  generalize eU : word32 (if slots p = 1 then narrow p S.val A.val else A.val) = U
  have hU : U.val = if slots p = 1 then narrow p S.val A.val else A.val := by
    rw [← eU, set_val (by split; exacts [small, A.hBounds])]
  rw [← hU] at u0
  step with min_spec as ⟨n, hn⟩
  have : kits.Layout.new_loop ⟨0#usize, n⟩ p t.slots count ⟨start, A⟩ U (alloc.vec.Vec.new _) ⦃ z => z.1 = p ∧ z.2.1 = d1 ∧ z.2.2.val = all ∧
      ∀ l ∈ all, l.lifted.val.length = 41 ∧ l.covered.2.2.val.length = 41 ∧ l.products.val.length = 64 ⦄ := by
    unfold kits.Layout.new_loop
    refine sim_mapM stepsSize _ _ _ _ _ u0 (fun pre c s => ∃ v, s = (c, v) ∧ v.val = pre ∧ c.wide.val = A.val ∧
      ∀ l ∈ pre, l.lifted.val.length = 41 ∧ l.covered.2.2.val.length = 41 ∧ l.products.val.length = 64) (by simp [filled, hn, ts])
      ⟨_, rfl, rfl, rfl, by simp⟩ ?_ ?_
    · rintro s it it' _ _ hk c y d hi n ⟨v, rfl, rfl, hA, hs⟩ u
      have hi : s.val = v.val.length := by simpa using hi
      simp only [filled, List.length_range] at hk
      simp only [filled, List.getElem_range, ← hi] at u
      replace u := turn_got u
      obtain ⟨x, u1, u⟩ := u
      simp only [kits.Layout.new_loop.body, n, bind_tc_ok, unc, u1]
      step with in_slot_spec W count t.slots s ts (by omega) (by omega) (by omega) as ⟨k, hk1, hk2⟩
      rw [← hk1] at u
      refine spec_bind (slot_runs W p.scale k U (.inr hp.sizes.2.2.2.2.2.2.2.2.2.2.2.2.2) (by exact hA) u) ?_
      rintro ⟨_, _⟩ ⟨rfl, rfl, a1, a2⟩
      simp only [unc]
      step as ⟨v', hv'⟩
      exact ⟨_, rfl, _, rfl, hv', a1, List.forall_mem_append.2 ⟨hs, by simpa using a2⟩⟩
    · rintro it it' _ n ⟨v, rfl, rfl, -, h⟩
      simp only [kits.Layout.new_loop.body, n, bind_tc_ok, unc, spec_ok]
      exact ⟨_, rfl, rfl, rfl, rfl, h⟩
  refine spec_bind this ?_
  rintro ⟨_, _, v⟩ ⟨rfl, rfl, rfl, h⟩
  simp only [unc]
  refine spec_bind (further_runs W hp count hc.2 u3) ?_
  rintro ⟨w, _⟩ ⟨rfl, rfl⟩
  simp only [unc, u2, bind_tc_ok, vec_eq' (v := v) rfl, vec_eq' (v := w) rfl]
  cases a with
  | Err x => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]
  | Ok P =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, spec_ok, true_and]
    rintro _ ⟨⟩ eA
    exact ⟨⟨chosen_of hp ad eA, eA, hc.2, by rw [mapM_length u3]; split <;> rfl⟩, mapM_length u0, h⟩
theorem plan_runs {p t S A count r} : kits.Layout.new p t S A count = ok r → kits.plan p t S A count ⦃ x => match r with
    | .Ok a => x = .Ok a.2
    | .Err e => x = .Err e ⦄ := by
  intro h
  unfold kits.plan
  rcases r with ⟨_, _⟩ | _ <;> simp [h, core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]
variable [X : serac.Ext]
theorem start_runs {sh k salt q l r} {S count} : kits.Layout.new sh.group.profile k.terms S q.preparers count = ok l → joins sh k salt q l = ok r →
    kits.Batch.start sh k salt q S count ⦃ x => match r with
      | .Ok a => x = .Ok (⟨a.1.1, a.1.2⟩, a.2)
      | .Err e => x = .Err e ⦄ := by
  intro h e
  unfold kits.Batch.start kits.Batch.begin
  simp only [h, bind_tc_ok, unc]
  cases l with
  | Err x =>
    obtain rfl := Result.ok_injective e
    simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]
  | Ok l =>
    obtain ⟨l1, l2⟩ := l
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, array_ne, unc, lift, no_bytes]
    simp only [joins] at e
    by_cases a : q.kid ≠ sh.group.kid ∨ k.me ≠ sh.me ∨ q.outsiders.val ≠ 0
    · rw [if_pos a] at e
      obtain rfl := Result.ok_injective e
      split_ifs
      any_goals simp
      simp_all [UScalar.eq_equiv]
    · rw [if_neg a] at e
      replace e := bind_ok e
      obtain ⟨x, u, e⟩ := e
      have o : q.outsiders = 0#u32 := by push_neg at a; scalar_tac
      rw [if_neg (by simp_all), if_neg (by simp_all), if_neg (by simp [o]), u]
      rcases x with ⟨_, _⟩ | _ <;> obtain rfl := Result.ok_injective e <;> simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]

end Refine.Serac.Proof.Scripts.OnKits
