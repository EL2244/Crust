import Refine.Serac.Statement.Nonces
import Refine.Serac.Proof.Programs.Items
import Refine.Serac.Proof.View.Limits
/-! # The program for nonces -/
noncomputable section
namespace Refine.Serac.Proof.Scripts.OnNonces
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust serac Refine.SeedEngine Classical
open Refine.NunatakCores (Script item lists weight Gate.xor Gate.and Gate.flip Gate.keep Gate.add Gate.addFrom)
open Refine.NunatakCores.Proof (bind_ok run_bind run_pure run_map run_bind_ok item_ok vec_val add_runs)
open Refine.NunatakCores.Proof.Lay
open Refine.NunatakCores.Proof.Sim (single_vec)
open seed_engine.program (Plan Program Wire Public Form)
open Refine.SeedEngine.Batch (Ring listed)
open Refine.SeedEngine.Batch.Build (word word_val set_val word_eq set_eq word_of_val)
open Refine.NunatakCores (Build Build.call Build.act Build.look Build.times Build.source Build.given Build.open Build.product Build.turn word32 Serves preparing gates)
variable {c c' : nunatak_cores.circuit.Builder} {A : ℕ}

theorem squares_runs (lanes sign : Usize) (hs : sign.val = 17) (hA : c.wide.val = A) {out}
    (e : (List.range 6).mapM (fun i => square A (17 - i % 5) lanes.val) c = ok (out, c')) :
    nonces.squares c lanes sign ⦃ r d => r.val = out ∧ d = c' ⦄ := by
  unfold nonces.squares nonces.squares_loop
  refine sim_mapM stepsSize _ _ _ _ _ e (fun pre c s => ∃ v, s = (c, v) ∧ v.val = pre ∧ c.wide.val = A) (by simp) ⟨_, rfl, rfl, hA⟩ ?_ ?_
  · rintro i it it' _ _ hk c y d hi n ⟨v, rfl, rfl, hA⟩ u
    have hi : i.val = v.val.length := by simpa using hi
    simp only [List.length_range] at hk
    simp only [List.getElem_range, ← hi] at u
    have w := same_square _ _ _ _ _ _ u
    simp only [nonces.squares_loop.body, n, bind_tc_ok, unc]
    split
    · step as ⟨j, hj⟩
      rw [show 17 - i.val % 5 = j.val by scalar_tac] at u
      simp only [square_runs j lanes hA u, bind_tc_ok, unc]
      step as ⟨v', hv'⟩
      exact ⟨_, rfl, _, rfl, hv', w ▸ hA⟩
    · rw [show 17 - i.val % 5 = sign.val by scalar_tac] at u
      simp only [square_runs sign lanes hA u, bind_tc_ok, unc]
      step as ⟨v', hv'⟩
      exact ⟨_, rfl, _, rfl, hv', w ▸ hA⟩
  · rintro it it' _ n ⟨v, rfl, rfl, -⟩
    simp [nonces.squares_loop.body, n]
theorem under_runs (forms : Slice (Wire × Wire × Option Wire)) (lifted : Slice (Wire × Public)) (hf : forms.val.length = 5)
    (hl : lifted.val.length = 6) (hA : c.wide.val = A) {out} (e : (forms.val.zip lifted.val).mapM (m := Build) (fun x => do
      let place ← Build.call (Program.keep_under · (Build.product x.1.1 x.1.2.1 x.1.2.2) (word32 A) 0#usize x.2.1)
      pure (place.2, ← Build.look (Program.ready_public · place.2))) c = ok (out, c')) :
    nonces.under c forms lifted ⦃ r d => r.1.val = out.map (·.1) ∧ r.2.val = (out.map (·.2)).foldr max 0 ∧ d = c' ∧ d.wide.val = A ⦄ := by
  unfold nonces.under
  have : nonces.under_loop ⟨0#usize, 5#usize⟩ c forms lifted (alloc.vec.Vec.new Public) 0#usize ⦃ z =>
      z.1 = c' ∧ z.2.1.val = out.map (·.1) ∧ z.2.2.val = (out.map (·.2)).foldr max 0 ∧ c'.wide.val = A ⦄ := by
    unfold nonces.under_loop
    refine sim_mapM stepsSize _ _ _ _ _ e (fun pre c s => ∃ v r, s = (c, v, r) ∧ v.val = pre.map (·.1) ∧ r.val = (pre.map (·.2)).foldr max 0 ∧
      c.wide.val = A) (by simp [hf, hl]) ⟨_, _, rfl, rfl, rfl, hA⟩ ?_ ?_
    · rintro i it it' _ pre hk c y d hi n ⟨v, r, rfl, hv, hr, hA⟩ u
      have hi : i.val = pre.length := by simpa using hi
      simp only [List.length_zip, hf, hl] at hk
      rw [List.getElem_zip] at u
      obtain ⟨⟨a, b, o⟩, e1⟩ : ∃ z, forms.val[pre.length] = z := ⟨_, rfl⟩
      obtain ⟨⟨w, q⟩, e2⟩ : ∃ z, lifted.val[pre.length] = z := ⟨_, rfl⟩
      have g1 := slice_at (v := forms) (i := i) (x := (a, b, o)) (by rw [hi, List.getElem?_eq_getElem (by omega), e1])
      have g2 := slice_at (v := lifted) (i := i) (x := (w, q)) (by rw [hi, List.getElem?_eq_getElem (by omega), e2])
      rw [e1, e2, ← hA, set_of_val] at u
      replace u := call_got u
      obtain ⟨⟨x1, x2⟩, pr, u1, u⟩ := u
      replace u := look_bind u
      obtain ⟨t, u2, u⟩ := u
      obtain ⟨rfl, rfl⟩ := pure_ok u
      simp only [nonces.under_loop.body, n, bind_tc_ok, unc, g1, g2, product_eq, u1]
      have lv : v.val.length = pre.length := by simp [hv]
      step as ⟨v', hv'⟩
      have g3 := (vec_at (v := v') (i := i) (x := x2) (by rw [hv', hi, ← lv]; simp)).2
      simp only [alloc.vec.Vec.index_slice_index, g3, bind_tc_ok, u2]
      step with max_spec as ⟨m, hm⟩
      exact ⟨_, rfl, _, _, rfl, by simp [hv', hv], by rw [hm, hr, List.map_append, List.map_singleton, foldr_max], hA⟩
    · rintro it it' _ n ⟨v, r, rfl, h⟩
      simp only [nonces.under_loop.body, n, bind_tc_ok, unc, spec_ok]
      exact ⟨_, rfl, rfl, h⟩
  refine spec_bind this ?_
  rintro ⟨_, v, r⟩ ⟨rfl, h1, h2, h3⟩
  exact .ret ⟨h1, h2, rfl, h3⟩
theorem slot_runs (W : Words64) (count sign : Usize) (hc : count.val ≤ 1024) (hs : sign.val = 17) (hA : c.wide.val = A) {x}
    (e : Nonces.slot A count.val c = ok (x, c')) :
    nonces.slot c count sign ⦃ y d => y = x ∧ d = c' ∧ d.wide.val = A ∧ x.lifted.val.length = 6 ∧ x.kept.val.length = 5 ⦄ := by
  have mx := NunatakCores.Proof.Sim.max_eq W
  have nv := nonce_val
  unfold Nonces.slot at e
  replace e := run_bind_ok e
  obtain ⟨fair, c1, u1, e⟩ := e
  replace e := run_bind_ok e
  obtain ⟨lifted, c2, u2, e⟩ := e
  replace e := call_got e
  obtain ⟨⟨r1, r2⟩, p1, u3, e⟩ := e
  replace e := got e
  obtain ⟨⟨w5, q5⟩, h5, e⟩ := e
  replace e := call_got e
  obtain ⟨s, p2, u4, e⟩ := e
  replace e := run_bind_ok e
  obtain ⟨forms, c3, u5, e⟩ := e
  replace e := run_bind_ok e
  obtain ⟨kept, c4, u6, e⟩ := e
  have a1 : c1.wide.val = A := same_times _ (same_call _) _ _ _ u1 ▸ hA
  have a2 : c2.wide.val = A := same_mapM (fun _ => same_square _ _ _) _ _ _ u2 ▸ a1
  have a3 : c3.wide.val = A := same_draw _ _ _ _ _ _ _ u5 ▸ a2
  unfold nonces.slot
  step as ⟨lanes, hl⟩
  rw [nv] at hl
  rw [← hl] at u1 u2 e
  refine spec_bind (bits_runs 65#usize lanes (by simp) u1) ?_
  rintro ⟨fv, _⟩ ⟨rfl, rfl⟩
  simp only [unc]
  refine spec_bind (squares_runs lanes sign hs a1 u2) ?_
  rintro ⟨lv, _⟩ ⟨rfl, rfl⟩
  have lf : fv.val.length = 65 := times_length u1
  have ll : lv.val.length = 6 := by simpa using mapM_length u2
  simp only [unc]
  step as ⟨i, hi⟩
  rw [← word_eq hi] at u3
  simp only [u3, bind_tc_ok, unc, alloc.vec.Vec.index_slice_index, (vec_at (i := 5#usize) h5).2, u4]
  step as ⟨low, h1⟩
  obtain ⟨all, d1, w1, w⟩ := draw_parts W sums copies tables.data.NONCE.to_slice (by simp) low
    (Array.to_slice (Array.make 1#usize [s])) (bits := fv.val) (n := 5) (by omega) (by simpa using h1) (by omega) (by simp [one_slice])
    (by rw [one_slice, Array.val_to_slice]; exact u5)
  have w1 : tables.products gates _ low = _ := w1
  simp only [w1, lift, bind_tc_ok, unc]
  step as ⟨high, h2⟩
  obtain ⟨keep, d2, gv, w2, w3, rfl, lg⟩ := w high (by simpa using h2)
  have lg : gv.val.length = 5 := by rw [lg]; simp only [Array.val_to_slice, tables.data.NONCE.property]; decide +kernel
  simp only [w2, w3, lift, bind_tc_ok, unc]
  rw [← deref_val gv, ← deref_val lv] at u6
  refine spec_bind (under_runs gv.deref lv.deref (by simp [lg]) (by simp [ll]) a3 u6) ?_
  rintro ⟨⟨kv, ready⟩, _⟩ ⟨hk, hr, rfl, a4⟩
  dsimp only at hk hr a4
  replace e := given_got e lanes ready rfl hr
  obtain ⟨xw, p3, u7, e⟩ := e
  replace e := given_got e profile.NONCE 0#usize nv rfl
  obtain ⟨kw, p4, u8, e⟩ := e
  replace e := given_got e i 0#usize hi rfl
  obtain ⟨mw, p5, u9, e⟩ := e
  replace e := call_got e
  obtain ⟨sh, p6, u10, e⟩ := e
  obtain ⟨rfl, rfl⟩ := pure_ok e
  rw [← a4, set_of_val] at u10
  simp only [unc, u7, u8, bind_tc_ok]
  step as ⟨i', hi'⟩
  obtain rfl : i' = i := by scalar_tac
  have lk : kept.length = 5 := by rw [mapM_length u6]; simp [lg, ll]
  simp only [u9, new_vec, u10, bind_tc_ok, unc, spec_ok, vec_eq' hk, vec_eq' (v := lv) rfl]
  exact ⟨rfl, rfl, a4, ll, by simp [hk, lk]⟩
theorem new_runs (W : Words64) {L p} (S A : U32) (count : Usize) (hp : Row p) (hL : IsLimits L p) (t r) (ht : Valid t)
    (e : Nonces.program p t S A count = ok r) :
    nonces.Layout.new L t S A count ⦃ x => x = r ∧ ∀ a, x = .Ok a → A.val = everyone p → Nonces.Shaped p a.1 ⦄ := by
  have z := hp.fields
  unfold nonces.Layout.new
  unfold Nonces.program at e
  rw [hL.profile, takes_iff] at *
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
  have most : nonces.MOST.val = 128 := by simp [nonces.MOST]
  split
  · rw [if_neg fun a => by have := a.2.1; scalar_tac] at e
    obtain rfl := Result.ok_injective e
    simp
  split
  · rw [if_neg fun a => by have := a.2.2; scalar_tac] at e
    obtain rfl := Result.ok_injective e
    simp
  have hc : 1 ≤ count.val ∧ count.val ≤ 128 := by scalar_tac
  rw [if_pos ⟨ad, hc⟩] at e
  obtain ⟨names, d, a, u1, u2, rfl⟩ := planned_ok e es
  replace u1 := map_ok u1
  obtain ⟨all, u1, rfl⟩ := u1
  have ts : t.slots.val = slots p := by rw [ad.1.2.2]
  have sl : slots p = p.cores.slots.val := rfl
  step with min_spec as ⟨n, hn⟩
  have : nonces.Layout.new_loop ⟨0#usize, n⟩ p L.window L.slots L.without L.kid t.slots count ⟨start, A⟩ (alloc.vec.Vec.new _) ⦃ z =>
      z.1 = d ∧ z.2.val = all ∧ ∀ l ∈ all, l.lifted.val.length = 6 ∧ l.kept.val.length = 5 ⦄ := by
    unfold nonces.Layout.new_loop
    refine sim_mapM stepsSize _ _ _ _ _ u1 (fun pre c s => ∃ v, s = (c, v) ∧ v.val = pre ∧ c.wide.val = A.val ∧
      ∀ l ∈ pre, l.lifted.val.length = 6 ∧ l.kept.val.length = 5) (by simp [filled, hn, ts]) ⟨_, rfl, rfl, rfl, by simp⟩ ?_ ?_
    · rintro s it it' _ _ hk c y d hi n ⟨v, rfl, rfl, hA, hs⟩ u
      have hi : s.val = v.val.length := by simpa using hi
      simp only [filled, List.length_range] at hk
      simp only [filled, List.getElem_range, ← hi] at u
      replace u := turn_got u
      obtain ⟨x, u1, u⟩ := u
      simp only [nonces.Layout.new_loop.body, n, bind_tc_ok, unc, u1, rule.SIGN]
      step as ⟨sg, hsg⟩
      step as ⟨b, hb⟩
      simp only [hb, if_true, bind_tc_ok]
      step with in_slot_spec W count t.slots s ts (by omega) (by omega) (by omega) as ⟨k, hk1, hk2⟩
      rw [← hk1] at u
      refine spec_bind (slot_runs W k 17#usize (by omega) rfl (by exact hA) u) ?_
      rintro ⟨_, _⟩ ⟨rfl, rfl, a1, a2⟩
      simp only [unc]
      step as ⟨v', hv'⟩
      exact ⟨_, rfl, _, rfl, hv', a1, List.forall_mem_append.2 ⟨hs, by simpa using a2⟩⟩
    · rintro it it' _ n ⟨v, rfl, rfl, -, h⟩
      simp only [nonces.Layout.new_loop.body, n, bind_tc_ok, unc, spec_ok]
      exact ⟨_, rfl, rfl, rfl, h⟩
  refine spec_bind this ?_
  rintro ⟨_, v⟩ ⟨rfl, rfl, h⟩
  simp only [unc, u2, bind_tc_ok, vec_eq' (v := v) rfl]
  cases a with
  | Err x => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]
  | Ok P =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, spec_ok, true_and]
    rintro _ ⟨⟩ eA
    exact ⟨⟨chosen_of hp ad eA, eA, hc.2⟩, mapM_length u1, h⟩
variable [X : serac.Ext]
theorem start_runs {sh k salt q l r} {L S count} : nonces.Layout.new L k.terms S q.preparers count = ok l → joins sh k salt q l = ok r →
    nonces.Batch.start sh k salt q L S count ⦃ x => match r with
      | .Ok a => x = .Ok (⟨a.1.1, a.1.2⟩, a.2)
      | .Err e => x = .Err e ⦄ := by
  intro h e
  unfold nonces.Batch.start nonces.Batch.begin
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

end Refine.Serac.Proof.Scripts.OnNonces
