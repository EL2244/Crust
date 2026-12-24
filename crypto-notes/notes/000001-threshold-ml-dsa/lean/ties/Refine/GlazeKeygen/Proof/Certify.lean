import Refine.GlazeKeygen.Proof.Certify.Record
/-! # The relay -/
noncomputable section
namespace Refine.GlazeKeygen
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_keygen
open Common (Bytes Fq q)
open Refine.Mldsa (Gives read)
open Refine.Glaze (Runs Words64 Flow Ints Vec ip strs text keyOf setting label cshake two IsListed)
open Refine.Pingo (P Crypto Obeys Res lex hashed slice Doing Reading Left)
open Refine.Pingo.Kg (Hx Has links)
open pingo (Abort)
open List (range)
open Refine.Pingo (run_bind run_need run_map run_pure run_orElse run_take run_done run_within branch_ok branch_err residual_err take need within done)
open Refine.Pingo.Sto (cell vget vmut sget aget grid_spec bang_set)
open ControlFlow
namespace Cer
/-- A table of N times N numbers. -/
def Grid (v : List (Vec Usize)) (N : ℕ) (f : ℕ → ℕ → ℕ) : Prop := v.length = N ∧ ∀ i < N, (v[i]!).val.length = N ∧ ∀ j < N, ((v[i]!).val[j]!).val = f i j
def count (c : Class) (n i j : ℕ) : ℕ := ((c.ordered.take n).filter fun H => c.dealer H = i ∧ H.testBit j).length
theorem ordered_le {c : Class} (N : c.N ≤ 25) : c.ordered.length ≤ 2 ^ 25 := by
  rw [Class.ordered, lex_length]; exact (Nat.choose_le_two_pow ..).trans (Nat.pow_le_pow_right (by norm_num) N)
theorem count_le {c : Class} (N : c.N ≤ 25) (n i j) : count c n i j ≤ 2 ^ 25 :=
  (List.length_filter_le ..).trans ((List.length_take_le' ..).trans (ordered_le N))
theorem width_le {s : Setup} (N : s.c.N ≤ 25) (n i j) : s.width n i j ≤ 2 ^ 31 := by
  have := (List.length_filter_le (fun H => s.c.dealer H = i ∧ H.testBit j) s.c.ordered).trans (ordered_le N)
  unfold Setup.width
  split_ifs <;> omega
theorem common_le {s : Setup} (F : Facts s.c) {n} (h : n < 5) : s.common n ≤ 2 ^ 15 := by
  have := centred_le F
  unfold Setup.common Setup.opening
  interval_cases n <;> simp <;> omega
theorem snoc_at {α : Type} (l : List (List α)) (x : List α) (j : ℕ) : (l ++ [x])[j]! = l[j]! ++ if j = l.length then x else [] := by
  rcases lt_trichotomy j l.length with h | rfl | h
  · rw [if_neg h.ne, List.append_nil, list_at _ _ (by simp; omega), list_at _ _ h, List.getElem_append_left h]
  · simp [show (default : List α) = [] from rfl]
  · rw [if_neg h.ne', getElem!_neg _ _ (by simp; omega), getElem!_neg _ _ (by omega), List.append_nil]
variable [pingo.Keys] (hw : Words64)
include hw

theorem on_spec {x s} (h : IsSetup x s) : run.Relay.on x ⦃ r => IsRelay r s [] ⦄ := by
  have F := h.cls.facts
  have f := centred_le F; have pv := packed_val; have N := F.sizes.2.2.1; have m9 := F.sizes.2.2.2.1; have mx := Pingo.Words64.max hw
  have kem : pingo.ext.KEM.val = 1568 := by simp [pingo.ext.KEM]
  unfold run.Relay.on
  refine spec_bind h.cls.n fun n en => ?_
  step as ⟨i, ei⟩
  step as ⟨v, ev, lv⟩
  have cl : (core.clone.CloneallocvecVec core.clone.CloneUsize).clone v = ok v := by
    obtain ⟨t, e, ht⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneUsize.clone) (s := v.slice) fun _ _ => rfl)
    simp only [alloc.vec.CloneVec.clone, e, bind_tc_ok, ← ht]
  refine spec_bind (alloc.vec.from_elem_spec _ v n cl) fun p ⟨ep, _⟩ => ?_
  refine spec_bind h.cls.m fun m em => ?_
  refine spec_bind (subsets_spec hw n m (by omega) (by omega)) fun all ea => ?_
  rw [en, em, ← Class.ordered] at ea
  have la : all.val.length = s.c.ordered.length := by simpa [nats] using congrArg List.length ea
  have : run.Relay.on_loop0 ⟨0#usize, all.len⟩ n p all ⦃ r => Grid r.val s.c.N fun i j => 1600 + 32 * count s.c all.len.val i j ⦄ := by
    unfold run.Relay.on_loop0
    refine index_loop _ (fun k (r : Vec (Vec Usize)) => Grid r.val s.c.N fun i j => 1600 + 32 * count s.c k i j) _ _ _ _ (by simp)
      ⟨by simp [ep, en], fun a ha => ?_⟩ ?_ ?_
    · rw [ep, list_at _ _ (by simp; omega), List.getElem_replicate, ev]
      exact ⟨by simp [en], fun b hb => by rw [list_at _ _ (by simp; omega), List.getElem_replicate, ei, kem]; simp [count]⟩
    · rintro k it it' r hk e g
      have hk : k.val < all.val.length := by simpa using hk
      simp only [run.Relay.on_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
      refine spec_bind (vget all k hk) fun H eH => ?_
      have eo : H.val = s.c.ordered[k.val] := by rw [eH]; exact Pingo.Sto.nats_at ea _ _
      have mem : H.val ∈ s.c.ordered := eo ▸ List.getElem_mem _
      refine spec_bind (dealer_spec N (Nat.le_add_left ..) n en H mem) fun d ed => ?_
      have dl := (dealer_mem N (Nat.le_add_left ..) mem).1
      have : run.Relay.on_loop0_loop0 ⟨0#usize, n⟩ r all k d ⦃ t => Grid t.val s.c.N fun i j => 1600 + 32 * count s.c (k.val + 1) i j ⦄ := by
        unfold run.Relay.on_loop0_loop0
        refine index_loop _ (fun b (t : Vec (Vec Usize)) => Grid t.val s.c.N fun i j =>
          1600 + 32 * count s.c k.val i j + if i = d.val ∧ j < b ∧ H.val.testBit j then 32 else 0) _ _ _ _ (by simp) (by simpa using g) ?_ ?_
        · rintro j it it' t hj e g
          simp only [run.Relay.on_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift]
          refine spec_bind (vget all k hk) ?_
          rintro _ rfl
          rw [← eH]
          step as ⟨a, ea, _⟩
          have bit : (UScalar.cast .Usize (a &&& 1#u32)).val = if H.val.testBit j.val then 1 else 0 := by
            have : (a &&& 1#u32).val = H.val / 2 ^ j.val % 2 := by rw [UScalar.val_and, ea, Nat.shiftRight_eq_div_pow]; simp [Nat.and_one_is_mod]
            rw [Pingo.Sto.cast_small _ (by omega) (by simp), this, Nat.testBit_eq_decide_div_mod_eq]
            split <;> simp_all
          have b1 : (UScalar.cast .Usize (a &&& 1#u32)).val ≤ 1 := by rw [bit]; split <;> omega
          step as ⟨w, ew⟩
          refine spec_bind (Pingo.Sto.umut t d (by rw [g.1]; omega)) ?_
          rintro ⟨u, back⟩ ⟨rfl, hb⟩
          obtain ⟨g1, g2⟩ := g.2 d.val (by omega)
          simp only [uncurry_apply_pair]
          refine spec_bind (Pingo.Sto.umut (t.val[d.val]!) j (by omega)) ?_
          rintro ⟨y, back'⟩ ⟨rfl, hb'⟩
          have cn := count_le N k.val d.val j.val
          have ey := g2 j.val (by omega)
          dsimp only at ey
          rw [if_neg (by omega)] at ey
          simp only [uncurry_apply_pair]
          step as ⟨z, ez⟩
          refine ⟨_, rfl, by rw [hb, List.length_set, g.1], fun a ha => ?_⟩
          rw [hb, bang_set _ _ _ _ (by rw [g.1]; omega)]
          split
          · rename_i c
            subst c
            refine ⟨by rw [hb', List.length_set, g1], fun b hb => ?_⟩
            rw [hb', bang_set _ _ _ _ (by omega)]
            split
            · rename_i c
              subst c
              rw [ez, ey, ew, bit]; split <;> simp_all
            · rw [g2 b hb]; exact congrArg _ (if_congr (by constructor <;> rintro ⟨_, _, _⟩ <;> exact ⟨rfl, by omega, ‹_›⟩) rfl rfl)
          · rename_i c
            refine ⟨(g.2 a ha).1, fun b hb => ?_⟩
            rw [(g.2 a ha).2 b hb]; simp [c]
        · rintro it it' t e g
          simp only [run.Relay.on_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
          refine (spec_ok _).2 ⟨_, rfl, g.1, fun a ha => ⟨(g.2 a ha).1, fun b hb => ?_⟩⟩
          rw [(g.2 a ha).2 b hb]
          simp only [count]
          rw [List.take_succ_eq_append_getElem (by omega), List.filter_append, List.length_append, ← eo, ed, en]
          by_cases c : s.c.dealer H.val = a ∧ H.val.testBit b
          · rw [if_pos ⟨c.1.symm, hb, c.2⟩, List.filter_cons_of_pos (by simpa using c)]; simp; omega
          · rw [if_neg fun k => c ⟨k.1.symm, k.2.2⟩, List.filter_cons_of_neg (by simpa using c)]; simp
      step with this as ⟨t, ht⟩
      exact ⟨_, rfl, ht⟩
    · rintro it it' r e g
      simp only [run.Relay.on_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, g⟩
  step with this as ⟨t, ht⟩
  refine spec_bind h.opened fun o eo => ?_
  step as ⟨a, ea'⟩
  step as ⟨b, eb⟩
  refine ⟨h, ⟨rfl, by simp, by simp⟩, ?_, ht.1, fun i hi => ⟨(ht.2 i hi).1, fun j hj c => ?_⟩⟩
  · simp [nats, List.range_succ, Setup.common, Setup.opening, eb, ea', pv, eo, pingo.ext.SIGNATURE]
  · rw [(ht.2 i hi).2 j hj, Setup.width, if_neg (by omega), if_pos rfl]
    simp only [count]
    rw [List.take_of_length_le (by simp [la])]; omega
variable {x s seen} (h : IsRelay x s seen)
include h
omit hw in
theorem width_spec (i j : Usize) (hi : i.val < s.c.N) (hj : j.val < s.c.N) : x.width i j ⦃ w => w.val = s.width seen.length i.val j.val ⦄ := by
  have l : x.seen.val.length = seen.length := by rw [← h.seen.1, List.length_map]
  unfold run.Relay.width Setup.width
  split
  · rename_i c; rw [if_pos (.inl (by rw [c]))]; simp
  rename_i c
  have c : j.val ≠ i.val := fun e => c (UScalar.eq_of_val_eq e)
  dsimp only
  split
  · rename_i g; rw [if_pos (.inr (by scalar_tac))]; simp
  rename_i g
  rw [if_neg (by scalar_tac), alloc.vec.Vec.is_empty, bind_tc_ok]
  split
  · rename_i k
    have k : seen.length = 0 := by rw [← l]; simpa using k
    obtain ⟨p1, p2⟩ := h.parcels.2 _ hi
    refine spec_bind (vget _ i (by rw [show x.parcels.val.length = _ from h.parcels.1]; exact hi)) ?_
    rintro _ rfl
    refine spec_mono (vget _ j (by rw [show (x.parcels.val[i.val]!).val.length = _ from p1]; exact hj)) ?_
    rintro _ rfl
    rw [p2 _ hj c, if_pos k, Setup.width, if_neg (by omega), if_pos rfl]
  · rename_i k
    rw [if_neg (by rw [← l]; simpa using k)]; simp
/-- Each list has grown by the part for its party. -/
def Grown (N : ℕ) (v v' : List (Vec U8)) (y : List Bytes) : Prop :=
  v'.length = N ∧ ∀ j < N, text v'[j]! = text v[j]! ++ y[j]! ∧ y[j]!.length ≤ 2 ^ 31
theorem parts_runs (i : Usize) (hi : i.val < s.c.N) {r m} (hr : Left r m) (each : Slice (Vec U8)) (le : each.val.length = s.c.N)
    (sm : ∀ j < s.c.N, (each.val[j]!).val.length ≤ 2 ^ 40) :
    Runs (x.parts i r each) ((range s.c.N).mapM (fun j => take (s.width seen.length i.val j)) m).run fun a y => match y with
      | .ok v => a.1 = .Ok () ∧ Left a.2.1 v.2 ∧ Grown s.c.N each.val a.2.2.val v.1
      | .error e => a.1 = .Err e := by
  have N := h.setup.cls.facts.sizes.2.2.1
  have ln : each.len.val = s.c.N := by simp [le]
  unfold run.Relay.parts run.Relay.parts_loop
  dsimp only
  conv => enter [2, 1, 2]; rw [← ln]
  refine Pingo.mapM_loop _ _ (fun ys m (z : pingo.wire.Reader × Slice (Vec U8)) => Left z.1 m ∧ Grown s.c.N each.val z.2.val ys) _ _ _ _
    ⟨hr, le, fun j _ => by simp [show (default : Bytes) = [] from rfl]⟩ ?_ ?_
  · rintro j it it' ⟨r, v⟩ ys m hj e ly ⟨q1, q2, q3⟩
    rw [ln] at hj
    dsimp only at q1 q2 q3
    simp only [run.Relay.parts_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    refine Glaze.Runs.step (spec_mono (width_spec h i j hi hj) fun w ew => ?_)
    rw [← Option.map_id' (x := (take _ m).run)]
    refine (Pingo.Kg.take_at q1 w _ ew).map (fun u r' b s' _ b2 b3 _ => ?_) fun e r' _ => ?_
    · obtain ⟨rfl, lb⟩ := b2
      have wl := width_le N seen.length i.val j.val
      simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
      step as ⟨p, ep⟩
      have lj : j.val < v.val.length := by omega
      step as ⟨o, back, eo, eb⟩
      have e0 : ys[j.val]! = [] := getElem!_neg _ _ (by omega)
      have t0 := (q3 _ hj).1
      rw [e0, List.append_nil, list_at _ _ lj, ← eo] at t0
      have l0 : o.val.length = (each.val[j.val]!).val.length := by simpa [text] using congrArg List.length t0
      have := sm _ hj
      refine spec_bind (app hw _ _ (by rw [deref_val, ep, ← bytes_length u.val]; omega)) fun o' eo' => (spec_ok _).2 ⟨_, rfl, b3, by simp [eb, q2], fun a ha => ?_⟩
      dsimp only
      rw [eb, Slice.set_val_eq, bang_set _ _ _ _ lj, snoc_at, ly]
      split
      · rename_i c
        subst c
        rw [e0, List.nil_append, text, eo', bytes_append, ← text, t0, deref_val, ep]
        exact ⟨rfl, by omega⟩
      · simpa using q3 a ha
    · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, spec_ok]
      exact ⟨_, rfl, rfl⟩
  · rintro it it' ⟨r, v⟩ ys m e - q
    simp only [run.Relay.parts_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, rfl, q⟩
theorem take_runs (h5 : seen.length < 5) (i : Usize) (hi : i.val < s.c.N) (msg : Slice U8) (com : Vec U8) (lc : com.val.length ≤ 2 ^ 40)
    (each : Slice (Vec U8)) (le : each.val.length = s.c.N) (sm : ∀ j < s.c.N, (each.val[j]!).val.length ≤ 2 ^ 40) (m : Bytes) :
    Runs (x.take i msg com each) (within (bytes msg.val) (do
        pure (← take (s.common seen.length), ← (range s.c.N).mapM fun j => take (s.width seen.length i.val j))) m).run fun a y => match y with
      | .ok v => a.1 = .Ok () ∧ v.2 = m ∧ text a.2.1 = text com ++ v.1.1 ∧ v.1.1.length = s.common seen.length ∧ Grown s.c.N each.val a.2.2.val v.1.2
      | .error e => a.1 = .Err e := by
  have l : x.seen.len.val = seen.length := by rw [← h.seen.1]; simp
  have cl := common_le h.setup.cls.facts h5
  unfold run.Relay.take
  refine Glaze.Runs.step ?_; step with Pingo.reader_new_spec msg as ⟨r, _, hr⟩
  refine Glaze.Runs.step (spec_mono (aget x.common x.seen.len (by simp only [l]; exact h5)) fun c ec => ?_)
  have ec : c.val = s.common seen.length := by
    rw [ec, l, Pingo.Sto.nats_at h.common _ (by simpa using h5)]; simp
  rw [run_within, run_bind, Option.bind_eq_bind, Option.map_bind]
  refine (Pingo.Kg.take_at hr c _ ec).bind (fun u r1 _ m1 _ hu h1 _ => ?_) fun e _ _ => by
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Glaze.Runs.ok rfl
  obtain ⟨rfl, lu⟩ := hu
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, Function.comp]
  refine Glaze.Runs.step (spec_mono (app hw _ _ (by rw [← bytes_length u.val]; omega)) fun c1 e1 => ?_)
  rw [run_bind, Option.bind_eq_bind, Option.map_bind]
  refine Glaze.Runs.bind (parts_runs hw h i hi h1 each le sm) ?_
  rintro ⟨a, r2, v⟩ (e | ⟨y, t⟩) - p
  · cases (show a = _ from p); simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Glaze.Runs.ok rfl
  obtain ⟨rfl, p1, p2⟩ : a = _ ∧ _ := p
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, Function.comp, run_pure, Pingo.Sto.run_pure', Option.map_some]
  refine Glaze.Runs.some ?_
  step with Pingo.done_spec p1 as ⟨d, hd⟩
  rw [hd]
  split_ifs
  · exact ⟨rfl, rfl, by rw [text, e1, bytes_append]; rfl, lu, p2⟩
  · rfl
omit h in
theorem replies_spec (n : Usize) (com : Vec U8) (lc : com.val.length ≤ 2 ^ 40) (each out : Vec (Vec U8)) (le : each.val.length = n.val) (hn : n.val ≤ 25)
    (sm : ∀ j < n.val, (each.val[j]!).val.length ≤ 2 ^ 40) (ho : out.val = []) : run.Relay.round_loop0_loop0 ⟨0#usize, n⟩ com each out ⦃ r =>
      r.val.map text = (range n.val).map fun j => text com ++ text each.val[j]! ⦄ := by
  have mx := Pingo.Words64.max hw
  unfold run.Relay.round_loop0_loop0
  refine index_loop _ (fun k (z : Vec (Vec U8) × Vec (Vec U8)) => z.1.val.length = n.val ∧ (∀ j, k ≤ j → z.1.val[j]! = each.val[j]!) ∧
    z.2.val.map text = (range k).map fun j => text com ++ text each.val[j]!) _ _ _ _ (by simp) ⟨le, fun _ _ => rfl, by simp [ho]⟩ ?_ ?_
  · rintro j it it' ⟨v, o⟩ hj e ⟨q1, q2, q3⟩
    dsimp only at q1 q2 q3
    have lo : o.val.length = j.val := by simpa using congrArg List.length q3
    have := sm _ hj
    simp only [run.Relay.round_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (vget v j (by omega)) ?_
    rintro _ rfl
    rw [q2 _ le_rfl]
    step as ⟨i, _⟩
    refine spec_bind (app hw _ _ (by rw [deref_val]; show 0 + _ ≤ _; omega)) fun a ea => ?_
    refine spec_bind (Pingo.Sto.umut v j (by omega)) ?_
    rintro ⟨_, back⟩ ⟨rfl, hb⟩
    simp only [uncurry_apply_pair, core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok, q2 _ le_rfl]
    have ea : a.val = com.val := by rw [ea, deref_val]; rfl
    refine spec_bind (app hw _ _ (by rw [deref_val, ea]; omega)) fun b eb => ?_
    step as ⟨w, ew⟩
    refine ⟨_, rfl, by rw [hb, List.length_set, q1], fun k hk => by rw [hb, bang_set _ _ _ _ (by omega), if_neg (by omega), q2 k (by omega)], ?_⟩
    rw [ew, List.map_append, q3, List.range_succ, List.map_append]
    simp [text, eb, ea, bytes_append]
  · rintro it it' ⟨v, o⟩ e q
    simp only [run.Relay.round_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, q.2.2⟩
theorem round_runs (messages : Slice (Vec U8)) : Runs (x.round messages) (s.relay seen (messages.val.map text) []).run fun r y =>
    Res (fun a b => a.val.map text = b.1.2 ∧ IsRelay r.2 s (seen ++ [b.1.1])) r.1 y ∧ (¬ y.isOk → r.2 = x) := by
  have N := h.setup.cls.facts.sizes.2.2.1; have mx := Pingo.Words64.max hw
  have l : x.seen.val.length = seen.length := by rw [← h.seen.1]; simp
  have lp : x.parcels.val.length = s.c.N := h.parcels.1
  unfold run.Relay.round Setup.relay
  rw [run_bind, run_need, Option.bind_eq_bind, Option.bind_some, List.length_map]
  dsimp only
  by_cases c1 : messages.val.length = s.c.N
  swap
  · rw [if_pos (by simp; scalar_tac), if_neg fun k => c1 k.1]; exact Glaze.Runs.ok ⟨rfl, fun _ => rfl⟩
  rw [if_neg (by simp; scalar_tac)]
  by_cases c2 : seen.length < 5
  swap
  · rw [if_pos (by scalar_tac), if_neg fun k => c2 k.2]; exact Glaze.Runs.ok ⟨rfl, fun _ => rfl⟩
  rw [if_neg (by scalar_tac), if_pos ⟨c1, c2⟩]
  have cl := common_le h.setup.cls.facts c2
  have cn : (core.clone.CloneallocvecVec core.clone.CloneU8).clone (alloc.vec.Vec.new U8) = ok (alloc.vec.Vec.new U8) := by
    obtain ⟨t, e, ht⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneU8.clone) (s := (alloc.vec.Vec.new U8).slice) fun _ _ => rfl)
    simp only [alloc.vec.CloneVec.clone, e, bind_tc_ok, ← ht]
  have ln : x.parcels.len.val = s.c.N := by simp [lp]
  refine Glaze.Runs.step (spec_mono (alloc.vec.from_elem_spec _ _ _ cn) fun each ⟨ee, _⟩ => ?_)
  dsimp only
  rw [run_bind, Pingo.Kg.mapM_range, List.length_zipIdx, List.length_map, c1]
  conv => enter [2, 1, 1, 2]; rw [← ln]
  unfold run.Relay.round_loop0
  refine Glaze.Runs.bind (Q := fun r y => match y with
      | .ok v => ∃ out, r.1 = .Ok out ∧ out.val.map text = (range s.c.N).map (fun j => v.1.flatMap (·.1) ++ v.1.flatMap (·.2[j]!)) ∧
          r.2.val.map text = seen ++ [v.1.flatMap (·.1)] ∧ (v.1.flatMap (·.1)).length = s.c.N * s.common seen.length
      | .error e => r = (.Err e, x.seen))
    (Pingo.mapM_loop _ _ (fun ys _ (z : Vec U8 × Vec (Vec U8)) => text z.1 = ys.flatMap (·.1) ∧ z.1.val.length = ys.length * s.common seen.length ∧
      z.2.val.length = s.c.N ∧ ∀ j < s.c.N, text z.2.val[j]! = ys.flatMap (·.2[j]!) ∧ (z.2.val[j]!).val.length ≤ ys.length * 2 ^ 31) _ _ _ _
      ⟨rfl, by simp, by simp [ee, lp], fun j hj => by rw [ee, list_at _ _ (by simp; omega), List.getElem_replicate]; exact ⟨rfl, by simp⟩⟩ ?_ ?_) ?_
  · rintro i it it' ⟨com, v⟩ ys m hi e ly ⟨q1, q2, q3, q4⟩
    rw [ln] at hi
    dsimp only at q1 q2 q3 q4
    simp only [run.Relay.round_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift, alloc.vec.Vec.deref_mut]
    refine Glaze.Runs.step (spec_mono (sget messages i (by omega)) ?_)
    rintro _ rfl
    have z : (messages.val.map text).zipIdx[i.val]! = (bytes (messages.val[i.val]!).deref.val, i.val) := by
      rw [list_at _ _ (by simp; omega), list_at _ _ (by omega), deref_val]; simp [text]
    rw [z, ← Option.map_id' (x := (within _ _ m).run)]
    have big : ys.length * s.common seen.length ≤ 25 * 2 ^ 15 := Nat.mul_le_mul (by omega) cl
    refine Glaze.Runs.map (take_runs hw h c2 i hi _ com (by omega) v.slice q3 (fun j hj => ((q4 j hj).2.trans (by omega))) m) ?_
    rintro ⟨a, com', t⟩ (e | ⟨y, m'⟩) - p
    · cases (show a = _ from p); simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, spec_ok]; exact ⟨_, rfl, rfl⟩
    obtain ⟨rfl, -, p1, p2, p3, p4⟩ : a = _ ∧ _ := p
    dsimp only at p1 p2 p3 p4
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, by simp [p1, q1], ?_, p3, fun j hj => ⟨(p4 j hj).1.trans (by rw [show text (v.slice.val[j]!) = _ from (q4 j hj).1]; simp), ?_⟩⟩
    · rw [← bytes_length, ← text, p1, List.length_append, text, bytes_length, q2, p2, List.length_append, Nat.add_mul]; simp
    · have := congrArg List.length (p4 j hj).1
      have a := (p4 j hj).2
      have b : (v.slice.val[j]!).val.length ≤ _ := (q4 j hj).2
      simp only [text, List.length_append, bytes_length, List.length_singleton] at this ⊢
      show (t.val[j]!).val.length ≤ _
      omega
  · rintro it it' ⟨com, v⟩ ys m e ly ⟨q1, q2, q3, q4⟩
    rw [ln] at ly
    dsimp only at q1 q2 q3 q4
    have big : ys.length * s.common seen.length ≤ 25 * 2 ^ 15 := Nat.mul_le_mul (by omega) cl
    simp only [run.Relay.round_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (replies_spec hw _ com (by omega) v _ (by omega) (by omega) (fun j hj => (q4 j (by omega)).2.trans (by omega)) rfl) fun o ho => ?_
    step as ⟨w, ew⟩
    refine ⟨_, rfl, o, rfl, ?_, by simp [ew, h.seen.1, q1], by rw [← q1, text, bytes_length, q2, ly]⟩
    rw [ho, ln, q1]
    exact List.map_congr_left fun j hj => by rw [(q4 j (List.mem_range.1 hj)).1]
  · rintro ⟨r, v⟩ (e | ⟨ys, m⟩) - p
    · cases (show _ = _ from p); exact Glaze.Runs.ok ⟨rfl, fun _ => rfl⟩
    obtain ⟨out, rfl, p1, p2, p3⟩ : ∃ _, r = _ ∧ _ := p
    refine Glaze.Runs.ok ⟨⟨p1, h.setup, ⟨p2, by simp; omega, fun n hn => ?_⟩, h.common, h.parcels⟩, fun k => (k rfl).elim⟩
    rw [snoc_at]
    split
    · rename_i c
      subst c
      rw [show seen[seen.length]! = [] from getElem!_neg _ _ (lt_irrefl _)]; exact p3
    · rw [List.append_nil]; exact h.seen.2.2 n (by simp at hn; omega)
theorem relayed_does : Does x.record (s.relayed seen) [] fun r y => bytes r.val = y := by
  have l : x.seen.val.length = seen.length := by rw [← h.seen.1]; simp
  have at' (n : ℕ) (hn : n < seen.length) : bytes (x.seen.val[n]!).deref.val = seen[n]! := by
    rw [deref_val, ← h.seen.1, list_at _ _ (by omega), list_at _ _ (by simp; omega), List.getElem_map]; rfl
  unfold Does run.Relay.record Setup.relayed
  rw [run_bind, run_need, Option.bind_eq_bind, Option.bind_some]
  dsimp only
  by_cases c : 4 ≤ seen.length
  swap
  · rw [if_pos (by scalar_tac), if_neg c]; exact Glaze.Runs.ok rfl
  rw [if_neg (by scalar_tac), if_pos c]
  dsimp only
  refine Glaze.Runs.step (spec_mono (vget _ 0#usize (by simp; omega)) ?_); rintro _ rfl
  refine Glaze.Runs.step (spec_mono (view_spec h.setup _) fun sid es => ?_)
  refine Glaze.Runs.step (spec_mono (vget _ 1#usize (by simp; omega)) ?_); rintro _ rfl
  refine Glaze.Runs.step (spec_mono (toss_spec sid _) ?_); rintro ⟨rho, salt⟩ ⟨e1, e2⟩
  refine Glaze.Runs.step (spec_mono (vget _ 2#usize (by simp; omega)) ?_); rintro _ rfl
  refine Glaze.Runs.step (spec_mono (vget _ 3#usize (by simp; omega)) ?_); rintro _ rfl
  have rc := record_does hw h.setup sid salt rho (x.seen.val[2]!).deref (x.seen.val[3]!).deref (by
    rw [Slice.length, ← bytes_length, at' 2 (by omega), h.seen.2.2 2 (by omega), mul_comm]; rfl)
  have lens : (bytes sid.val).length = 64 ∧ (bytes rho.val).length = 32 ∧ (bytes salt.val).length = 64 := by simp
  dsimp only at e1 e2
  rw [show (0#usize).val = 0 from rfl, at' 0 (by omega)] at es
  rw [show (1#usize).val = 1 from rfl, at' 1 (by omega)] at e1 e2
  rw [at' 2 (by omega), at' 3 (by omega)] at rc
  rw [run_within, ← es, ← e1, ← e2]
  unfold Does at rc
  rcases e : (s.record (bytes sid.val) (bytes rho.val) (bytes salt.val) seen[2]! seen[3]!).run with _ | _ | ⟨y, t⟩ <;> rw [e] at rc
  · exact rc
  · exact rc
  · obtain rfl := (record_ok e lens).1
    exact rc
end Cer
theorem relays : Relays := fun C hC hw => ⟨IsRelay, fun desc => by
  unfold Does run.Relay.new
  rw [← Option.map_id' (x := (setup C _ []).run)]
  refine Glaze.Runs.map (read_does hC hw desc []) ?_
  rintro (x | e) (e' | ⟨s, m⟩) - p
  · exact p.elim
  · simp only [branch_ok, bind_tc_ok]
    exact spec_bind (Cer.on_spec hw p.1) fun r hr => (spec_ok _).2 hr
  · cases (show e = e' from p); simp only [branch_err, bind_tc_ok, residual_err]; exact (spec_ok _).2 rfl
  · exact p.elim, fun _ _ _ h => ⟨Cer.relayed_does hw h, Cer.round_runs hw h⟩⟩

end Refine.GlazeKeygen
