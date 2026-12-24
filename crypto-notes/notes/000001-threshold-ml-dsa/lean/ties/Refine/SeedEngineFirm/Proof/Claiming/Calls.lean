import Refine.SeedEngineFirm.Proof.Claiming.Reply
import Refine.SeedEngineFirm.Proof.Dispute.Cache
import Refine.SeedEngineFirm.Proof.Dispute.Marks
/-! # claim and basic -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute hiding Next
open SeedEngineFirm.Proof (Below)
open Common (Bytes)
variable {R T : Type} [CommRing R] {d : Dying} {r : run.Run} {aes : Cipher}

theorem decode_lt {b q} (h : Ask.decode b = some q) : ∀ n ∈ q.n, n < 2 ^ 32 := by
  unfold Ask.decode at h
  split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
  subst h
  intro n m
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 m
  exact (number_lt _).trans_le ((Nat.pow_le_pow_right (by omega) (List.length_take_le 4 _)).trans (by norm_num))
theorem claiming (N : Needs) : Claiming := fun X aes A W d r H J held y s p kid question => by
  intro m h hd hs eP F hS g
  have um := umax W
  unfold run.dead.Run.claim
  simp only [uncurry_apply_pair]
  refine spec_bind ((N.responds X aes A W).2.1 question) fun o eo => ?_
  rw [← eo] at g ⊢
  cases o with
  | none => exact (spec_ok _).2 ⟨rfl, rfl, rfl⟩
  | some q =>
    have hq : ∀ n ∈ q.n.val, n.val < 2 ^ 32 := fun n mn => decode_lt eo.symm _ (List.mem_map_of_mem mn)
    simp only [Option.map_some]
    refine spec_bind (searched_spec W h) fun b hb => ?_
    split
    swap
    · next c => simp only [if_neg fun k : d.Searched ∧ (askOf q).test < (ringsOf d.b.P 0).length => c (hb.2 k.1)]; exact (spec_ok _).2 ⟨rfl, rfl, rfl⟩
    next c =>
    have S := hb.1 c
    obtain ⟨ok, hh, ps⟩ := hS S
    rw [plan_eq h ok]
    refine spec_bind (tests_spec (S.sent.facts ok)) fun l el => ?_
    have ll : l.val.length = (ringsOf d.b.P 0).length := by simp [el, ringsOf]
    split
    · next k =>
      have no : ¬ (d.Searched ∧ (askOf q).test < (ringsOf d.b.P 0).length) := fun k' => by have : q.test.val < _ := k'.2; scalar_tac
      simp only [if_neg no]; exact (spec_ok _).2 ⟨rfl, rfl, rfl⟩
    next k =>
    have hi : q.test.val < (ringsOf d.b.P 0).length := by scalar_tac
    obtain ⟨a, ea⟩ : ∃ a, r.dead = some a := by
      have := S.1; rw [← h.firm.2] at this; exact Option.isSome_iff_exists.1 (by simpa using this)
    have ex : d.x.asked = some a.asked.val := by rw [← h.firm.2, ea]; rfl
    obtain ⟨da, lt⟩ := hd a ea
    simp only [ea, core.option.Option.take, uncurry_apply_pair, if_pos (show d.Searched ∧ (askOf q).test < _ from ⟨S, hi⟩), ex, Option.getD_some,
      Option.map_some]
    step as ⟨i, ei⟩
    have h' := acts_ask h none
    have back : ∀ a' : run.dead.Dead, a'.asked = i → Acts { r with plan := d.b.P, dead := some a' } { d.x with asked := some (a.asked.val + 1) } :=
      fun a' e => by have := acts_ask h (some a'); simp only [Option.map_some, e, ei] at this; rw [← plan_eq h ok]; exact this
    have most : firm.dispute.MOST_QUESTIONS.val = 32 := by unfold firm.dispute.MOST_QUESTIONS; rfl
    have e8 : asks.CLAIM.val = 8 := by unfold asks.CLAIM; rfl
    unfold run.dead.Run.reply
    simp only [uncurry_apply_pair, ← plan_eq h ok]
    simp only [← plan_eq h ok] at back
    split
    · next k =>
      simp only [bind_tc_ok, uncurry_apply_pair, core.option.Option.ok_or, spec_ok]
      exact ⟨back _ rfl, fun _ e => by cases e; exact da, by rw [if_pos (by scalar_tac)]; exact ⟨rfl, rfl⟩⟩
    next k =>
    simp only [if_neg (show ¬ 32 ≤ a.asked.val by scalar_tac)]
    split
    · next k8 =>
      simp only [bind_assoc, if_pos (show (askOf q).kind = 8 by rw [askOf, k8, e8])]
      refine spec_bind (sworn_claim N W A (d := d.ask none) h' (ok.ask _) S.sent hs kid q hq (g _ rfl)) ?_
      rintro ⟨o, s'⟩ ho
      change match sworn d (askOf q) with | some a => _ | none => _ at ho
      cases e : sworn d (askOf q) <;> simp only [e] at ho ⊢
      · obtain ⟨rfl, rfl⟩ := ho
        simp only [bind_tc_ok, uncurry_apply_pair, core.option.Option.ok_or, spec_ok]
        exact ⟨back _ rfl, fun _ e => by cases e; exact da, rfl, rfl⟩
      · obtain ⟨out, n, sig, rfl, k⟩ := ho
        simp only [bind_tc_ok, uncurry_apply_pair, core.option.Option.ok_or, spec_ok]
        exact ⟨back _ rfl, fun _ e => by cases e; exact da, out, n, sig, rfl, k⟩
    next k8 =>
    simp only [bind_assoc, if_neg (show (askOf q).kind ≠ 8 from fun e => k8 (UScalar.eq_of_val_eq (e.trans e8.symm)))]
    refine spec_bind (in_ring_spec N W A (d := d.ask none) h' (ok.ask _) S.sent (y := y) hh ps (a := { a with asked := i }) da q hq hi) ?_
    rintro ⟨o, a'⟩ ⟨e1, e2, e3⟩
    change _ = respond aes d y _ at e1
    rw [← e1]
    cases o <;> simp only [bind_tc_ok, uncurry_apply_pair, core.option.Option.ok_or, spec_ok] <;>
      exact ⟨back _ e3, fun _ e => by cases e; exact e2, rfl, rfl⟩

theorem basicEq (row : firm.dispute.Basic) : firm.dispute.Basic.Insts.CoreCmpPartialEqBasic.eq row .Join = .ok (decide (row = .Join)) := by
  cases row <;> simp [firm.dispute.Basic.Insts.CoreCmpPartialEqBasic.eq, read_discriminant, firm.dispute.Basic.read_discriminant]
theorem first_spec (l : Slice Ring) (ring : Ring) : run.dead.first l ring ⦃ o => o.map (·.val) = l.val.findIdx? (· = ring) ⦄ := by
  unfold run.dead.first run.dead.first_loop
  refine index_loop _ (fun k (o : Option Usize) => o.map (·.val) = (l.val.take k).findIdx? (· = ring)) _ _ _ _ (by simp) rfl ?_ ?_
  · intro k it it' o hk e ho
    have hk : k.val < l.val.length := by simpa using hk
    simp only [run.dead.first_loop.body, e, bind_tc_ok]
    rw [List.take_succ_eq_append_getElem hk, List.findIdx?_append, ← ho]
    cases o with
    | some j => simp
    | none =>
      simp only [core.option.Option.is_none, Option.isNone_none, if_true]
      step as ⟨x, ex⟩
      simp only [ringEq_eq, bind_tc_ok, ← ex]
      split <;> rename_i c <;> simp at c <;> simp [c, List.length_take, hk.le]
  · intro it it' o e ho
    simp only [run.dead.first_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using ho⟩
/-- In an open batch basic goes by the row. -/
theorem basic_eq [Ext] (W : Words64) (h : Acts r d.x) {H} (J : Held H) (held) {row} (ne : row ≠ .Join) {post} (k : if d.Searched then ∀ a ∈ r.dead,
    (match row with
      | .Join => .ok (.Err .Order)
      | .Word ring => run.dead.Run.word_in r d.k ring
      | .Lane w i => run.dead.Run.lane_of r a.cache w i
      | .Carried ring n => run.dead.Run.carried J r held ring n) ⦃ post ⦄ else post (.Err .Order)) : run.dead.Run.basic J r d.k held row ⦃ post ⦄ := by
  unfold run.dead.Run.basic
  simp only [basicEq, ne, decide_false, bind_tc_ok, Bool.false_eq_true, if_false]
  refine spec_bind (searched_spec W h) fun b hb => ?_
  cases e : r.dead with
  | none =>
    rw [if_neg fun s : d.Searched => by have := s.1; rw [← h.firm.2, e] at this; cases this] at k
    exact (spec_ok _).2 k
  | some a =>
    dsimp only
    split
    · next c => rw [if_pos (hb.1 c)] at k; have := k a e; cases row <;> exact this
    · next c => rw [if_neg (mt hb.2 c)] at k; exact (spec_ok _).2 k

theorem lent_coords {C : Dead R T} {P I} (L : Laws C P I) (c : C.Wide) (x : List U64) : C.ofCoords (nats (x.take (deg P))) = C.ofCoords (nats x) := by
  have g := L.known
  clear L
  cases g
  iterate 3 cases c
  exact along_congr _ fun i hi => by simp [nats, List.getElem?_take, hi]
variable [X : Ext] {D : ℕ → Dead R T} {I : field.Whole T}
theorem basic_on (N : Needs) (W : Words64) (A : Aes X aes) (h : Acts r d.x) (ok : d.Ok) (S : d.Searched) (hd : ∀ a ∈ r.dead, IsDead aes d a)
    (G : InRing D I d.b.P) {H} {J : Held H} {held y} (hh : IsHeld (D (deg d.b.P)) d.b J held y)
    (word : run.dead.Run.word_in r d.k (D (deg d.b.P)).whole = do
      let v ← program.firm.Plan.rings_of r.plan 0#usize
      let o ← run.dead.first v.deref (D (deg d.b.P)).whole
      match o with
      | none => .ok (.Err .Order)
      | some i =>
        let w ← run.dead.Run.word I r d.k i
        .ok (.Ok ((D (deg d.b.P)).data (alloc.slice.Slice.into_vec (Array.make 1#usize [w]).to_slice))))
    (lane : ∀ c (w : Wire) i, w.val < d.b.P.nodes.val.length → i.val < (node d.b.P w.val).count.val → Basic d.b.P w.val →
      classOf (node d.b.P w.val).ring = (D (deg d.b.P)).cls → ∀ {post}, (do let u ← run.dead.Run.lane I r c w i; .ok (core.result.Result.Ok (E := Abort) u)) ⦃ post ⦄ →
        run.dead.Run.lane_of r c w i ⦃ post ⦄) : BasicOn (D (deg d.b.P)) aes d J held r y := by
  have L := G.laws
  have hP := ok.rules.1.plan.1.terms
  refine ⟨fun i e => basic_eq W h J held (by simp) ?_, fun w i h1 h2 h3 h4 => basic_eq W h J held (by simp) ?_, fun n hn => basic_eq W h J held (by simp) ?_⟩ <;>
    rw [if_pos S] <;> intro a ea
  · simp only [word, plan_eq h ok]
    refine spec_bind ((N.below.loads W _ (S.sent.facts ok).plan.1).1 0#usize (by rw [tally_one ok]; simp)) fun v ev => spec_bind (first_spec _ _) fun o ho => ?_
    rw [deref_val, ev, show (0#usize).val = 0 from rfl, e] at ho
    obtain ⟨j, rfl, rfl⟩ := Option.map_eq_some_iff.1 ho
    obtain ⟨lt, p, -⟩ := List.findIdx?_eq_some_iff_getElem.1 e
    refine spec_bind (word_spec N.below W A h ok S.sent G j lt (by rw [getElem!_pos (ringsOf d.b.P 0) _ lt]; simpa using p)) fun w hw => ?_
    exact (spec_ok _).2 ⟨_, rfl, _, rfl, by simpa [alloc.slice.Slice.into_vec, Field.Are, Check.Proof.Are] using are_nil.push hw⟩
  · refine lane _ w i h1 h2 h3 h4 ?_
    have k := L.classes _ ((S.sent.facts ok).wires.2.2.2 (node d.b.P w.val) (by
      rw [node, getElem!_pos d.b.P.nodes.val _ h1]; exact List.getElem_mem _)) h4
    simp only [run.dead.Run.lane, L.rings.1, plan_eq h ok, view_eq h ok, bind_tc_ok, bind_assoc]
    refine spec_bind (L.base hP _ rfl) fun base hb => spec_bind (point_spec ⟨W, L, sees h ok, (S.sent.facts ok)⟩ (stored h ok) (hd a ea).1 w i h1 h2 h4)
      fun v hv => spec_bind (node_at w h1) ?_
    rintro _ rfl
    exact spec_bind (value_data L hP hb ((Classical.em _).imp k.1 k.2) hv) fun u hu => (spec_ok _).2 ⟨u, rfl, hu⟩
  · have ns := small_narrow L
    obtain ⟨nw, cls⟩ := L.narrow _ ns
    unfold run.dead.Run.carried
    simp only [whole_eq, nw, decide_false, bind_tc_ok, Bool.false_eq_true, if_false, plan_eq h ok]
    refine spec_bind (L.base hP _ cls) fun base hb => spec_bind (carried_spec ⟨W, L, sees h ok, (S.sent.facts ok)⟩ hh n hn) fun o ho => ?_
    generalize y n.val = z at ho
    cases ho with
    | none => exact (spec_ok _).2 rfl
    | @some x z hx =>
      refine spec_bind (Pₘ := fun u => IsLent (D (deg d.b.P)) (deg d.b.P) u z) ?_ fun u hu => (spec_ok _).2 hu
      unfold IsLent
      unfold Loose at hx
      split
      · next c =>
        rw [if_pos c] at hx
        obtain ⟨k, ek⟩ := L.known.small.1 c
        have em := hb.2.2.1
        have m8 : deg d.b.P ≤ 8 := by rcases hb.2.1 with e | e | e <;> omega
        simp only [sums.Value.data, ek, whole_eq, IsWhole, field.width, bind_tc_ok]
        simp only [reduceCtorEq, exists_false, or_self, decide_false, Bool.false_eq_true, if_false, core.option.Option.is_some, Option.isSome_some, if_true]
        split
        · next g => exact (@of_decide_eq_true _ (_) g).elim
        refine spec_bind (Polys.Ring.array_head x base.e.m (by simp; omega)) fun s es => ?_
        refine spec_bind (toVec_spec core.clone.CloneU64 (fun _ => rfl) s) fun v ev => ?_
        refine (spec_ok _).2 ⟨_, rfl, by rw [ev, es, List.length_take, em]; simp; omega, ?_⟩
        rw [← hx, ev, es, em]
        exact lent_coords L c _
      · next c =>
        rw [if_neg c] at hx
        obtain ⟨t, -, ht⟩ := spec_imp_exists (L.small _ _ _ hb (show Loose _ x z by rw [Loose, if_neg c]; exact hx))
        have := value_data L hP hb (.inr ns) (a := ⟨x, t⟩) ⟨ht, by rw [if_neg nw]; exact hx⟩
        simpa only [sums.Value.data, whole_eq, nw, decide_false, bind_tc_ok, Bool.false_eq_true, if_false] using this
theorem lane_of_eq (h : Acts r d.x) (ok : d.Ok) (S : d.Searched) (c) (w : Wire) (i : Usize) {post} (k : if w.val < d.b.P.nodes.val.length ∧
    i.val < (node d.b.P w.val).count.val ∧ Basic d.b.P w.val then (match classOf (node d.b.P w.val).ring with
      | 0 => do let u ← run.dead.Run.lane k.K.Insts.Seed_engineFirmDisputeFieldWhole r c w i; .ok (core.result.Result.Ok (E := Abort) u)
      | 1 => do let u ← run.dead.Run.lane fq.F.Insts.Seed_engineFirmDisputeFieldWhole r c w i; .ok (core.result.Result.Ok (E := Abort) u)
      | 3 => do let u ← run.dead.Run.lane lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole r c w i; .ok (core.result.Result.Ok (E := Abort) u)
      | _ => do let u ← run.dead.Run.lane fp.P.Insts.Seed_engineFirmDisputeFieldWhole r c w i; .ok (core.result.Result.Ok (E := Abort) u)) ⦃ post ⦄ else post (.Err .Order)) :
    run.dead.Run.lane_of r c w i ⦃ post ⦄ := by
  unfold run.dead.Run.lane_of
  rw [plan_eq h ok]
  dsimp only
  split
  · next c => exact (spec_ok _).2 (by rwa [if_neg fun k => by have := k.1; scalar_tac] at k)
  next c1 =>
  have h1 : w.val < d.b.P.nodes.val.length := by scalar_tac
  refine spec_bind (node_at w h1) ?_
  rintro _ rfl
  split
  · next c => exact (spec_ok _).2 (by rwa [if_neg fun k => by have := k.2.1; scalar_tac] at k)
  next c2 =>
  refine spec_bind (basic_spec ok.rules.1.plan.1.toFramed w h1) fun b hb => ?_
  split
  swap
  · next c => exact (spec_ok _).2 (by rwa [if_neg fun k => c (hb.2 k.2.2)] at k)
  next c3 =>
  rw [if_pos ⟨h1, by scalar_tac, hb.1 c3⟩] at k
  refine spec_bind (node_at w h1) ?_
  rintro _ rfl
  have fr := (S.sent.facts ok).wires.2.2.2 (node d.b.P w.val) (by rw [node, getElem!_pos d.b.P.nodes.val _ h1]; exact List.getElem_mem _)
  generalize (node d.b.P w.val).ring = ring at k fr ⊢
  rcases fr with (rfl | rfl | rfl | rfl) | (rfl | rfl) | ⟨n, -, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ <;> exact k
omit X in
theorem basics (N : Needs) : Basics := fun X aes A W d r H J held y => by
  intro m h hd hS
  refine ⟨?_, fun S => ?_, fun row ne k => basic_eq W h J held ne ?_⟩
  · obtain ⟨⟨s, es, -⟩, -⟩ := h.firm
    unfold run.dead.Run.basic run.dead.Run.revealed
    simp only [basicEq, decide_true, bind_tc_ok, if_true, core.option.Option.is_some, es, Option.isSome_some, h.fixed.1]
    cases e : d.x.plan.run
    swap
    · simp
    simp only [Bool.false_eq_true, if_false, bind_assoc, true_and]
    refine spec_bind (Proof.fits_spec W h.remains d.k) fun b hb => ?_
    cases b
    · simp [← hb]
    obtain ⟨u, eu, hu⟩ := spec_imp_exists (sent_bytes h 0#usize)
    have lu : u.val.length = (d.x.sent.getD 0 []).length := by rw [← show _ = d.x.sent.getD 0 [] from hu]; simp [bytes]
    have same : run.firm.Run.sent { r with plan := { d.x.plan with run := false }, firm := some s } 0#usize = .ok u := by
      rw [← eu]; simp [run.firm.Run.sent, run.firm.Run.state, es]
    simp only [if_true, eu, bind_tc_ok, uncurry_apply_pair, hb.1 rfl, true_and, same]
    split
    swap
    · next c => exact (spec_ok _).2 (by rw [if_neg (by rw [← lu]; scalar_tac)])
    next c =>
    have l64 : u.val.length = 64 := by scalar_tac
    simp only [if_pos (lu ▸ l64)]
    step as ⟨v, ev⟩
    have ev : bytes v.val = (d.x.sent.getD 0 []).take 32 := by rw [← show _ = d.x.sent.getD 0 [] from hu, ev]; simp [bytes, List.slice, List.map_take]
    refine spec_mono (Batch.Proof.decode_spec W 2 .K 1#usize v (by simp [RingOk, PlainRing]) (by simp)) fun o ho => ?_
    rw [ev, decode, if_pos (by rw [List.length_take, ← lu, l64]; rfl)] at ho
    cases o with
    | Err _ => exact ho.elim
    | Ok a =>
      obtain ⟨l, rfl, e, -⟩ := IsVec.k ho nofun
      exact ⟨_, rfl, l, rfl, fun _ _ => trivial, (Vec.k.inj e).symm.trans (by simp [List.take_take])⟩
  · obtain ⟨ok, hh⟩ := hS S
    have hP := ok.rules.1.plan.1.terms
    refine ⟨basic_on N W A h ok S hd (ringK N W A hP) hh.2.1 ?_ ?_, basic_on N W A h ok S hd (ringF N W A hP) hh.2.2.1 ?_ ?_,
      basic_on N W A h ok S hd (ringP N W A hP) hh.2.2.2.1 ?_ ?_, fun b => basic_on N W A h ok S hd (ringL N W A hP b) hh.2.2.2.2 ?_ ?_⟩
    all_goals first
      | (intro c w i h1 h2 h3 h4 post k; exact lane_of_eq h ok S c w i (by rw [if_pos ⟨h1, h2, h3⟩, h4]; exact k))
      | (simp only [run.dead.Run.word_in, lift, bind_tc_ok, deadK, deadF, deadP, deadL, fieldK, fieldF, fieldP, fieldL, checkK, checkF, checkP]; rfl)
  split
  swap
  · rfl
  next S =>
  obtain ⟨ok, -⟩ := hS S
  intro a _
  replace k := k.resolve_left (not_not.2 S)
  cases row with
  | Join => exact absurd rfl ne
  | Word ring =>
    simp only [run.dead.Run.word_in, plan_eq h ok]
    refine spec_bind ((N.below.loads W _ (S.sent.facts ok).plan.1).1 0#usize (by rw [tally_one ok]; simp)) fun v ev => spec_bind (first_spec _ _) fun o ho => ?_
    rw [deref_val, ev, List.findIdx?_eq_none_iff.2 fun x m => by simpa using fun e : x = ring => k (e ▸ m)] at ho
    obtain rfl : o = none := by simpa using ho
    exact (spec_ok _).2 rfl
  | Lane w i => exact lane_of_eq h ok S _ w i (by rw [if_neg k])
  | Carried ring n => simp [run.dead.Run.carried, whole_eq, show IsWhole ring from k]

end Refine.SeedEngineFirm.Dispute
