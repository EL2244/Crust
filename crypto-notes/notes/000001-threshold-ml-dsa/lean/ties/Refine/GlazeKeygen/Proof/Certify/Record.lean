import Refine.GlazeKeygen.Proof.Certify.Opened
/-! # The record and round 5 -/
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
/-- The tests on the values of the openings, and the record from them. -/
def Fine (s : Setup) (y : List ((ℕ → Fq) × (ℕ → Fq))) : Prop :=
  (∀ j < s.c.N, ∀ e < 256 * s.c.par.k, through s.c.T (fun j => y[j]!.2 e) (j + 1) = y[j]!.2 e) ∧
    ∀ e < 256 * s.c.centred, |ZMod.valMinAbs (y.map (·.1 e) : List Fq).sum| < 2 ^ 18
def formed (s : Setup) (sid rho salt listed : Bytes) (y : List ((ℕ → Fq) × (ℕ → Fq))) : Bytes :=
  s.did ++ sid ++ hashed "glaze/key-list" (sid ++ listed) 64 ++ salt ++ rho ++ pack s.c.centred (fun e => (y.map (·.1 e)).sum) ++
    pack s.c.par.k fun e => through s.c.T (fun j => y[j]!.2 e) 0 - if s.c.Recentred then s.c.image rho (fun e => (y.map (·.1 e)).sum) e else 0
theorem record_run (s : Setup) (sid rho salt listed m) : (s.record sid rho salt listed m).run =
    ((range s.c.N).mapM (opener s sid listed) m).run >>= fun
      | .ok v => some (if v.2 = [] then if Fine s v.1 then .ok (formed s sid rho salt listed v.1, v.2) else .error .Test else .error .Malformed)
      | .error e => some (.error e) := by
  show (((range s.c.N).mapM (opener s sid listed) >>= fun y => done >>= fun _ => need (Fine s y) .Test >>= fun _ =>
    pure (formed s sid rho salt listed y)) m).run = _
  rw [run_bind]
  congr 1; funext y
  rcases y with e | v
  · rfl
  dsimp only
  rw [run_bind, run_done]
  split
  · simp only [Option.bind_eq_bind, Option.bind_some, run_bind, run_need]; split_ifs <;> rfl
  · rfl
theorem flat_length {ι : Type} (f : ι → Bytes) (n : ℕ) (l : List ι) (e : ∀ a ∈ l, (f a).length = n) : (l.flatMap f).length = n * l.length := by
  rw [List.length_flatMap, List.map_congr_left e]; simp [mul_comm]
end Cer
open Cer
theorem record_ok {s : Setup} {sid rho salt listed m b m'} (h : (s.record sid rho salt listed m).run = some (.ok (b, m')))
    (hl : sid.length = 64 ∧ rho.length = 32 ∧ salt.length = 64) : m' = [] ∧ b.length = 256 + s.opening := by
  rw [record_run] at h
  rcases e : ((range s.c.N).mapM (opener s sid listed) m).run with _ | _ | ⟨y, t⟩ <;> rw [e] at h
  · cases h
  · cases h
  simp only [Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at h
  split_ifs at h with c <;> cases h
  refine ⟨c, ?_⟩
  simp only [formed, List.length_append, pack_length, Setup.did, Pingo.Kg.hashed_length, hl.1, hl.2.1, hl.2.2, Setup.opening]
  omega
variable [pingo.Keys]

variable (hw : Words64)
include hw
theorem Cer.written {x s} (h : IsSetup x s) (sid salt : Digest) (rho : Std.Array U8 32#usize) (listed : Slice U8) (a b : Slice Poly) {u w}
    (ha : Has a.val s.c.centred u) (hb : Has b.val s.c.par.k w) : (do
      let y ← glaze_keygen.hash (Rust.toStr "glaze/key-list") (Array.make 2#usize [sid.to_slice, listed]).to_slice
      let lst ← mldsa.keccak.Xof.digest64 y
      let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 x.did.to_slice
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out sid.to_slice
      let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 lst.to_slice
      let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 salt.to_slice
      let out4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out3 rho.to_slice
      let out5 ← store.pack a out4
      let out6 ← store.pack b out5
      ok (core.result.Result.Ok out6 : core.result.Result _ Abort)) ⦃ r => ∃ v, r = .Ok v ∧ text v = s.did ++ bytes sid.val ++
        hashed "glaze/key-list" (bytes sid.val ++ bytes listed.val) 64 ++ bytes salt.val ++ bytes rho.val ++ pack s.c.centred u ++ pack s.c.par.k w ⦄ := by
  have f := centred_le h.cls.facts
  have mx := Pingo.Words64.max hw
  refine spec_bind (hash_spec "glaze/key-list" _ (labels _ (by decide)) _) fun y hy => ?_
  step with Pingo.Kg.digest64_spec hy as ⟨lst, el⟩
  step as ⟨o0, e0⟩
  step as ⟨o1, e1⟩
  step as ⟨o2, e2⟩
  step as ⟨o3, e3⟩
  have l3 : o3.val.length = 256 := by simp [e3, e2, e1, e0]
  step as ⟨o4, e4⟩
  have l4 : o4.val.length = 288 := by simp [e4, e3, e2, e1, e0]
  step with pack_spec hw a ha o4 (by show o4.val.length + _ < _; omega) as ⟨o5, e5⟩
  have l5 : o5.val.length = 288 + 736 * s.c.centred := by rw [← bytes_length, ← text, e5, List.length_append, text, bytes_length, l4, pack_length]
  step with pack_spec hw b hb o5 (by show o5.val.length + _ < _; omega) as ⟨o6, e6⟩
  refine ⟨_, rfl, ?_⟩
  rw [e6, e5, text, e4, e3, e2, e1, e0]
  simp [bytes_append, el, h.did]
theorem record_does {x s} (h : IsSetup x s) (sid salt : Digest) (rho) (listed openings : Slice U8) (hl : listed.length = 64 * s.c.N) :
    Does (run.record x sid (rho, salt) listed openings) (s.record (bytes sid.val) (bytes rho.val) (bytes salt.val) (bytes listed.val))
      (bytes openings.val) fun r y => text r = y := by
  have F := h.cls.facts
  have r0 : x.class.rows.val[0]? = some s.c.first := by rw [h.cls.rows.1, ← List.head?_eq_getElem?, List.head?_map]; exact F.first.1
  obtain ⟨l0, r0⟩ := List.getElem?_eq_some_iff.1 r0
  obtain ⟨T5, TN, N25, -⟩ := F.sizes
  unfold Does run.record
  rw [record_run]
  refine Glaze.Runs.bind (opened_runs hw h sid listed openings hl) ?_
  rintro r (e | ⟨ys, m⟩) - p
  · cases (show r = _ from p); simp only [branch_err, bind_tc_ok, residual_err]; exact Glaze.Runs.ok rfl
  dsimp only at p ⊢
  by_cases c0 : m = []
  swap
  · rw [if_neg c0] at p ⊢; rw [p]; simp only [branch_err, bind_tc_ok, residual_err]; exact Glaze.Runs.ok rfl
  rw [if_pos c0] at p ⊢
  obtain ⟨sums, im, rfl, ly, q1, q2, q3⟩ := p
  simp only [branch_ok, bind_tc_ok]
  refine Glaze.Runs.step ?_; step as ⟨r, er⟩
  obtain rfl : r = s.c.first := er.trans r0
  have li : im.deref.length = s.c.N := by rw [Slice.length, deref_val, q2, ly]
  have hi (j) (hj : j < im.deref.length) : Has (im.deref.val[j]!).val s.c.par.k ys[j]!.2 := by rw [deref_val]; exact q3 j (by omega)
  have eT : s.c.first.t.val = s.c.T := rfl
  refine Glaze.Runs.step (spec_mono (aligned_spec im.deref s.c.first.t _ (fun j => ys[j]!.2) (by omega) hi) fun b hb => ?_)
  rw [li, eT] at hb
  by_cases c1 : b = true
  swap
  · rw [if_neg c1, if_neg fun g : Fine s ys => c1 (hb.2 g.1)]; exact Glaze.Runs.ok rfl
  rw [if_pos c1]
  refine Glaze.Runs.step (spec_mono (through_spec im.deref s.c.first.t 0#u32 _ (fun j => ys[j]!.2) (by omega) (by simp) hi) fun t ht => ?_)
  rw [eT, show ((0#u32).val : Fq) = 0 from Nat.cast_zero] at ht
  have ce : x.class.centre.isSome ↔ s.c.Recentred := by
    have := congrArg Option.isSome h.cls.centre
    by_cases g : s.c.Recentred
    · rw [if_pos g, Option.isSome_map] at this; exact iff_of_true this g
    · rw [if_neg g, Option.isSome_map] at this; exact iff_of_false (by rw [this]; simp) g
  simp only [core.option.Option.is_some, lift, bind_tc_ok]
  by_cases c2 : s.c.Recentred
  · have ec : s.c.centred = s.c.polys := if_pos c2
    rw [if_pos (ce.2 c2)]
    refine Glaze.Runs.step (spec_mono (long_spec sums.deref (by rw [deref_val]; exact q1)) fun l hl => ?_)
    by_cases c3 : l = true
    · obtain ⟨e, he, g⟩ := hl.1 c3
      rw [if_pos c3, if_neg fun k : Fine s ys => (k.2 e he).not_ge g]; exact Glaze.Runs.ok rfl
    rw [if_neg c3, if_pos (show Fine s ys from ⟨hb.1 c1, fun e he => lt_of_not_ge fun g => c3 (hl.2 ⟨e, he, g⟩)⟩)]
    refine Glaze.Runs.some ?_
    step with image_spec hw h rho sums.deref (by rw [deref_val, ← ec]; exact q1) as ⟨less, hs⟩
    have lt : t.len.val = s.c.par.k := by simp [ht.1]
    unfold run.record_loop
    refine spec_bind (rows_loop (· - ·) _ Mldsa.sub_assign_spec _ id less.val t t.len (lt ▸ ht) (lt ▸ hs)
      (fun _ _ _ _ e => by simp only [run.record_loop.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref])
      fun _ _ _ e => by simp only [run.record_loop.body, e, bind_tc_ok, uncurry_apply_pair, id]) ?_
    rintro v ⟨_, rfl, hv⟩
    refine spec_mono (written hw h sid salt rho listed sums.deref v.deref (by rw [deref_val]; exact q1) (by rw [deref_val, ← lt]; exact hv)) ?_
    rintro _ ⟨o, rfl, ho⟩
    exact ho.trans (by simp only [formed, if_pos c2])
  · have ec : s.c.centred = 0 := if_neg c2
    rw [if_neg (mt ce.1 c2), if_pos (show Fine s ys from ⟨hb.1 c1, fun e he => by omega⟩)]
    refine spec_mono (written hw h sid salt rho listed sums.deref t.deref (by rw [deref_val]; exact q1) (by rw [deref_val]; exact ht)) ?_
    rintro _ ⟨o, rfl, ho⟩
    exact ho.trans (by simp only [formed, if_neg c2, sub_zero])
omit hw
theorem Cer.pair_key_spec {x r} (h : Fixed x r) (hr : strs x.roots.val.val = r.k.others.map r.pairRoot) (kid : Digest) (a : Usize) (ha : a.val < r.k.c.N - 1) :
    x.pair_key kid a ⦃ y => bytes y.val.val = hashed "glaze/key-pair" (bytes kid.val ++ le 8 (word {r.k.i, other r.k.i a.val}) ++ r.pairRoot (other r.k.i a.val)) 32 ⦄ := by
  have N : r.k.c.N ≤ 25 := h.setup.2 ▸ h.setup.1.cls.facts.sizes.2.2.1
  have hi := h.i
  rw [others_eq N hi.2, List.map_map] at hr
  have lr : x.roots.val.val.length = r.k.c.N - 1 := by simpa [strs] using congrArg List.length hr
  have pw : 2 ^ a.val < 2 ^ (r.k.c.N - 1) := Nat.pow_lt_pow_right (by norm_num) ha
  unfold run.KeyGen.pair_key
  have a32 : a.val < 32 := by omega
  refine spec_bind (U32.ShiftLeft_spec 1#u32 a a32) fun i ⟨ei, _⟩ => ?_
  have p24 : 2 ^ a.val < 2 ^ 24 := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have ei : i.val = 2 ^ a.val := by rw [ei, Nat.shiftLeft_eq]; simp [U32.size, U32.numBits]; omega
  step with with_spec x.i i (by omega) (by omega) as ⟨w, ew⟩
  step with named_spec w as ⟨n, en⟩
  simp only [lift, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
  step with Pingo.Sto.uget x.roots.val a (by omega) as ⟨t, et⟩
  refine spec_bind (hash_spec "glaze/key-pair" _ (labels _ (by decide)) _) fun y hy => spec_mono (secret_spec hy _) fun z hz => ?_
  have e1 : bytes t.val = r.pairRoot (other r.k.i a.val) := by
    have := congrArg (·[a.val]?) hr
    simp only [strs, List.getElem?_map, List.getElem?_range ha, List.getElem?_eq_getElem (show a.val < x.roots.val.val.length by omega), Option.map_some,
      Option.some.injEq, Function.comp] at this
    rw [et, list_at _ _ (by omega), this]
  rw [hz, ← (grp_pair N hi.2 ha).1, (grp_facts N hi.2 pw).1]
  simp [en, ew, ei, hi.1, e1]
theorem Cer.lengths {x r} (h : Fixed x r) : r.k.seeds.length ≤ 2 ^ 25 ∧ r.entries.length ≤ 2 ^ 40 := by
  have F : Facts r.k.c := h.setup.2 ▸ h.setup.1.cls.facts
  have f := centred_le F
  have m : 1 ≤ r.k.c.m := Nat.le_add_left ..
  constructor
  · rw [Held.seeds, flat_length _ 32 _ h.lengths, held_eq F.sizes.2.2.1 h.i.2 m, List.length_map, Held.level, lex_length]
    have := F.counts.1 (r.k.c.m - 1) (by omega)
    omega
  · unfold Run.entries
    split
    · rw [Held.drawn, Pingo.Kg.hashed_length]; norm_num
    · rw [flat_length _ (1472 * r.k.c.polys) _ fun _ _ => by rw [List.length_append, pack_length, pack_length]; omega]
      have := (List.length_filter_le (·.testBit r.k.i) r.k.c.sets).trans F.counts.2.2.1
      calc _ ≤ 1472 * 15 * 2 ^ 25 := Nat.mul_le_mul (by omega) this
        _ ≤ _ := by norm_num
include hw
theorem certify_does {C} (hC : Obeys C) {x r} (h : Stands x r) (h4 : r.round = 4) (msg : Slice U8) : Does (x.certify msg) (r.certify C) (bytes msg.val)
    fun a y => ∃ record stored sig, a = .Certify record stored sig ∧ text record = y.1 ∧ text stored.val = y.2.1 ∧ text sig = y.2.2 := by
  obtain ⟨k1, k2, k3, k4⟩ := h.known (by omega)
  obtain ⟨t1, t2, -, -, -, t3, t4⟩ := h.tossed (by omega)
  obtain ⟨hs, ec⟩ := h.setup
  have F := hs.cls.facts
  have f := centred_le F; have N := F.sizes.2.2.1; have mx := Pingo.Words64.max hw
  obtain ⟨b1, b2⟩ := lengths h.toFixed
  have hi := h.i
  have op : r.s.opening = 736 * (r.s.c.centred + r.s.c.par.k) + 32 := rfl
  have rc := record_does hw hs x.sid x.salt x.rho x.listed.deref msg (by rw [Slice.length, deref_val, ← bytes_length, ← text, k1, k2, ec])
  rw [deref_val, ← text, k1, k3, t1, t2] at rc
  unfold Does run.KeyGen.certify Run.certify
  rw [run_bind]
  refine Glaze.Runs.bind rc ?_
  rintro (o | e) (e' | ⟨y, m⟩) hy p
  · exact p.elim
  rotate_left
  · cases (show e = e' from p); simp only [branch_err, bind_tc_ok, residual_err]; exact Glaze.Runs.ok rfl
  · exact p.elim
  obtain rfl : text o = y := p
  have lo : o.val.length = 256 + r.s.opening := by
    rw [← bytes_length]; exact (record_ok hy ⟨by rw [← k3]; simp, by rw [← t2]; simp, by rw [← t1]; simp⟩).2
  simp only [branch_ok, bind_tc_ok, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
    zeroize.Zeroizing.new, Pingo.Nm.full_index, uncurry_apply_pair, glaze.list.List.impl.sets, core.slice.Slice.is_empty]
  refine Glaze.Runs.step (spec_mono hs.cls.n fun n en => ?_)
  rw [← ec] at en N
  have lr : x.roots.val.val.length = r.k.c.N - 1 := by
    have := congrArg List.length k4
    rw [others_eq N hi.2] at this; simpa [strs] using this
  have wt : x.waiting ⦃ z => bytes z.val.val = bytes x.guard.val.val ⦄ := by
    unfold run.KeyGen.waiting core.slice.SliceArray.as_flattened
    simp only [lift, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    rw [dif_pos (by rw [deref_val, List.length_flatMap]; simp; omega), bind_tc_ok]
    refine spec_bind (hash_spec "glaze/key-guard" _ (labels _ (by decide)) _) fun y hy => spec_mono (secret_spec hy _) fun z hz => ?_
    rw [hz, t4, ← k4, ← t3]
    simp [text, strs, bytes, List.flatMap, List.map_flatten, Function.comp_def]
  refine Glaze.Runs.step (spec_mono wt fun z hz => ?_)
  refine Glaze.Runs.step (spec_mono (same_spec _ _ (by simp)) fun b hb => ?_)
  rw [if_pos (hb.2 (by simpa using hz))]
  refine Glaze.Runs.step (spec_mono (kid_spec _) fun kid ek => ?_)
  rw [deref_val, ← text] at ek
  have es : x.s.class.list.sets.deref.length = 0 ↔ r.k.c.sets = [] := by
    rw [ec, ← hs.cls.names.2, Slice.length, deref_val]; simp [nats]
  have sd := h.seeds
  rw [h4] at sd
  have ls : x.seeds.val.val.length ≤ 2 ^ 25 := by rw [← bytes_length, ← text, sd]; split; exacts [b1, Nat.zero_le _]
  have lt : x.entries.val.val.length ≤ 2 ^ 40 := by rw [← bytes_length, ← text, t3]; exact b2
  have : (if decide (x.s.class.list.sets.deref.length = 0) = true then ok x.seeds.val.len else ok 0#usize) ⦃ c => c.val = x.seeds.val.val.length ⦄ := by
    split
    · exact (spec_ok _).2 (by simp)
    · rename_i g
      refine (spec_ok _).2 ?_
      rw [← bytes_length, ← text, sd, if_neg (by rintro (k | k); exacts [by omega, g (decide_eq_true (es.2 k))])]; rfl
  refine Glaze.Runs.step (spec_mono this fun c ec' => ?_)
  iterate 5 refine Glaze.Runs.step ?_; step
  refine Glaze.Runs.step (spec_mono (space_spec _ _) ?_)
  rintro _ ⟨v0, rfl, e0⟩
  simp only [branch_ok, bind_tc_ok]
  refine Glaze.Runs.step (spec_mono (number_spec _) fun a ea => ?_)
  refine Glaze.Runs.step ?_; step as ⟨v1, e1⟩
  have l1 : v1.val.length + o.deref.val.length = 2 + o.val.length := by simp [e1, e0]
  refine Glaze.Runs.step ?_; step as ⟨v2, e2⟩
  refine Glaze.Runs.step ?_; step as ⟨n1, en1⟩
  let key (p : ℕ) := hashed "glaze/key-pair" (bytes kid.val ++ le 8 (word {r.k.i, other r.k.i p}) ++ r.pairRoot (other r.k.i p)) 32
  have lk (n : ℕ) : ((range n).flatMap key).length = 32 * n := by
    rw [flat_length _ 32 _ fun _ _ => Pingo.Kg.hashed_length .., List.length_range]
  have l2 : v2.val.length = 2 + o.val.length := by simp [e2, e1, e0]
  have lp : run.KeyGen.certify_loop ⟨0#usize, n1⟩ x.s.class.list x.s.class.rows x.s.class.sizes x.s.class.levels x.s.class.centre x.s.did x.s.few x.s.proof
      x.s.keys x.i x.round x.kem x.run x.signer x.held x.seeds x.sent x.roots x.own x.listed x.sid x.salt x.rho x.expected x.entries x.opening x.guard kid ⟨v2⟩
      ⦃ z => text z.val = text v2 ++ (range n1.val).flatMap key ⦄ := by
    unfold run.KeyGen.certify_loop
    refine index_loop _ (fun n (z : Z (Vec U8)) => text z.val = text v2 ++ (range n).flatMap key) _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro p it it' z hp e g
      simp only [run.KeyGen.certify_loop.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, Pingo.Nm.full_index]
      refine spec_bind (pair_key_spec h.toFixed k4 kid p (by omega)) fun y hy => ?_
      have : z.val.val.length = 2 + o.val.length + 32 * p.val := by rw [← bytes_length, ← text, g, List.length_append, lk, text, bytes_length, l2]
      refine spec_bind (app hw _ _ (by simp; omega)) fun w ew => (spec_ok _).2 ?_
      exact ⟨_, rfl, by rw [text, ew, bytes_append, ← text, g, List.range_succ, List.flatMap_append]; simp [hy, key]⟩
    · rintro it it' z e g
      simp only [run.KeyGen.certify_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, g⟩
  refine Glaze.Runs.step (spec_mono lp fun z ez => ?_)
  have lz : z.val.val.length = 2 + o.val.length + 32 * n1.val := by rw [← bytes_length, ← text, ez, List.length_append, lk, text, bytes_length, l2]
  refine Glaze.Runs.step ?_; step as ⟨s7, e7, _⟩
  have e7 : s7.val = x.seeds.val.val := by rw [e7, ec']; simp [List.slice]
  refine Glaze.Runs.step (spec_mono (app hw _ _ (by rw [e7]; omega)) fun v3 e3 => ?_)
  have l3 : v3.val.length = z.val.val.length + x.seeds.val.val.length := by rw [e3, e7, List.length_append]
  refine Glaze.Runs.step (spec_mono (app hw _ _ (by rw [deref_val]; omega)) fun v4 e4 => ?_)
  have bd : text v4 = two r.k.i ++ text o ++ r.body (kidOf (text o)) := by
    rw [text, e4, e3, e7, bytes_append, bytes_append, ← text, ez, deref_val, ← text, ← text, sd, t3, text, e2, e1, e0, Run.body, Run.entries,
      others_eq N hi.2, List.flatMap_map, en1, en, ← ek]
    by_cases g : r.k.c.sets = [] <;> simp [g, bytes_append, ea, hi.1, text, key]
  have l4 : v4.val.length = v3.val.length + x.entries.val.val.length := by rw [e4, List.length_append, deref_val]
  refine Glaze.Runs.step ?_; step as ⟨i8, e8⟩
  refine Glaze.Runs.step ?_; step as ⟨s9, e9, _⟩
  have e9 : bytes s9.val = r.body (kidOf (text o)) := by
    rw [e9, bytes_drop, ← text, bd, List.drop_left' (by simp [e8, two, text])]
  refine Glaze.Runs.step (spec_mono (tag_spec _ _ _) fun tag et => ?_)
  refine Glaze.Runs.step (spec_mono (app hw _ _ (by simp; omega)) fun v5 e5 => ?_)
  refine Glaze.Runs.step (spec_mono (certifies_spec _ _) fun tx ex => ?_)
  refine Glaze.Runs.step ?_; step as ⟨a5, ea5⟩
  refine Glaze.Runs.step ?_; step as ⟨a7, ea7⟩
  have sg := h.signer
  obtain ⟨s0, s1, es⟩ : ∃ a b, x.signer.val.val = [a, b] := List.length_eq_two.1 (by simp)
  simp only [es, strs, List.map_cons, List.map_nil, List.cons.injEq, and_true] at sg
  refine Glaze.Runs.step (spec_mono (hC.sign a5 store.CONTEXT tx.deref a7) fun sig hsig => ?_)
  rw [context_eq, deref_val, ← text, ex, ek, hi.1, show a5 = s0 by simp [ea5, es], show a7 = s1 by simp [ea7, es], sg.1, sg.2] at hsig
  rw [run_bind, run_orElse, Option.bind_eq_bind, Option.bind_some, ← hsig]
  rcases sig with _ | sig
  · simp only [core.option.Option.ok_or, branch_err, bind_tc_ok, residual_err]; exact Glaze.Runs.ok rfl
  simp only [core.option.Option.ok_or, branch_ok, bind_tc_ok]
  refine Glaze.Runs.ok ⟨_, _, _, rfl, rfl, ?_, rfl⟩
  show text v5 = _
  rw [text, e5, bytes_append, ← text, bd]
  simp [et, ek, e9, hi.1]

end Refine.GlazeKeygen
