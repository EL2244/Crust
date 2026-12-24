import Refine.GlazeKeygen.Proof.Begin.Short
/-! # Round 1 -/
noncomputable section
namespace Refine.GlazeKeygen
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_keygen ControlFlow
open Common (Bytes Fq q)
open Refine.Mldsa (Gives read)
open Refine.Glaze (Runs Words64 Flow Ints Vec ip strs text keyOf setting label cshake two IsListed)
open Refine.Pingo (P Crypto Obeys Res lex hashed slice Doing Reading Left run_bind run_need run_orElse run_pure run_done branch_ok branch_err residual_err)
open Refine.Pingo.Kg (Hx Has links padded take_at cut_slice nats_get hashed_length finish_spec digest32_spec digest64_spec)
open pingo (Abort)
open List (range)

theorem take_next (l : List ℕ) (n : ℕ) (h : n < l.length) : l.take (n + 1) = l.take n ++ [l[n]!] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, getElem!_pos l n h]; rfl
theorem holds_bit (x : U32) (p : Usize) (hp : p.val < 32) : x >>> p ⦃ y => (y &&& 1#u32 = 1#u32 ↔ x.val.testBit p.val) ⦄ := by
  step as ⟨y, hy⟩
  rw [UScalar.eq_equiv, UScalar.val_and, hy]
  simp [Nat.testBit, Nat.and_one_is_mod, Nat.one_and_eq_mod_two]
/-- The seeds that the party deals and j holds, by places. -/
theorem plain_eq (k : Held) (j : ℕ) : ((k.places k.i).filter fun x => k.held[x]!.testBit j).flatMap (fun x => k.seed k.held[x]!) =
    (k.held.filter fun H => k.c.dealer H = k.i ∧ H.testBit j).flatMap k.seed := by
  have : (k.held.filter fun H => k.c.dealer H = k.i ∧ H.testBit j) = ((k.places k.i).map (k.held[·]!)).filter (·.testBit j) := by
    rw [places_map, List.filter_filter]; congr 1; funext H; simp [Bool.and_comm]
  rw [this, List.filter_map, List.flatMap_map]; rfl

variable [pingo.Keys] (hw : Words64)
include hw
theorem holdings_spec {k : Held} (F : Facts k.c) (hi : k.i < k.c.N) (n m i : Usize) (hn : n.val = k.c.N) (hm : m.val = k.c.m) (e : i.val = k.i) :
    run.holdings n m i ⦃ r => ∃ v, r = .Ok v ∧ v.val.map (fun y => (y.1.val, y.2.val)) = k.held.map fun H => (H, k.c.dealer H) ⦄ := by
  have S := F.sizes; have M : k.c.m = k.c.N - k.c.T + 1 := rfl; have L := held_few F hi; have := usize_big
  have eh := held_eq S.2.2.1 hi (show 1 ≤ k.c.m by omega)
  unfold run.holdings
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step with choose_spec a b (by omega) (by omega) as ⟨c, _⟩
  refine spec_bind (space_spec (U32 × U8) c) ?_
  rintro _ ⟨v, rfl, hv⟩
  simp only [branch_ok, bind_tc_ok]
  step as ⟨a', ha'⟩
  step as ⟨b', hb'⟩
  step with subsets_spec hw a' b' (by omega) (by omega) as ⟨o, ho⟩
  have eo : nats o.val = k.level (k.c.m - 1) := by rw [ho, Held.level]; congr <;> omega
  have lo : o.val.length = k.held.length := by rw [eh, List.length_map, ← eo]; simp [nats]
  have : run.holdings_loop ⟨0#usize, o.len⟩ n i v o ⦃ z => z.val.map (fun y => (y.1.val, y.2.val)) = k.held.map fun H => (H, k.c.dealer H) ⦄ := by
    unfold run.holdings_loop
    refine index_loop _ (fun t (z : Vec (U32 × U8)) => z.val.map (fun y => (y.1.val, y.2.val)) = (k.held.take t).map fun H => (H, k.c.dealer H)) _ _ _ _
      (by simp) (by simp [hv]) ?_ ?_
    · rintro t it it' z ht e' q
      have ht : t.val < o.val.length := by simpa using ht
      have lz : z.val.length ≤ 2 ^ 20 := by have := congrArg List.length q; simp at this; omega
      simp only [run.holdings_loop.body, e', bind_tc_ok, uncurry_apply_pair, lift]
      step as ⟨w, ew⟩
      have mw : w.val ∈ k.level (k.c.m - 1) := by rw [← eo, ew]; exact List.mem_map_of_mem (List.getElem_mem _)
      have bw : w.val < 2 ^ 24 := ((mem_lex_range (by omega)).1 mw).1.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      step with with_spec i w (by omega) bw as ⟨H, eH⟩
      have gH : H.val = k.held[t.val]! := by
        rw [eH, eh, getElem!_pos _ t.val (by rw [← eh]; omega), List.getElem_map, e, ew, nats_get eo, getElem!_pos]
      have mH : H.val ∈ k.c.ordered := List.mem_of_mem_filter (gH ▸ Pingo.Sto.bang_mem (by omega) : H.val ∈ k.held)
      step with dealer_spec S.2.2.1 (by omega) n hn H mH as ⟨d, ed⟩
      have := (dealer_mem S.2.2.1 (by omega) mH).1
      step as ⟨z', hz⟩
      refine ⟨_, rfl, ?_⟩
      rw [hz, take_next _ _ (by omega), List.map_append, List.map_append, q, ← gH]
      simp only [List.map_cons, List.map_nil, UScalar.cast_val_eq, ← ed]
      rw [Nat.mod_eq_of_lt (show d.val < 2 ^ UScalarTy.U8.numBits from show d.val < 2 ^ 8 by omega)]
    · rintro it it' z e' q
      simp only [run.holdings_loop.body, e', bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp [lo])] at q⟩
  step with this as ⟨z, hz⟩
  exact ⟨_, rfl, hz⟩
variable {x : run.KeyGen} {r : Run}
theorem own_seeds (h : Fixed x r) (hr : bytes x.run.val.val = r.run) (h0 : x.seeds.val.val = .replicate (32 * r.k.held.length) 0#u8) (dealt : Vec Usize)
    (hd : nats dealt.val = r.k.places r.k.i) :
    run.KeyGen.begin_loop0 ⟨0#usize, dealt.len⟩ x.i x.s.class x.s.did x.s.few x.s.proof x.s.keys x.kem x.run x.signer x.held x.seeds x.sent x.roots x.own
      x.listed x.sid x.salt x.rho x.expected x.entries x.opening x.guard dealt ⦃ z => z.val.val.length = 32 * r.k.held.length ∧ ∀ m < r.k.held.length,
      slice (bytes z.val.val) 32 m = if r.k.c.dealer r.k.held[m]! = r.k.i then r.draw 1 m 32 else .replicate 32 0 ⦄ := by
  have L := held_few (h.setup.2 ▸ h.setup.1.cls.facts) h.i.2; have := usize_big
  have ld : dealt.val.length = (r.k.places r.k.i).length := by simpa [nats] using congrArg List.length hd
  unfold run.KeyGen.begin_loop0
  refine index_loop _ (fun n (z : Z (Vec U8)) => z.val.val.length = 32 * r.k.held.length ∧ ∀ m < r.k.held.length,
    slice (bytes z.val.val) 32 m = if m ∈ (r.k.places r.k.i).take n then r.draw 1 m 32 else .replicate 32 0) _ _ _ _ (by simp)
    ⟨by simp [h0], fun m hm => by
      rw [h0, if_neg (by simp)]; simp only [slice, bytes, List.map_replicate, List.drop_replicate, List.take_replicate]
      rw [show min 32 (32 * r.k.held.length - 32 * m) = 32 by omega]; rfl⟩ ?_ ?_
  · rintro n it it' z hn e ⟨q1, q2⟩
    have hn : n.val < dealt.val.length := by simpa using hn
    simp only [run.KeyGen.begin_loop0.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, Pingo.Nm.full_index]
    step as ⟨p, hp⟩
    step as ⟨p', hp'⟩
    obtain rfl : p = p' := hp.trans hp'.symm
    have ep : p.val = (r.k.places r.k.i)[n.val]! := by rw [hp, nats_get hd]
    have lp := (mem_places.1 (ep ▸ Pingo.Sto.bang_mem (by omega) : p.val ∈ r.k.places r.k.i)).1
    refine spec_bind (draw_is 32#usize _ r hr 1#u8 p) fun w ew => ?_
    step as ⟨a, ha⟩
    step as ⟨a', ha'⟩
    step as ⟨b, hb⟩
    step as ⟨t, back, t1, t2, t3⟩
    step as ⟨u, hu⟩
    refine ⟨_, rfl, by simp [t3, q1], fun m hm => ?_⟩
    simp only [t3, hu, to_slice_val, show ∀ l, (z.val.setSlice! a.val l).val = z.val.val.setSlice! a.val l from fun _ => by simp [alloc.vec.Vec.setSlice!]; rfl]
    rw [ha, block_set _ _ _ _ (by simp) (by omega), take_next _ _ (by omega), ← ep, q2 m hm, ew]
    by_cases g : m = p.val
    · simp [g]
    · simp [g]
  · rintro it it' z e ⟨q1, q2⟩
    simp only [run.KeyGen.begin_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, q1, fun m hm => ?_⟩
    rw [q2 m hm, List.take_of_length_le (by simp [ld])]
    exact if_congr (by simp [-List.getElem!_eq_getElem?_getD, mem_places, hm]) rfl rfl
theorem seal_loop (h : Fixed x r) (hs : text x.seeds.val = r.k.seeds) (j : Usize) (hj : j.val < 32) (dealt : Slice Usize) (hd : nats dealt.val = r.k.places r.k.i)
    (out : Vec U8) (ho : out.length < 2 ^ 40) (pad f) (hp : Gives pad f 0) (s) :
    run.KeyGen.seal_loop ⟨0#usize, dealt.len⟩ x.held x.seeds j dealt out pad s ⦃ o =>
      bytes o.val = bytes out.val ++ padded f ((r.k.held.filter fun H => r.k.c.dealer H = r.k.i ∧ H.testBit j.val).flatMap r.k.seed) ∧
      o.length ≤ out.length + 2 ^ 30 ⦄ := by
  have L := held_few (h.setup.2 ▸ h.setup.1.cls.facts) h.i.2; have := Pingo.Words64.max hw
  have ld : dealt.val.length = (r.k.places r.k.i).length := by simpa [nats] using congrArg List.length hd
  have lp : (r.k.places r.k.i).length ≤ r.k.held.length := (List.length_filter_le ..).trans (by simp)
  obtain ⟨l1, g1⟩ := held_at h.held
  have l3 : x.seeds.val.val.length = 32 * r.k.held.length := by rw [← bytes_length, ← text, hs, Held.seeds, Pingo.Kg.flat_length _ _ h.lengths]
  let pl (n : ℕ) := (((r.k.places r.k.i).take n).filter fun y => r.k.held[y]!.testBit j.val).flatMap fun y => r.k.seed r.k.held[y]!
  unfold run.KeyGen.seal_loop
  refine index_loop _ (fun n (y : Vec U8 × mldsa.keccak.Stream × Std.Array U8 32#usize) => bytes y.1.val = bytes out.val ++ padded f (pl n) ∧
    Gives y.2.1 f (pl n).length ∧ (pl n).length ≤ 32 * n) _ _ _ _ (by simp) ⟨by simp [pl, padded, Pingo.xor], by simpa [pl] using hp, by simp [pl]⟩ ?_ ?_
  · rintro n it it' ⟨o, p, z⟩ hn e ⟨q1, q2, q3⟩
    have hn : n.val < dealt.val.length := by simpa using hn
    simp only [run.KeyGen.seal_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, Array.to_slice_mut]
    step as ⟨y, hy⟩
    have ey : y.val = (r.k.places r.k.i)[n.val]! := by rw [hy, nats_get hd]
    have ly := (mem_places.1 (ey ▸ Pingo.Sto.bang_mem (by omega) : y.val ∈ r.k.places r.k.i)).1
    have nx : pl (n.val + 1) = pl n.val ++ if r.k.held[y.val]!.testBit j.val then r.k.seed r.k.held[y.val]! else [] := by
      simp only [pl]; rw [take_next _ _ (by omega), ← ey, List.filter_append, List.flatMap_append]
      split <;> rename_i c <;> simp [-List.getElem!_eq_getElem?_getD, c]
    step as ⟨H, d, hH⟩
    have eH : H.val = r.k.held[y.val]! := by rw [← (g1 _ (by omega)).1, ← hH]
    step with holds_bit H j hj as ⟨b, hb⟩
    rw [eH] at hb
    split
    swap
    · rename_i c
      exact (spec_ok _).2 ⟨_, rfl, by rw [nx, if_neg (mt hb.2 c), List.append_nil]; exact ⟨q1, q2, by omega⟩⟩
    rename_i c
    rw [if_pos (hb.1 c)] at nx
    have ls := h.lengths _ (Pingo.Sto.bang_mem ly)
    step as ⟨a, ha⟩
    step as ⟨a', ha'⟩
    step as ⟨a'', ha''⟩
    step as ⟨t, ht, lt⟩
    have et : bytes t.val = r.k.seed r.k.held[y.val]! := by
      rw [ht, cut_slice _ 32 y.val _ _ ha (by omega), ← text, hs, Held.seeds, seed_at _ _ h.lengths _ ly]
    step with cover_spec q2 t z.to_slice (by rw [Slice.length, ← bytes_length, et, ls]) (by simp) as ⟨p', u, u1, u2, u3⟩
    have lo : o.val.length ≤ out.val.length + 32 * n.val := by
      have := congrArg List.length q1; simp [Pingo.Kg.padded_length] at this q3; omega
    refine spec_bind (extend_spec _ _ (by simp at ho ⊢; omega)) fun o' ho' => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [nx, padded_join, List.length_append, ls, ho', bytes_append, q1, to_slice_val, Pingo.back_val _ _ (by simpa using u1), u2, et, List.append_assoc]
    exact ⟨rfl, u3, by omega⟩
  · rintro it it' ⟨o, p, z⟩ e ⟨q, -, q3⟩
    simp only [run.KeyGen.seal_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, by rw [q]; simp only [pl]; rw [List.take_of_length_le (by simp [ld]), plain_eq], ?_⟩
    have e := congrArg List.length q
    simp [Pingo.Kg.padded_length] at e q3 ⊢; omega
variable {C} (hC : Obeys C)
include hC
def parcelOf (C : Crypto) (r : Run) (j : ℕ) : P ((Bytes × Bytes) × Bytes) := do
  let l ← Pingo.orElse .Refused (C.encaps (r.s.kem j) (r.draw 2 j 32))
  let x := Run.keyed r.s.did r.k.i j r.own l
  let plain := (r.k.held.filter fun H => r.k.c.dealer H = r.k.i ∧ H.testBit j).flatMap r.k.seed
  let sealed := Pingo.xor plain (hashed "glaze/key-pad" x plain.length)
  pure (l, l.1 ++ sealed ++ hashed "glaze/key-tag" (x ++ sealed) 32)
theorem seal_runs (h : Fixed x r) (hr : bytes x.run.val.val = r.run) (hs : text x.seeds.val = r.k.seeds) (ho : bytes x.own.val = r.own) (j : Usize)
    (hj : j.val < r.k.c.N) (dealt : Slice Usize) (hd : nats dealt.val = r.k.places r.k.i) (out : Vec U8) (lo : out.length < 2 ^ 39) (m : Bytes) :
    Runs (x.seal j dealt out) (parcelOf C r j.val m).run fun a y => Res (fun u v => links [u] = [v.1.1] ∧ v.2 = m ∧
      bytes a.2.val = bytes out.val ++ v.1.2 ∧ a.2.length ≤ out.length + 2 ^ 31) a.1 y := by
  have S := (h.setup.2 ▸ h.setup.1.cls.facts : Facts r.k.c).sizes; have := Pingo.Words64.max hw
  unfold run.KeyGen.seal
  simp only [bind_tc_ok, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
  refine Runs.step (spec_mono (h.setup.1.kem j (h.setup.2 ▸ hj)) fun ek e4 => ?_)
  refine Runs.step (spec_mono (draw_is 32#usize x r hr 2#u8 j) fun z hz => ?_)
  refine Runs.step (spec_mono (hC.encaps ek z.val) fun o ⟨e5, lr⟩ => ?_)
  rw [e4, hz] at e5
  simp only [parcelOf, run_bind, run_orElse, Option.bind_eq_bind, Option.bind_some]
  rw [show C.encaps (r.s.kem j.val) (r.draw 2 j.val 32) = _ from e5.symm]
  rcases o with _ | ⟨ct, ss⟩
  · simp only [core.option.Option.ok_or, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  have lc := lr _ rfl
  simp only [core.option.Option.ok_or, branch_ok, bind_tc_ok, Option.map_some, Option.elim, run_pure]
  refine Runs.some ?_
  refine spec_bind (keyed_spec "glaze/key-pad" _ (labels _ (by decide)) _ _ r.k.i j.val (by simp [nats, h.i.1]) ..) fun y hy => ?_
  step with finish_spec hy as ⟨pad, hp⟩
  refine spec_bind (extend_spec _ _ (by simp at lc lo ⊢; omega)) fun o1 h1 => ?_
  have l1 : o1.val.length = out.val.length + ct.val.length := by simp [h1]
  step with seal_loop hw h hs j (by omega) dealt hd o1 (by simp at lc lo ⊢; omega) pad _ hp as ⟨o2, h2, l2⟩
  refine spec_bind (keyed_spec "glaze/key-tag" _ (labels _ (by decide)) _ _ r.k.i j.val (by simp [nats, h.i.1]) ..) fun x1 hx1 => ?_
  have l3 : o1.val.length ≤ o2.val.length := by simpa using (congrArg List.length h2).ge.trans' (by simp)
  step as ⟨t, ht, _⟩
  step with Pingo.Kg.with_spec hx1 t as ⟨x2, hx2⟩
  step with digest32_spec hx2 as ⟨d, hd'⟩
  refine spec_bind (extend_spec _ _ (by simp at lc lo l2 ⊢; omega)) fun o3 h3 => ?_
  rw [ht, bytes_drop, h2, List.drop_left' (by simp)] at hd'
  simp only [to_slice_val, deref_val, h.setup.1.did, ho] at hd' h2 h1
  refine (spec_ok _).2 ⟨rfl, rfl, ?_, by simp [h3] at lc lo l2 ⊢; omega⟩
  rw [h3, bytes_append, h2, h1, bytes_append, to_slice_val, hd']
  simp [padded, hashed]
theorem parcels (h : Fixed x r) (hr : bytes x.run.val.val = r.run) (hs : text x.seeds.val = r.k.seeds) (ho : bytes x.own.val = r.own) (h0 : x.sent.val = [])
    (dealt : Vec Usize) (hd : nats dealt.val = r.k.places r.k.i) (out : Vec U8) (lo : out.length = 64) (n : Usize) (hn : n.val = r.k.c.N - 1) (m : Bytes) :
    Runs (run.KeyGen.begin_loop1 ⟨0#usize, n⟩ x.i x.s.class x.s.did x.s.few x.s.proof x.s.keys x.kem x.run x.signer x.held x.seeds x.sent x.roots x.own
      x.listed x.sid x.salt x.rho x.expected x.entries x.opening x.guard dealt out)
      (r.k.others.mapM (parcelOf C r) m).run (Res fun a y => (∃ v, a.1 = { x with round := 1#u8, sent := v } ∧ links v.val = y.1.map (·.1)) ∧
        y.1.length = r.k.c.N - 1 ∧ bytes a.2.val = bytes out.val ++ y.1.flatMap (·.2)) := by
  have F : Facts r.k.c := h.setup.2 ▸ h.setup.1.cls.facts
  have S := F.sizes; have := Pingo.Words64.max hw
  unfold run.KeyGen.begin_loop1
  rw [Pingo.Kg.mapM_range, others_count F h.i.2, ← hn]
  refine Pingo.mapM_loop _ _ (fun ys _ (y : Vec _ × Vec U8) => links y.1.val = ys.map (·.1) ∧ bytes y.2.val = bytes out.val ++ ys.flatMap (·.2) ∧
    y.2.length ≤ 64 + 2 ^ 31 * ys.length) _ n _ _ ⟨by simp [links, h0], by simp, by simp [lo]⟩ ?_ ?_
  · rintro a it it' ⟨v, o⟩ ys m ha e ly ⟨q1, q2, q3⟩
    simp only [run.KeyGen.begin_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    refine Runs.step (spec_mono (other_spec _ a (by omega)) fun j hj => ?_)
    rw [other_at F h.i.2 (by omega), ← h.i.1, ← show j.val = other x.i.val a.val from hj]
    have : 2 ^ 31 * ys.length ≤ 2 ^ 31 * 25 := Nat.mul_le_mul_left _ (by omega)
    have f : Fixed { x with round := 1#u8, sent := v } r := ⟨h.setup, h.i, h.signer, h.held, h.lengths⟩
    have := seal_runs hw hC f hr hs ho j (hj ▸ other_below (by omega)) dealt.deref (by rwa [deref_val]) o (by simp at q3 ⊢; omega) m
    rw [← Pingo.An.bind_some (parcelOf C r j.val m).run]
    refine Runs.bind this ?_
    rintro ⟨u | e', o'⟩ (e'' | ⟨y, m'⟩) - q
    · exact q.elim
    · obtain ⟨p1, rfl, p3, p4⟩ := q
      simp only [branch_ok, bind_tc_ok, uncurry_apply_pair]
      have lv : v.val.length = ys.length := by simpa [links] using congrArg List.length q1
      refine Runs.some ?_
      step as ⟨v', hv⟩
      refine ⟨_, rfl, ?_, by rw [p3, q2]; simp, by
        rw [List.length_append, List.length_singleton, Nat.mul_add, Nat.mul_one, ← Nat.add_assoc]; exact p4.trans (Nat.add_le_add_right q3 _)⟩
      rw [hv, List.map_append, ← q1, List.map_singleton, ← p1]; simp [links]
    · simp only [branch_err, bind_tc_ok, residual_err, uncurry_apply_pair]; exact Runs.ok ⟨_, rfl, q⟩
    · exact q.elim
  · rintro it it' ⟨v, o⟩ ys m e ly ⟨q1, q2, -⟩
    simp only [run.KeyGen.begin_loop1.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, ⟨_, rfl, q1⟩, ly, q2⟩
theorem start_does (seed) (i : Usize) (desc : Slice U8) (count : U32) (fresh) : Does (run.KeyGen.start seed i desc count fresh)
    (begin C (bytes seed.val) i.val (bytes desc.val) count.val (bytes fresh.val)) [] fun r y => Stands r.1 y.1 ∧ bytes r.2.val = y.2 := by
  unfold Does run.KeyGen.start begin
  rw [run_bind]
  refine Pingo.An.doing_bind (read_does hC hw desc) [] (fun st s h => ?_) fun e => by simp only [branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  have F := h.cls.facts
  have S := F.sizes; have := Pingo.Words64.max hw; have M : s.c.m = s.c.N - s.c.T + 1 := rfl
  simp only [branch_ok, bind_tc_ok]
  rw [run_bind, run_need, Option.bind_eq_bind, Option.bind_some]
  unfold run.KeyGen.begin
  simp only [bind_tc_ok, lift, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
    Pingo.Nm.full_index, ct.open, uncurry_apply_pair, pingo.ext.KEM]
  refine Runs.step (spec_mono h.cls.n fun n hn => ?_)
  refine Runs.step (spec_mono h.cls.m fun m hm => ?_)
  by_cases c1 : i.val < s.c.N
  swap
  · rw [if_pos (by scalar_tac)]; rw [if_neg (show ¬ Admits C s (bytes seed.val) i.val count.val (bytes fresh.val) from fun a => c1 a.1)]; exact Runs.ok rfl
  rw [if_neg (by scalar_tac)]
  refine Runs.step (spec_mono (h.both i c1) fun b hb => ?_)
  refine Runs.step (spec_mono (enrolled_spec hC seed b) fun v hv => ?_)
  rw [hb] at hv
  by_cases c2 : s.both i.val = enrolled C (bytes seed.val)
  swap
  · rw [if_neg (mt hv.1 c2)]; rw [if_neg (show ¬ Admits C s (bytes seed.val) i.val count.val (bytes fresh.val) from fun a => c2 a.2.1)]; exact Runs.ok rfl
  rw [if_pos (hv.2 c2)]
  refine Runs.step (spec_mono (same_spec _ _ (by simp)) fun b1 e1 => ?_)
  have z64 : bytes (Array.repeat 64#usize 0#u8).to_slice.val = .replicate 64 0 := by simp [bytes]; rfl
  rw [z64, to_slice_val] at e1
  by_cases c3 : b1 = true
  · rw [if_pos c3]; rw [if_neg (show ¬ Admits C s (bytes seed.val) i.val count.val (bytes fresh.val) from fun a => a.2.2.1 (e1.1 c3))]; exact Runs.ok rfl
  rw [if_neg c3]
  refine Runs.step (spec_mono (same_spec _ _ (by simp)) fun b2 e2 => ?_)
  rw [to_slice_val, to_slice_val] at e2
  by_cases c4 : b2 = true
  · rw [if_pos c4]; rw [if_neg (show ¬ Admits C s (bytes seed.val) i.val count.val (bytes fresh.val) from fun a => a.2.2.2.1 (e2.1 c4))]; exact Runs.ok rfl
  rw [if_neg c4]
  by_cases c5 : count = 0#u32
  · rw [if_pos c5]; rw [if_neg (show ¬ Admits C s (bytes seed.val) i.val count.val (bytes fresh.val) from fun a => by have := a.2.2.2.2.1; scalar_tac)]; exact Runs.ok rfl
  rw [if_neg c5]
  refine Runs.step (spec_mono (show run.RUNS ⦃ y => y.val = 2 ^ 20 ⦄ by unfold run.RUNS; step*) fun top et => ?_)
  by_cases c6 : count > top
  · rw [if_pos c6]; rw [if_neg (show ¬ Admits C s (bytes seed.val) i.val count.val (bytes fresh.val) from fun a => by have := a.2.2.2.2.2; scalar_tac)]; exact Runs.ok rfl
  rw [if_neg c6, if_pos (show Admits C s _ _ _ _ from ⟨c1, c2, mt e1.2 c3, mt e2.2 c4, by scalar_tac, by scalar_tac⟩)]
  dsimp only
  let r : Run := ⟨s, bytes seed.val, hashed "glaze/key-run" (bytes seed.val ++ s.did ++ two i.val ++ le 4 count.val ++ bytes fresh.val) 64, 1,
    ⟨s.c, [], [], i.val, fun _ => []⟩, [], [], [], [], []⟩
  have L : r.k.held.length ≤ 2 ^ 20 := held_few F c1
  refine Runs.step (spec_mono (holdings_spec hw (k := r.k) F c1 n m i hn hm rfl) ?_)
  rintro _ ⟨held, rfl, eh⟩
  have lh := (held_at eh).1
  simp only [branch_ok, bind_tc_ok]
  refine Runs.step ?_; step with number_spec i as ⟨w, ew⟩
  refine Runs.step (spec_mono (hash_spec "glaze/key-run" _ (labels _ (by decide)) _) fun y hy => ?_)
  refine Runs.step ?_; step with secret_spec hy 64#usize as ⟨z, hz⟩
  have ez : bytes z.val.val = r.run := by rw [hz]; simp [r, h.did, ew, u32_to_le]
  unfold store.kem_seed store.identity_seed
  simp only [lift, bind_tc_ok, bind_assoc]
  refine Runs.step (spec_mono (hash_spec "glaze/enrol-kem" _ (labels _ (by decide)) _) fun y1 hy1 => ?_)
  refine Runs.step ?_; step with secret_spec hy1 64#usize as ⟨z1, hz1⟩
  refine Runs.step (spec_mono (hash_spec "glaze/enrol-identity" _ (labels _ (by decide)) _) fun y2 hy2 => ?_)
  refine Runs.step ?_; step with secret_spec hy2 32#usize as ⟨z2, hz2⟩
  refine Runs.step ?_; step as ⟨n8, e8⟩
  refine Runs.step (spec_mono (room_spec _ _ n8 0#u8 rfl) ?_)
  rintro _ ⟨v1, rfl, ev⟩
  simp only [branch_ok, bind_tc_ok]
  refine Runs.step ?_; step as ⟨a1, _⟩
  refine Runs.step ?_; step as ⟨a2, _⟩
  refine Runs.step ?_; step as ⟨a3, _⟩
  refine Runs.step ?_; step as ⟨a4, _⟩
  refine Runs.step (spec_mono (draw_is 32#usize _ r ez 4#u8 0#usize) fun hedge e4 => ?_)
  refine Runs.step ?_; step as ⟨sg, es⟩
  refine Runs.step (spec_mono (draw_is 64#usize _ r ez 0#u8 0#usize) fun coin ec => ?_)
  refine Runs.step ?_; step with number_spec i as ⟨w', ew'⟩
  refine Runs.step (spec_mono (hash_spec "glaze/key-coin" _ (labels _ (by decide)) _) fun y3 hy3 => ?_)
  refine Runs.step ?_; step with digest64_spec hy3 as ⟨own, eo⟩
  have eo' : bytes own.val = hashed "glaze/key-coin" (s.did ++ two i.val ++ r.draw 0 0 64) 64 := by
    rw [eo]; simp [h.did, ew', show bytes coin.val.val = r.draw 0 0 64 from ec]
  refine Runs.step (spec_mono (dealt_by_spec (k := r.k) _ (by rwa [deref_val]) i) fun dealt ed => ?_)
  have ld : dealt.val.length ≤ 2 ^ 20 := by
    have := congrArg List.length ed; simp only [nats, List.length_map] at this
    rw [this]; exact ((List.length_filter_le ..).trans (by simp)).trans L
  have fx (sd) (f : ℕ → Bytes) (o) (q : ∀ H ∈ r.k.held, (f H).length = 32) :
      Fixed ⟨st, i, 1#u8, z1, z, ⟨sg⟩, held, sd, .with_capacity _ a1, ⟨.with_capacity _ a2⟩, own, .new _, .repeat _ 0#u8, .repeat _ 0#u8, .repeat _ 0#u8,
        ⟨.with_capacity _ a4⟩, ⟨.new _⟩, ⟨.new _⟩, ⟨.repeat _ 0#u8⟩⟩ { r with own := o, k := { r.k with seed := f } } :=
    ⟨⟨h, rfl⟩, ⟨rfl, c1⟩, by
      have : bytes hedge.val.val = r.draw 4 0 32 := e4
      simp [strs, es, this, hz2]; exact ⟨rfl, rfl⟩, eh, q⟩
  refine Runs.step (spec_mono (own_seeds hw (fx v1 (fun _ => .replicate 32 0) [] fun _ _ => by simp) ez (by
    show v1.val.val = .replicate (32 * r.k.held.length) _
    rw [ev, e8, ← lh]; simp) dealt ed) fun sd ⟨s1, s2⟩ => ?_)
  change ∀ m < r.k.held.length, slice _ 32 m = if s.c.dealer r.k.held[m]! = i.val then r.draw 1 m 32 else .replicate 32 0 at s2
  obtain ⟨t1, t2⟩ := flat_of_blocks r.k.held (fun H => if s.c.dealer H = i.val then r.draw 1 (r.k.held.idxOf H) 32 else .replicate 32 0) (bytes sd.val.val)
    (by rw [bytes_length]; exact s1) fun m hm => by
      rw [s2 m hm, getElem!_pos r.k.held m hm, (held_nodup (k := r.k) S.2.2.1 c1).idxOf_getElem]
  refine Runs.step ?_; step as ⟨b1, _⟩
  refine Runs.step ?_; step as ⟨b2, _⟩
  have : b1.val * b2.val ≤ 25 * 1600 := Nat.mul_le_mul (by omega) (by omega)
  refine Runs.step ?_; step as ⟨b3, _⟩
  refine Runs.step ?_; step as ⟨b4, _⟩
  refine Runs.step ?_; step as ⟨b5, _⟩
  refine Runs.step ?_; step as ⟨b6, _⟩
  have : b6.val * dealt.len.val ≤ 288 * 2 ^ 20 := Nat.mul_le_mul (by omega) (by simpa using ld)
  refine Runs.step ?_; step as ⟨b7, _⟩
  refine Runs.step ?_; step as ⟨b8, _⟩
  refine Runs.step (spec_mono (space_spec U8 b8) ?_)
  rintro _ ⟨o0, rfl, e0⟩
  simp only [branch_ok, bind_tc_ok]
  refine Runs.step (spec_mono (extend_spec _ _ (by simp [e0]; omega)) fun out eout => ?_)
  refine Runs.step ?_; step as ⟨b9, e9⟩
  have f1 := fx sd _ (bytes own.val) t2
  have := parcels hw hC f1 ez t1 rfl rfl dealt ed out (by simp [eout, e0]) b9 (by rw [e9, hn]) []
  rw [eo'] at this f1
  rw [run_bind, ← bind_pure (run.KeyGen.begin_loop1 ..)]
  refine Runs.bind this ?_
  rintro (⟨_, o⟩ | e) (e' | y) - q
  · exact q.elim
  · obtain ⟨⟨v, rfl, q1⟩, q2, q3⟩ := q
    refine Runs.ok ⟨⟨⟨f1.setup, f1.i, f1.signer, f1.held, f1.lengths⟩, ⟨rfl, le_rfl, show 1 ≤ 4 by decide⟩, eo', fun _ => ⟨by simpa using hz1, rfl⟩,
      fun _ => ⟨ez, q1, (List.length_map ..).trans q2, rfl⟩, by rw [if_pos (.inl (show 1 ≤ 2 by decide))]; exact t1,
      fun c => absurd c (show ¬ 2 ≤ 1 by decide), fun c => absurd c (show ¬ 3 ≤ 1 by decide)⟩, ?_⟩
    rw [q3, eout, e0, List.nil_append, to_slice_val, eo']
  · exact Runs.ok q
  · exact q.elim

end Refine.GlazeKeygen
