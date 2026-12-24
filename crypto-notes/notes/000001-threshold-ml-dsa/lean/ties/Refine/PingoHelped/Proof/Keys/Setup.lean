import Refine.PingoHelped.Proof.Keys.Base
/-! # Descriptions, certificates, dealers and the state of a run -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped
open pingo (Abort)
open Common (Bytes Dig Fq Pair)
open _root_.Pingo
open Refine.Mldsa (Gives read AllRed Red)
open Refine.Glaze (Flow label cshake stream digest two Runs)
open Refine.Pingo (P take num done need orElse ends many within lex hashed putBits getBits Record image' matrix Words64 Res Left IsRow IsSeeds Counts word Digest slice)
open List (ofFn range)
open Refine.Pingo (Crypto Obeys xor enrolled didOf context tagOf Reading Doing formed)
open pingo (Keys)
open ControlFlow
namespace Kg
open Refine.Pingo Refine.Pingo.Kg

structure IsSetup (s : keygen.Setup) (x : Plan) (did keys : Bytes) : Prop where
  plan : IsPlan s.plan x ∧ x.Valid
  n : s.n.val = x.row.N ∧ x.row.N ≤ 25
  did : bytes s.did.val = did
  keys : bytes s.keys.val = keys ∧ s.keys.val.length = 4160 * x.row.N
/-- The count of seeds that i deals and j holds. -/
def dealtTo (x : Plan) (i j : ℕ) : ℕ := (x.seeded.filter fun H => x.dealer H = i ∧ H.testBit j).length
def Dealt (s : keygen.Setup) (x : Plan) : Prop := pairs s.seeds.val = x.seeded.map (fun H => (H, x.dealer H)) ∧
  s.counts.val.length = x.row.N * x.row.N ∧ ∀ i < x.row.N, ∀ j < x.row.N, (s.counts.val[i * x.row.N + j]!).val = dealtTo x i j
theorem part_le (x : Plan) : x.part ≤ 7936 := by unfold Plan.part Plan.steps; split <;> omega
theorem spot_lt {n i j : ℕ} (hi : i < n) (hj : j < n) : i * n + j < n * n := by nlinarith
section
variable {s x did keys} (h : IsSetup s x did keys) (j : Usize) (hj : j.val < x.row.N)
include h hj
theorem kem_spec : keygen.Setup.kem s j ⦃ r => bytes r.val = kemOf keys j.val ⦄ := by
  have := h.n; have := h.keys.2
  have : 4160 * (j.val + 1) ≤ 4160 * x.row.N := Nat.mul_le_mul_left _ hj
  unfold keygen.Setup.kem pingo.ext.IDENTITY
  simp only [keys_eq, bind_tc_ok]
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  step as ⟨e, he⟩
  step as ⟨r, hr, _⟩
  rw [hr, kemOf, slice, ← h.keys.1, List.slice, bytes_take, bytes_drop, List.drop_take, List.drop_drop, show e.val - b.val = 4160 - 2592 by omega, hb, ha]
theorem identity_spec : keygen.Setup.identity s j ⦃ r => bytes r.val = identityOf keys j.val ⦄ := by
  have := h.n; have := h.keys.2
  have : 4160 * (j.val + 1) ≤ 4160 * x.row.N := Nat.mul_le_mul_left _ hj
  unfold keygen.Setup.identity pingo.ext.IDENTITY
  simp only [keys_eq, bind_tc_ok]
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  step as ⟨r, hr, _⟩
  rw [hr, identityOf, slice, ← h.keys.1, List.slice, bytes_take, bytes_drop, List.take_take, show c.val - a.val = min 2592 4160 by omega, ha]
omit hj in
theorem part_spec : keygen.Setup.part s ⦃ r => r.val = x.part ∧ r.val ≤ 7936 ⦄ := by
  have := part_le x
  unfold keygen.Setup.part
  simp only [rows.Plan.impl.row, image_eq, bind_tc_ok]
  step with (fraction_len_spec h.plan.1).1 as ⟨a, ha⟩
  unfold Plan.part at *
  step*
theorem parcel_spec (hd : Dealt s x) (i : Usize) (hi : i.val < x.row.N) :
    keygen.Setup.parcel s j i ⦃ r => r.val = 1568 + 32 * dealtTo x j.val i.val + 32 ∧ dealtTo x j.val i.val ≤ 2 ^ 25 ⦄ := by
  have := h.n; have := hd.2.1
  have c : dealtTo x j.val i.val ≤ 2 ^ 25 := (List.length_filter_le ..).trans h.plan.2.small.seeded.2.1
  have := spot_lt hj hi
  have : x.row.N * x.row.N ≤ 25 * 25 := Nat.mul_le_mul h.n.2 h.n.2
  unfold keygen.Setup.parcel pingo.ext.KEM
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  rw [h.n.1] at ha
  step with Refine.Pingo.Sto.uget s.counts b (by omega) as ⟨w, hw⟩
  rw [hb, ha] at hw
  have : w.val = dealtTo x j.val i.val := hw ▸ hd.2.2 _ hj _ hi
  step*
end
theorem dealer_lt {x : Plan} (hv : x.Valid) {H} (h : H ∈ x.seeded) : x.dealer H < x.row.N ∧ H.testBit (x.dealer H) := by
  have s := hv.small
  obtain ⟨a, b⟩ := s.seeded.2.2 H h
  have l : x.seeded.idxOf H % x.level < (members H).length := by rw [← size, b]; exact Nat.mod_lt _ (by have := s.level; omega)
  have m : H.testBit (x.dealer H) := by
    rw [Plan.dealer, getElem!_pos (members H) _ l]; exact (List.mem_filter.1 (List.getElem_mem l)).2
  have n : (H &&& x.all).testBit (x.dealer H) := by rw [a]; exact m
  rw [Nat.testBit_and, Plan.all, Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq] at n
  exact ⟨n.2, m⟩
theorem serves_eq {s x did keys} (h : IsSetup s x did keys) (d : Digest) :
    keygen.Setup.serves s d = ok (if did = bytes d.val then .Ok s else .Err .Refused) := by
  simp only [keygen.Setup.serves, Rust.array_eq, bind_tc_ok, ← h.did, bytes_inj, ← Array.eq_iff, decide_eq_true_eq]
  split_ifs <;> rfl
theorem first_spec (hw : Words64) {s x did keys} (h : IsSetup s x did keys) (hd : Dealt s x) (i : Usize) (hi : i.val < x.row.N) :
    keygen.Setup.first s i ⦃ _ => True ⦄ := by
  have n := h.n
  have := hw.max
  unfold keygen.Setup.first keygen.Setup.first_loop
  refine index_loop _ (fun j (l : Usize) => l.val ≤ 64 + 2 ^ 31 * j) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro j it it' l hj e q
    have hj : j.val < x.row.N := n.1 ▸ hj
    simp only [keygen.Setup.first_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    split
    · refine spec_bind (parcel_spec h i hi hd j hj) fun p hp => ?_
      step as ⟨l', hl⟩
      exact ⟨_, rfl, by omega⟩
    · exact (spec_ok _).2 ⟨_, rfl, by omega⟩
  · rintro it it' l e -
    simp only [keygen.Setup.first_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, trivial⟩
theorem deal_spec (hw : Words64) {s x did keys} (h : IsSetup s x did keys) (h0 : s.counts.val = .replicate (x.row.N * x.row.N) 0#usize) :
    keygen.Setup.deal s ⦃ r => ∃ t, r = .Ok t ∧ IsSetup t x did keys ∧ Dealt t x ⦄ := by
  have sm := h.plan.2.small
  have L := listed hw _ _ h.plan.1 h.plan.2
  have hn := h.n
  have sq : x.row.N * x.row.N ≤ 25 * 25 := Nat.mul_le_mul hn.2 hn.2
  have big := @usize_big
  unfold keygen.Setup.deal
  refine spec_bind L.2.2.2.2.2.2.2.1 ?_
  rintro _ ⟨v, rfl, hv⟩
  simp only [branch_ok, bind_tc_ok, Refine.Pingo.Mem.space_eq]
  step with L.2.2.2.2.2.2.1 as ⟨g, eg⟩
  have lv : v.val.length = x.seeded.length := by rw [← hv]; simp [nats]
  have ls := sm.seeded.2.1
  let cnt (n i j : ℕ) := ((x.seeded.take n).filter fun H => x.dealer H = i ∧ H.testBit j).length
  have : keygen.Setup.deal_loop0 ⟨0#usize, v.len⟩ s.n (.with_capacity _ v.len) s.counts v g ⦃ w c => Refine.Pingo.Kg.pairs w.val = x.seeded.map (fun H => (H, x.dealer H)) ∧
      c.val.length = x.row.N * x.row.N ∧ ∀ i < x.row.N, ∀ j < x.row.N, (c.val[i * x.row.N + j]!).val = dealtTo x i j ⦄ := by
    unfold keygen.Setup.deal_loop0
    refine index_loop _ (fun n (z : alloc.vec.Vec (U64 × Usize) × alloc.vec.Vec Usize) => Refine.Pingo.Kg.pairs z.1.val = (x.seeded.take n).map (fun H => (H, x.dealer H)) ∧
      z.2.val.length = x.row.N * x.row.N ∧ ∀ i < x.row.N, ∀ j < x.row.N, (z.2.val[i * x.row.N + j]!).val = cnt n i j) _ _ _ _ (by simp)
      ⟨by simp [Refine.Pingo.Kg.pairs, alloc.vec.Vec.with_capacity], by simp [h0], fun i hi j hj => by
        rw [h0, getElem!_pos _ _ (by simpa using spot_lt hi hj)]; simp [cnt]⟩ ?_ ?_
    · rintro m it it' ⟨w, c⟩ hm e ⟨q1, q2, q3⟩
      dsimp only at q1 q2 q3
      have hm : m.val < x.seeded.length := by simpa [lv] using hm
      simp only [keygen.Setup.deal_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
      step as ⟨H, hH⟩
      have eH : H.val = x.seeded[m.val] := by rw [hH]; simp [← hv, nats]
      have mem : H.val ∈ x.seeded := eH ▸ List.getElem_mem hm
      have g0 : 0 < g.val := by have := sm.level; omega
      step as ⟨k, hk⟩
      step with member_spec H k (by rw [(sm.seeded.2.2 _ mem).2, ← eg, hk]; exact Nat.mod_lt _ g0) as ⟨d, hd⟩
      have ed : d.val = x.dealer H.val := by
        rw [hd, Plan.dealer, show x.seeded.idxOf H.val = m.val by rw [eH]; exact sm.seeded.1.idxOf_getElem .., hk, eg]
      have dl : d.val < x.row.N := ed ▸ (dealer_lt h.plan.2 mem).1
      have le (i j) : cnt m.val i j ≤ 2 ^ 25 := (List.length_filter_le ..).trans ((List.length_take_le' ..).trans ls)
      have inner : keygen.Setup.deal_loop0_loop0 ⟨0#usize, s.n⟩ s.n c v m d ⦃ c' => c'.val.length = x.row.N * x.row.N ∧ ∀ i < x.row.N, ∀ j < x.row.N,
          (c'.val[i * x.row.N + j]!).val = cnt m.val i j + if d.val = i ∧ H.val.testBit j then 1 else 0 ⦄ := by
        unfold keygen.Setup.deal_loop0_loop0
        refine index_loop _ (fun n (z : alloc.vec.Vec Usize) => z.val.length = x.row.N * x.row.N ∧ ∀ i < x.row.N, ∀ j < x.row.N,
          (z.val[i * x.row.N + j]!).val = cnt m.val i j + if d.val = i ∧ H.val.testBit j ∧ j < n then 1 else 0) _ _ _ _ (by simp)
          ⟨q2, fun i hi j hj => by simpa using q3 i hi j hj⟩ ?_ ?_
        · rintro j it it' z hj e ⟨p1, p2⟩
          rw [hn.1] at hj
          have := spot_lt dl hj
          simp only [keygen.Setup.deal_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift]
          step as ⟨H', hH'⟩
          obtain rfl : H' = H := by rw [hH', hH]
          step as ⟨y, hy, _⟩
          have bit : (UScalar.cast .Usize y &&& 1#usize).val = if H'.val.testBit j.val then 1 else 0 := by
            have w64 : System.Platform.numBits = 64 := hw
            rw [UScalar.val_and, UScalar.cast_val_eq, Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits, w64]; exact y.hBounds), hy]
            rw [show (1#usize).val = 1 from rfl, Nat.and_one_is_mod, Nat.testBit, Nat.one_and_eq_mod_two]
            rcases Nat.mod_two_eq_zero_or_one (H'.val >>> j.val) with e | e <;> simp [e]
          generalize UScalar.cast .Usize y &&& 1#usize = b at bit
          step as ⟨a, ha⟩
          step as ⟨a1, ha1⟩
          rw [hn.1] at ha
          step with Refine.Pingo.Sto.umut z a1 (by omega) as ⟨u, back, hu, hb⟩
          have eu := p2 _ dl _ hj
          rw [← ha, ← ha1, ← hu, if_neg (by omega)] at eu
          have := le d.val j.val
          step as ⟨u1, hu1⟩
          · split at bit <;> omega
          refine ⟨_, rfl, by simp [hb, p1], fun i hi j' hj' => ?_⟩
          rw [hb, Refine.Pingo.Sto.bang_set _ _ _ _ (by omega)]
          split
          · rename_i q
            rw [ha1, ha] at q
            obtain rfl : j' = j.val := by
              have := congrArg (· % x.row.N) q
              simpa [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hj'] using this
            obtain rfl : i = d.val := Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_right_cancel q)
            rw [hu1, eu, bit]; simp
          · rename_i q
            rw [p2 i hi j' hj']
            refine congrArg _ (if_congr ⟨fun ⟨a, b, c⟩ => ⟨a, b, by omega⟩, fun ⟨a, b, c⟩ => ⟨a, b, ?_⟩⟩ rfl rfl)
            by_contra k
            exact q (by rw [ha1, ha, a, show j' = j.val by omega])
        · rintro it it' z e ⟨p1, p2⟩
          simp only [keygen.Setup.deal_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
          exact ⟨_, rfl, p1, fun i hi j hj => by rw [p2 i hi j hj]; simp [hn.1, hj]⟩
      step with inner as ⟨c', p1, p2⟩
      step as ⟨H', hH'⟩
      obtain rfl : H' = H := by rw [hH', hH]
      have lw : w.val.length = m.val := by simpa [Refine.Pingo.Kg.pairs, min_eq_left hm.le] using congrArg List.length q1
      step as ⟨w', hw'⟩
      refine ⟨_, rfl, ?_, p1, fun i hi j hj => ?_⟩
      · rw [List.take_add_one, List.getElem?_eq_getElem hm, List.map_append, ← q1, hw', Refine.Pingo.Kg.pairs, List.map_append, ← eH]
        simp [Refine.Pingo.Kg.pairs, ed]
      · rw [p2 i hi j hj]
        simp only [cnt]
        rw [take_filter _ _ _ hm, List.length_append, getElem!_pos x.seeded _ hm, ← eH, ed]
        congr 1; split <;> simp_all
    · rintro it it' ⟨w, c⟩ e ⟨q1, q2, q3⟩
      simp only [keygen.Setup.deal_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
      simp only [cnt, alloc.vec.Vec.len_val, alloc.vec.Vec.length, lv, List.take_length] at q1 q3
      exact ⟨_, rfl, q1, q2, q3⟩
  step with this as ⟨w, c, h1, h2, h3⟩
  exact ⟨_, rfl, ⟨h.plan, h.n, h.did, h.keys⟩, h1, h2, h3⟩
theorem Dealt.get {s x} (h : Dealt s x) : s.seeds.val.length = x.seeded.length ∧ ∀ m (hm : m < s.seeds.val.length),
    s.seeds.val[m].1.val = x.seeded[m]! ∧ s.seeds.val[m].2.val = x.dealer x.seeded[m]! := by
  have l : s.seeds.val.length = x.seeded.length := by simpa [Refine.Pingo.Kg.pairs] using congrArg List.length h.1
  refine ⟨l, fun m hm => ?_⟩
  have := List.getElem_of_eq h.1 (i := m) (by simpa [Refine.Pingo.Kg.pairs] using hm)
  rw [getElem!_pos _ _ (by omega)]; simpa [Refine.Pingo.Kg.pairs] using this
theorem dealtTo_held (k : Keyed) (j : ℕ) : dealtTo k.x j k.i = (k.held.filter (k.x.dealer · = j)).length := by
  rw [dealtTo, Keyed.held, List.filter_filter]; congr 2; funext H; simp

/-- What a run holds in each round. -/
structure Fixed (k : keygen.KeyGen) (s : Run) : Prop where
  setup : IsSetup k.s s.k.x s.did s.keys ∧ Dealt k.s s.k.x
  i : k.i.val = s.k.i ∧ s.k.i < s.N
  lasting : bytes k.lasting.val.val = s.lasting ∧ bytes k.run.val.val = s.run
  held : nats k.held.val = s.k.held ∧ nats k.dealers.val = s.k.held.map s.k.x.dealer
  seeds : bytes k.seeds.val.val = s.k.held.flatMap s.k.seed ∧ ∀ H ∈ s.k.held, (s.k.seed H).length = 32
structure Stands (k : keygen.KeyGen) (s : Run) : Prop extends Fixed k s where
  sent : links k.sent.val = s.sent ∧ s.sent.length = s.others.length
  own : bytes k.own.val = s.own
  round : k.round.val = s.round ∧ 1 ≤ s.round ∧ s.round ≤ 4
  listed : 2 ≤ s.round → bytes k.listed.val = s.listed ∧ s.listed.length = (if s.round = 4 then 64 + s.k.x.part else 64) * s.N ∧
    bytes k.sid.val = s.k.sid
  tossed : if s.round ≤ 2 then k.part.val.val = [] else
    (bytes k.part.val.val = s.part ∧ bytes k.sd.val.val = s.sd) ∧ bytes k.salt.val = s.k.salt ∧ bytes k.rho.val = s.rho
section
variable {k : keygen.KeyGen} {s : Run} (h : Fixed k s)
include h
theorem Fixed.n : k.s.n.val = s.N ∧ s.N ≤ 25 := h.setup.1.n
theorem Fixed.nodup : s.k.held.Nodup := h.setup.1.plan.2.small.seeded.1.filter _
theorem Fixed.lens : k.held.val.length = s.k.held.length ∧ k.dealers.val.length = s.k.held.length ∧ k.seeds.val.val.length = 32 * s.k.held.length ∧
    s.k.held.length ≤ 2 ^ 25 := by
  refine ⟨by simpa [nats] using congrArg List.length h.held.1, by simpa [nats] using congrArg List.length h.held.2, ?_,
    (List.length_filter_le ..).trans h.setup.1.plan.2.small.seeded.2.1⟩
  rw [← bytes_length, h.seeds.1, List.length_flatMap, List.map_congr_left h.seeds.2]; simp [mul_comm]
theorem Fixed.others : keygen.KeyGen.others k ⦃ v => nats v.val = s.others ∧ v.val.length = s.others.length ∧ s.others.length ≤ 25 ∧
    ∀ j ∈ v.val, j.val < s.N ∧ j.val ≠ s.k.i ⦄ := spec_mono (others_spec k) fun v e => by
  rw [h.n.1, h.i.1] at e
  have e : nats v.val = s.others := e
  refine ⟨e, by simpa [nats] using congrArg List.length e, (List.length_filter_le ..).trans (by simpa using h.n.2), fun j hj => ?_⟩
  have : j.val ∈ s.others := e ▸ List.mem_map_of_mem hj
  simpa [Run.others] using this
theorem Fixed.draw (N : Usize) (w : U8) (x : Usize) : keygen.KeyGen.draw N k w x ⦃ r => bytes r.val.val = s.draw (byte w) x.val N.val ⦄ :=
  spec_mono (draw_spec N k w x) fun _ e => by rw [e, h.lasting.2, Run.draw]
theorem Fixed.draw_on (N : Usize) (w : U8) (x : Digest) : keygen.KeyGen.draw_on N k w x ⦃ r => bytes r.val.val = s.drawOn (byte w) (bytes x.val) N.val ⦄ :=
  spec_mono (draw_on_spec N k w x) fun _ e => by rw [e, h.lasting.2, Run.drawOn]
theorem Fixed.pair (j : Usize) (a b : U64) (ha : a.val = 2 ^ k.i.val) (hb : b.val = 2 ^ j.val) : (a ||| b).val = s.pair j.val := by
  rw [UScalar.val_or, ha, hb, h.i.1, Run.pair]
theorem Fixed.root (hs : bytes k.sid.val = s.k.sid) (G : U64) (hG : G.val.testBit s.k.i) :
    pieces.root k.sid G k.held.deref k.seeds.val.deref ⦃ r => bytes r.val.val = s.k.root G.val ⦄ :=
  root_spec s.k k.sid G _ _ hs ⟨by rw [deref_val]; exact h.held.1, by rw [deref_val]; exact h.seeds.1, h.seeds.2⟩ hG
theorem Fixed.pair_root (hs : bytes k.sid.val = s.k.sid) (j : Usize) (hj : j.val < s.N) :
    keygen.KeyGen.pair_root k j ⦃ r => bytes r.val.val = s.k.root (s.pair j.val) ⦄ := by
  have := h.n; have := h.i
  unfold keygen.KeyGen.pair_root
  step with Refine.Pingo.Sto.one_shl k.i (by omega) as ⟨a, ha⟩
  step with Refine.Pingo.Sto.one_shl j (by omega) as ⟨b, hb⟩
  simp only [lift, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
  have e := h.pair j a b ha hb
  refine spec_mono (h.root hs _ ?_) fun r hr => by rw [hr, e]
  rw [e, Run.pair]; simp
theorem Fixed.same_of (hs : bytes k.sid.val = s.k.sid) (a b j : Usize) (hj : j.val < s.N) (l) : keygen.KeyGen.same_of k a b j l ⦃ x =>
    Hx x "pingo/key-same" (Refine.Pingo.Run.keyed s.k.sid a.val b.val [] (bytes l.1.val, bytes l.2.val.val) ++ s.k.root (s.pair j.val)) ⦄ := by
  obtain ⟨v, z⟩ := l
  unfold keygen.KeyGen.same_of
  simp only [lift, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, Refine.Pingo.Nm.full_index]
  refine spec_bind (keyed_spec "pingo/key-same" _ (by decide +kernel) (by decide) (by decide) ..) fun x hx => ?_
  step with h.pair_root hs j hj as ⟨r, hr⟩
  refine spec_mono (with_spec hx _) fun y hy => ?_
  rw [hs, deref_val, to_slice_val r.val, hr] at hy; exact hy
end

/-- read on a plan, in the form of a reading. -/
theorem plan_reads (hw : Words64) {r s} (h : Left r s) : Reading (fun p x => IsPlan p x ∧ x.Valid) (rows.Plan.read r) r planned s := by
  have := readsPlan hw r s h
  unfold Reading
  rcases e : (planned s).run with _ | e' | x <;> rw [e] at this
  · obtain ⟨_, -, -, f⟩ := spec_imp_exists this; exact f.elim
  · exact spec_mono this fun ⟨a, b⟩ ⟨q1, q2⟩ => ⟨q1, by dsimp only at q2 ⊢; rw [q2]⟩
  · refine spec_mono this fun ⟨a, b⟩ ⟨q1, p, q2, q3, q4⟩ => ⟨q1, ?_⟩
    dsimp only at q2 ⊢; rw [q2]; exact ⟨⟨q3, ((oneHead _ _ _).1 e).1⟩, q4⟩
theorem IsPlan.n {p x} (h : IsPlan p x) : p.row.base.n.val = x.row.N := h.1.1.2.1
theorem digest_spec (desc : Slice U8) : pingo.keygen.digest desc ⦃ r => bytes r.val = didOf (bytes desc.val) ⦄ := by
  unfold pingo.keygen.digest
  simp only [lift, bind_tc_ok]
  refine spec_bind (Refine.Pingo.Kg.hash_spec "pingo/key-description" _ (by decide +kernel) (by decide) (by decide) _) fun y hy => ?_
  simpa [didOf] using digest64_spec hy
theorem fields_does (hw : Words64) (desc : Slice U8) : Doing (fun r y => (IsPlan r.1 y.1 ∧ y.1.Valid) ∧ bytes r.2.val = y.2 ∧ r.2.val.length = 4160 * y.1.row.N)
    (keygen.Setup.fields desc) (within (bytes desc.val) do let x ← planned; pure (x, ← take (4160 * x.row.N))) := by
  intro m
  have err {T δ : Type} {Q : T → δ → Prop} (e : Abort) : Runs (ok (.Err e : core.result.Result T Abort)) (some (.error e)) (Res Q) := Runs.ok rfl
  unfold keygen.Setup.fields
  rw [Refine.Pingo.run_within, run_bind, Option.map_eq_bind, Option.bind_eq_bind, Option.bind_assoc]
  refine Runs.step ?_; step with reader_new_spec desc as ⟨r, _, hr⟩
  refine (plan_reads hw hr).bind (fun p r1 x s1 _ hp h1 _ => ?_) fun e _ _ => by
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact err e
  have := hp.2.small.row; have := IsPlan.n hp.1
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, rows.Plan.impl.row, keys_eq, run_bind, Option.bind_eq_bind, Option.bind_assoc]
  refine Runs.step ?_; step as ⟨n, hn⟩
  refine (take_at h1 n (4160 * x.row.N) (by omega)).bind (fun a r2 a' s2 _ ha h2 _ => ?_) fun e _ _ => by
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact err e
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, run_pure, Sto.run_pure', Option.bind_some, Function.comp, Refine.Pingo.Mem.copy_eq, bind_assoc]
  refine Runs.step ?_; step as ⟨v, hv⟩
  refine Runs.step ?_; step with done_spec h2 as ⟨d, hd⟩
  subst hd
  split
  · simp only [branch_ok, bind_tc_ok]
    exact Runs.ok (by exact And.intro hp.1 ⟨hp.2, by rw [hv]; exact ha.1, by rw [hv, ← ha.2, ← ha.1, bytes_length], rfl⟩)
  · simp only [branch_err, bind_tc_ok, residual_err]; exact err _

section
variable {s x did keys} (h : IsSetup s x did keys) (j : Usize) (hj : j.val < x.row.N) [Keys] {C : Crypto} (hC : Obeys C)
include h hj hC
theorem fine_spec : keygen.Setup.fine s j ⦃ r => (r = true ↔ C.valid (kemOf keys j.val) ∧
    ∀ l < j.val, kemOf keys j.val ≠ kemOf keys l ∧ identityOf keys j.val ≠ identityOf keys l) ⦄ := by
  unfold keygen.Setup.fine keygen.Setup.fine_loop
  step with kem_spec h j hj as ⟨k, hk⟩
  rw [hC.valid, hk, bind_tc_ok]
  refine index_loop _ (fun n (b : Bool) => b = true ↔ C.valid (kemOf keys j.val) ∧
    ∀ l < n, kemOf keys j.val ≠ kemOf keys l ∧ identityOf keys j.val ≠ identityOf keys l) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro l it it' b hl e q
    simp only [keygen.Setup.fine_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    have : keygen.Setup.apart s j l ⦃ r => (r = true ↔ kemOf keys j.val ≠ kemOf keys l.val ∧ identityOf keys j.val ≠ identityOf keys l.val) ⦄ := by
      unfold keygen.Setup.apart
      step with kem_spec h j hj as ⟨u, hu⟩
      step with kem_spec h l (by omega) as ⟨v, hv⟩
      rw [shared_ne, bind_tc_ok, hu, hv]
      split
      · step with identity_spec h j hj as ⟨x, hx⟩
        step with identity_spec h l (by omega) as ⟨y, hy⟩
        rw [shared_ne, hx, hy]; simp_all
      · simp_all
    step with this as ⟨r, hr⟩
    exact ⟨_, rfl, by rw [Bool.and_eq_true, q, hr, Nat.forall_lt_succ_right, and_assoc]⟩
  · rintro it it' b e q
    simpa only [keygen.Setup.fine_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok, done.injEq, exists_eq_left'] using q
theorem certifier_spec (kid : Digest) (sig : Slice U8) : keygen.Setup.certifier s kid j sig ⦃ r =>
    r = C.verify (identityOf keys j.val) context (bytes kid.val ++ two j.val) (bytes sig.val) ⦄ := by
  unfold keygen.Setup.certifier
  step with identity_spec h j hj as ⟨x, hx⟩
  step with certifies_spec kid j as ⟨v, hv⟩
  rw [hC.verify, hx, deref_val, hv, show bytes keygen.CONTEXT.val = context by unfold keygen.CONTEXT; decide +kernel]; simp
end

variable [Keys] {C : Crypto} (hC : Obeys C) (hw : Words64)
include hC hw
theorem read_does (desc : Slice U8) : Doing (fun s y => IsSetup s y.1 (didOf (bytes desc.val)) y.2 ∧ s.seeds.val = [] ∧
    s.counts.val = .replicate (y.1.row.N * y.1.row.N) 0#usize) (keygen.Setup.read desc) (setup C (bytes desc.val)) := by
  intro m
  unfold keygen.Setup.read setup
  rw [run_bind]
  refine Refine.Pingo.An.doing_bind (fields_does hw desc) m (fun ⟨p, keys⟩ ⟨x, ks⟩ ⟨hp, hk⟩ => ?_) fun e => by
    simp only [branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  dsimp only at hp hk
  have := hp.2.small.row; have n := IsPlan.n hp.1
  have sq : x.row.N * x.row.N ≤ 25 * 25 := Nat.mul_le_mul (by omega) (by omega)
  simp only [branch_ok, bind_tc_ok, rows.Plan.impl.row, run_bind, run_need, run_pure, Option.bind_eq_bind, Option.bind_some]
  refine Runs.step ?_; step with digest_spec desc as ⟨a, ha⟩
  refine Runs.step ?_; step as ⟨i, hi⟩
  refine Runs.step ?_; step as ⟨v, hv, _⟩
  have st : IsSetup ⟨p, p.row.base.n, a, keys, .new _, v⟩ x (didOf (bytes desc.val)) ks := ⟨hp, ⟨n, by omega⟩, ha, hk⟩
  have : keygen.Setup.read_loop ⟨0#usize, p.row.base.n⟩ p.row.base.n p a keys (.new _) v ⦃ r =>
      r = if ∀ j < x.row.N, C.valid (kemOf ks j) ∧ ∀ l < j, kemOf ks j ≠ kemOf ks l ∧ identityOf ks j ≠ identityOf ks l
        then .Ok ⟨p, p.row.base.n, a, keys, .new _, v⟩ else .Err .Refused ⦄ := by
    unfold keygen.Setup.read_loop
    refine span_scan stepsSize _ (fun n => ∀ j < n, C.valid (kemOf ks j) ∧ ∀ l < j, kemOf ks j ≠ kemOf ks l ∧ identityOf ks j ≠ identityOf ks l)
      _ _ _ (by simp) ?_ ?_
    · rintro j it it' - hj e q
      rw [n] at hj
      simp only [keygen.Setup.read_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      step with fine_spec st j hj hC as ⟨b, hb⟩
      by_cases c : b = true
      · rw [if_pos c]; exact (spec_ok _).2 (.inl ⟨rfl, Nat.forall_lt_succ_right.2 ⟨q, hb.1 c⟩⟩)
      · rw [if_neg c]; exact (spec_ok _).2 (.inr (by rw [if_neg fun g => c (hb.2 (g _ hj))]))
    · rintro it it' e q
      simp only [keygen.Setup.read_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, by rw [if_pos (by simpa [n] using q)]⟩
  obtain ⟨r, e, rfl⟩ := spec_imp_exists this
  rw [e]
  split
  · exact Runs.ok (by exact And.intro st ⟨rfl, by rw [← n, ← hi]; exact hv, rfl⟩)
  · exact Runs.ok rfl
omit hw in
theorem certified_spec {s x did keys} (h : IsSetup s x did keys) (kid : Digest) (cert : Slice U8) : keygen.Setup.certified s kid cert ⦃ r =>
    r = if cert.val.length = 4627 * x.row.N then if ∀ j < x.row.N, C.verify (identityOf keys j) context (bytes kid.val ++ two j) (slice (bytes cert.val) 4627 j)
      then .Ok () else .Err .Test else .Err .Malformed ⦄ := by
  have := h.n
  unfold keygen.Setup.certified pingo.ext.SIGNATURE
  step as ⟨a, ha⟩
  split
  · rename_i c; rw [if_neg fun e => by simp at c; exact c (by scalar_tac)]; simp
  rename_i c
  have c : cert.val.length = 4627 * x.row.N := by simp at c; rw [c, ha, this.1]
  rw [if_pos c]
  unfold keygen.Setup.certified_loop
  refine span_scan stepsSize _ (fun n => ∀ j < n, C.verify (identityOf keys j) context (bytes kid.val ++ two j) (slice (bytes cert.val) 4627 j)) _ _ _ (by simp) ?_ ?_
  · rintro j it it' - hj e p
    rw [this.1] at hj
    have : 4627 * (j.val + 1) ≤ 4627 * x.row.N := Nat.mul_le_mul_left _ hj
    simp only [keygen.Setup.certified_loop.body, e, bind_tc_ok, uncurry_apply_pair, pingo.ext.SIGNATURE]
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    step as ⟨w, hw⟩
    step as ⟨t, ht, _⟩
    step with certifier_spec h j hj hC kid t as ⟨b, hb⟩
    rw [ht, cut_slice _ 4627 j.val _ _ (by simpa using hu) (by omega)] at hb
    by_cases q : b = true
    · rw [if_pos q]; exact (spec_ok _).2 (.inl ⟨rfl, Nat.forall_lt_succ_right.2 ⟨p, hb ▸ q⟩⟩)
    · rw [if_neg q]; exact (spec_ok _).2 (.inr (by rw [if_neg fun c => q (hb ▸ c _ hj)]))
  · rintro it it' e p
    simp only [keygen.Setup.certified_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rw [if_pos (by simpa [this.1] using p)]⟩

end Kg

end Refine.PingoHelped
