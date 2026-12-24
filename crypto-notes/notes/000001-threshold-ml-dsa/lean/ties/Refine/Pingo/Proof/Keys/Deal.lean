import Refine.Pingo.Proof.Keys.Setup
/-! # Dealers, parcels and the state of a run -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open ControlFlow
open Coin (Row)
open List (range ofFn)
namespace Kg
theorem clear_bit (p : ℕ) : ∀ H : ℕ, (H &&& (H - 1)).testBit p = (H.testBit p && decide (∃ q < p, H.testBit q)) := by
  induction p with
  | zero => intro H; simp [Nat.testBit_zero]; omega
  | succ p ih =>
    intro H
    rw [Nat.testBit_succ, Nat.and_div_two, Nat.testBit_succ]
    rcases Nat.mod_two_eq_zero_or_one H with e | e
    · rw [show (H - 1) / 2 = H / 2 - 1 by omega, ih]
      congr 2
      exact propext ⟨fun ⟨q, a, b⟩ => ⟨q + 1, by omega, by rwa [Nat.testBit_succ]⟩, fun ⟨q, a, b⟩ => by
        cases q with
        | zero => simp [Nat.testBit_zero, e] at b
        | succ q => exact ⟨q, by omega, by rwa [Nat.testBit_succ] at b⟩⟩
    · rw [show (H - 1) / 2 = H / 2 by omega, Nat.and_self, decide_eq_true ⟨0, by omega, by simp [Nat.testBit_zero, e]⟩, Bool.and_true]
theorem filter_tail (P : ℕ → Bool) (n : ℕ) : (range n).filter (fun p => P p && decide (∃ q < p, P q)) = ((range n).filter P).tail := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.filter_append, ih]
    rcases e : (range n).filter P with _ | ⟨a, r⟩
    · have : ¬ ∃ q < n, P q := fun ⟨q, a, b⟩ => by simpa [b] using List.filter_eq_nil_iff.1 e q (by simpa)
      by_cases c : P n <;> simp [List.filter_cons, this, c]
    · have : ∃ q < n, P q := by
        have : a ∈ (range n).filter P := by rw [e]; simp
        exact ⟨a, by simpa using this⟩
      simp [List.filter_cons, this]
theorem find_head (P : ℕ → Bool) (n a : ℕ) (r) (h : (range n).filter P = a :: r) : (range n).findIdx P = a := by
  have : (range n).find? P = some a := by rw [← List.head?_filter, h]; rfl
  obtain ⟨h1, h2, h3⟩ := List.find?_range_eq_some.1 this
  rw [List.findIdx_eq (by simpa using h2)]
  exact ⟨by simpa using h1, fun j hj => by simpa using h3 j hj⟩
variable {ρ : Row}
theorem holder_bits {H} (hN : ρ.N ≤ 25) (h : H ∈ holderSets ρ) : H < 2 ^ 25 ∧ (range 64).filter H.testBit = (range ρ.N).filter H.testBit ∧
    ((range ρ.N).filter H.testBit).length = Ramp.holders ρ := by
  obtain ⟨U, hU, rfl⟩ := (mem_lex ..).1 h
  have out (p : ℕ) (hp : ρ.N ≤ p) : (word U).testBit p = false := by
    rw [Bool.eq_false_iff, Ne, Sd.testBit_word']; rintro ⟨u, -, e⟩; have := u.2; omega
  have e : (range 64).filter (word U).testBit = (range ρ.N).filter (word U).testBit := by
    rw [show 64 = ρ.N + (64 - ρ.N) by omega, List.range_add, List.filter_append, List.append_right_eq_self, List.filter_eq_nil_iff]
    intro a ha; obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha; simp [out]
  exact ⟨Nat.lt_pow_two_of_testBit _ fun p hp => out p (by omega), e, by rw [← e, ← hU]; exact Sto.pop_word (by omega) U⟩
theorem holders_length (hN : ρ.N ≤ 25) : (holderSets ρ).length ≤ 2 ^ 25 := by
  have := ((lex_nodup ρ.N (Ramp.holders ρ)).subperm (l₂ := range (2 ^ 25)) fun H h => List.mem_range.2 (holder_bits hN h).1).length_le
  rwa [List.length_range] at this
theorem held_length (hN : ρ.N ≤ 25) (k : Keyed ρ) : k.held.length ≤ 2 ^ 25 := (List.length_filter_le ..).trans (holders_length hN)
theorem held_nodup (k : Keyed ρ) : k.held.Nodup := (lex_nodup ..).filter _
theorem dealer_lt {H} (hN : ρ.N ≤ 25) (hg : 0 < Ramp.holders ρ) (h : H ∈ holderSets ρ) : dealer ρ H < ρ.N := by
  have l := (holder_bits hN h).2.2
  rw [dealer, getElem!_pos _ _ (by rw [l]; exact Nat.mod_lt _ hg)]
  exact List.mem_range.1 (List.mem_filter.1 (List.getElem_mem _)).1

def pairs (l : List (U64 × Usize)) : List (ℕ × ℕ) := l.map fun y => (y.1.val, y.2.val)
def Dealt (s : keygen.Setup) (ρ : Row) : Prop := pairs s.seeds.val = (holderSets ρ).map fun H => (H, dealer ρ H)
theorem serves_eq {s desc} (h : IsSetup s ρ desc) (d : Digest) :
    keygen.Setup.serves s d = ok (if didOf desc = bytes d.val then .Ok s else .Err .Refused) := by
  simp only [keygen.Setup.serves, Rust.array_eq, bind_tc_ok, ← h.did, bytes_inj, ← Array.eq_iff, decide_eq_true_eq]
  split_ifs <;> rfl
theorem IsSetup.count {s desc} (h : IsSetup s ρ desc) : ramp.Ramp.held s.ramp ⦃ _ => True ⦄ := by
  obtain ⟨-, -, -, d, -, e, hd⟩ := h.row
  exact count_spec hd (e ▸ h.ramp)
theorem deal_spec {s desc} (h : IsSetup s ρ desc) : keygen.Setup.deal s ⦃ r => ∃ t, r = .Ok t ∧ IsSetup t ρ desc ∧ Dealt t ρ ⦄ := by
  obtain ⟨-, -, -, d, -, e, hd⟩ := h.row
  have hg := h.ramp
  rw [← e] at hg
  have hN := h.row.n.2
  have L := holders_length hN
  unfold keygen.Setup.deal
  step with holders_spec hd hg as ⟨v, _, ev, hv⟩
  simp only [ev, Mem.space_eq, branch_ok, bind_tc_ok]
  have lv : v.val.length = (holderSets ρ).length := by rw [← hv]; simp [nats]
  have : keygen.Setup.deal_loop0 ⟨0#usize, v.len⟩ s.ramp (.with_capacity _ v.len) v ⦃ w => pairs w.val = (holderSets ρ).map fun H => (H, dealer ρ H) ⦄ := by
    unfold keygen.Setup.deal_loop0
    refine index_loop _ (fun n (w : alloc.vec.Vec (U64 × Usize)) => pairs w.val = ((holderSets ρ).take n).map fun H => (H, dealer ρ H)) _ _ _ _ (by simp)
      (by simp [pairs, alloc.vec.Vec.with_capacity]) ?_ ?_
    · rintro m it it' w hm e q
      have hm : m.val < (holderSets ρ).length := by simpa [lv] using hm
      simp only [keygen.Setup.deal_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift]
      step as ⟨H, hH⟩
      have eH : H.val = (holderSets ρ)[m.val] := by rw [hH]; simp [← hv, nats]
      obtain ⟨b1, b2, b3⟩ := holder_bits hN (eH ▸ List.getElem_mem hm : H.val ∈ holderSets ρ)
      step with g_spec hd hg as ⟨g, eg⟩
      have g0 : 0 < g.val := by rw [eg, Ramp.holders]; omega
      step as ⟨c, hc⟩
      have cl : c.val < g.val := hc ▸ Nat.mod_lt _ g0
      have inner : keygen.Setup.deal_loop0_loop0 ⟨0#usize, c⟩ H ⦃ x => (range 64).filter x.val.testBit = ((range 64).filter H.val.testBit).drop c.val ⦄ := by
        unfold keygen.Setup.deal_loop0_loop0
        refine index_loop _ (fun n (x : U64) => (range 64).filter x.val.testBit = ((range 64).filter H.val.testBit).drop n) _ _ _ _ (by simp) (by simp) ?_ ?_
        · rintro i it it' x hi e q
          simp only [keygen.Setup.deal_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift]
          have : x.val ≠ 0 := fun z => by
            have := congrArg List.length q
            rw [z, List.length_drop, b2, b3, List.filter_eq_nil_iff.2 (by simp), List.length_nil] at this; omega
          step as ⟨y, hy⟩
          refine ⟨_, rfl, ?_⟩
          rw [← List.tail_drop, ← q, ← filter_tail, UScalar.val_and, hy]
          exact List.filter_congr fun p _ => clear_bit p x.val
        · rintro it it' x e q
          simpa only [keygen.Setup.deal_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok, done.injEq, exists_eq_left'] using q
      step with inner as ⟨x, hx⟩
      step as ⟨H', hH'⟩
      step as ⟨t, ht⟩
      have lw : w.val.length = m.val := by simpa [pairs, min_eq_left hm.le] using congrArg List.length q
      step as ⟨w', hw'⟩
      refine ⟨_, rfl, ?_⟩
      rw [List.drop_eq_getElem_cons (by rw [b2, b3]; omega)] at hx
      have lt : t.val < 64 := by
        rw [ht, find_head _ _ _ _ hx]; exact List.mem_range.1 (List.mem_filter.1 (List.getElem_mem _)).1
      have : (UScalar.cast .Usize t).val = dealer ρ H.val := by
        rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by scalar_tac), ht, find_head _ _ _ _ hx, dealer,
          show (holderSets ρ).idxOf H.val = m.val by rw [eH]; exact (lex_nodup ..).idxOf_getElem .., show m.val % Ramp.holders ρ = c.val by rw [hc, eg], getElem!_pos _ _ (by rw [b3]; omega)]
        simp only [b2]
      rw [List.take_add_one, List.getElem?_eq_getElem hm, List.map_append, ← q, hw', pairs, List.map_append, ← eH]
      simp [pairs, this, hH', hH]
    · rintro it it' w e q
      simp only [keygen.Setup.deal_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp [lv])] at q⟩
  step with this as ⟨w, hw⟩
  exact ⟨_, rfl, ⟨h.row, h.ramp, h.did, h.keys⟩, hw⟩
theorem Dealt.get {s} (h : Dealt s ρ) : s.seeds.val.length = (holderSets ρ).length ∧ ∀ m (hm : m < s.seeds.val.length),
    s.seeds.val[m].1.val = (holderSets ρ)[m]! ∧ s.seeds.val[m].2.val = dealer ρ (holderSets ρ)[m]! := by
  have l : s.seeds.val.length = (holderSets ρ).length := by simpa [pairs] using congrArg List.length h
  refine ⟨l, fun m hm => ?_⟩
  have := List.getElem_of_eq h (i := m) (by simpa [pairs] using hm)
  rw [getElem!_pos _ _ (by omega)]; simpa [pairs] using this
theorem take_filter (l : List ℕ) (P : ℕ → Bool) (m : ℕ) (h : m < l.length) :
    (l.take (m + 1)).filter P = (l.take m).filter P ++ if P l[m]! then [l[m]!] else [] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, List.filter_append, getElem!_pos l m h]; split <;> simp [*]
theorem parcel_spec {s} (h : Dealt s ρ) (hN : ρ.N ≤ 25) (k : Keyed ρ) (j i : Usize) (hi : i.val = k.i) :
    keygen.Setup.parcel s j i ⦃ r => r.val = 1568 + 32 * (k.held.filter (dealer ρ · = j.val)).length + 32 ⦄ := by
  have L := holders_length hN
  have := k.i.2
  unfold keygen.Setup.parcel ext.KEM
  have : keygen.Setup.parcel_loop ⟨0#usize, s.seeds.len⟩ s.seeds j i 0#usize ⦃ c => c.val = (k.held.filter (dealer ρ · = j.val)).length ∧ c.val ≤ 2 ^ 25 ⦄ := by
    unfold keygen.Setup.parcel_loop
    refine index_loop _ (fun n (c : Usize) => c.val = (((holderSets ρ).take n).filter fun H => dealer ρ H = j.val && H.testBit k.i).length) _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro m it it' c hm e q
      have hm : m.val < s.seeds.val.length := by simpa using hm
      obtain ⟨g1, g2⟩ := h.get.2 _ hm
      simp only [keygen.Setup.parcel_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift]
      step as ⟨a, b, hab⟩
      have cl : c.val ≤ 2 ^ 25 := by rw [q]; exact (List.length_filter_le ..).trans ((List.length_take_le' ..).trans L)
      rw [← hab] at g1 g2
      refine spec_bind (Pₘ := fun x : Bool => x = (decide (dealer ρ (holderSets ρ)[m.val]! = j.val) && (holderSets ρ)[m.val]!.testBit k.i)) ?_ fun x hx => ?_
      · split
        · rename_i c1
          step as ⟨a', b', hab'⟩
          rw [← hab] at hab'; cases hab'
          step with Rp.bit_iff a i (by omega) as ⟨y, hy⟩
          rw [← g2, ← g1, c1, ← hi]; simp [hy]
        · rename_i c1
          have : dealer ρ (holderSets ρ)[m.val]! ≠ j.val := fun e => c1 (by rw [UScalar.eq_equiv]; exact g2.trans e)
          rw [decide_eq_false this]; simp
      step as ⟨c', hc'⟩
      · cases x <;> simp [core.convert.num.FromUsizeBool.from] <;> scalar_tac
      refine ⟨_, rfl, ?_⟩
      rw [take_filter _ _ _ (h.get.1 ▸ hm), ← hx, List.length_append, ← q, hc']
      cases x <;> simp [core.convert.num.FromUsizeBool.from]
    · rintro it it' c e q
      simp only [keygen.Setup.parcel_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
      rw [List.take_of_length_le (by simp [h.get.1])] at q
      exact ⟨_, rfl, by rw [q, Keyed.held, List.filter_filter], by rw [q]; exact (List.length_filter_le ..).trans L⟩
  step with this as ⟨c, hc, _⟩
  step*
theorem first_spec (hw : Words64) {s desc} (hs : IsSetup s ρ desc) (h : Dealt s ρ) (k : Keyed ρ) (i : Usize) : keygen.Setup.first s i ⦃ _ => True ⦄ := by
  have n := hs.row.n
  have := hw.max
  unfold keygen.Setup.first keygen.Setup.first_loop
  refine index_loop _ (fun j (l : Usize) => l.val ≤ 64 + 2 ^ 31 * j) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro j it it' l hj e q
    have hj : j.val < ρ.N := n.1 ▸ hj
    simp only [keygen.Setup.first_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    split
    · let k' : Keyed ρ := { k with i := ⟨j.val, hj⟩ }
      refine spec_bind (parcel_spec h n.2 k' i j rfl) fun p hp => ?_
      have := (List.length_filter_le (dealer ρ · = i.val) k'.held).trans (held_length n.2 k')
      step as ⟨l', hl⟩
      exact ⟨_, rfl, by omega⟩
    · exact (spec_ok _).2 ⟨_, rfl, by omega⟩
  · rintro it it' l e -
    simp only [keygen.Setup.first_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, trivial⟩

def links (v : List (alloc.vec.Vec U8 × zeroize.Zeroizing (Std.Array U8 32#usize))) : List (Bytes × Bytes) := v.map fun y => (bytes y.1.val, bytes y.2.val.val)
/-- What a run holds in each round. -/
structure Fixed (k : keygen.KeyGen) (s : Run ρ) : Prop where
  setup : IsSetup k.s ρ s.desc ∧ Dealt k.s ρ
  i : k.i.val = s.k.i
  lasting : bytes k.lasting.val.val = s.lasting ∧ bytes k.run.val.val = s.run
  held : nats k.held.val = s.k.held ∧ nats k.dealers.val = s.k.held.map (dealer ρ)
  seeds : bytes k.seeds.val.val = s.k.held.flatMap s.k.seed ∧ ∀ H ∈ s.k.held, (s.k.seed H).length = 32
structure Stands (ρ : Row) (k : keygen.KeyGen) (s : Run ρ) : Prop extends Fixed k s where
  sent : links k.sent.val = s.sent ∧ s.sent.length = s.others.length
  own : bytes k.own.val = s.own
  round : k.round.val = s.round ∧ 1 ≤ s.round ∧ s.round ≤ 4
  listed : 2 ≤ s.round → bytes k.listed.val = s.listed ∧ s.listed.length = (if s.round = 4 then 8000 else 64) * ρ.N ∧ bytes k.sid.val = s.k.sid
  tossed : if s.round ≤ 2 then k.part.val.val = [] else
    (bytes k.part.val.val = s.part ∧ bytes k.sd.val.val = s.sd) ∧ bytes k.salt.val = s.k.salt ∧ bytes k.rho.val = s.rho
variable {k : keygen.KeyGen} {s : Run ρ} (h : Fixed k s)
include h
theorem Fixed.n : k.s.row.n.val = ρ.N ∧ ρ.N ≤ 25 := h.setup.1.row.n
theorem Fixed.lens : k.held.val.length = s.k.held.length ∧ k.dealers.val.length = s.k.held.length ∧ k.seeds.val.val.length = 32 * s.k.held.length ∧
    s.k.held.length ≤ 2 ^ 25 := by
  refine ⟨by simpa [nats] using congrArg List.length h.held.1, by simpa [nats] using congrArg List.length h.held.2, ?_, held_length h.n.2 _⟩
  rw [← bytes_length, h.seeds.1, List.length_flatMap, List.map_congr_left h.seeds.2]; simp [mul_comm]
theorem Fixed.others : keygen.KeyGen.others k ⦃ v => nats v.val = s.others ∧ v.val.length = s.others.length ∧ s.others.length ≤ 25 ∧
    ∀ j ∈ v.val, j.val < ρ.N ∧ j.val ≠ s.k.i ⦄ := spec_mono (others_spec k) fun v e => by
  rw [h.n.1, h.i] at e
  have e : nats v.val = s.others := e
  refine ⟨e, by simpa [nats] using congrArg List.length e, (List.length_filter_le ..).trans (by simpa using h.n.2), fun j hj => ?_⟩
  have : j.val ∈ s.others := e ▸ List.mem_map_of_mem hj
  simpa [Run.others] using this
theorem Fixed.draw (N : Usize) (w : U8) (x : Usize) : keygen.KeyGen.draw N k w x ⦃ r => bytes r.val.val = s.draw (byte w) x.val N.val ⦄ :=
  spec_mono (draw_spec N k w x) fun _ e => by rw [e, h.lasting.2, Run.draw]
theorem Fixed.draw_on (N : Usize) (w : U8) (x : Digest) : keygen.KeyGen.draw_on N k w x ⦃ r => bytes r.val.val = s.drawOn (byte w) (bytes x.val) N.val ⦄ :=
  spec_mono (draw_on_spec N k w x) fun _ e => by rw [e, h.lasting.2, Run.drawOn]
theorem Fixed.pair (j : Usize) (hj : j.val < ρ.N ∧ j.val ≠ s.k.i) (a b : U64) (ha : a.val = 2 ^ k.i.val) (hb : b.val = 2 ^ j.val) :
    (a ||| b).val = 2 ^ s.k.i.val + 2 ^ j.val := by
  rw [UScalar.val_or, ha, hb, h.i]
  refine Nat.eq_of_testBit_eq fun p => ?_
  have := Sd.testBit_word' (U := ({s.k.i, ⟨j.val, hj.1⟩} : Finset (Fin ρ.N))) (p := p)
  rw [word, Finset.sum_pair fun e => hj.2 (congrArg Fin.val e).symm] at this
  rw [Bool.eq_iff_iff, this]; simp [Nat.testBit_two_pow]
theorem Fixed.pair_root (hs : bytes k.sid.val = s.k.sid) (j : Usize) (hj : j.val < ρ.N ∧ j.val ≠ s.k.i) :
    keygen.KeyGen.pair_root k j ⦃ r => bytes r.val.val = s.pairRoot j.val ⦄ := by
  have := h.n; have := h.i; have := s.k.i.2
  unfold keygen.KeyGen.pair_root
  step with Sto.one_shl k.i (by omega) as ⟨a, ha⟩
  step with Sto.one_shl j (by omega) as ⟨b, hb⟩
  simp only [lift, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
  have e := h.pair j hj a b ha hb
  refine spec_mono (key_root_spec s.k k.sid _ _ _ hs (by rw [deref_val]; exact h.held.1) (by rw [deref_val]; exact h.seeds.1) h.seeds.2 ?_) fun r hr => by
    rw [hr, e, Run.pairRoot]
  rw [UScalar.val_or, ha, h.i]; simp
theorem Fixed.same_of (hs : bytes k.sid.val = s.k.sid) (a b j : Usize) (hj : j.val < ρ.N ∧ j.val ≠ s.k.i) (l) : keygen.KeyGen.same_of k a b j l ⦃ x =>
    Hx x "pingo/key-same" (Run.keyed s.k.sid a.val b.val [] (bytes l.1.val, bytes l.2.val.val) ++ s.pairRoot j.val) ⦄ := by
  obtain ⟨v, z⟩ := l
  unfold keygen.KeyGen.same_of
  simp only [lift, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, Nm.full_index]
  refine spec_bind (keyed_spec "pingo/key-same" _ (by decide +kernel) (by decide) (by decide) ..) fun x hx => ?_
  step with h.pair_root hs j hj as ⟨r, hr⟩
  refine spec_mono (with_spec hx _) fun y hy => ?_
  rw [hs, deref_val, to_slice_val r.val, hr] at hy; exact hy

end Kg

end Refine.Pingo
