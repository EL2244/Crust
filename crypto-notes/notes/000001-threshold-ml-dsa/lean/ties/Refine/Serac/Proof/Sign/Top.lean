import Refine.Serac.Proof.Sign.Stage
import Refine.Serac.Proof.View
import Refine.NunatakCores.Proof.Profile.Rows
/-! # The top -/
noncomputable section
namespace Refine.Serac.Proof.Sign
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine serac Refine.SeedEngine Refine.SeedEngine.Proof Fips204
open Refine.SeedEngine.Batch (listed)
open Refine.NunatakCores (Pads keyBytes shifted IsPair block deg slotE slotOf slotF byPlace)
open Refine.NunatakCores.Proof.Sign hiding pads Ready others_lt others_spec pads_spec padQ shift_spec terms_spec opened_spec add_planes_spec plane_spec digits_spec wbit zero_loop packed_spec core_val
open Common (Bytes)
open Refine.Mldsa (read rq Gives AllRed vq)
set_option linter.unusedSectionVars false
variable [X : serac.Ext]

/-- Bit p of plane c of the digit that holds lane p. -/
def wbit (a : attempts.Attempt) (c p : ℕ) : Bool := bit (a.w.val[p / 1536]!).val (64 * (c * 24) + p % 1536)

theorem plane_spec {m : ℕ} (hm : m ≤ 8) (words mask : Slice U64) (a : attempts.Attempt) (w c d : Usize) (hw : w.val = 24) (hc : c.val < m)
    (hd : d.val < 4) (h1 : words.val.length = 96) (h2 : mask.val.length = 24)
    (ha : a.w.val.length = 4 ∧ ∀ v ∈ a.w.val, v.val.length = m * 24) :
    sign.add_planes_loop0_loop0_loop0 ⟨0#usize, w⟩ words a mask w c d ⦃ r a' => a' = a ∧ r.val.length = 96 ∧
      ∀ p, bit r.val p = if p / 1536 = d.val then (bit words.val p ^^ (wbit a c.val p && bit mask.val (p % 1536))) else bit words.val p ⦄ := by
  unfold sign.add_planes_loop0_loop0_loop0
  have hd' : d.val < a.w.val.length := by omega
  have hv := ha.2 _ (List.getElem_mem hd')
  refine index_loop _ (fun k (r : Slice U64) => r.val.length = 96 ∧ ∀ p, bit r.val p = if p / 1536 = d.val ∧ p % 1536 < 64 * k then
    (bit words.val p ^^ (wbit a c.val p && bit mask.val (p % 1536))) else bit words.val p) _ _ _ words (by simp) ⟨h1, by simp⟩ ?_ ?_
  · rintro i it it' s hi e ⟨l, q⟩
    simp only [sign.add_planes_loop0_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨v, ev⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    have : i2.val < v.val.length := by rw [ev, hv, e2, e1, hw]; omega
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    step as ⟨i7, e7⟩
    have b7 : i7.val = d.val * 24 + i.val := by rw [e7, e6, hw]
    have : i7.val < s.val.length := by omega
    step as ⟨i8, e8⟩
    step as ⟨i9, e9⟩
    step as ⟨s', hs⟩
    refine ⟨_, rfl, by simp [hs, l], fun p => ?_⟩
    rw [hs, Slice.set_val_eq, Copy.bit_set _ _ _ (by omega)]
    split
    · rename_i c1
      have old := q p
      rw [if_neg (by omega)] at old
      rw [if_pos (by omega), e9, UScalar.val_xor, Nat.testBit_xor, e5, UScalar.val_and, Nat.testBit_and, e8, e3, e4,
        Copy.bit_at _ _ _ _ (by omega), Copy.bit_at _ _ _ _ (by omega), Copy.bit_at _ _ _ _ (by omega),
        show 64 * i7.val + p % 64 = p by omega, old, wbit, show p / 1536 = d.val by omega, getElem!_pos a.w.val _ hd', ← ev,
        show 64 * i2.val + p % 64 = 64 * (c.val * 24) + p % 1536 by rw [e2, e1, hw]; omega, show 64 * i.val + p % 64 = p % 1536 by omega]
    · rw [q p]
      exact if_congr (by omega) rfl rfl
  · rintro it it' s e ⟨l, q⟩
    simp only [sign.add_planes_loop0_loop0_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, rfl, l, fun p => ?_⟩
    rw [q p]
    exact if_congr (by omega) rfl rfl

theorem planes_spec {m : ℕ} (hm : m ≤ 8) (words mask : Slice U64) (a : attempts.Attempt) (w c n : Usize) (hw : w.val = 24) (hc : c.val < m)
    (hn : n.val ≤ 4) (h1 : words.val.length = 96) (h2 : mask.val.length = 24)
    (ha : a.w.val.length = 4 ∧ ∀ v ∈ a.w.val, v.val.length = m * 24) :
    sign.add_planes_loop0_loop0 ⟨0#usize, n⟩ words a mask w c ⦃ r a' => a' = a ∧ r.val.length = 96 ∧
      ∀ p, bit r.val p = if p / 1536 < n.val then (bit words.val p ^^ (wbit a c.val p && bit mask.val (p % 1536))) else bit words.val p ⦄ := by
  unfold sign.add_planes_loop0_loop0
  refine index_loop _ (fun k (s : Slice U64 × attempts.Attempt) => s.2 = a ∧ s.1.val.length = 96 ∧ ∀ p, bit s.1.val p = if p / 1536 < k then
    (bit words.val p ^^ (wbit a c.val p && bit mask.val (p % 1536))) else bit words.val p) _ _ _ (words, a) (by simp) ⟨rfl, h1, by simp⟩ ?_ ?_
  · rintro d it it' ⟨s, _⟩ hd e ⟨rfl, l, q⟩
    simp only [sign.add_planes_loop0_loop0.body, e, bind_tc_ok]
    refine spec_bind (plane_spec hm s mask _ w c d hw hc (by omega) l h2 ha) ?_
    rintro ⟨r, _⟩ ⟨rfl, g1, g2⟩
    refine (spec_ok _).2 ⟨_, rfl, rfl, g1, fun p => ?_⟩
    have old := q p
    dsimp only at old g2 ⊢
    rw [g2 p, old]
    by_cases c1 : p / 1536 = d.val
    · rw [if_pos c1, if_neg (by omega), if_pos (by omega)]
    · rw [if_neg c1]
      exact if_congr (by omega) rfl rfl
  · rintro it it' ⟨s, _⟩ e ⟨rfl, l, q⟩
    simp only [sign.add_planes_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, l, q⟩

theorem add_planes_spec {m : ℕ} {x : K} (words mask : Slice U64) (a : attempts.Attempt) (e : small.Small) (col : U8) (he : IsSmall e m)
    (hx : IsE m col x) (h1 : words.val.length = 96) (h2 : mask.val.length = 24)
    (ha : a.w.val.length = 4 ∧ ∀ v ∈ a.w.val, v.val.length = m * 24) :
    sign.add_planes words a mask e col ⦃ r => r.val.length = 96 ∧ ∀ p < 6144, bit r.val p =
      (bit words.val p ^^ (bit mask.val (p % 1536) && pr m (x * lane m 24 (a.w.val[p / 1536]!).val (p % 1536)))) ⦄ := by
  unfold sign.add_planes sign.add_planes_loop0
  have hm : m ≤ 8 := he.1.bounds.2.1
  have := core_val
  step as ⟨w, hw⟩
  have hw : w.val = 24 := by omega
  refine index_loop _ (fun k (s : Slice U64 × attempts.Attempt × U8) => s.2.1 = a ∧ IsE m s.2.2 (zeta m ^ k * x) ∧ s.1.val.length = 96 ∧
    ∀ p < 6144, Of m (x * ∑ c ∈ Finset.range k, ((wbit a c p).toNat : K) * zeta m ^ c) ∧ bit s.1.val p =
      (bit words.val p ^^ (bit mask.val (p % 1536) && pr m (x * ∑ c ∈ Finset.range k, ((wbit a c p).toNat : K) * zeta m ^ c))))
    _ _ _ (words, a, col) (by simp) ⟨rfl, by show IsE m col (zeta m ^ 0 * x); rwa [pow_zero, one_mul], h1,
      fun p _ => by simp [of_zero, pr_zero he.1]⟩ ?_ ?_
  · rintro c it it' ⟨s, _, y⟩ hc n ⟨rfl, hy, l, q⟩
    dsimp only at hy l q
    simp only [sign.add_planes_loop0.body, n, bind_tc_ok]
    step as ⟨b, hb⟩
    have hbit : b = 1#u8 ↔ y.val.testBit 0 = true := by
      rw [UScalar.eq_equiv, hb, UScalar.val_and, Nat.testBit, Nat.and_comm]; simp
    have hpr : pr m (zeta m ^ c.val * x) = y.val.testBit 0 := by rw [← hy.2, pr_of he.1 hy.1]
    have hk : ∃ k : Usize, (if b = 1#u8 then ok 4#usize else ok 0#usize : Result Usize) = ok k ∧
        k.val = if y.val.testBit 0 then 4 else 0 := by
      by_cases c1 : b = 1#u8
      · exact ⟨4#usize, if_pos c1, by rw [if_pos (hbit.1 c1)]; rfl⟩
      · exact ⟨0#usize, if_neg c1, by rw [if_neg (mt hbit.2 c1)]; rfl⟩
    obtain ⟨k, ek, hk⟩ := hk
    rw [ek, bind_tc_ok]
    refine spec_bind (planes_spec hm s mask _ w c k hw (he.2.1 ▸ hc) (by rw [hk]; split <;> omega) l h2 ha) ?_
    rintro ⟨r, _⟩ ⟨rfl, g1, g2⟩
    refine spec_bind (double_spec e y he hy) fun y' g3 => ?_
    rw [← mul_assoc, ← pow_succ'] at g3
    refine (spec_ok _).2 ⟨_, rfl, rfl, g3, g1, fun p hp => ?_⟩
    obtain ⟨q1, q2⟩ := q p hp
    dsimp only at g2 ⊢
    rw [g2 p, q2, hk, Finset.sum_range_succ, mul_add]
    cases hb' : wbit _ c.val p
    · simp [q1]
    · have o : Of m (zeta m ^ c.val * x) := ⟨_, hy.1, hy.2⟩
      rw [Bool.toNat_true, Nat.cast_one, one_mul, mul_comm x (zeta m ^ c.val), pr_add he.1 q1 o, hpr]
      refine ⟨q1.add o, ?_⟩
      have : p / 1536 < 4 := by omega
      cases y.val.testBit 0 <;> cases bit mask.val (p % 1536) <;> simp [this]
  · rintro it it' ⟨s, _, y⟩ n ⟨rfl, -, l, q⟩
    simp only [sign.add_planes_loop0.body, n, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, l, fun p hp => ?_⟩
    rw [(q p hp).2, he.2.1]; rfl


theorem cut_spec (W : Words64) {c : nunatak_cores.profile.Profile} (h : NunatakCores.Cores c) (words : Slice U64) (a n : Usize)
    (hw : words.val.length = 96) (hn : a.val + n.val ≤ block c) :
    sign.cut c words a n ⦃ r => r.val.length = (4 * c.stages.val * n.val + 63) / 64 ∧ ∀ i, bit r.val i = (decide (i < 4 * c.stages.val * n.val) &&
      bit words.val (i / n.val / c.stages.val * 1536 + (i / n.val % c.stages.val * block c + a.val + i % n.val))) ⦄ := by
  obtain ⟨b1, -, -, b4, b5, b6⟩ := h.block_eq
  have big := @usize_big
  have most : 4 * c.stages.val * n.val ≤ 6144 := by nlinarith
  have hcore := core_val
  unfold sign.cut
  step as ⟨i, ei⟩
  have : i.val * n.val = 4 * c.stages.val * n.val := by rw [ei]
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  step with alloc.vec.from_elem_spec core.clone.CloneU64 0#u64 i2 rfl as ⟨out, eo, lo⟩
  step as ⟨i3, e3⟩
  have lo : out.val.length = (4 * c.stages.val * n.val + 63) / 64 := by simp at lo; omega
  unfold sign.cut_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec U64) => r.val.length = (4 * c.stages.val * n.val + 63) / 64 ∧ ∀ i, bit r.val i = (decide (i < k * n.val) &&
      bit words.val (i / n.val / c.stages.val * 1536 + (i / n.val % c.stages.val * block c + a.val + i % n.val)))) _ _ _ _ (by simp)
    ⟨lo, fun p => by rw [bit_eq, eo, Residue.replicate_zero (z := 0#u64) rfl]; simp⟩ ?_ ?_
  · rintro k it it' r hk e ⟨l, q⟩
    have d1 : k.val / c.stages.val < 4 := Nat.div_lt_of_lt_mul (by omega)
    have d2 : (k.val % c.stages.val + 1) * block c ≤ 1536 := b1 ▸ Nat.mul_le_mul_right _ (Nat.mod_lt _ (by omega))
    have d3 : (k.val + 1) * n.val ≤ 4 * c.stages.val * n.val := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at d2 d3
    simp only [sign.cut_loop.body, e, bind_tc_ok, lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
    refine spec_bind (Usize.div_spec k (by omega)) fun j0 f0 => spec_bind (Usize.mul_spec (by rw [hcore]; omega)) fun j1 f1 =>
      spec_bind (Usize.rem_spec k (by omega)) fun j2 f2 => spec_bind (NunatakCores.Proof.block_spec' h) fun j3 f3 => ?_
    rw [hcore] at f1
    have : j2.val * j3.val = k.val % c.stages.val * block c := by rw [f2, f3]
    refine spec_bind (Usize.mul_spec (by omega)) fun j4 f4 => spec_bind (Usize.add_spec (by omega)) fun j5 f5 =>
      spec_bind (Usize.add_spec (by omega)) fun j6 f6 => spec_bind (Usize.mul_spec (by omega)) fun j7 f7 => ?_
    refine spec_bind (copy_bits_spec W _ words j7 j6 n (by show r.val.length < _; omega) (by omega) (by show _ ≤ 64 * r.val.length; omega) (by omega)
      fun p _ => (q _).trans (by simp [f7])) fun s ⟨g1, g2⟩ => (spec_ok _).2 ⟨_, rfl, g1.trans l, fun p => (g2 p).trans ?_⟩
    rw [Nat.succ_mul]
    split
    · rename_i c1
      have u1 : p / n.val = k.val := Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul]; omega)
      have u2 := Nat.div_add_mod p n.val
      rw [u1, Nat.mul_comm] at u2
      rw [decide_eq_true (by omega), Bool.true_and, u1]
      congr 1; omega
    · refine (q p).trans ?_
      congr 2; simp; omega
  · rintro it it' r e h
    simp only [sign.cut_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, e3 ▸ h⟩

theorem digits_spec (W : Words64) {sh : key.Share} {L : view.Limits} (a : attempts.Attempt) (x : Usize × Usize × U32) (h : FitShare sh)
    (hL : IsLimits L sh.group.profile) (ha : FitAttempt sh.group.profile a) (hx : x.1.val + x.2.1.val ≤ block sh.group.profile.cores)
    (hO : x.2.2.val < 2 ^ N sh.group.profile) : sign.digits sh L a x ⦃ r =>
      r.val.length = (4 * stages sh.group.profile * x.2.1.val + 63) / 64 ∧ wide r.val = topBits sh a (part x) ⦄ := by
  have row := h.group.row
  have hc := row.cores
  have := row.sizes; have := h.me; have := hc.degree.2
  have hcore := core_val
  obtain ⟨b1, -, -, b4, b5, b6⟩ := hc.block_eq
  obtain ⟨f, n, O⟩ := x
  unfold sign.digits
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step with alloc.vec.from_elem_spec core.clone.CloneU64 0#u64 i1 rfl as ⟨words, hz, l0⟩
  have l0 : words.val.length = 96 := by simp at l0; omega
  refine spec_bind (NunatakCores.Proof.small_spec' hc) fun e he => ?_
  unfold sign.digits_loop
  refine spec_bind (index_loop _ (fun k (v : alloc.vec.Vec U64) => v.val.length = 96 ∧ ∀ p < 6144, bit v.val p =
      (decide (slotOf sh.group.profile.cores (block sh.group.profile.cores) (p % 1536 % block sh.group.profile.cores) < k) &&
      pr (deg sh.group.profile.cores) (weightAt sh O.val (p % 1536) * lane (deg sh.group.profile.cores) 24 (a.w.val[p / 1536]!).val (p % 1536))))
    (fun r : (Usize × Usize × U32) × alloc.vec.Vec U64 => r.1 = (f, n, O) ∧ r.2.val.length = 96 ∧ ∀ p < 6144, bit r.2.val p =
      pr (deg sh.group.profile.cores) (weightAt sh O.val (p % 1536) * lane (deg sh.group.profile.cores) 24 (a.w.val[p / 1536]!).val (p % 1536)))
    _ _ words (by simp) ⟨l0, fun p _ => by rw [bit_eq, hz, Residue.replicate_zero (z := 0#u64) rfl]; simp⟩ ?_ ?_) ?_
  · rintro s it it' v hs ex ⟨l, q⟩
    have hs' : s.val < L.slots.val.length := hL.slots ▸ hs
    simp only [sign.digits_loop.body, ex, alloc.vec.Vec.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (vec_at L.slots s hs') ?_
    rintro ⟨rs, mask⟩ ep
    have m2 := (hL.slot s.val hs').2
    rw [← ep] at m2
    refine spec_bind (NunatakCores.Proof.slotE_spec' s hc hs) fun y hy => ?_
    refine spec_bind (lagrange_atE_spec (N sh.group.profile) e O sh.me y he hy (by simp only [N, slots] at *; omega) hO h.me (by omega)) fun col hcol => ?_
    refine spec_bind (add_planes_spec _ mask.to_slice a e col he hcol l (by simp) ha.w) ?_
    rintro r ⟨g3, g4⟩
    refine (spec_ok _).2 ⟨_, rfl, g3, fun p hp => ?_⟩
    show bit r.val p = _
    rw [g4 p hp, to_slice_val, m2 _ (by omega)]
    show (bit v.val p ^^ _) = _
    rw [q p hp]
    by_cases c : slotOf sh.group.profile.cores (block sh.group.profile.cores) (p % 1536 % block sh.group.profile.cores) = s.val
    · simp [c, weightAt]
    · simp only [c, decide_false, Bool.false_and, Bool.xor_false]
      congr 1; simp; omega
  · rintro it it' v ex ⟨l, q⟩
    simp only [sign.digits_loop.body, ex, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, l, fun p hp => by rw [q p hp, decide_eq_true (hc.slotOf_lt (.inr rfl) _), Bool.true_and]⟩
  rintro ⟨_, w⟩ ⟨rfl, l, q⟩
  refine spec_bind (cut_spec W hc _ f n (by rw [deref_val]; exact l) hx) fun r ⟨g1, g2⟩ =>
    spec_bind (wipe_vec _ (fun _ => ⟨_, rfl⟩) _) fun _ _ => (spec_ok _).2 ⟨g1, Nat.eq_of_testBit_eq fun p => ?_⟩
  rw [topBits, Nat.testBit_ofBits]
  refine (g2 p).trans ?_
  show _ = dite (p < 4 * sh.group.profile.cores.stages.val * n.val) (fun _ => pr _ (weightAt sh O.val
    (p / n.val % sh.group.profile.cores.stages.val * block sh.group.profile.cores + f.val + p % n.val) * lane _ 24
    (a.w.val[p / n.val / sh.group.profile.cores.stages.val]!).val
    (p / n.val % sh.group.profile.cores.stages.val * block sh.group.profile.cores + f.val + p % n.val))) fun _ => false
  split
  · rename_i hp
    have n0 : 0 < n.val := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hp)
    have d1 : p / n.val / sh.group.profile.cores.stages.val < 4 := Nat.div_lt_of_lt_mul (by
      rw [Nat.mul_comm]; exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]))
    have d2 : (p / n.val % sh.group.profile.cores.stages.val + 1) * block sh.group.profile.cores ≤ 1536 :=
      b1 ▸ Nat.mul_le_mul_right _ (Nat.mod_lt _ (by omega))
    have d3 := Nat.mod_lt p n0
    rw [Nat.succ_mul] at d2
    dsimp only at hx
    generalize p / n.val / sh.group.profile.cores.stages.val = d at d1 ⊢
    generalize hl : p / n.val % sh.group.profile.cores.stages.val * block sh.group.profile.cores + f.val + p % n.val = l'
    rw [decide_eq_true hp, Bool.true_and, deref_val, q _ (by omega), show (d * 1536 + l') % 1536 = l' by omega, show (d * 1536 + l') / 1536 = d by omega]
  · rename_i hp
    rw [decide_eq_false hp, Bool.false_and]

theorem pad_bits_spec (words : Slice U64) (s : mldsa.keccak.Stream) (n : Usize) {t i} (hs : Gives s t i) (hn : n.val ≤ 8 * words.val.length) :
    sign.pad_bits words s n ⦃ r s' => r.val.length = words.val.length ∧ wide r.val = wide words.val ^^^ number (read t i n.val) ∧
      Gives s' t (i + n.val) ⦄ := by
  unfold sign.pad_bits
  step with alloc.vec.from_elem_spec core.clone.CloneU8 0#u8 n rfl as ⟨p0, _, lp⟩
  have lp : p0.val.length = n.val := by simpa using lp
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  refine spec_bind (Mldsa.squeeze_spec s _ hs) ?_
  rintro ⟨s', pad⟩ ⟨hl, hp, hs'⟩
  change pad.val.length = p0.val.length at hl
  change bytes pad.val = read t i p0.val.length at hp
  change Gives s' t (i + p0.val.length) at hs'
  rw [lp] at hl hp hs'
  simp only [uncurry_apply_pair]
  unfold sign.pad_bits_loop
  refine spec_bind (index_loop _ (fun k (v : Slice U64) => v.val.length = words.val.length ∧
    ∀ p, bit v.val p = (bit words.val p ^^ (decide (p < 8 * k) && (number (bytes pad.val)).testBit p)))
    (fun v => v.val.length = words.val.length ∧ wide v.val = wide words.val ^^^ number (bytes pad.val)) _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_)
    fun r hr => spec_bind (wipe_vec _ (fun _ => ⟨_, rfl⟩) _) fun _ _ => (spec_ok _).2 ⟨hr.1, hp ▸ hr.2, hs'⟩
  · rintro k it it' v hk e ⟨l, h2⟩
    simp only [sign.pad_bits_loop.body, e, bind_tc_ok]
    refine spec_bind (vec_at _ k (show k.val < pad.val.length by omega)) fun y hy => ?_
    have hy : y = pad.val[k.val] := hy
    step as ⟨y1, hy1⟩
    step as ⟨r, hr⟩
    step as ⟨sh, hsh⟩
    step as ⟨y2, hy2⟩
    step as ⟨j, hj⟩
    step as ⟨x, hx⟩
    step as ⟨x1, hx1⟩
    step as ⟨z, hb⟩
    refine ⟨_, rfl, by simp [hb, l], fun p => ?_⟩
    have e1 : y1.val = y.val := by rw [hy1]; simp
    rw [hb, Slice.set_val_eq, Copy.bit_set _ _ _ (by omega)]
    split
    · rename_i c
      have old := h2 p
      rw [bit_eq v.val, c, getElem!_pos _ _ (by omega), ← hx] at old
      rw [hx1, UScalar.val_xor, Nat.testBit_xor, old, hy2, show U64.size = 2 ^ 64 by simp [U64.size, U64.numBits], Nat.testBit_mod_two_pow,
        Nat.testBit_shiftLeft, e1, hy, Take.byte_digit, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
      by_cases c1 : p < 8 * k.val
      · simp [c1, show p < 8 * (k.val + 1) by omega, show ¬ p % 64 ≥ sh.val by omega]
      · by_cases c2 : p < 8 * (k.val + 1)
        · simp [c1, c2, show p % 64 ≥ sh.val by omega, show p % 64 - sh.val < 8 by omega, show p % 64 < 64 by omega,
            show p % 64 - sh.val + 8 * k.val = p by omega]
        · simp [c1, c2, show ¬ p % 64 - sh.val < 8 by omega]
    · rw [h2]; congr 2; simp; omega
  · rintro it it' v e ⟨l, h2⟩
    simp only [sign.pad_bits_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨v, rfl, l, Nat.eq_of_testBit_eq fun p => ?_⟩
    rw [Nat.testBit_xor]
    show bit _ p = (bit _ p ^^ _)
    rw [h2 p]
    by_cases c : p < 8 * n.val
    · simp [c]
    · rw [Nat.testBit_lt_two_pow ((Take.number_lt' pad.val).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))]
      simp

/-- The words of each own block hold its number. -/
def Tops (sh : key.Share) (S : ℕ) (v : List (alloc.vec.Vec U64)) (x : ℕ → ℕ) : Prop := v.length = (own sh S).length ∧
  ∀ b < (own sh S).length, (v[b]!).val.length = (4 * stages sh.group.profile * (own sh S)[b]!.2.1 + 63) / 64 ∧ wide (v[b]!).val = x b

theorem pad_top_spec (W : Words64) {st sh layer L} (h : Signer sh layer L st.signers.val) (o : Slice (Usize × Usize × U32)) (l : Usize)
    (tops : Slice (alloc.vec.Vec U64)) {x} (ho : o.val.map part = own sh st.signers.val) (hl : l.val < N sh.group.profile)
    (hv : Tops sh st.signers.val tops.val x) : sign.Step.pad_top st sh layer L o l tops ⦃ r =>
      Tops sh st.signers.val r.val fun b => x b ^^^ topPad sh (keyBytes layer.val) st.signers.val (bytes st.d.val) l.val b ⦄ := by
  have row := h.share.group.row
  have := h.ready.small
  have lo : o.val.length = (own sh st.signers.val).length := by rw [← ho, List.length_map]
  unfold sign.Step.pad_top sign.Step.pad_top_loop
  refine spec_bind (pads_spec h.ready l 0#usize _ (by constructor <;> decide +kernel) hl (by decide)) fun t ht => ?_
  refine index_loop _ (fun k (z : Slice (alloc.vec.Vec U64) × mldsa.keccak.Stream) =>
    Gives z.2 ((pads st sh layer).tape "serac/top" 0 l.val)
      ((((own sh st.signers.val).take k).filter (·.2.2.testBit l.val)).map (topBytes sh.group.profile)).sum ∧
    Tops sh st.signers.val z.1.val fun b => if b < k then x b ^^^ topPad sh (keyBytes layer.val) st.signers.val (bytes st.d.val) l.val b else x b)
    _ _ _ _ (by simp) ⟨ht, hv⟩ ?_ ?_
  · rintro k it it' ⟨y, u⟩ hk en ⟨g1, g2, g3⟩
    have hk : k.val < (own sh st.signers.val).length := by simpa [lo] using hk
    dsimp only at g1 g2 g3
    obtain ⟨⟨f, m, O⟩, et, ex⟩ := spec_imp_exists (part_at ho k hk)
    have ex' : (own sh st.signers.val)[k.val]! = part (f, m, O) := by rw [getElem!_pos (own sh st.signers.val) _ hk, ex]
    have fits := blocks_within row _ (List.mem_of_mem_filter (List.getElem_mem hk))
    have := row.cores.block_eq
    simp only [sign.Step.pad_top_loop.body, en, et, bind_tc_ok, uncurry_apply_pair, ← bind_assoc (O >>> l)]
    refine spec_bind (bit_one O l (by omega)) fun c hc => ?_
    rw [List.take_succ_eq_append_getElem hk, List.filter_append, List.map_append, List.sum_append, ← ex]
    split
    · rename_i c1
      refine spec_bind (Slice.index_mut_usize_spec y k (by simp; omega)) ?_
      rintro ⟨w, back⟩ ⟨ew, eb⟩
      simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair] at ew eb ⊢
      obtain ⟨q1, q2⟩ := g3 k.val hk
      rw [getElem!_pos y.val _ (by omega), ← ew, ex'] at q1
      rw [getElem!_pos y.val _ (by omega), ← ew, if_neg (lt_irrefl _)] at q2
      refine spec_bind (top_bytes_spec W (f, m, O) row h.limits (by rw [← ex] at fits; simp only [part] at fits ⊢; omega)) fun n en => ?_
      refine spec_bind (pad_bits_spec _ u n g1 (by show _ ≤ 8 * w.val.length; rw [q1, en, topBytes]; omega)) ?_
      rintro ⟨r, u'⟩ ⟨p1, p2, p3⟩
      refine (spec_ok _).2 ⟨_, rfl, by simpa [part, hc.1 c1, en] using p3, by simp [eb, g2], fun b hb => ?_⟩
      dsimp only at p1 p2 ⊢
      rw [eb, Slice.set_val_eq]
      by_cases cb : b = k.val
      · subst cb
        rw [show (y.val.set k.val ⟨r⟩)[k.val]! = (⟨r⟩ : alloc.vec.Vec U64) by simp [show k.val < y.val.length by omega], if_pos (by omega), topPad, ex', if_pos (by exact hc.1 c1), ← q2, ← en]
        exact ⟨p1.trans q1, p2⟩
      · rw [show (y.val.set k.val ⟨r⟩)[b]! = y.val[b]! by simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm cb)], if_congr (show b < k.val + 1 ↔ b < k.val by omega) rfl rfl]
        exact g3 b hb
    · rename_i c1
      refine (spec_ok _).2 ⟨_, rfl, by simpa [part, mt hc.2 c1] using g1, g2, fun b hb => ⟨(g3 b hb).1, (g3 b hb).2.trans ?_⟩⟩
      by_cases cb : b = k.val
      · subst cb
        beta_reduce
        rw [if_neg (lt_irrefl _), if_pos (by omega), topPad, ex', if_neg (by exact mt hc.2 c1), Nat.xor_zero]
      · exact if_congr (by omega) rfl rfl
  · rintro it it' ⟨y, u⟩ en ⟨-, g2, g3⟩
    simp only [sign.Step.pad_top_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g2, fun b hb => ⟨(g3 b hb).1, (g3 b hb).2.trans (if_pos (by simpa [lo] using hb))⟩⟩

theorem put_digits_spec (W : Words64) (out : alloc.vec.Vec U8) (words : Slice U64) (n : Usize) (ho : out.val.length < 2 ^ 60)
    (hn : n.val < 2 ^ 60) (hw : words.val.length = (n.val + 63) / 64) :
    sign.put_digits out words n ⦃ o _ => bytes o.val = bytes out.val ++ le ((n.val + 7) / 8) (wide words.val % 2 ^ n.val) ⦄ := by
  unfold sign.put_digits
  step as ⟨b, hb⟩
  refine spec_bind (Pₘ := fun r : Slice U64 => r.val.length = words.val.length ∧ wide r.val = wide words.val % 2 ^ n.val) ?_ fun r ⟨l, e⟩ =>
    spec_bind (put_bits_spec W out r n ho (by omega) hn) fun o h => (spec_ok _).2 (e ▸ h)
  split
  · rename_i c
    have c : n.val % 64 = 0 := by simpa [c] using hb
    exact (spec_ok _).2 ⟨rfl, (Nat.mod_eq_of_lt ((wide_lt _).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))).symm⟩
  · rename_i c
    have c : n.val % 64 ≠ 0 := by simpa [c] using hb
    step as ⟨i, ei⟩
    step as ⟨i1, e1⟩
    have e1 : i1.val = 2 ^ i.val := by
      rw [e1, Nat.one_shiftLeft, show U64.size = 2 ^ 64 by simp [U64.size, U64.numBits], Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))]
    have := Nat.two_pow_pos i.val
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨x, ex⟩
    step as ⟨y, ey⟩
    step as ⟨r, er⟩
    refine ⟨by simp [er], Nat.eq_of_testBit_eq fun p => ?_⟩
    rw [Nat.testBit_mod_two_pow]
    show bit r.val p = (_ && bit words.val p)
    rw [er, Slice.set_val_eq, Copy.bit_set _ _ _ (by omega)]
    split
    · rw [ey, UScalar.val_and, Nat.testBit_and, e2, e1, Nat.testBit_two_pow_sub_one, ex, Copy.bit_at _ _ _ _ (by omega),
        show 64 * i3.val + p % 64 = p by omega, Bool.and_comm]
      congr 1; simp; omega
    · by_cases c2 : p < n.val
      · simp [c2]
      · rw [decide_eq_false c2, Bool.false_and]
        exact Nat.testBit_lt_two_pow ((wide_lt _).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))

theorem top_spec (W : Words64) {st sh layer L} (h : Signer sh layer L st.signers.val) (v : view.View) (a : attempts.Attempt)
    (out : alloc.vec.Vec U8) (hv : FitView sh.group.profile st.signers.val v) (ha : FitAttempt sh.group.profile a) (ho : out.val.length < 2 ^ 59) :
    sign.Step.top st sh layer L v a out ⦃ r => bytes r.val = bytes out.val ++ topMessage sh (keyBytes layer.val) st.signers.val (bytes st.d.val) a ⦄ := by
  have row := h.share.group.row
  have rd := h.ready
  have := rd.small; have := rd.me; have := row.stages; have := row.cores.block_eq
  have big := @usize_big
  have few : (own sh st.signers.val).length ≤ 17 := (List.length_filter_le ..).trans (blocks_length row)
  have fits : ∀ p ∈ own sh st.signers.val, p.1 + p.2.1 ≤ block sh.group.profile.cores ∧ p.2.2 < 2 ^ N sh.group.profile := fun p hp =>
    ⟨blocks_within row p (List.mem_of_mem_filter hp), ((inBounds_holds _ _ row h.signs.1).2.2.2.1 p (List.mem_of_mem_filter hp)).2.1⟩
  unfold sign.Step.top
  refine spec_bind (opens_spec _ sh.me (by omega)) fun o eo => spec_bind (others_spec rd L) fun ot eot => ?_
  rw [deref_val, hv.parts, ← own] at eo
  have lo : o.val.length = (own sh st.signers.val).length := by rw [← eo, List.length_map]
  have lot : ot.val.length = (pads st sh layer).others.length := by rw [← eot, nats_length]
  have at' (i : Usize) (hi : i.val < (own sh st.signers.val).length) :
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) o i ⦃ x => part x = (own sh st.signers.val)[i.val] ⦄ :=
    spec_mono (vec_at o i (by omega)) fun x e => by simp only [← eo, List.getElem_map, e]
  unfold sign.Step.top_loop0 sign.Step.top_loop1 sign.Step.top_loop2
  refine spec_bind (index_loop _ (fun k (t : alloc.vec.Vec (alloc.vec.Vec U64)) => t.val.length = k ∧ ∀ b < k,
    (t.val[b]!).val.length = (4 * stages sh.group.profile * (own sh st.signers.val)[b]!.2.1 + 63) / 64 ∧
    wide (t.val[b]!).val = topBits sh a (own sh st.signers.val)[b]!)
    (fun t => Tops sh st.signers.val t.val fun b => topBits sh a (own sh st.signers.val)[b]!) _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_) fun t0 h0 => ?_
  · rintro k it it' t hk e ⟨g1, g2⟩
    have hk : k.val < (own sh st.signers.val).length := by simpa [lo] using hk
    simp only [sign.Step.top_loop0.body, e, bind_tc_ok]
    refine spec_bind (at' k hk) fun x ex => ?_
    have f := fits _ (ex ▸ List.getElem_mem hk)
    refine spec_bind (digits_spec W a x h.share h.limits ha f.1 f.2) fun w hw => spec_bind (alloc.vec.Vec.push_spec t w (by omega)) fun t' et =>
      (spec_ok _).2 ⟨_, rfl, by simp [et, g1], fun b hb => ?_⟩
    by_cases c : b = k.val
    · rw [c, getElem!_pos (own sh st.signers.val) _ hk, ← ex, et, show (t.val ++ [w])[k.val]! = w by simp [← g1]]; exact hw
    · rw [et, show (t.val ++ [w])[b]! = t.val[b]! by simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (show b < t.val.length by omega)]]
      exact g2 b (by omega)
  · rintro it it' t e ⟨g1, g2⟩
    simp only [sign.Step.top_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [lo] using g1, by simpa [lo] using g2⟩
  refine spec_bind (index_loop _ (fun k (t : alloc.vec.Vec (alloc.vec.Vec U64)) => Tops sh st.signers.val t.val fun b =>
    ((pads st sh layer).others.take k).foldl (fun n l => n ^^^ topPad sh (keyBytes layer.val) st.signers.val (bytes st.d.val) l b)
      (topBits sh a (own sh st.signers.val)[b]!)) (fun t => Tops sh st.signers.val t.val fun b => (pads st sh layer).others.foldl
      (fun n l => n ^^^ topPad sh (keyBytes layer.val) st.signers.val (bytes st.d.val) l b) (topBits sh a (own sh st.signers.val)[b]!))
    _ _ _ (by simp) h0 ?_ ?_) fun t1 h1 => ?_
  · rintro j it it' t hj e g
    have hj : j.val < (pads st sh layer).others.length := by simpa [lot] using hj
    simp only [sign.Step.top_loop1.body, e, bind_tc_ok, lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
    refine spec_bind (at_list eot j hj) fun l el => spec_bind (pad_top_spec W h _ l _ (by rw [deref_val]; exact eo)
      (el ▸ others_lt rd _ (List.getElem_mem _)) g) fun r hr => (spec_ok _).2 ⟨_, rfl, ?_⟩
    simp only [List.take_succ_eq_append_getElem hj, List.foldl_append, List.foldl_cons, List.foldl_nil, ← el]
    exact hr
  · rintro it it' t e g
    simp only [sign.Step.top_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [lot])] at g⟩
  obtain ⟨g, hg⟩ : ∃ g, (fun x : Part × ℕ => le (topBytes sh.group.profile x.1) ((pads st sh layer).others.foldl (fun n l => n ^^^
    topPad sh (keyBytes layer.val) st.signers.val (bytes st.d.val) l x.2) (topBits sh a x.1) % 2 ^ (4 * stages sh.group.profile * x.1.2.1))) = g := ⟨_, rfl⟩
  refine spec_bind (index_loop _ (fun k (z : alloc.vec.Vec U8 × alloc.vec.Vec (alloc.vec.Vec U64)) => z.1.val.length ≤ out.val.length + 2400 * k ∧
    bytes z.1.val = bytes out.val ++ ((own sh st.signers.val).zipIdx.take k).flatMap g ∧ z.2.val.length = t1.val.length ∧
    ∀ b, k ≤ b → z.2.val[b]! = t1.val[b]!)
    (fun z => bytes z.1.val = bytes out.val ++ topMessage sh (keyBytes layer.val) st.signers.val (bytes st.d.val) a)
    _ _ _ (by simp) ⟨by simp, by simp, rfl, fun _ _ => rfl⟩ ?_ ?_) fun ⟨_, _⟩ h =>
      spec_bind (wipe_vec _ (fun v => (spec_imp_exists (wipe_vec _ (fun _ => ⟨_, rfl⟩) v)).imp fun _ e => e.1) _) fun _ _ => (spec_ok _).2 h
  · rintro k it it' ⟨u, t⟩ hk e ⟨g1, g2, g3, g4⟩
    have hk : k.val < (own sh st.signers.val).length := by simpa [lo] using hk
    have l1 := h1.1
    dsimp only at g1 g2 g3 g4
    simp only [sign.Step.top_loop2.body, e, bind_tc_ok]
    step as ⟨w, back, ew, eb⟩
    simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
    refine spec_bind (Usize.mul_spec (by simp only [stages] at *; simp; omega)) fun i1 e1 => spec_bind (at' k hk) ?_
    rintro ⟨f, m, O⟩ ex
    have f' := (fits _ (ex ▸ List.getElem_mem hk)).1
    have most : 4 * stages sh.group.profile * m.val ≤ 4 * 3 * 1536 := Nat.mul_le_mul (by omega) (by simp only [part] at f'; omega)
    have e1 : i1.val = 4 * stages sh.group.profile := e1
    refine spec_bind (Usize.mul_spec (by rw [e1]; omega)) fun n en => ?_
    rw [e1] at en
    obtain ⟨q1, q2⟩ := h1.2 k.val hk
    beta_reduce at q2
    rw [← g4 _ le_rfl, getElem!_pos t.val _ (by omega), ← ew, getElem!_pos (own sh st.signers.val) _ hk, ← ex] at q1 q2
    refine spec_bind (put_digits_spec W u _ n (by omega) (by omega) (en ▸ q1)) ?_
    rintro ⟨u', s⟩ hu
    have lu := congrArg List.length hu
    simp only [bytes_length, List.length_append, le_length] at lu
    refine (spec_ok _).2 ⟨_, rfl, by dsimp only at lu ⊢; omega, ?_, by simp [eb, g3], fun b hb => ?_⟩
    · rw [List.take_succ_eq_append_getElem (by simpa using hk), List.flatMap_append, ← List.append_assoc, ← g2, List.flatMap_singleton,
        List.getElem_zipIdx, ← hg, ← ex, Nat.zero_add]
      exact hu.trans (by rw [en]; exact congrArg (fun z => _ ++ le _ (z % _)) q2)
    · rw [← g4 b (by omega), eb]
      simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (show k.val ≠ b by omega)]
  · rintro it it' ⟨u, t⟩ e ⟨-, g2, -⟩
    simp only [sign.Step.top_loop2.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [lo]), ← hg] at g2⟩

end Refine.Serac.Proof.Sign
