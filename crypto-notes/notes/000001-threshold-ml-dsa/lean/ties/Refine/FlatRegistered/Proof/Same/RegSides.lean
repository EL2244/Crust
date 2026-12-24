-- Copied by test/flat-copies.py. Do not edit.
import Refine.FlatRegistered.Proof.Same.RegRequire
import Refine.FlatRegistered.Proof.Same.RegKernels
import Refine.FlatRegistered.Proof.Same.Digest
import Refine.FlatRegistered.Proof.Same.Weights
import Refine.FlatRegistered.Proof.Same.Run
/-! # The sums that read no proof word -/
noncomputable section
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result Finset Rust Aggregate.Iop Refine.Aggregate Refine.Flat aggregate_flat_verify_registered
open Aggregate.Registered (Pub Mid cutOf onPlace pointQ pointP)
open Aggregate.Flat (eqR cat)

theorem eight_spec {p : ℕ → Fq} (v : Slice fq.F) (hv : Pt IsF v.val 8 p) :
    registered.rounds.eight v ⦃ r => ∃ a, r = .Ok a ∧ Pt IsF a.val 8 p ⦄ := by
  unfold registered.rounds.eight
  have hl := hv.1
  have e : v.len = primes.COEFFICIENT_BITS := UScalar.eq_of_val_eq (by simp [primes.COEFFICIENT_BITS, hl])
  simp only [e, need_eq, decide_true, if_true, bind_tc_ok, branch_ok]
  refine WP.spec_bind (at_slice hv 0#usize (by decide)) fun _ a0 => WP.spec_bind (at_slice hv 1#usize (by decide)) fun _ a1 => ?_
  refine WP.spec_bind (at_slice hv 2#usize (by decide)) fun _ a2 => WP.spec_bind (at_slice hv 3#usize (by decide)) fun _ a3 => ?_
  refine WP.spec_bind (at_slice hv 4#usize (by decide)) fun _ a4 => WP.spec_bind (at_slice hv 5#usize (by decide)) fun _ a5 => ?_
  refine WP.spec_bind (at_slice hv 6#usize (by decide)) fun _ a6 => WP.spec_bind (at_slice hv 7#usize (by decide)) fun _ a7 => ?_
  refine (WP.spec_ok _).2 ⟨_, rfl, rfl, fun i hi => ?_⟩
  interval_cases i
  exacts [a0, a1, a2, a3, a4, a5, a6, a7]
theorem reg_ring_weights_spec {key : ℕ → Fq} (keys : Array fq.F 7#usize) (hk : Pt IsF keys.val 7 key) {a : fq.F} {x : Fq}
    (ha : IsF a x) : registered.rounds.ring_weights keys a ⦃ r => Pt IsF r.val 13 fun k => if k < 6 then key k else
      if k < 12 then x * algebraMap (ZMod 8380417) Fq 32⁻¹ * A.x ^ (k - 6) else x * A.x ^ 6 ⦄ := by
  unfold registered.rounds.ring_weights
  refine WP.spec_bind (at_array hk 0#usize (by decide)) fun _ a0 => WP.spec_bind (at_array hk 1#usize (by decide)) fun _ a1 => ?_
  refine WP.spec_bind (at_array hk 2#usize (by decide)) fun _ a2 => WP.spec_bind (at_array hk 3#usize (by decide)) fun _ a3 => ?_
  refine WP.spec_bind (at_array hk 4#usize (by decide)) fun _ a4 => WP.spec_bind (at_array hk 5#usize (by decide)) fun _ a5 => ?_
  refine WP.spec_bind (ring_weights_whole (v := fun k => if k < 6 then key k else x) _ ⟨rfl, fun i hi => ?_⟩) fun w hw => ?_
  · interval_cases i
    exacts [a0, a1, a2, a3, a4, a5, ha]
  refine WP.spec_bind (times_power_of_x_spec ha mldsa.K (by rw [K_val]; decide)) fun y hy => ?_
  refine pt_push (hw.congr fun i hi => ?_) (by rwa [K_val] at hy) (by decide)
  by_cases c : i < 6 <;> simp only [c, hi, if_true, if_false, lt_self_iff_false]

variable [X : Ext] {P : Pub} {g : ℕ} {R : Type} (rn : run.Runner R) (u : R)
variable {x : Tape.Points Fq Fp} {pl : Flat203.Reg.Places Fq Fp} {f : Flat203.Reg.Folds Fq Fp}
  {st : registered.statement.Statement} {pts : primes.Rounds} {places : registered.rounds.Places} {folds : registered.rounds.Folds}
  {first : Flat203.Reg.Queried Fq Fp → Fq × Fp}

omit X in
theorem RegStIs.sizes (hs : RegStIs st P g) : 6 ≤ P.n ∧ P.n ≤ 14 ∧ P.s ≤ P.slots ∧ P.slots ≤ 2 ^ P.n ∧ 2 ^ P.n ≤ 2 ^ 14 ∧
    st.indices.val.length = P.s := by
  obtain ⟨h, -, h2, -⟩ := hs.pin.ok
  have : 6 ≤ P.n ∧ P.n ≤ 14 := by
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    omega
  exact ⟨this.1, this.2, Nat.le_add_right _ _, h2, Nat.pow_le_pow_right (by omega) this.2, by simpa using congrArg List.length hs.indices⟩
omit X in
theorem RegStIs.slots (hs : RegStIs st P g) : st.slots ⦃ r => r.val = P.slots ⦄ := by
  obtain ⟨-, -, h1, h2, h3, h4⟩ := hs.sizes
  refine WP.spec_mono (slots_spec hs.pin.digest st.indices.len (by simp; omega)) fun r hr => ?_
  rw [hr, hs.pin.n]; simp [h4, Pub.slots, Pub.cut]

theorem reg_key_side_spec (hs : RegStIs st P g) (hx : RoundsIs pts P.n (4 + P.cut.lc) true (Flat203.Reg.shownAt B P) x)
    (hp : PlacesIs places pl) : registered.rounds.key_side st pts places ⦃ r => ∃ w t cv, r = .Ok (w, t, cv) ∧
      Pt IsF w.val 13 (Flat203.Reg.weightOf A x pl) ∧ Pt IsF t.val 256 (onPlace x.rho x.xu) ∧
      IsF cv (Flat203.Reg.target A P x pl) ⦄ := by
  obtain ⟨-, hn, h1, h2, -, h4⟩ := hs.sizes
  have cK := K_val
  have cL := L_val
  unfold registered.rounds.key_side registered.rounds.plain.Transform.new registered.rounds.plain.Transform.total
  refine WP.spec_bind (eight_spec _ (deref_val _ ▸ hx.rho)) ?_
  rintro _ ⟨rho, rfl, hrho⟩
  simp only [branch_ok, bind_tc_ok]
  refine WP.spec_bind (eight_spec _ (deref_val _ ▸ hx.xu)) ?_
  rintro _ ⟨xu, rfl, hxu⟩
  simp only [branch_ok, bind_tc_ok, lift, bind_assoc]
  refine WP.spec_bind (below_spec _ (deref_val _ ▸ hx.xs) (by omega) _ (by simp; omega)) fun set hset => ?_
  rw [show st.indices.len.val = P.s by simpa using h4] at hset
  refine WP.spec_bind (transform_table_spec _ _ (to_slice_val rho ▸ hrho) (to_slice_val xu ▸ hxu)) fun t ht => ?_
  refine WP.spec_bind (digest_total_spec _ (deref_val _ ▸ ht)) fun _ all => WP.spec_bind (fq_sub_spec IsF.zero all) fun _ neg => ?_
  rw [zero_sub] at neg
  refine WP.spec_bind (reg_ring_weights_spec _ hp.key neg) fun w hw => ?_
  change Pt IsF w.val 13 (Flat203.Reg.weightOf A x pl) at hw
  have := hw.1
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  step as ⟨s3, e4⟩
  have hs3 : Pt IsF s3.val 6 fun k => Flat203.Reg.weightOf A x pl (6 + k) := by
    rw [e4, show i1.val = 6 by omega, show i3.val = 12 by omega]
    exact (hw.drop 6).take (a := 6) (by decide)
  refine WP.spec_bind (digest_total_spec _ hs3) fun _ f2 => WP.spec_bind (fq_mul_spec hset f2) fun _ f3 => ?_
  refine WP.spec_bind (at_zero_spec _ (to_slice_val xu ▸ hxu)) fun _ f4 => ?_
  step as ⟨i4, e5⟩
  refine WP.spec_bind (at_array hp.key i4 (by omega)) fun _ f5 => WP.spec_bind (fq_mul_spec f4 f5) fun _ f6 => ?_
  refine WP.spec_bind (times_power_of_x_spec f6 mldsa.K (by rw [cK]; decide)) fun _ f7 => WP.spec_bind (fq_add_spec f3 f7) fun _ pub => ?_
  have cZ : planes.Z_OFFSET.val = 524091 := by simp [planes.Z_OFFSET]
  refine WP.spec_bind (fq_scale_spec hset planes.Z_OFFSET (by omega)) fun _ f8 => ?_
  have := hp.key.1
  step as ⟨s5, e6⟩
  have hs5 : Pt IsF s5.val 5 pl.key := by
    rw [e6, cL]; simpa [List.slice] using hp.key.take (a := 5) (by decide)
  refine WP.spec_bind (digest_total_spec _ hs5) fun _ f9 => WP.spec_bind (fq_mul_spec f8 f9) fun _ off => ?_
  refine WP.spec_bind (fq_add_spec hx.claim off) fun _ f10 => WP.spec_bind (fq_sub_spec f10 pub) fun _ f11 => ?_
  refine (WP.spec_ok _).2 ⟨_, _, _, rfl, hw, ht, ?_⟩
  rw [show i4.val = 6 by omega, cK, cZ] at f11
  convert f11 using 1
  simp only [Flat203.Reg.target]; push_cast; ring

theorem ring_sides_spec (hs : RegStIs st P g) (hx : RoundsIs pts P.n (4 + P.cut.lc) true (Flat203.Reg.shownAt B P) x)
    (hp : PlacesIs places pl) (hf : FoldsIs folds P first f) (a : Slice U32)
    (ha : Pt (fun x y => x.val = y.val) a.val P.tq fun i => pointQ (f.xs.getD i 0)) :
    registered.rounds.ring_sides st pts places folds a ⦃ r => ∃ w v, r = .Ok (w, v) ∧ let o := Flat203.Reg.mid A B P x pl
      Pt IsF w.val 13 o.weight ∧ Pt IsF v.val 3 fun i => if i = 0 then Flat203.Reg.onEntries P o f else
        if i = 1 then Flat203.Reg.onRecords P o f else f.γ ^ (P.tq + 1) * o.cv ⦄ := by
  obtain ⟨h0, hn, h1, h2, -, -⟩ := hs.sizes
  have c := LOG_PLACES_val
  have tq := hs.pin.tq.2.2
  unfold registered.rounds.ring_sides
  refine WP.spec_bind (reg_key_side_spec hs hx hp) ?_
  rintro _ ⟨w, t, cv, rfl, hw, ht, hcv⟩
  simp only [branch_ok, bind_tc_ok]
  refine WP.spec_bind (kernel_to hf.ring _ (by omega)) fun s s0 => ?_
  rw [c] at s0
  refine WP.spec_bind (pt_joined _ fq_copy s0 (deref_val _ ▸ hp.ring) (by decide)) fun _ v => ?_
  refine WP.spec_bind (transform_at_spec t ht _ (deref_val _ ▸ v)) fun _ f0 => WP.spec_bind (kernel_from hf.ring _ (by omega)) fun _ s4 => ?_
  rw [c, Nat.add_sub_cancel] at s4
  refine WP.spec_bind (indices_ring_spec _ _ _ (deref_val _ ▸ hx.xs) s4 (by omega) hs.indices (by omega) hs.pin.ok.2.2.2) fun _ f1 => ?_
  refine WP.spec_bind (fq_mul_spec f0 f1) fun _ f2 => WP.spec_bind (ring_powers_spec a ha (by omega) _ (deref_val _ ▸ hf.ring)) fun _ v1 => ?_
  refine WP.spec_bind (fq_by_powers_spec hf.steps.1 _ (deref_val _ ▸ v1)) fun _ f3 => WP.spec_bind (fq_add_spec f2 f3) fun _ en => ?_
  refine WP.spec_bind (after_queries_spec follows_F _ hf.steps.1 _) fun _ last => ?_
  rw [show a.len.val = P.tq by simpa using ha.1] at last
  refine WP.spec_bind (row_point_spec _ fq_copy hx.xs hx.xu (by omega) (by omega)) fun _ v2 => WP.spec_bind fq_ONE_spec fun _ f4 => ?_
  have e : P.n + 6 = 4 + (P.n + 2) := by omega
  refine WP.spec_bind (at_records_spec follows_F _ f4 (deref_val _ ▸ v2) (deref_val _ ▸ e ▸ hf.ring) (by omega)) fun _ f5 => ?_
  rw [← e] at f5
  refine WP.spec_bind (fq_mul_spec last f5) fun _ re => WP.spec_bind (fq_mul_spec last hcv) fun _ f6 => ?_
  refine (WP.spec_ok _).2 ⟨_, _, rfl, hw, rfl, fun i hi => ?_⟩
  interval_cases i
  exacts [en, re, f6]

theorem digest_side_spec (hs : RegStIs st P g) (hx : RoundsIs pts P.n (4 + P.cut.lc) true (Flat203.Reg.shownAt B P) x)
    (hp : PlacesIs places pl) : registered.rounds.digest_side st pts places ⦃ r =>
      IsG r.1 (Flat203.Reg.factor B P x pl) ∧ IsG r.2 x.claim' ⦄ := by
  obtain ⟨h0, hn, h1, h2, -, h4⟩ := hs.sizes
  have en := hs.pin.n
  unfold registered.rounds.digest_side
  refine WP.spec_bind hs.slots fun i hi => ?_
  have e : st.indices.len.val = P.s := by simpa using h4
  refine WP.spec_bind (slot_weights_spec _ (deref_val _ ▸ (hx.digest rfl).1) (by omega) _ i (by omega) (by omega)) fun w hw => ?_
  rw [e, hi] at hw
  refine WP.spec_bind (side_value_spec hs.pin.digest (n := P.n) (by rw [en]; exact hx) hp.mat _ (deref_val _ ▸ hw) fun h => ?_) fun _ a => ?_
  · rw [en]; simp [Pub.slots, h, Pub.cut]
  refine WP.spec_bind (digest_claim_spec hs.pin.digest hx st.ct ?_) fun _ b => (WP.spec_ok _).2 ⟨by rw [en] at a; exact a, b⟩
  rw [en, Flat203.Reg.shownAt, hs.ct.2]; rfl

theorem digest_sides_spec (hs : RegStIs st P g) (hx : RoundsIs pts P.n (4 + P.cut.lc) true (Flat203.Reg.shownAt B P) x)
    (hp : PlacesIs places pl) (hf : FoldsIs folds P first f) (a : Slice U64)
    (ha : Pt (fun x y => x.val = y.val) a.val P.tq fun i => pointP (f.xs.getD i 0)) :
    registered.rounds.digest_sides st pts places folds a ⦃ r => ∃ v, r = .Ok v ∧ let o := Flat203.Reg.mid A B P x pl
      Pt IsG v.val 3 fun i => if i = 0 then Flat203.Reg.onEntries' P o f else
        if i = 1 then Flat203.Reg.onRecords' P o f else f.γ' ^ (P.tq + 1) * o.cv' ⦄ := by
  obtain ⟨h0, hn, h1, h2, -, -⟩ := hs.sizes
  obtain ⟨ys, yu, yg, rho, -⟩ := hx.digest rfl
  have c := LOG_PLACES_val
  have tq := hs.pin.tq.2.2
  unfold registered.rounds.digest_sides
  refine WP.spec_bind (digest_side_spec hs hx hp) ?_
  rintro ⟨mat, cv⟩ ⟨hm, hcv⟩
  refine WP.spec_bind (ring_index_spec _ _ (deref_val _ ▸ yg) (deref_val _ ▸ yu) (by omega)) fun _ ix => ?_
  refine WP.spec_bind (kernel_to hf.digest _ (by omega)) fun s s0 => ?_
  rw [c] at s0
  refine WP.spec_bind (pt_joined _ fp_copy s0 (deref_val _ ▸ hp.digest) (by decide)) fun _ v => ?_
  refine WP.spec_bind (shifts_at_spec _ _ (deref_val _ ▸ ix) rho (deref_val _ ▸ v)) fun _ f0 => ?_
  refine WP.spec_bind (kernel_from hf.digest _ (by omega)) fun _ s4 => ?_
  rw [c, Nat.add_sub_cancel] at s4
  refine WP.spec_bind (indices_digest_spec _ _ _ (deref_val _ ▸ ys) s4 (by omega) hs.indices (by omega) hs.pin.ok.2.2.2) fun _ f1 => ?_
  refine WP.spec_bind (fp_mul_spec f0 f1) fun _ f2 => WP.spec_bind (digest_powers_spec a ha (by omega) _ (deref_val _ ▸ hf.digest)) fun _ v1 => ?_
  refine WP.spec_bind (fp_by_powers_spec hf.steps.2 _ (deref_val _ ▸ v1)) fun _ f3 => WP.spec_bind (fp_add_spec f2 f3) fun _ en => ?_
  refine WP.spec_bind (after_queries_spec follows_G _ hf.steps.2 _) fun _ last => ?_
  rw [show a.len.val = P.tq by simpa using ha.1] at last
  refine WP.spec_bind (fp_mul_spec last hm) fun _ f4 => ?_
  refine WP.spec_bind (row_point_spec _ fp_copy ys yu (by omega) (by omega)) fun _ v2 => WP.spec_bind fp_ONE_spec fun _ f5 => ?_
  have e : P.n + 6 = 4 + (P.n + 2) := by omega
  refine WP.spec_bind (at_records_spec follows_G _ f5 (deref_val _ ▸ v2) (deref_val _ ▸ e ▸ hf.digest) (by omega)) fun _ f6 => ?_
  rw [← e] at f6
  refine WP.spec_bind (fp_mul_spec f4 f6) fun _ re => WP.spec_bind (fp_mul_spec last hcv) fun _ f7 => ?_
  refine (WP.spec_ok _).2 ⟨_, rfl, rfl, fun i hi => ?_⟩
  interval_cases i
  exacts [en, re, f7]

theorem reg_sides_spec {st pts places folds first} (hs : RegStIs st P g)
    (hx : RoundsIs pts P.n (4 + P.cut.lc) true (Flat203.Reg.shownAt B P) x) (hp : PlacesIs places pl) (hf : FoldsIs folds P first f) :
    registered.rounds.sides rn st pts places folds u ⦃ r => ∃ sd, r = .Ok sd ∧ RegSidesIs sd P (Flat203.Reg.mid A B P x pl) f ⦄ := by
  have tq := hs.pin.tq.2.2
  have hl := hf.opened.queries.2.1
  unfold registered.rounds.sides
  refine WP.spec_bind (points_of_spec _ (deref_val _ ▸ hf.positions) (by omega)) ?_
  rintro ⟨a, b⟩ ⟨ha, hb⟩
  rw [hl] at ha hb
  refine WP.spec_bind (ring_sides_spec hs hx hp hf _ (deref_val _ ▸ ha)) ?_
  rintro _ ⟨w, v, rfl, hw, hv⟩
  refine WP.spec_bind (digest_sides_spec hs hx hp hf _ (deref_val _ ▸ hb)) ?_
  rintro _ ⟨v', rfl, hv'⟩
  simp only [paired_eq, branch_ok, bind_tc_ok]
  have lc : P.cut.lc ≤ 1 := by unfold Pub.cut cutOf; split_ifs <;> simp
  refine WP.spec_bind (fp_eq_table_spec _ (deref_val _ ▸ (hx.digest rfl).2.2.1) (by omega)) fun _ d => ?_
  refine WP.spec_bind (at_array hv 0#usize (by decide)) fun _ f1 => WP.spec_bind (at_array hv' 0#usize (by decide)) fun _ f2 => ?_
  refine WP.spec_bind (at_array hv 1#usize (by decide)) fun _ f3 => WP.spec_bind (at_array hv' 1#usize (by decide)) fun _ f4 => ?_
  refine WP.spec_bind (at_array hv 2#usize (by decide)) fun _ f5 => WP.spec_bind (at_array hv' 2#usize (by decide)) fun _ f6 => ?_
  exact (WP.spec_ok _).2 ⟨_, rfl, hw, d, fun _ => ⟨f1, f2, f3, f4⟩, f5, f6⟩

end Refine.FlatRegistered.Code
