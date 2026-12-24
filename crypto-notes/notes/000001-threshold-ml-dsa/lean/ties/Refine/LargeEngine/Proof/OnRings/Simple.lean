import Refine.LargeEngine.Proof.OnRings.Words
import Refine.LargeEngine.Proof.CheckCalls
import Refine.LargeEngine.Proof.Calls.Numbers
import Refine.LargeEngine.Proof.Calls.Planes
import Refine.LargeEngine.Proof.Calls.Points
import Refine.LargeEngine.Proof.Laws.Turns
/-! # minus, embed, scale, join and vanishes -/
noncomputable section
namespace Refine.LargeEngine.Calls
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open Proof
open Proof.OnRings

theorem is_zero_spec {Self : Type} {ty : UScalarTy} (B : base.Base Self (UScalar ty)) {ρ : Ring} [L : Laws B ρ] (h : ρ ≠ .Huge)
    (x : Planes Self (UScalar ty)) (hx : x.count.val ≤ per ρ * x.data.val.length) :
    check.ring.is_zero B x ⦃ r => (r = true ↔ ∀ i < x.count.val, lane ρ x.data.val i % 2 ^ bitsOf ρ = 0) ⦄ := by
  have W := words64 B
  have bits : 1 ≤ bitsOf ρ ∧ bitsOf ρ ≤ 64 := by cases ρ <;> first | exact absurd rfl h | simp [bitsOf]
  have : check.ring.is_zero_loop B ⟨0#usize, x.count⟩ x.data 0#u64 ⦃ r =>
      (r.val = 0 ↔ ∀ i < x.count.val, lane ρ x.data.val i % 2 ^ bitsOf ρ = 0) ⦄ := by
    unfold check.ring.is_zero_loop
    refine index_loop _ (fun k r => (r.val = 0 ↔ ∀ i < k, lane ρ x.data.val i % 2 ^ bitsOf ρ = 0)) _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro i it it' o hi e ho
      simp only [check.ring.is_zero_loop.body, e, bind_tc_ok]
      step with Base.get_spec B x.data.deref i (by rw [deref_val]; exact hi.trans_le hx) as ⟨v, hv⟩
      step as ⟨r, hr⟩
      subst hr
      step as ⟨b, hb⟩
      step with mask_spec b (by omega) (by omega) as ⟨m, hm⟩
      step as ⟨u, hu⟩
      step as ⟨w, hw⟩
      refine ⟨_, rfl, ?_⟩
      rw [hw, UScalar.val_or, Nat.or_eq_zero_iff, ho, hu, UScalar.val_and, hm, hb, hv, Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 bits.2), Nat.forall_lt_succ_right, deref_val]
    · rintro it it' o e ho
      simp only [check.ring.is_zero_loop.body, e, bind_tc_ok]
      exact ⟨_, rfl, ho⟩
  unfold check.ring.is_zero
  step with this as ⟨a, ha⟩
  rw [← ha, decide_eq_true_eq]
  exact ⟨fun e => by rw [e]; rfl, fun e => UScalar.eq_of_val_eq e⟩

variable {Self L T S G U R : Type} {ty : UScalarTy} (C : check.ring.Check Self L T S G U R (UScalar ty)) {ρ : Ring}
  {I : Sight ρ L T S G U R} [K : CheckLaws C ρ I]
include K

@[step] theorem minus_spec (a b : L) (x y : Chk ρ) (ha : I.one a x) (hb : I.one b y) : check.ring.minus C a b ⦃ r => I.one r (x - y) ⦄ := by
  unfold check.ring.minus
  step with Base.minus_spec C.baseHeldInst.BaseInst as ⟨i, hi⟩
  refine spec_mono (Check.add_value_spec C a b x y i (-1) ha hb (value_of_scalar K.computes hi)) fun r hr => ?_
  rwa [Int.cast_neg, Int.cast_one, mul_neg_one, ← sub_eq_add_neg] at hr

@[step] theorem embed_spec (a : T) (p : Element) (f : Ten ρ) (v : ℕ → ℤ) (ha : I.ten a f) (hp : AreValues ρ p v) :
    check.ring.embed C a p ⦃ r => I.one r (applied ρ f v) ⦄ := by
  have W := words64 C.baseHeldInst.BaseInst
  have := coords_le ρ
  unfold check.ring.embed check.ring.embed_loop
  step as ⟨o, ho⟩
  step as ⟨r, hr⟩
  subst hr
  step as ⟨n, hn⟩
  refine index_loop _ (fun k r => I.one r (∑ c ∈ range k, f c * v c)) _ _ _ _ (by simp) (by simpa using ho) ?_ ?_
  · rintro c it it' o hc e h
    simp only [check.ring.embed_loop.body, e, bind_tc_ok]
    step with Check.lane_spec C a f c ha (by omega) as ⟨t, ht⟩
    step with Turns.array_at p c (by scalar_tac) as ⟨i, hi⟩
    step with Check.add_value_spec C o t _ _ i (v c) h ht (hi ▸ hp c (by omega)) as ⟨o', ho'⟩
    exact ⟨_, rfl, by rwa [sum_range_succ]⟩
  · rintro it it' o e h
    simp only [check.ring.embed_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, by rwa [hn] at h⟩

@[step] theorem scale_spec (a : T) (p : Element) (f : Ten ρ) (y : Pt ρ) (ha : I.ten a f) (hp : IsElem ρ p y) :
    check.ring.scale C a p ⦃ r => I.ten r (scaled ρ f y) ⦄ := by
  have W := words64 C.baseHeldInst.BaseInst
  unfold check.ring.scale check.ring.scale_loop
  step as ⟨o, ho⟩
  step as ⟨r, hr⟩
  subst hr
  step as ⟨n, hn⟩
  refine index_loop _ (fun k (s : T × Element) => I.ten s.1 (fun d => ∑ c ∈ range k, f c * (coord r (y * zed r ^ c) d : Chk r)) ∧
    (k < coords r → IsElem r s.2 (y * zed r ^ k))) _ _ _ _ (by simp) ⟨ho, fun _ => by simpa using hp⟩ ?_ ?_
  · rintro c it it' ⟨o, col⟩ hc e ⟨h, h'⟩
    have el := h' (by omega)
    simp only [check.ring.scale_loop.body, e, bind_tc_ok]
    step with Check.lane_spec C a f c ha (by omega) as ⟨t, ht⟩
    step with Check.add_outer_spec C o t col _ _ _ h ht (values_of_elem K.computes el) as ⟨o', ho'⟩
    step with points.double_spec C.baseHeldInst.BaseInst K.computes col (row_good el) as ⟨col', _, hd⟩
    refine ⟨_, rfl, by simpa only [sum_range_succ] using ho', fun lt => ?_⟩
    have := hd _ (fun q => by rw [q, coords_Q] at lt; omega) el
    rwa [mul_left_comm, ← pow_succ'] at this
  · rintro it it' ⟨o, col⟩ e ⟨h, -⟩
    simp only [check.ring.scale_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, by rwa [hn] at h⟩

@[step] theorem join_spec (a b : T) (m : R) (f g : Ten ρ) (ha : I.ten a f) (hb : I.ten b g) (hm : I.room m) :
    check.ring.join C a b m ⦃ r m' => I.one r (pairing ρ f g) ∧ I.room m' ⦄ := by
  unfold check.ring.join
  step as ⟨s, hs⟩
  step with Check.add_lanewise_spec C s a b m 0 f g hs ha hb hm as ⟨s', m', hs', hm'⟩
  step with Check.total_spec C s' _ hs' as ⟨t, _, ht, _⟩
  exact ⟨by rwa [zero_add] at ht, hm'⟩

@[step] theorem vanishes_spec (a : L) (x : Chk ρ) (ha : I.one a x) : check.ring.vanishes C a ⦃ r => (r = true ↔ Vanishes ρ x) ⦄ := by
  have W := words64 C.baseHeldInst.BaseInst
  have := degree_le ρ
  unfold check.ring.vanishes
  step as ⟨r, hr⟩
  subst hr
  step as ⟨n, hn⟩
  step with Planes.new_spec C.baseHeldInst.BaseInst 1#usize n (by simp) (by omega) as ⟨p, hp⟩
  have pl : Plane r (degreeOf r) p.data.val fun _ => 0 := hn ▸ one_plane hp rfl
  simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok, uncurry]
  step with Check.write_spec C p.data.slice 0#usize a x ha (by simpa [alloc.vec.Vec.val] using room pl) (by simp) pl.reduced as ⟨s, hs⟩
  have q : Plane r (degreeOf r) s.val (coef r x) := plane_add pl hs (fun i hi => by simp [hi]) fun i hi => by simp [hi.not_gt]
  have c : p.count.val = degreeOf r := hp.count.trans hn
  refine spec_mono (is_zero_spec C.baseHeldInst.BaseInst K.computes { p with data := ⟨s⟩ } (c ▸ room q)) fun b hb => ?_
  rw [hb, Vanishes]
  refine c ▸ forall₂_congr fun i hi => ?_
  rw [low, ← lane_of_see q.reduced (q.inside i (c ▸ hi)), Int.toNat_natCast]
  rfl

end Refine.LargeEngine.Calls
