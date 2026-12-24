import Refine.MoulinHelped.Core.Proof.Fips.Matrix
open Common Refine.Moulin.Fips
/-! # A challenge and its products -/
namespace Refine.Helped.Fips
open Rust moulin_core
open Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games Shared.Games.Rust moulin_core
variable {n : ℕ}

/-- The challenge with given coefficients. -/
theorem of_spec {a : Array I64 256#usize} {c : Fin 256 → ℤ} (h : IntsAre a.val c) : fips.Challenge.of a ⦃ r => ChallengeIs r c ⦄ := by
  unfold fips.Challenge.of fips.Challenge.of_loop
  refine spec_bind (range_loop _ 256 (fun k v => Holds v.val 256 (upTo k (wide fun k => (c k : Fq)) 0))
    (fun v => Below q v.val fun k => (c k : Fq)) _ _ n_val (by simp) ⟨Array.property _, fun x hx => ?_⟩ ?_ ?_) fun v hv => ?_
  · simp only [Array.repeat_val]
    rw [getElem!_pos _ _ (by rwa [List.length_replicate]), List.getElem_replicate]
    exact zero_val
  · rintro k it it' v hk e hv
    simp only [fips.Challenge.of_loop.body, e, bind_tc_ok]
    obtain ⟨h', ex⟩ := map_get h hk
    refine spec_bind (Array.index_usize_spec a k h') fun x e1 => spec_bind (from_spec x) fun y ey => ?_
    refine spec_bind (Array.update_spec v k y (by simpa using hk)) fun v1 e2 => (spec_ok _).2 ⟨v1, rfl, ?_⟩
    rw [e2, Array.set_val_eq, ← upTo_succ, wide_lt _ hk]
    exact hv.set _ (by rw [ey, e1, ex])
  · rintro it v e hv
    simp only [fips.Challenge.of_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨v, rfl, below_iff.2 hv.upTo'⟩
  · simp only [Std.lift, Array.to_slice_mut, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (ntt_one (w := v.to_slice) (by rwa [Array.val_to_slice])) fun s hs => (spec_ok _).2 ?_
    rwa [ChallengeIs, Array.from_slice_val _ _ hs.length]

theorem by_entries_spec {ch : fips.Challenge} {c : Fin 256 → Fq} (hc : Below q ch.val c) {v : Slice U32} {x : Vec n Fq}
    (hv : Below q v.val x) : fips.Challenge.by_entries ch v ⦃ r => Below q r.val fun i => x i * c i.modNat ⦄ := by
  have cs := consts
  unfold fips.Challenge.by_entries fips.Challenge.by_entries_loop
  refine range_loop _ (n * 256) (fun k st => st.1 = ch ∧ Holds st.2.val (n * 256) (upTo k (wide fun i => x i * c i.modNat) (wide x)))
    _ _ _ hv.length (by simp) ⟨rfl, (upTo_zero _ _).symm ▸ below_iff.1 hv⟩ ?_ ?_
  · rintro k it it' ⟨_, v⟩ hk e ⟨rfl, hv⟩
    simp only [fips.Challenge.by_entries_loop.body, e, bind_tc_ok]
    refine spec_bind (read_spec hv k hk) fun a ha => ?_
    rw [upTo_at, wide_lt _ hk] at ha
    step as ⟨i, ei⟩
    rw [n_val] at ei
    obtain ⟨h', ex⟩ := map_get hc (show i.val < 256 by omega)
    refine spec_bind (Array.index_usize_spec _ i h') fun b eb => spec_bind (mul_spec ha (eb ▸ ex)) fun t ht => ?_
    refine spec_bind (write_spec hv k hk ht) fun v1 h1 => (spec_ok _).2 ⟨_, rfl, rfl, ?_⟩
    rw [← upTo_succ, wide_lt _ hk]
    simp only [ei] at h1
    exact h1
  · rintro it ⟨_, v⟩ e ⟨rfl, hv⟩
    simp only [fips.Challenge.by_entries_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨v, rfl, below_iff.2 hv.upTo'⟩

/-- c times each polynomial of a vector. -/
theorem challenge_times_spec {ch : fips.Challenge} {c : Fin 256 → ℤ} (hc : ChallengeIs ch c) {v : Slice U32} {x : Vec n Fq}
    (hv : Below q v.val x) : fips.Challenge.times ch v ⦃ r => Below q r.val (scale c x) ⦄ := by
  unfold fips.Challenge.times
  simp only [to_vec_spec, alloc.vec.Vec.deref_mut, Std.lift, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (ntt_spec hv) fun s1 h1 => spec_bind (by_entries_spec hc h1) fun s3 h3 => ?_
  refine spec_bind (inverse_ntt_spec h3) fun s5 h5 => (spec_ok _).2 ?_
  rwa [scale_eq] at h5

theorem take_from_spec {a b : Slice U32} {x y : Fin n → Fq} (ha : Below q a.val x) (hb : Below q b.val y) :
    fips.take_from a b ⦃ r => Below q r.val (x - y) ⦄ := by
  unfold fips.take_from fips.take_from_loop
  refine range_loop _ n (fun k b => Holds b.val n (upTo k (wide (x - y)) (wide y))) _ _ _ hb.length (by simp)
    ((upTo_zero _ _).symm ▸ below_iff.1 hb) ?_ ?_
  · rintro k it it' b hk e hb
    simp only [fips.take_from_loop.body, e, bind_tc_ok]
    refine spec_bind (map_read ha k hk) fun s hs => spec_bind (read_spec hb k hk) fun t ht => ?_
    rw [upTo_at, wide_lt _ hk] at ht
    refine spec_bind (sub_spec hs ht) fun d hd => spec_bind (write_spec hb k hk hd) fun b1 h1 => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [← upTo_succ, wide_lt _ hk]
  · rintro it b e hb
    simp only [fips.take_from_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨b, rfl, below_iff.2 hb.upTo'⟩
end Refine.Helped.Fips
