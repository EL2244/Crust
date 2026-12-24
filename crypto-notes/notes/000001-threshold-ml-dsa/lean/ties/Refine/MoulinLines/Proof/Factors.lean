import Refine.MoulinLines.Proof.Write
/-! # The two factors of each line -/
noncomputable section
namespace Refine.MoulinLines
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Finset moulin_lines MoulinTracked.Lines MoulinTracked.Rejection Refine.Moulin
open _root_.Moulin (P Fp sign)

namespace Factor
variable {D : profile.Profile} {M : Profile} {first : Fin 3 → M.Line} {N : Source M.Public M.Secret M.attempts}
  (L : Layout D M first N) (G : Good M first) (y : Slice U8) (e : Slice U64)
  (weights : alloc.vec.Vec U64) (scale : U64) (hy : y.length = publicBytes M) (he : outerAt M ≤ e.length)
  (hr : Reduced e.val) (hs : Fp1 scale 4⁻¹)
  (hw : (nats weights.val).map Nat.cast = (List.range (4 * M.length)).map fun i => levelWeight M first (i % 4) (i / 4))
include L G hy he hr hs hw
/-- All lines of direction a. -/
theorem direction_spec (s t : alloc.vec.Vec U64) (kinds : alloc.vec.Vec Usize) (a : Usize) (ha : a.val < directions M)
    (hk : kinds.val.length = M.q) (h : Both M y e (M.q ^ 2 * a.val) s t) :
    sums.factors_loop0_loop0 ⟨0#usize, D.prime⟩ D.prime D.levels D.directions D.mixed D.counts D.weights D.lengths
      D.own_short D.own_long D.attempts D.variance D.noise y e weights scale s t kinds a ⦃ r =>
      Both M y e (M.q ^ 2 * (a.val + 1)) r.1 r.2.1 ∧ r.2.2.val.length = M.q ⦄ := by
  have S := L.sized
  have hq := S.prime
  have four : profile.SHORT.val = 4 := by unfold profile.SHORT; rfl
  unfold sums.factors_loop0_loop0
  refine index_loop _ (fun b (x : alloc.vec.Vec U64 × alloc.vec.Vec U64 × alloc.vec.Vec Usize) =>
    Both M y e (M.q ^ 2 * a.val + M.q * b) x.1 x.2.1 ∧ x.2.2.val.length = M.q) _ _ _ _ (by simp) ⟨h, hk⟩ ?_ ?_
  · rintro b it it' ⟨s, t, kinds⟩ hb en ⟨h, hk⟩
    rw [hq] at hb
    unfold sums.factors_loop0_loop0.body
    simp only [en, bind_tc_ok, profile_eta]
    step with kinds_spec L G kinds a b hk ha hb as ⟨k, ek⟩
    have sums (lo hi : Usize) := sums_spec L G y e weights.deref k.deref a b lo hi _ hy he hr (by rwa [deref_val])
      (by rwa [deref_val]) (fun _ => classAt_le _) ha hb
    step with sums 0#usize profile.SHORT (by simp) (four ▸ G.length.1) as ⟨near, n1, n2⟩
    step with sums profile.SHORT D.levels (by rw [four, S.levels]; exact G.length.1) S.levels.le as ⟨far, f1, f2⟩
    rw [four] at n2 f2
    rw [S.levels] at f2
    step with write_spec L G y e scale s t near far k a b he hr hs ha hb ek ⟨n1, n2⟩ ⟨f1, f2⟩ h as ⟨s', t', h'⟩
    exact ⟨_, rfl, h', by simpa [nats] using congrArg List.length ek⟩
  · rintro it it' ⟨s, t, kinds⟩ en h
    unfold sums.factors_loop0_loop0.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [hq, ← sq, ← Nat.mul_succ] at h⟩

theorem directions_spec (s t : alloc.vec.Vec U64) (kinds : alloc.vec.Vec Usize) (hk : kinds.val.length = M.q)
    (h : Both M y e 0 s t) :
    sums.factors_loop0 ⟨0#usize, D.directions⟩ D.prime D.levels D.directions D.mixed D.counts D.weights D.lengths
      D.own_short D.own_long D.attempts D.variance D.noise y e weights scale s t kinds ⦃ r =>
      Both M y e (M.q ^ 2 * directions M) r.1 r.2 ⦄ := by
  have hd := L.sized.directions
  unfold sums.factors_loop0
  refine index_loop _ (fun a (x : alloc.vec.Vec U64 × alloc.vec.Vec U64 × alloc.vec.Vec Usize) =>
    Both M y e (M.q ^ 2 * a) x.1 x.2.1 ∧ x.2.2.val.length = M.q) _ _ _ _ (by simp) ⟨h, hk⟩ ?_ ?_
  · rintro a it it' ⟨s, t, kinds⟩ ha en ⟨h, hk⟩
    unfold sums.factors_loop0.body
    simp only [en, bind_tc_ok]
    step with direction_spec L G y e weights scale hy he hr hs hw s t kinds a (hd ▸ ha) hk h as ⟨s', t', k, h', hk'⟩
    exact ⟨_, rfl, h', hk'⟩
  · rintro it it' ⟨s, t, kinds⟩ en h
    unfold sums.factors_loop0.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hd ▸ h.1⟩
end Factor

open Factor in
theorem factors {D M first N} (L : Layout D M first N) (G : Good M first) : Factors D M := by
  obtain ⟨hq, -, -, -, -, lines, -, outer, -, -, size⟩ := L.sized
  have levels := L.weights
  refine fun y e => ⟨fun hy he hr => ?_, fun h r er => ?_⟩
  · unfold sums.factors
    simp only [secret_new, bind_tc_ok]
    step with size as ⟨n, hn⟩
    step
    step with outer as ⟨o, ho⟩
    step
    step with levels as ⟨weights, hw⟩
    step with Circ.reduce_spec as ⟨f, hf⟩
    step with Circ.inv_spec _ _ hf as ⟨scale, hs⟩
    rw [show profile.DIVISOR.val = 4 by unfold profile.DIVISOR; rfl] at hs
    step with lines as ⟨c, hc⟩
    step with zeros_spec as ⟨s, es⟩
    step with lines as ⟨c', hc'⟩
    step with zeros_spec as ⟨t, et⟩
    step as ⟨kinds, _, hk⟩
    refine spec_mono (directions_spec L G y e weights scale hy he hr hs hw s t kinds (hk.trans hq)
      ⟨⟨es.1.trans hc, by simp⟩, et.1.trans hc', by simp⟩) fun r h => ?_
    rw [mul_comm] at h
    exact ⟨h.1.below G, h.2.below G⟩
  · unfold sums.factors at er
    obtain ⟨n, en, er⟩ := of_bind er
    obtain ⟨h1, er⟩ := of_assert er
    obtain ⟨o, eo, er⟩ := of_bind er
    obtain ⟨h2, -⟩ := of_assert er
    have hn := of_spec size en
    have ho := of_spec outer eo
    scalar_tac
end Refine.MoulinLines
