import Refine.Ogive.Witness.Call
import Refine.Ogive.Witness.PickThree
import Refine.Ogive.Witness.Release.Run
import Refine.Ogive.Witness.Runs
/-! # The translated calls reach Release and Reclaim -/
noncomputable section
namespace Refine.Ogive.Witness.Release
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust
open Common hiding fixed part
open Fips204 (part)
open Refine.Mldsa (Gives read)
set_option maxRecDepth 100000
open ogive
open Aeneas.Std.alloc.vec (Vec)
open Call (toVec toVec_bytes array_of gives moves sums)

theorem steps_of [ogive.Ext] {RM RT} (hM : MakingClaims toy RM RT) {x s} (hs : IsSigner x s) : ∀ (vs : List (alloc.vec.Vec U8)) {u m a}, RM u m → m.τ = s.g.τ →
    Walks s m (owned vs) a → ∃ y, Steps x u vs y ∧ IsPool s.g.τ y a
  | [], _, _, _, _, _, w => w.elim
  | [v], u, m, a, hu, t, w => by
    obtain ⟨z, e, hz⟩ := gives (hM.step u m x s v.deref hu hs (fun _ => t.symm)
      fun _ _ => ⟨fun _ _ _ _ => coins_end _, fun _ => ⟨fun _ _ _ => coins_end _, fun _ _ _ => coins_end _⟩⟩) (by rw [deref_val]; exact w)
    cases z with
    | Round _ _ => exact hz.elim
    | Kept y => exact ⟨y, e, t ▸ hz⟩
  | v :: v' :: rest, u, m, a, hu, t, ⟨m', b, e, t', _, w⟩ => by
    obtain ⟨z, e, hz⟩ := gives (hM.step u m x s v.deref hu hs (fun _ => t.symm)
      fun _ _ => ⟨fun _ _ _ _ => coins_end _, fun _ => ⟨fun _ _ _ => coins_end _, fun _ _ _ => coins_end _⟩⟩) (by rw [deref_val]; exact e)
    cases z with
    | Kept _ => exact hz.elim
    | Round u' r =>
      obtain ⟨y, k, hy⟩ := steps_of hM hs (v' :: rest) hz.1 (t'.trans t) w
      exact ⟨y, ⟨u', r, e, k⟩, hy⟩
theorem data_short {rho B} (h : Keyed three rho B) : (described three).length ≤ 2 ^ 30 ∧ (data three rho).length ≤ 2 ^ 30 := by
  obtain ⟨a, b⟩ := Whole.short_data h.fit (by decide)
  refine ⟨a, Eq.trans_le ?_ b⟩
  simp [data, Witness.data, published, Witness.published, h.len]; omega
theorem released (recovers : Recovers) (makes : Makes) (keeps : Keeps) : Released := by
  obtain ⟨rho, B, ctx, msg, x, l1, ex, lc, lm, lx, hx, steer⟩ := pick_three
  have key : Keyed three rho B := ⟨three_tame, l1, ex⟩
  let _ := outside
  obtain ⟨-, KC⟩ := recovers toy computes
  obtain ⟨R, T, MC⟩ := makes toy computes
  obtain ⟨K, BC, LC, SC, -⟩ := keeps toy computes
  obtain ⟨s, e0, g0, i0⟩ := recover_toy key (i := 1) (by simp [Terms.parties, three])
  have hs : First s := ⟨by rw [g0]; rfl, by rw [g0]; rfl, i0⟩
  obtain ⟨pk, hpk⟩ := Option.isSome_iff_exists.1 (steer s.g (by rw [hs.τ]; rfl) (by rw [hs.τ]; rfl) (by rw [g0]; rfl) (by rw [g0]; rfl)
    (by rw [g0]; simp [Group.t, grp]))
  rw [hs.τ] at hpk
  obtain ⟨m, rest, a, e1, m1, walk, brief, fa⟩ := pool_toy (p := 0) Whole.three_ready.toWhole (by decide) ⟨hs.τ, hs.i⟩ hs.gid
  obtain ⟨a1, d, _, ua, e4⟩ := commit_toy hs fa [ones 16]
  obtain ⟨_, e5⟩ := open_toy hs ua d [ones 16] ⟨lx, hx⟩
  have e6 := take_toy hs ua d [ones 16] ⟨lx, hx⟩
  obtain ⟨_, e7⟩ := list_toy hs ua (ones 64) (three.row.opened x) d [ones 16] lc msg
  obtain ⟨a2, l, _, p1, p2, p3, p4, p5, p6, e8⟩ := score_toy hs ua (ones 64) _ d [ones 16] hpk
  obtain ⟨l', r, q1, q2, q3, lr, e9⟩ := release_toy hs ⟨p1, p2⟩ ⟨p3, p4, p5, p6⟩ [ones 16]
  obtain ⟨_, e10⟩ := reclaim_toy (s := s) (a := a2) ⟨q1, q2, q3⟩ [ones 16]
  obtain ⟨s1, s2⟩ := data_short key
  have ls := (sums_toy hs ⟨lx, hx⟩).1
  have lh : head.length = 19 := by decide
  have lq : (request ctx msg).length ≤ 2 ^ 30 := by simp [request, listRequest, poolNames]; omega
  obtain ⟨sd, hsd⟩ := array_of 32#usize (seed 1) rfl
  obtain ⟨fr, hfr⟩ := array_of 96#usize fresh rfl
  obtain ⟨y, c0, hy⟩ := gives (KC.recover sd (toVec (described three)).deref (toVec (data three rho)).deref)
    (by rw [hsd, toVec_bytes s1, toVec_bytes s2, e0])
  obtain ⟨⟨u, r0⟩, c1, hu, -⟩ := gives (MC.toss y s (toVec (order three 7).bytes).deref fr hy) (by rw [hfr, toVec_bytes (by decide), e1])
  have back : owned (rest.map toVec) = rest := by
    rw [owned, List.map_map]
    exact (List.map_congr_left fun b hb => (deref_val (toVec b) ▸ toVec_bytes (brief b hb) :)).trans (List.map_id _)
  obtain ⟨p, c2, hp⟩ := steps_of MC hy (rest.map toVec) hu (m1.trans hs.τ.symm) (back.symm ▸ walk)
  obtain ⟨k0, c3, h0⟩ := spec_imp_exists (BC.new y s hy)
  obtain ⟨_, k1, c4, -, h1⟩ := moves (BC.keep k0 _ _ p _ h0 hp fun _ => rfl) (keep_toy hs fa)
  obtain ⟨r1, k2, c5, -, h2⟩ := moves (BC.commit k1 _ (toVec head).deref h1) (by rw [toVec_bytes (by omega), e4])
  obtain ⟨r2, k3, c6, -, h3⟩ := moves (BC.open k2 _ (toVec (head ++ ones 192 ++ sums x)).deref h2) (by rw [toVec_bytes (by simp [lh, ls]), e5])
  obtain ⟨_, k4, c7, -, h4⟩ := moves (BC.take k3 _ (toVec (head ++ ones 144)).deref h3) (by rw [toVec_bytes (by simp [lh]), e6])
  obtain ⟨r3, k5, c8, -, h5⟩ := moves (LC.approve k4 _ (toVec (request ctx msg)).deref y.g.did y.g.gid y.i p.set (toVec ctx).deref (toVec msg).deref h4
    (by rw [Slice.length, ← bytes_length, toVec_bytes lq]; exact lq))
    (by rw [toVec_bytes lq, toVec_bytes (by omega), toVec_bytes (by omega), hy.group.names.1, hy.group.names.2.1, hy.party.1, hs.gid, hp.set.2.1,
      fa.set]; exact e7)
  obtain ⟨r4, k6, c9, -, h6⟩ := moves (SC.score k5 _ (toVec (ones 16 ++ [1, 0, 0] ++ zeros 96)).deref h5) (by rw [toVec_bytes (by simp), e8])
  obtain ⟨r5, k7, c10, same, h7⟩ := moves (SC.release k6 _ (toVec (ones 16 ++ [1, 0])).deref h6) (by rw [toVec_bytes (by simp), e9])
  obtain ⟨_, k8, c11, -, -⟩ := moves (SC.reclaim k7 _ (toVec (ones 16 ++ zeros 32)).deref h7) (by rw [toVec_bytes (by simp), e10])
  generalize toVec (order three 7).bytes = w0 at c1
  generalize toVec head = w1 at c5
  generalize toVec (head ++ ones 192 ++ sums x) = w2 at c6
  generalize toVec (head ++ ones 144) = w3 at c7
  generalize toVec (request ctx msg) = w4 at c8
  generalize toVec (ones 16 ++ [1, 0, 0] ++ zeros 96) = w5 at c9
  generalize toVec (ones 16 ++ [1, 0]) = w6 at c10
  generalize toVec (ones 16 ++ zeros 32) = w7 at c11
  refine ⟨outside, toy, computes, _, _, toVec ctx, toVec msg, fun k => [w0, w1, w2, w3, w4, w5, w6, w7][k]!,
    fun k => [r0, r1, r2, r3, r4, r5][k]!, sd, y, fr, u, _, p, k0, k1, k2, k3, k4, k5, k6, k7, k8, c0, form_inj.1 ?_, c1, c2, c3, c4, c5, c6,
    c7, c8, c9, c10, ?_, c11⟩
  · rw [hy.group.terms.form, hs.τ]; rfl
  · show r5.val.length = 1664
    rw [← bytes_length, show bytes r5.val = r from same, lr]
end Refine.Ogive.Witness.Release
