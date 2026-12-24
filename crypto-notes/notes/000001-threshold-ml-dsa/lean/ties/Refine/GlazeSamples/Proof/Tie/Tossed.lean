import Refine.GlazeSamples.Statement.Tie
import Refine.GlazeSamples.Proof.Shape.Counts
import Refine.GlazeLasting.Proof.Setup.Rows.First
import Refine.GlazeLasting.Proof.Vectors
import Refine.Glaze.Proof.Invert
/-! # Toss A -/
noncomputable section
namespace Refine.GlazeSamples.Tie.Tossing
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_samples Classical
open Glaze (Runs Words64 cshake stream draws firstKept)
open Mldsa (Gives)
open GlazeLasting (ZQ AreZ IsZ drawQ get_set)
open GlazeLasting.Ring (pair_inj)
open GlazeLasting.Setup (Ask big32)
open GlazeLasting.Setup.Rows (tossed_spec residues_runs omega_loop half_eq)
open MoulinUnaided.Ring (big big_word shr_spec)
open moulin_mpc.ring.int192 (I192)
open glaze_lasting (zq.Zq)
attribute [local irreducible] Glaze.Runs

theorem tossed_eq : setup.tie.tossed = glaze_lasting.setup.rows.tossed := by with_unfolding_all rfl
theorem residues_eq : setup.tie.residues = glaze_lasting.setup.rows.residues := by with_unfolding_all rfl
theorem omega_eq : setup.tie.First.new_loop2 = glaze_lasting.setup.rows.First.new_loop1 := by with_unfolding_all rfl
theorem half_same : setup.tie.HALF = glaze_lasting.setup.rows.HALF := by with_unfolding_all rfl
theorem low_bits (x : U64) (m : I32) (hm : m.val = 2 ^ 22 - 1) : (UScalar.hcast .I32 x &&& m).val = x.val % 2 ^ 22 := by
  obtain rfl : m = 4194303#i32 := IScalar.eq_of_val_eq (by rw [hm]; rfl)
  have e : (UScalar.hcast .I32 x &&& 4194303#i32).bv.toNat = x.val % 2 ^ 22 := by
    show ((x.bv.zeroExtend 32) &&& (4194303#32)).toNat = x.bv.toNat % 2 ^ 22
    rw [BitVec.toNat_and, BitVec.toNat_setWidth, show (4194303#32).toNat = 2 ^ 22 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_mod_of_dvd _ (by norm_num)
  show (UScalar.hcast .I32 x &&& 4194303#i32).bv.toInt = _
  have cast (k : ℕ) : ((x.val % 2 ^ k : ℕ) : ℤ) = x.val % 2 ^ k := by push_cast; rfl
  rw [BitVec.toInt_eq_toNat_of_lt (by rw [e]; simp; omega), e, cast]

/-- The pieces of the values below x stand, and those of value x below p. -/
def Cut (chi : List I32) (z : List ℤ) (x p : ℕ) : Prop := chi.length = 32 * 9984 ∧ ∀ l < 4, ∀ q < 8, ∀ i < 9984,
  9984 * l + i < x ∨ (9984 * l + i = x ∧ q < p) → chi[(8 * l + q) * 9984 + i]!.val = z[9984 * l + i]! / 2 ^ (22 * q) % 2 ^ 22
variable {c : List ℤ} {whole : alloc.vec.Vec I192} {chi : alloc.vec.Vec I32}
theorem pieces_val : setup.tie.PIECES.val = 8 := by unfold setup.tie.PIECES; rfl
theorem cut_one (n x : Usize) (hn : n.val = 9984) (hx : x.val < 4 * 9984) (hw : Bigs whole.val c) (lc : c.length = 4 * 9984) (h : Cut chi.val c x.val 0) :
    setup.tie.First.new_loop0_loop0 ⟨0#usize, setup.tie.PIECES⟩ n whole chi x ⦃ r => Cut r.val c (x.val + 1) 0 ⦄ := by
  have := big32; have pv := pieces_val
  have bv : setup.tie.PIECE.val = 22 := by unfold setup.tie.PIECE; rfl
  have lw : whole.val.length = 4 * 9984 := by rw [← lc, ← hw, List.length_map]
  unfold setup.tie.First.new_loop0_loop0
  refine range_loop _ 8 (fun p (s : alloc.vec.Vec I32) => Cut s.val c x.val p) _ _ _ pv (by simp) h ?_ ?_
  · rintro p it it' s hp e ⟨h1, h2⟩
    unfold setup.tie.First.new_loop0_loop0.body
    simp only [e, bind_tc_ok, lift, uncurry_apply_pair]
    step as ⟨w, hw'⟩
    have ew : big w = (c)[x.val]! := by rw [← hw, getElem!_pos _ _ (by rw [List.length_map]; omega), List.getElem_map, hw']
    have cp : (UScalar.cast .U32 p).val = p.val := by scalar_tac
    have m0 : setup.tie.PIECE.val * (UScalar.cast .U32 p).val = 22 * p.val := by rw [bv, cp]
    step as ⟨k, hk⟩
    step with shr_spec (a := w) k (by omega) as ⟨t, ht⟩
    step as ⟨u, hu⟩
    step as ⟨o, ho, _⟩
    replace ho : o.val = 2 ^ 22 := by rw [ho, bv]; simp [I32.size, I32.numBits]; rfl
    step as ⟨m, hm⟩
    step as ⟨i8, h8⟩
    rw [hn] at h8
    have m1 : i8.val * setup.tie.PIECES.val = 8 * i8.val := by rw [pv, mul_comm]
    step as ⟨i9, h9⟩
    step as ⟨i10, h10⟩
    have m2 : i10.val * n.val = i10.val * 9984 := by rw [hn]
    step as ⟨i11, h11⟩
    step as ⟨i12, h12⟩
    rw [hn] at h12
    step as ⟨i13, h13⟩
    step as ⟨_, back, _, hb⟩
    refine ⟨_, rfl, by simp [hb, h1], fun l hl q hq i hi d => ?_⟩
    simp only [hb, alloc.vec.Vec.set_val_eq]
    rw [get_set]
    split_ifs with z
    · obtain ⟨rfl, rfl, ex⟩ : q = p.val ∧ l = x.val / 9984 ∧ 9984 * (x.val / 9984) + i = x.val := by omega
      have := big_word t
      rw [getElem!_pos _ 0 (by simp), ← hu, ht, ew, hk, m0] at this
      rw [low_bits u m (by omega), ex, this]
      exact Int.emod_emod_of_dvd _ (by norm_num)
    · exact h2 l hl q hq i hi (by omega)
  · rintro it s e ⟨h1, h2⟩
    unfold setup.tie.First.new_loop0_loop0.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    exact spec_ok _ |>.2 ⟨_, rfl, h1, fun l hl q hq i hi d => h2 l hl q hq i hi (by omega)⟩
theorem cut_all (n m : Usize) (hn : n.val = 9984) (hm : m.val = 4 * 9984) (hw : Bigs whole.val c) (lc : c.length = 4 * 9984) (h : chi.val.length = 32 * 9984) :
    setup.tie.First.new_loop0 ⟨0#usize, m⟩ n whole chi ⦃ r => Cut r.val c (4 * 9984) 0 ⦄ := by
  unfold setup.tie.First.new_loop0
  refine range_loop _ (4 * 9984) (fun x (s : alloc.vec.Vec I32) => Cut s.val c x 0) _ _ _ hm (by simp) ⟨h, fun _ _ _ _ _ _ d => by simp at d⟩ ?_ ?_
  · rintro x it it' s hx e hs
    unfold setup.tie.First.new_loop0.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    step with cut_one n x hn hx hw lc hs as ⟨r, hr⟩
    exact ⟨_, rfl, hr⟩
  · rintro it s e hs
    unfold setup.tie.First.new_loop0.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    exact spec_ok _ |>.2 ⟨_, rfl, hs⟩

theorem tossed_val : params.TOSSED.val = 2 := by unfold params.TOSSED; rfl
variable [A : GlazeLasting.Arith.Laws]
/-- 1 at the own mask, and 0 at the other one. -/
def ends (l n : ℕ) : List ZQ := (List.range n).map fun m => if m = l then 1 else 0
theorem masks_spec (l : Usize) (lane : alloc.vec.Vec zq.Zq) {u} (h : AreZ lane.val u) (lu : u.length = 8205) :
    setup.tie.First.new_loop1_loop0 ⟨0#usize, params.TOSSED⟩ l lane ⦃ r => AreZ r.val (u ++ ends l.val 2) ⦄ := by
  have := big32
  unfold setup.tie.First.new_loop1_loop0
  refine range_loop _ 2 (fun m (s : alloc.vec.Vec zq.Zq) => AreZ s.val (u ++ ends l.val m)) _ _ _ tossed_val (by simp) (by simpa [ends] using h) ?_ ?_
  · rintro m it it' s hm e hs
    have : s.val.length = 8205 + m.val := by rw [hs.length_eq]; simp [ends, lu]
    unfold setup.tie.First.new_loop1_loop0.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    have next : u ++ ends l.val (m.val + 1) = u ++ ends l.val m.val ++ [if m.val = l.val then 1 else 0] := by simp [ends, List.range_succ]
    split
    · next z =>
      step as ⟨r, hr⟩
      exact ⟨_, rfl, by rw [hr, next, if_pos (by rw [z])]; exact List.rel_append hs (.cons A.one .nil)⟩
    · next z =>
      step as ⟨r, hr⟩
      exact ⟨_, rfl, by rw [hr, next, if_neg fun y => z (UScalar.eq_of_val_eq y)]; exact List.rel_append hs (.cons A.zero .nil)⟩
  · rintro it s e hs
    unfold setup.tie.First.new_loop1_loop0.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    exact spec_ok _ |>.2 ⟨_, rfl, hs⟩
/-- Lane l holds its draws and then the two weights of the masks. -/
def Laned (v : List (alloc.vec.Vec zq.Zq)) (u : List (List ZQ)) : Prop := v.length = u.length ∧ ∀ l < u.length, u[l]!.length = 8205 ∧ AreZ v[l]!.val (u[l]! ++ ends l 2)
theorem lanes_runs {s a st f i} (hs : ShapeIs s a) (h : Gives st f i) (v : alloc.vec.Vec (alloc.vec.Vec zq.Zq)) (hv : v.val = []) :
    Runs (setup.tie.First.new_loop1 ⟨0#usize, params.TOSSED⟩ s.form s.threshold s.parties st v) (draws (draws (drawQ f) 8205) 2 i) fun r y =>
      Gives r.1 f y.2 ∧ Laned r.2.val y.1 := by
  have := big32; have tv := tossed_val
  unfold setup.tie.First.new_loop1
  rw [← tv]
  refine Runs.draws_loop _ _ (fun xs j (x : mldsa.keccak.Stream × alloc.vec.Vec (alloc.vec.Vec zq.Zq)) => Gives x.1 f j ∧ Laned x.2.val xs)
    _ _ _ _ ⟨h, by rw [hv]; rfl, fun _ z => by simp at z⟩ ?_ ?_
  · rintro k it it' ⟨s', w⟩ xs j hk e lx ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    simp only [setup.tie.First.new_loop1.body, e, bind_tc_ok, uncurry_apply_pair, residues_eq]
    refine Runs.step (spec_mono (Shape.Own.places_spec hs) fun p hp => Runs.step ?_)
    step as ⟨n, hn⟩
    rw [show 8205 = n.val by omega, ← Option.map_id_apply (x := draws _ _ _)]
    refine Runs.map (residues_runs h1 n) fun ⟨lane, s2⟩ y _ ⟨b1, b2, b3⟩ => ?_
    simp only [uncurry_apply_pair]
    step with masks_spec k lane b1 (by omega) as ⟨r, hr⟩
    step as ⟨w', hw'⟩
    refine ⟨_, rfl, b3, by simp [hw', h2], fun l hl => ?_⟩
    dsimp only [id] at hl ⊢
    rw [hw']
    by_cases z : l < xs.length
    · rw [List.getElem!_append_left _ _ _ z, List.getElem!_append_left _ _ _ (by omega)]; exact h3 l z
    · obtain rfl : l = xs.length := by simp at hl; omega
      rw [List.getElem!_append_right _ _ _ le_rfl, List.getElem!_append_right _ _ _ (by omega), h2, Nat.sub_self, lx]
      exact ⟨by simpa using (by omega : y.1.length = 8205), hr⟩
  · rintro it it' ⟨s', w⟩ xs j e lx h1
    simp only [setup.tie.First.new_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h1⟩

omit A in
theorem kept_of {α : Type} {w : ℕ} {keep : Common.Bytes → Option α} {f i p} (h : firstKept w keep f i = some p) : ∃ b, keep b = some p.1 := by
  unfold firstKept at h
  split at h
  · cases h; exact ⟨_, (Option.some_get _).symm⟩
  · cases h
omit A in
theorem wide_range {f j} : ∀ x ∈ drawWide f j, 0 ≤ x.1 ∧ x.1 < Q2 := fun x h => by
  obtain ⟨b, hb⟩ := kept_of h
  split at hb
  · next z => rw [← Option.some.inj hb]; exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.2 z⟩
  · cases hb

omit A in
theorem _root_.Refine.GlazeSamples.Tie.Tossed.claim : Tossed.Claim := by
  intro _ _ A W s a dg total hs
  unfold setup.tie.First.new First.new
  obtain ⟨half, eh, hh⟩ := half_eq
  have := big32; have pv := pieces_val
  have ov : params.OWN_LANES.val = 4 := by unfold params.OWN_LANES; rfl
  have lv : params.TIE_LANES.val = 12 := by unfold params.TIE_LANES; rfl
  simp only [Std.lift, bind_tc_ok, tossed_eq, half_same, omega_eq, eh, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  refine Runs.step (spec_mono (tossed_spec _ "glaze-samples/toss-a" (by decide) (by decide) (by decide) dg total) fun st h0 => ?_)
  refine Runs.step (spec_mono (hs.1 ▸ Shape.Own.long_spec) fun n (hn : n.val = 9984) => Runs.step ?_)
  have m1 : params.OWN_LANES.val * n.val = 4 * 9984 := by rw [ov, hn]
  step as ⟨i, hi⟩
  refine Runs.step (spec_mono (alloc.vec.from_elem_spec _ _ i rfl) fun whole ⟨_, lw⟩ => Runs.step ?_)
  have m2 : params.OWN_LANES.val * setup.tie.PIECES.val = 32 := by rw [ov, pv]
  step as ⟨i1, h1⟩
  refine Runs.step ?_
  have m3 : i1.val * n.val = 32 * 9984 := by rw [h1, m2, hn]
  step as ⟨i2, h2⟩
  refine Runs.step (spec_mono (alloc.vec.from_elem_spec _ _ i2 rfl) fun chi ⟨_, lc⟩ => ?_)
  have fill := W.fill st whole.slice h0
  rw [show whole.slice.length = 4 * 9984 by rw [← m1, ← hi]; exact lw] at fill
  refine Runs.bind fill fun ⟨s3, s4⟩ ⟨C, j⟩ hC ⟨c1, c2⟩ => Runs.step ?_
  dsimp only at c1 c2
  obtain ⟨lC, rC⟩ := Glaze.draws_all (P := fun x => 0 ≤ x ∧ x < (Q2 : ℤ)) (fun _ => wide_range) hC
  have l4 : s4.val.length = 4 * 9984 := by rw [← lC, ← c1, List.length_map]
  refine spec_mono (cut_all (whole := ⟨s4⟩) n _ hn (by simpa using l4) c1 lC (by rw [← m3, ← h2]; exact lc)) fun chi1 hc => ?_
  refine Runs.bind (lanes_runs hs c2 _ (with_capacity_val _)) fun ⟨s5, lanes⟩ ⟨U, k⟩ hU ⟨u1, u2, u3⟩ => ?_
  dsimp only at u1 u2 u3
  have lU : U.length = 2 := Glaze.draws_length hU
  refine Runs.step (spec_mono (hs.1 ▸ Shape.Own.keyed_spec) fun q (hq : q.val = 8192) => Runs.step ?_)
  have m4 : params.TIE_LANES.val * q.val = 12 * 8192 := by rw [lv, hq]
  step as ⟨cnt, hcnt⟩
  have c32 : (UScalar.cast .U32 half).val = 2 ^ 23 := by rw [UScalar.cast_val_eq, hh]; rfl
  refine Runs.step ?_
  step as ⟨i6, h6⟩
  refine Runs.step ?_
  step as ⟨m, hm⟩
  rw [show 12 * 8192 = cnt.val by omega]
  refine Runs.bind (omega_loop u1 cnt m (by omega) _ (with_capacity_val _) _) fun o ⟨O, _⟩ hO ⟨o1, o2⟩ => Runs.ok ?_
  refine ⟨⟨lC, rC, hc.1, fun l hl p hp i hi => hc.2 l hl p hp i hi (.inl (by omega))⟩, ⟨u2.trans lU, fun l hl => ?_⟩, o1, (Glaze.draws_length hO).trans (by omega), o2⟩
  have l2 : l < 2 := lU ▸ u2 ▸ hl
  obtain ⟨a1, a2⟩ := u3 l (by omega)
  rw [getElem!_pos lanes.val l hl] at a2
  have e : ([U[0]! ++ [1, 0], U[1]! ++ [0, 1]] : List (List ZQ))[l]! = U[l]! ++ ends l 2 := by
    obtain rfl | rfl : l = 0 ∨ l = 1 := by omega
    all_goals simp [ends, List.range_succ]
  dsimp only
  rw [e]
  refine ⟨by rw [a2.length_eq, List.length_append, a1]; simp [ends], fun v hv => ?_⟩
  have := a2.pt.2 v (a2.length_eq ▸ hv)
  rwa [getElem!_pos _ v hv] at this
end Refine.GlazeSamples.Tie.Tossing
