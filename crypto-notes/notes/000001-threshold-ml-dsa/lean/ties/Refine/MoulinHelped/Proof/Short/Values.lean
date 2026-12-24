import Refine.MoulinHelped.Proof.Short.Model
import Refine.MoulinHelped.Proof.Short.State
open Common Refine.Moulin MoulinMajority MoulinHelped MoulinHelped.MacField
/-! # The shares of rounds 2 to 4 -/
noncomputable section
namespace Refine.Helped.Short
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority moulin_helped
open Moulin.Engine (nth)
open Refine.Helped.Tags (holds_nil)
open Refine.Helped.Sign (AttemptIs Loaded chosen rel_get)
variable {G : Setup} {X : Tables} {role : Role} {b : deposit.Ready} {H0 H : Here G} {keep o : OutputShares} {p : ReadyBatch} {pub : ℕ → ℕ → Fq}
  {ts l : List ℕ} {w : Vals} {pick : ℕ → Option Pick} {s : short.Short} {early : Bool} {skew : ℕ}

theorem live_at {v : alloc.vec.Vec short.Live} {R : short.Live → ℕ → Prop} (h : List.Forall₂ R v.val l) (i : Usize) (hi : i.val < l.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) v i ⦃ x => R x l[i.val] ⦄ := by
  obtain ⟨a, r⟩ := rel_get h hi
  step as ⟨x, e⟩
  exact e ▸ r
theorem chosen_of {τ y} (e : pick τ = some y) : (chosen pick τ).getD 0 = y.c := by rw [chosen, e]; rfl
variable (hb : Signer role b H0 keep o p) (hc : ChannelIs role early skew s.ch H) (ht : H.l.task = H0.l.task) (hs : H.l.party = H0.l.party)
  (hl : List.Forall₂ (LiveOne role H0.l.task keep o pub p ts w pick) s.live.val l) (h32 : l.length ≤ 32)
include hb hc ht hs hl h32

omit hc ht hs hl h32 in
/-- The share of delta_w - phi_w of one attempt. -/
theorem error_w {x : short.Live} {τ} (hx : LiveOne role H0.l.task keep o pub p ts w pick x τ) {β} (k : field.F8 → Result β) (post : β → Prop)
    (hk : ∀ f, Tags.Holds fqLaws (Array.to_slice f).val 8 (fun g => (gvShare H0.l.task p ts (chosen pick) w o τ g).2) → k f ⦃ post ⦄) :
    (do let term ← field.F8.Insts.Moulin_coreFieldElementFq.read (alloc.vec.Vec.deref x.guard.term.2) 0#usize
        let mask ← field.F8.Insts.Moulin_coreFieldElementFq.read (alloc.vec.Vec.deref x.guard.random.2) 0#usize
        let f1 ← deposit.inner (alloc.vec.Vec.deref b.keys.2) x.w.deref
        let f2 ← field.F8.Insts.CoreOpsArithSubF8F8.sub term f1
        let f3 ← field.F8.Insts.CoreOpsArithSubF8F8.sub f2 mask
        k f3) ⦃ post ⦄ := by
  refine spec_bind (read8 (deref hx.guard.term.2) 0#usize (by simp)) fun a ha => spec_bind (read8 (deref hx.guard.random.2) 0#usize (by simp)) fun m hm =>
    spec_bind (inner_spec (holdsQ_of (deref hb.keys.2)) (holdsQ_of (deref hx.w)) le_rfl le_rfl) fun i hi =>
    spec_bind (f8_sub_spec a i ha.1 hi.1) fun d hd => spec_bind (f8_sub_spec d m hd.1 hm.1) fun f hf => hk f ((values8 hf.1).congr fun g hg => ?_)
  rw [hf.2, hd.2, ha.2, hm.2, hi.2, nth, dif_pos hg, map_sub, map_sub]
  simp only [gvShare, MoulinHelped.inner, MacField.narrow, MacField.element, MacField.wide, ofP, ofQ, skip, Pi.add_apply, Pi.sub_apply, Prod.snd_add, Prod.snd_sub,
    zero_add, nth, dif_pos hg]
  have e (z : Vals) : Small.vals8 (MacField.coordsq.symm fun c => (z (8 * (0#usize).val + c)).2) ⟨g, hg⟩ = (z g).2 :=
    (congrFun (Small.vals8.apply_symm_apply _) _).trans (by simp)
  rw [e, e, show (Small.vals8 : Small.F8 ≃ₗ[Fq] _) = MacField.coordsq from rfl]
/-- Round 2 gives the shares of v and of delta_w - phi_w. -/
theorem second_spec (X : Tables) : short.Short.second s b ⦃ r => Both r (1 * l.length, 8 * l.length) (inRow l (1, 8) (gvShare H0.l.task p ts (chosen pick) w o)) ⦄ := by
  unfold short.Short.second short.Short.second_loop
  have ll : s.live.len.val = l.length := by simpa using hl.length_eq
  let v (i : ℕ) : Moulin.Fp := if role = .follower then 0 else testShare H0.l.task p.maskedKey ((chosen pick (l.getD i 0)).getD 0) (l.getD i 0) keep
  rw [deal_none, bind_tc_ok]
  refine spec_bind (index_loop (post := fun r : deposit.Ready × alloc.vec.Vec U64 × alloc.vec.Vec U32 => r.1 = b ∧ Tags.Holds fpLaws r.2.1.val l.length v ∧
      Tags.Holds fqLaws r.2.2.val (8 * l.length) fun k => (inRow l (1, 8) (gvShare H0.l.task p ts (chosen pick) w o) k).2) _
    (fun i (r : alloc.vec.Vec U64 × alloc.vec.Vec U32) => Tags.Holds fpLaws r.1.val i v ∧
      Tags.Holds fqLaws r.2.val (8 * i) fun k => (inRow l (1, 8) (gvShare H0.l.task p ts (chosen pick) w o) k).2) _ _ _ (by simp) ⟨holds_nil _, holds_nil _⟩ ?_ ?_) ?_
  · rintro i it it' ⟨u, z⟩ hi e ⟨J1, J2⟩
    have hi : i.val < l.length := by omega
    simp only [short.Short.second_loop.body, e, bind_tc_ok]
    refine spec_bind (live_at hl i hi) fun x hx => spec_bind hc.is_party fun c ec => ?_
    obtain ⟨y, P, -, ey, hp, small⟩ := hx.pick
    have fin (f : U64) (hf : fpLaws.good f ∧ fpLaws.val f = v i.val) : (do
        let p1 ← secret.SecretVec.push field.Fp.Insts.ZeroizeDefaultIsZeroes u f
        let term ← field.F8.Insts.Moulin_coreFieldElementFq.read (alloc.vec.Vec.deref x.guard.term.2) 0#usize
        let mask ← field.F8.Insts.Moulin_coreFieldElementFq.read (alloc.vec.Vec.deref x.guard.random.2) 0#usize
        let f1 ← deposit.inner (alloc.vec.Vec.deref b.keys.2) x.w.deref
        let f2 ← field.F8.Insts.CoreOpsArithSubF8F8.sub term f1
        let f3 ← field.F8.Insts.CoreOpsArithSubF8F8.sub f2 mask
        let q1 ← secret.SecretVec.extend_from_slice field.Fq.Insts.ZeroizeDefaultIsZeroes z (Array.to_slice f3)
        ok (ControlFlow.cont (it', p1, q1) : ControlFlow _ (deposit.Ready × alloc.vec.Vec U64 × alloc.vec.Vec U32))) ⦃ r => ∃ t, r = .cont (it', t) ∧
          Tags.Holds fpLaws t.1.val (i.val + 1) v ∧ Tags.Holds fqLaws t.2.val (8 * (i.val + 1)) fun k => (inRow l (1, 8) (gvShare H0.l.task p ts (chosen pick) w o) k).2 ⦄ :=
      spec_bind (Tags.push_spec _ u f (by rw [J1.1]; scalar_tac)) fun p1 e1 => error_w hb hx _ _ fun f3 h3 =>
        spec_bind (Tags.extend_spec Tags.copies_q z _ (by rw [J2.1, h3.1]; scalar_tac)) fun q1 e2 => (spec_ok _).2
          ⟨_, rfl, e1 ▸ J1.push hf, e2 ▸ J2.append (h3.congr fun g hg => (inRow_q (w := (1, 8)) hi hg).symm)⟩
    simp only [secret_deref, bind_tc_ok, Std.lift]
    split
    · have r : role ≠ .follower := by simpa [ec] using ‹c = true›
      refine spec_bind (Sign.statistic_spec (X := X.ext) hb.toLoaded hp small hx.attempt r) fun f ef => fin f ?_
      simp only [v, if_neg r, List.getD_eq_getElem _ _ hi, chosen_of ey]; exact Fips.okp_of ef
    · have r : role = .follower := by simpa [ec] using ‹¬ c = true›
      exact fin _ (by simpa only [v, if_pos r] using zero_p)
  · rintro it it' ⟨u, z⟩ e J
    simp only [short.Short.second_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, ll ▸ J⟩
  rintro ⟨b', u, z⟩ ⟨e, J1, J2⟩
  obtain rfl : b' = b := e
  simp only [secret_deref_mut, Std.lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  refine spec_bind (weigh_spec (b := false) (L := fpLaws) hc hb.sorted.1 (ht ▸ hb.sorted.2.1) (ht ▸ hb.sorted.2.2) (v := u.slice) J1) fun r hr =>
    (spec_ok _).2 ⟨?_, J2⟩
  rw [one_mul]
  refine hr.congr fun i hi => ?_
  have := inRow_p (w := (1, 8)) (y := gvShare H0.l.task p ts (chosen pick) w o) hi Nat.one_pos
  rw [one_mul, add_zero] at this
  rw [this, sort_toFinset, hs]
  simp only [gvShare, ofP, ofQ, Pi.add_apply, Prod.fst_add, add_zero, hb.gvPoint, v, List.getD_eq_getElem _ _ hi]
  split
  · rw [weightAs, if_pos ‹_›]; exact (mul_zero _).trans (zero_mul _).symm
  · rfl
omit hc ht hs in
/-- Round 3 gives the shares of the masked error and of the verdicts. -/
theorem third_spec (nd : l.Nodup) {v : Slice U64} {u : Slice U32} {x : Vals} (hv : Tags.Holds fpLaws v.val l.length fun k => (x k).1)
    (hu : Tags.Holds fqLaws u.val (8 * l.length) fun k => (x k).2) : short.Short.third s b v u ⦃ r =>
      Both r (4 * l.length, 8 * #H0.l.task.signers * l.length) (inRow l (4, 8 * #H0.l.task.signers) (gapShare H0.l.task l (chosen pick) x o)) ⦄ := by
  unfold short.Short.third short.Short.third_loop
  have ll : s.live.len.val = l.length := by simpa using hl.length_eq
  obtain ⟨-, n0, n1⟩ := hb.count
  rw [deal_none, bind_tc_ok]
  refine index_loop _ (fun i (r : alloc.vec.Vec U64 × alloc.vec.Vec U32) =>
    Both r (4 * i, 8 * #H0.l.task.signers * i) (inRow l (4, 8 * #H0.l.task.signers) (gapShare H0.l.task l (chosen pick) x o))) _ _ _ _ (by simp)
    ⟨holds_nil _, holds_nil _⟩ ?_ ?_
  · rintro i it it' ⟨a, z⟩ hi e ⟨J1, J2⟩
    have hi : i.val < l.length := by omega
    have at' : l.idxOf l[i.val] = i.val := nd.idxOf_getElem _ hi
    simp only [short.Short.third_loop.body, e, bind_tc_ok, unc]
    obtain ⟨y0, ey0, hx⟩ := spec_imp_exists (live_at hl i hi)
    obtain ⟨y, P, -, ey, hp, small⟩ := hx.pick
    rw [ey0, bind_tc_ok, bind_tc_ok]
    refine spec_bind (slice_at hv i hi) fun f hf => spec_bind (gap_spec b y0 (r := H0.l.task.row) (Gate.rowIs_of hb.params) (Sign.row_facts _).1 hp.2.2.2.1 small hp.2.2.2.2
      hb.difference (wp_of hx.guard.term.1) (wp_of hb.products) (wp_of hb.keys.1) (wp_of hx.guard.random.1) f hf.1) fun g ⟨g1, g2⟩ => ?_
    have gm := gap_model H0.l.task y.c (fpOf f) l[i.val] o
    dsimp only at g2 gm
    rw [gm] at g2
    simp only [secret_deref, bind_tc_ok, Std.lift]
    have m : 8 * #H0.l.task.signers * i.val + 8 * #H0.l.task.signers ≤ 2 ^ 30 := by
      have : 8 * #H0.l.task.signers * i.val ≤ 8 * 128 * 32 := Nat.mul_le_mul (by omega) (by omega)
      omega
    refine spec_bind (Tags.extend_spec Tags.copies_p a _ (by rw [show a.val.length = 4 * i.val from J1.1, (values4 g1).1, hb.wide]; omega)) fun a' ea =>
      spec_bind (vec_from hx.guard.term.2 8#usize (by simp)) fun t1 h1 => spec_bind (vec_from hx.guard.random.2 8#usize (by simp)) fun t2 h2 =>
      spec_bind (read8 hu i (by omega)) fun f2 hf2 => spec_bind (times_q hb.wide n1 (by simpa using h2) hf2) fun t3 h3 =>
      spec_bind (add_spec z J2 (by simpa using h1) (deref h3) (fun k hk => ?_) m) fun z' ez => (spec_ok _).2 ⟨_, rfl, ?_, ez⟩
    · rw [inRow_q (w := (4, 8 * #H0.l.task.signers)) hi hk]
      simp [gapShare, at', ofQ, MacField.narrow, nth]
    · rw [show (a' : alloc.vec.Vec U64).val = _ from ea]
      refine J1.append ((values4 g1).congr fun k hk => ?_)
      rw [inRow_p (w := (4, 8 * #H0.l.task.signers)) hi hk, g2]
      have testVal : (Sign.gvOf l x l[i.val]).getD 0 = fpOf f := by
        rw [Sign.gvOf, List.idxOf?_eq_some_iff.2 ⟨hi, rfl, fun j hj c => by have := nd.getElem_inj_iff.1 c; omega⟩]; exact hf.2.symm
      simp only [gapShare, testVal, chosen_of ey, ofQ, MacField.narrow, Pi.add_apply, Prod.fst_add, add_zero]
      rw [show (Small.vals4 : Small.F4 ≃ₗ[Moulin.Fp] _) = MacField.coords from rfl]
  · rintro it it' ⟨a, z⟩ e J
    simp only [short.Short.third_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ll ▸ J⟩
end Refine.Helped.Short
