import Refine.Seed.Proof.Batch.World
import Refine.Seed.Proof.Batch.Params
import Refine.Seed.Proof.Batch.Follow

/-! # The steps after T goes -/

namespace Refine.Seed.Batch.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP varve Refine.Seed Refine.Seed.Batch Classical
open Finset Rust Result ControlFlow
open Refine.Seed.Proof hiding slice_val
open _root_.Seed (through hankel)
open _root_.Seed.Phase (Member Step Ctx Got Body active nameOf runOf frameOf countedOf seedOf context)
open _root_.Refine.Seed.Session (Wide wide rising parties present following packF unpackF keyBytes keyIn digIn setOfPoints
  decode words octets numbers sourceOf)
open _root_.Refine.Seed.Session.Proof hiding World Outcome Inv FrameIs Fits Came
attribute [local irreducible] rising
attribute [local irreducible] keysWidth ranks squaresList

variable {H : Calls} {st : setup.Setup} {γ : Ground} {π : Process} {c : session.Carry} {m : Member F (types st)} {t : Trail}
  {r : varve_keys.batch.Member}
variable [varve_keys.Ext] {id : setup.Identity} {k : ext.SigningKey} {b : Slice U8} {ps : Slice log.Post}

theorem bodyOf_digits (j : F) (y : Log.Message) : bodyOf H st π m .digits j y =
    ((unpackF y.body (keys st * 44)).map fun l => ((Body.digits fun c => l.getD c.val 0 : Body F (types st)),
      (none : Option (_root_.Seed.Phase.Part F (types st))), (none : Option (_root_.Seed.Phase.Slice F (types st))))).getD
      (.malformed .digits y.id, if y.parts.length = st.n.val ∧ y.part = none then none else some ([], fun _ => none), none) := rfl

theorem spread_keys_step (w : World H st γ π c m t r) (hk : signer H st π = some k) (hl : m.last = some .digits)
    (h : Sees st (activeOf st m) b ps.val (postOf H st π m c (nats b.val) (context (planOf H st γ m) m .digits) .digits)) :
    varve_keys.batch.Member.spread_keys r st id ps b ⦃ o => Outcome H st γ π c t r id k
      (_root_.Seed.Phase.spreadKeys (planOf H st γ m) (env H st π) m (heard H st γ π c m (nats b.val))) .TooFew o ⦄ := by
  have hn : last st m = 24 := last_some hl
  have hI := w.inv
  have hs := w.ok
  have n := hs.2.1
  have big := w.big
  have hf : st.f.val ≤ 42 := by obtain ⟨a1, a2, a3, -⟩ := hs; omega
  have hK := w.keys_pos
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (hI.valued (.inr (.inr (by omega))))
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (hI.squared (by omega))
  unfold varve_keys.batch.Member.spread_keys session.Carry.take_tails
  have dg : varve_keys.secret.DIGITS.val = 44 := by unfold varve_keys.secret.DIGITS; rfl
  step as ⟨i, hi⟩
  have ei : i.val = keys st * 44 := by rw [hi, dg]
  obtain ⟨H', run', stp', ks', hR⟩ := h.reads
  refine spec_bind (of_bodies_is hR n i (by rw [ei]; unfold packedLen; omega)) ?_
  rintro p hp
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  refine spec_bind (open_is hp hf i2 (by omega)) ?_
  rintro o ho
  rw [ei] at ho
  have eX : _root_.Seed.Phase.spreadKeys (planOf H st γ m) (env H st π) m (heard H st γ π c m (nats b.val)) =
      ((decode st (keys st * 44) fun j => (postOf H st π m c (nats b.val) (context (planOf H st γ m) m .digits) .digits j).bind
        fun y => unpackF y.body (keys st * 44)).map fun (W : F → List F) x (i : Fin (keys st * 44)) => (W x).getD i.val 0).bind
      fun (W : F → Fin (keys st * 44) → F) =>
      let q := planOf H st γ m
      let sl := ((env H st π).tails.map fun t => _root_.Seed.Phase.slices (active q m) (q.lin y (W 0) (a, t) +
        q.const y (W 0))).getD fun _ => none
      _root_.Seed.Phase.post q { m with digits := some (W 0) } .spreadKeys
        (.spreadKeys ((env H st π).tails.map fun _ j => q.slice (sl j))) (fun _ => none) sl := by
    unfold _root_.Seed.Phase.spreadKeys
    simp only [ha, hy, Option.bind_some]
    congr 1
    show (decode st _ _).map _ = (decode st _ _).map _
    congr 2
    funext j
    dsimp only
    unfold heard
    split_ifs with hj
    · rw [active_planOf] at hj
      cases e : postOf H st π m c (nats b.val) (context (planOf H st γ m) m .digits) .digits j with
      | none => rfl
      | some y =>
        simp only [Option.map_some, Option.bind_some, bodyOf_digits]
        cases u : unpackF y.body (keys st * 44) with
        | none => rfl
        | some l =>
          simp only [Option.map_some, Option.getD_some]
          exact congrArg some (ofFn_whole (unpackF_some u).2.1)
    · rw [active_planOf] at hj
      have : postOf H st π m c (nats b.val) (context (planOf H st γ m) m .digits) .digits j = none := by
        unfold postOf; rw [if_neg hj]
      rw [this]; rfl
  rw [eX]
  simp only [varve_keys.batch.need, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
  cases eW : decode st (keys st * 44) (fun j => (postOf H st π m c (nats b.val) (context (planOf H st γ m) m .digits) .digits j).bind
      fun y => unpackF y.body (keys st * 44)) with
  | none =>
    rw [eW] at ho
    obtain rfl : o = none := by simpa using ho
    simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    exact ret rfl
  | some W =>
  rw [eW] at ho
  obtain ⟨dv, rfl, hdv⟩ : ∃ dv, o = some dv ∧ words dv = residues (W 0) := by
    cases o with
    | none => cases ho
    | some dv => exact ⟨dv, rfl, Option.some.inj ho⟩
  simp only [Option.map_some, Option.bind_some, bind_tc_ok, wraps, uncurry_apply_pair]
  set ω : Fin (keys st * 44) → F := fun i => (W 0).getD i.val 0 with hω
  have lW := decode_length eW 0
  have eω : List.ofFn ω = W 0 := ofFn_whole lW
  obtain ⟨rest, hvr⟩ := (w.values (by omega)).2 a ha
  have hsq : Is r.squares.val (squaresList y) := by have := w.squares; rw [hy] at this; exact this
  have hdig : Is dv.val (List.ofFn ω) := by rw [eω]; exact hdv
  have ht : Is r.carry.tails.val.val π.tails := by
    have := w.holds.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [if_pos (by omega)] at this
    exact this.trans w.fits.2.1
  refine spec_bind (keyed_model w.calls w.ready r.values.val.slice r.squares.slice dv.slice r.carry.tails.val.slice y ω a rest
    π.tails hvr hsq hdig ht w.fits.2.2.1) ?_
  rintro ⟨rk, sd, ⟨lst⟩⟩ ⟨k1, k2, k3⟩
  try dsimp only
  set q := planOf H st γ m with hq
  set sl := ((env H st π).tails.map fun tt => _root_.Seed.Phase.slices (active q m) (q.lin y ω (a, tt) + q.const y ω)).getD
    fun _ => none with hsl
  set m' : Member F (types st) := { m with digits := some ω, last := some .spreadKeys } with hm'
  set Y : _root_.Seed.Phase.Post F (types st) := (context q { m with digits := some ω } .spreadKeys,
    .spreadKeys ((env H st π).tails.map fun _ j => q.slice (sl j)), fun _ => none, sl) with hY
  have et : (r.carry.tails.val.val).isEmpty = decide (π.tails = []) := by
    have := ht.len
    cases e : π.tails <;> cases e' : r.carry.tails.val.val <;> simp_all
  set r' : varve_keys.batch.Member := { r with ranks := rk, seeds := sd, carry := { r.carry with tails := { val := alloc.vec.Vec.new U16 } } } with hr'
  let fin (self1 : varve_keys.batch.Member) (s6 : source.Source) (c7 : session.Carry) : varve_keys.batch.Member :=
    { self1 with seed := s6, values := { val := alloc.vec.Vec.new U16 }, carry := c7 }
  have main : ∀ parts : alloc.vec.Vec (alloc.vec.Vec U8), parts.val.map octets = partsBytes st m' Y →
      (∀ p ∈ parts.val, p.val.length ≤ 2 ^ 50) →
      (do
        let (reply, self1) ← varve_keys.batch.Member.post r' id varve_keys.batch.Step.SpreadKeys r.context
          (Std.Array.empty U8).to_slice parts.slice
        let s6 ← source.Source.spent
        let c7 ← session.Carry.spend self1.carry
        ok (reply, fin self1 s6 c7)) ⦃ o => Outcome H st γ π c t r id k (some (m', some Y)) .TooFew o ⦄ := by
    intro parts hp1 hp2
    refine spec_bind (w.post hk id m' Y _ .SpreadKeys r.context (Std.Array.empty U8).to_slice parts.slice ⟨rfl, rfl⟩ rfl rfl rfl
      (.inr (by omega)) rfl (by rw [w.context_is hl]; rfl) (by rw [no_bytes]; rfl) hp1 (by rw [no_bytes]; simp) hp2) ?_
    rintro ⟨o1, s1⟩ ⟨e1, e2⟩
    dsimp only at e1 e2 ⊢
    subst e1
    refine spec_bind spent_is ?_
    rintro s6 h6
    rw [session.Carry.spend, bind_assoc]
    refine spec_bind spent_is ?_
    rintro s7 h7
    rw [bind_tc_ok]
    refine ret (outcome_post ?_ e2)
    have hp : t.posted = some .digits := (hI.posted (by rw [hl]; simp)).trans hl
    have hh := w.holds
    have hc := w.context_is hl
    rw [holds_iff] at hh ⊢
    rw [context_flat] at hc
    obtain ⟨a1, -, -, a4, a5, a6, a7, -, a9, a10, a11, a12, a13, -, a15, -, -, a18, a19, a20, a21, -, -, a24, a25, a26⟩ := hh
    have e : last st m' = 25 := rfl
    have ea : (after t m').posted = some .spreadKeys := if_neg (by simp [hm'])
    have ey : m'.squares.getD 0 = y := by show m.squares.getD 0 = y; rw [hy]; rfl
    rw [if_neg (by rw [hp]; simp)] at a11 a12
    rw [if_pos (by omega)] at a24
    rw [if_neg (by omega)] at a26
    exact ⟨a1, rfl, hc, a4, a5, a6, a7, h6.trans (if_neg (by omega)).symm, a9, a10,
      a11.trans (if_neg (by rw [ea]; simp)).symm, a12.trans (if_neg (by rw [ea]; simp)).symm, a13, (if_neg (by omega)).symm, a15,
      k1.trans (by rw [if_pos (by omega), ey]), k2.trans (by rw [if_pos (by omega), ey]; rfl), a18, a19, a20, a21,
      h7.trans (if_neg (by omega)).symm, (if_neg (by omega)).symm, a24.trans (if_pos (by omega)).symm, a25,
      (if_neg (by omega)).mpr a26⟩
  rw [et]
  split
  · rename_i e
    have e : π.tails = [] := of_decide_eq_true e
    have : (env H st π).tails = none := by simp [env, e]
    simp only [bind_tc_ok]
    exact main (alloc.vec.Vec.new _) (by rw [hY]; simp only [partsBytes, this, Option.map_none]; rfl) (by simp)
  · rename_i e
    have e : π.tails ≠ [] := by simpa using e
    obtain ⟨l1, l2⟩ := k3 e
    refine spec_bind (spread_keys_model w.ready w.many r.active.slice lst.slice w.active y ω
      (a, fun i => π.tails.getD i.val 0) l1 l2) ?_
    rintro parts ⟨p1, p2⟩
    refine main parts ?_ p2
    rw [p1, hY]
    have : (env H st π).tails = some fun i => π.tails.getD i.val 0 := by simp [env, e]
    simp only [partsBytes, this, Option.map_some, hsl, Option.getD_some]
    refine List.map_congr_left fun j _ => ?_
    rw [active_planOf, show q.lin y ω (a, fun i => π.tails.getD i.val 0) + q.const y ω = keysAt H y ω (a, fun i => π.tails.getD i.val 0)
      from affine H st γ _ _ y ω _]
    show _ = sliceBytes (keysWidth (m.squares.getD 0)) _
    rw [hy]; rfl

end Refine.Seed.Batch.Proof
