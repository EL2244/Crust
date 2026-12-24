import Refine.MoulinUnaided.Proof.KeygenLate
/-! # src/keygen.rs: the steps after the conversion, and the starts -/
noncomputable section
namespace Refine.MoulinUnaided.Wire
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin _root_.MoulinUnaided Rust moulin_unaided moulin_mpc Classical
variable [X : Ext] {E ε ω : Type} {I : engine.Engine E} {En : Engine ε ω} {σ : Seat} {pl : placement.Placement}
  {B : Box I pl.layout En σ} {k : Size} {R : KeyRun ω} {K : Kem} {expand : Rho → Mat} {s : keygen.Keygen E} {ch : Chan} {st : Making ε ω}
  {L : channel.Landed} {l : Landed} {fs : List Field} {r : crs.Crs}
variable (w : Wide) (hx : ∀ rho, Expands rho (expand rho)) (a : AtGen σ pl k s ch st) (h : KeygenIs expand pl B k R s ch st l.fields)
  (hl : Heard ch l.fields L l)
section
include w a h hl
theorem gen_reveal_seed {x} (ph : st.phase = .convert x) :
    keygen.Keygen.reveal_seed I s L ⦃ y => Made expand B k R s ch y (st.next calls expand K En ch l) ⦄ := by
  obtain ⟨old, new, ctx, kem, coins, prep, fourth, pts, wide, phase⟩ := st
  obtain rfl : old = none := a.old
  obtain rfl : phase = _ := ph
  have big := usize_big
  have old := a.seated.old
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, seed, -, ⟨y, e, hy⟩, hf⟩ := h
  unfold keygen.Keygen.reveal_seed
  simp only [Making.next, Making.gen, Option.isNone_none, show s.kept = some y from e, asks, bind_tc_ok, Std.uncurry_apply_pair, Std.lift]
  refine spec_bind (keyEnd.2.1 y _ x.1 hy.1 hy.2.1) ?_
  rintro ⟨o, after, delta⟩ ⟨ho, hafter, ed⟩
  dsimp only at ho hafter ed
  subst ed
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (values_of w (hf ▸ hl) (i := 0#usize) rfl (fun _ => .inl old.1) (by norm_num)) fun v ⟨hv, lv⟩ => ?_
  have one : List.Forall₂ (fun o x => mac.Opening.shares o ⦃ v => Holding v.val x ⦄) [o] [List.ofFn (ungroup (m := 12) (x.1.seed .seed))] :=
    .cons (spec_mono (shown _ _ _ o _ _ _ _ _ ho (by omega)).1 fun _ h => Holding.of (by simpa [KeyingShare.seed, Field.of] using h)) .nil
  refine spec_bind (reveal_spec w (s := { s with phase := .Seed, kept := none, delta := y.shift, sums := v, after_seed := some after })
    (xs := [List.ofFn (ungroup (m := 12) (x.1.seed .seed))]) (os := alloc.slice.Slice.into_vec (Array.make 1#usize [o] rfl).to_slice) a.chan old.1 (by exact one)
    (by simp [-List.ofFn_succ])) ?_
  rintro ⟨Rd, s'⟩ ⟨hR, -, -, es⟩
  obtain rfl : s' = _ := es
  rw [List.flatten_singleton, List.length_ofFn] at hR
  have sums : Below P v.val (wideValues (wideOf (chunk 1301 (l.values P 0) 0))) := by rw [wide_of]; exact below_chunk hv (hv.length.trans lv)
  have late : Below P v.val (wideValues ((sumsOf true (l.values P 0)).a, (sumsOf true (l.values P 0)).db)) ∧
      (sumsOf true (l.values P 0)).D = 0 := by simp only [sumsOf, if_true]; exact ⟨sums, trivial⟩
  generalize sumsOf true (l.values P 0) = u at late ⊢
  exact (spec_ok _).2 ⟨hR, ⟨a.seated, a.parties, a.crs, rfl, a.com, a.ctx, a.placement, a.layout, a.params, a.coins, a.points, a.task, seed, rfl, ⟨hy.2.2, late⟩, ⟨_, rfl, hafter⟩, ⟨_, rfl, ho⟩, rfl⟩, rfl⟩
theorem gen_check_seed {x u} (ph : st.phase = .seed x u) : keygen.Keygen.check_seed I s L ⦃ o => Ends (fun Rd z => ∃ y, z.1 = .round y ∧
    ChannelIs o.2.channel z.2.1 ∧ z.2.1.party = ch.party ∧ RoundIs Rd z.2.1 y ∧ KeygenIs expand pl B k R o.2 z.2.1 z.2.2 y.fields) o.1
      (st.step calls expand K En R ch l) ⦄ := by
  obtain ⟨old, new, ctx, kem, coins, prep, fourth, pts, wide, phase⟩ := st
  obtain rfl : old = none := a.old
  obtain rfl : phase = _ := ph
  have big := usize_big
  have old := a.seated.old
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, seed, -, late, after, ⟨o, claims, ho⟩, hf⟩ := h
  unfold keygen.Keygen.check_seed
  simp only [Making.step, Making.gen, Making.mine, Option.isNone_none]
  refine spec_bind (values_of w (hf ▸ hl) (i := 0#usize) rfl (fun _ => .inl old.1) (by norm_num)) fun v ⟨hv, lv⟩ => ?_
  have sd : Below P v.val (chunk 12 (l.values P 0) 0) := below_chunk hv (hv.length.trans lv)
  refine spec_bind (weighs _ _ _ (by rw [deref_val]; exact sd)) fun g hg => ?_
  rw [a.chan.sid] at hg
  refine spec_bind (bind_weights_spec w a.chan hg) fun c hc => ?_
  refine spec_mono (gen_commit w (s := { s with channel := c, phase := .SeedCommit, weights := g, revealed := v }) hc a.coins
    (a := "seed-commit") (b := "seed-open") (x := .SeedCommit) (y := .SeedOpen) (by rfl) rfl rfl (fun _ => ⟨nofun, nofun⟩) (os := [o]) claims
    (by simp [OpensAs.rows ho, sd.length]) (by simp) (first := (roleOf ch).2) (δ := x.1.seedCheck true (chunk 12 (l.values P 0) 0) u.D) ?_) ?_
  · rintro _ e (_ | ⟨-, _ | _⟩)
    rename_i p
    have hp : Below P p.val (chunk 12 (l.values P 0) 0) := by rw [show p.val = v.val by simpa using e]; exact sd
    exact ⟨_, .cons ((shown _ _ _ o _ _ _ _ _ ho (by omega)).2.1 p _ hp) .nil, by simp [KeyingShare.seedCheck, bare]⟩
  rintro ⟨r, _⟩ ⟨⟨cl, m, rfl⟩, hr⟩
  rcases hr.split with ⟨z, rfl, e⟩ | ⟨Rd, ⟨k', y⟩, rfl, e, h1, h2, h3⟩ <;> erw [e]
  · rfl
  exact ⟨_, rfl, hc, rfl, h2, a.seated, a.parties, a.crs, rfl, a.com, a.ctx, a.placement, a.layout, a.params, a.coins, a.points, a.task, seed, rfl, late, ⟨after, sd, hg⟩, h1, h3⟩
theorem gen_check_key {x u sd} (ph : st.phase = .claims x u sd) :
    keygen.Keygen.check_key I s L ⦃ y => Made expand B k R s ch y (st.next calls expand K En ch l) ⦄ := by
  obtain ⟨old, new, ctx, kem, coins, prep, fourth, pts, wide, phase⟩ := st
  obtain rfl : old = none := a.old
  obtain rfl : phase = _ := ph
  have big := usize_big
  have old := a.seated.old
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, seed, -, late, hw, hm, ⟨o₀, o₁, o₂, claims, h₀, h₁, h₂⟩, hf⟩ := h
  unfold keygen.Keygen.check_key
  simp only [Making.next, Making.gen, Making.mine, Making.opened, Option.isNone_none, if_true]
  refine spec_bind (values_of w (hf ▸ hl) (i := 0#usize) rfl (fun _ => .inl old.1) (by norm_num)) fun v ⟨hv, lv⟩ => ?_
  replace hv : Holding v.val (l.values P 0) := hv
  have len : v.val.length = 1560 := hv.length.trans lv
  refine spec_bind (listed_q w (hf ▸ hl) (i := 1#usize) rfl) fun ls ⟨hls, lls⟩ => ?_
  refine spec_bind (gen_commit w (s := { s with phase := .ClaimsCommit, revealed := v, listed := ls }) a.chan a.coins
    (a := "key-commit") (b := "key-open") (x := .KeyCommit) (y := .KeyOpen) (by rfl) rfl rfl (fun _ => ⟨nofun, nofun⟩) (os := [o₂, o₁, o₀]) claims
    (by simp [OpensAs.rows h₀, OpensAs.rows h₁, OpensAs.rows h₂, len]) (by simp) (first := (roleOf ch).2)
    (δ := x.1.openedCheck true (weightsOf calls ch.sid sd) (expand sd.rho) (chunk 21 ((l.values P 0).drop 3) 0 -
      shift (weightsOf calls ch.sid sd) u.D u.db) (coords.symm (chunk 3 (l.values P 0) 0)) (tildeOf (chunk 1536 ((l.values P 0).drop 24) 0))) ?_) ?_
  · rintro _ e (_ | ⟨l₂, _ | ⟨l₁, _ | ⟨l₀, _ | _⟩⟩⟩)
    rename_i p₂ p₁ p₀
    rw [OpensAs.rows h₂] at l₂; rw [OpensAs.rows h₁] at l₁; rw [OpensAs.rows h₀] at l₀
    replace e : p₀.val ++ (p₁.val ++ p₂.val) = v.val := by simpa using e
    have b₀ : Below P p₀.val (chunk 3 (l.values P 0) 0) := by
      rw [show p₀.val = v.val.take 3 by rw [← e, List.take_left' l₀]]; exact first_of hv (by omega)
    have b₁ : Below P p₁.val (chunk 21 ((l.values P 0).drop 3) 0) := by
      rw [show p₁.val = (v.val.drop 3).take 21 by rw [← e, List.drop_left' l₀, List.take_left' l₁]]
      exact first_of (holding_drop hv 3) (by simp; omega)
    have b₂ : Below P p₂.val (chunk 1536 ((l.values P 0).drop 24) 0) := by
      rw [show p₂.val = v.val.drop 24 by rw [← e, ← List.append_assoc, List.drop_left' (by simp [l₀, l₁])]]
      exact below_chunk (holding_drop hv 24) (by simp; omega)
    obtain ⟨_, -, t, -, slots⟩ := spec_imp_exists (keyEnd.2.2.2.1 p₂.deref _ (by rw [deref_val]; exact b₂))
    have et := epsilon_spec (p := fun t : Vec 6 Fp => ∀ g, slotsAt t g = group (chunk 1536 ((l.values P 0).drop 24) 0) (finProdFinEquiv g)) ⟨t, slots⟩
    have eb : group (m := 3 * 1) (chunk 3 (l.values P 0) 0) 0 = coords.symm (chunk 3 (l.values P 0) 0) := coords.injective (funext fun c => by
      rw [coords_group _ c (by have := c.isLt; omega)]; simp)
    refine ⟨_, .cons ((shown _ _ _ _ _ _ _ _ _ h₂ (by omega)).2.1 p₂ _ b₂) (.cons ((shown _ _ _ _ _ _ _ _ _ h₁ (by omega)).2.1 p₁ _ b₁)
      (.cons ((shown _ _ _ _ _ _ _ _ _ h₀ (by omega)).2.1 p₀ _ b₀) .nil)), ?_⟩
    simp only [KeyingShare.openedCheck, checks, convClaim, bitsClaim, tildeClaim, tildeOf, List.sum_cons, List.sum_nil, Equiv.refl_apply,
      Code.group_shift, et, if_true, Pi.zero_apply, sub_zero, Fin.sum_univ_one, Fin.val_zero, eb, add_zero]
    ring
  rintro ⟨r, _⟩ ⟨⟨cl, m, rfl⟩, hr⟩
  refine spec_bind (erase_spec a.coins _) fun c hc => (spec_ok _).2 ?_
  rcases hr.split with ⟨z, rfl, e⟩ | ⟨Rd, ⟨k', y⟩, rfl, e, h1, h2, h3⟩ <;> erw [e]
  · rfl
  exact ⟨h2, ⟨a.seated, a.parties, a.crs, rfl, a.com, a.ctx, a.placement, a.layout, a.params, hc, a.points, a.task, seed, rfl, late,
    ⟨hw, hm, hv, len, hls, lls.trans (by rw [a.size.2.1, a.size.1])⟩, h1, h3⟩, rfl⟩
theorem gen_store {x u sd y c l₀} (ph : st.phase = .claimsOpen x u sd y c l₀) : keygen.Keygen.store I s L ⦃ o => Ends (fun N z =>
    ∃ b y Rd, N = .Store b Rd ∧ z.1 = .store (bytes (alloc.vec.Vec.val b)) y ∧ z.2.1 = ch ∧ ChannelIs o.2.channel ch ∧ RoundIs Rd ch y ∧
      KeygenIs expand pl B k R o.2 ch z.2.2 y.fields) o.1 (st.step calls expand K En R ch l) ⦄ := by
  obtain ⟨old, new, ctx, kem, coins, prep, fourth, pts, wide, phase⟩ := st
  obtain rfl : old = none := a.old
  obtain rfl : phase = _ := ph
  have big := usize_big
  have old := a.seated.old
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, seed, -, late, ⟨hw, ⟨m, em, hm⟩, hv, len, hls, lls⟩, hc, hf⟩ := h
  have three : mac.KEYS.val = 3 := by simp [mac.KEYS]
  have checks : convert.CHECKS.val = 21 := by simp [convert.CHECKS]
  have hP : share.SHARE_P.val = 5895 := by simp [share.SHARE_P]
  have com : ComIs s.committee new := a.com
  have pts' : PointsIs s.points pts := a.points
  have size : σ.signers.length = new.N ∧ (ch.parties.places .signers).length = new.N := ⟨a.size.1, a.size.2.1⟩
  unfold keygen.Keygen.store
  simp only [Making.step, Making.close, Making.gen, Making.opened, Option.isNone_none, if_true]
  refine spec_bind (check_settle w a.chan (fun _ => old.2.1) hc (hf ▸ hl)) ?_
  rintro ⟨r, mc⟩ hr
  rcases Ends.split hr with ⟨z, e', e⟩ | ⟨_, _, e', e, -⟩ <;> dsimp only at e' <;> subst e' <;>
    simp only [e, asks, bind_tc_ok, ok_bind, err_bind, Std.uncurry_apply_pair]
  · exact (spec_ok _).2 rfl
  refine spec_bind (public_key_spec w (s := { s with check := mc }) em hm hv len) ?_
  rintro ⟨r, s'⟩ hr
  rcases Ends.split hr with ⟨z, e', e⟩ | ⟨key, _, e', e, hkey, ht, es⟩ <;> dsimp only at e' <;> subst e' <;>
    simp only [e, asks, bind_tc_ok, ok_bind, err_bind, Std.uncurry_apply_pair]
  · exact (spec_ok _).2 rfl
  obtain rfl : s' = _ := es
  simp only [Std.lift, bind_tc_ok]
  have zero : Below P (Array.repeat 1280#usize moulin_core.field.Fp.ZERO).to_slice.val u.D.1.s1 := by
    rw [late.2.2]
    rw [show (Array.repeat 1280#usize moulin_core.field.Fp.ZERO).to_slice.val = List.replicate 1280 moulin_core.field.Fp.ZERO by
      rw [Array.val_to_slice, Array.repeat_val]; rfl]
    refine Upto.below ⟨List.length_replicate, fun j _ => ?_⟩
    rw [getElem!_pos _ _ (by rw [List.length_replicate]; exact j.isLt), List.getElem_replicate]
    simpa [KeyVec.s1, KeyVec.values, ungroup] using fp_zero
  refine spec_bind (converts.2.2.1 _ _ u.D u.a u.db (by rw [deref_val]; exact late.2.1) zero).1 fun dq hdq => ?_
  step as ⟨i, hi⟩
  step as ⟨xi, hxi, _⟩
  refine spec_bind (com_numbers w com).1 fun t et => ?_
  obtain ⟨lists, le, few⟩ := listed_model com.2 hls (lls.trans (by rw [size.1]))
  refine spec_bind (converts.2.2.2.2 new.model _ _ xi (chunk 21 ((y.values P 0).drop 3) 0) dq.deref s.listed.deref _ _ t hw ?_
    (by rw [deref_val]; exact hdq) (by rw [deref_val]; exact lists) et le few) fun r hr => ?_
  · rw [hxi, hi, three, checks]; exact first_of (holding_drop hv 3) (by simp; omega)
  rw [hr, check]
  by_cases good : Conforms new.model (weightsOf calls ch.sid sd) (chunk 21 ((y.values P 0).drop 3) 0) (dqOf u.D u.a) (listsOf (y.listed q 1)) <;>
    simp only [good, if_true, if_false, asks, bind_tc_ok, ok_bind, err_bind, secret_new]
  swap
  · exact (spec_ok _).2 rfl
  by_cases p : ch.party = true
  all_goals
    simp only [p, if_true, if_false, Bool.false_eq_true]
    refine spec_bind (com_numbers w com).2.2.2.2.1 fun nm hnm => ?_
    have G : GroupIs ⟨nm, s.channel.digest, key, s.prep.next_seed⟩
      ⟨new.hash calls, ch.dg, sd.rho, expand sd.rho, reduceQ (tildeOf (chunk 1536 ((y.values P 0).drop 24) 0)), prep.seed⟩ :=
      ⟨hnm, a.chan.dg, seed, hkey, ht⟩
    have close {β} {f : channel.Round → Result β} {Q} (go : ∀ Rd, RoundIs Rd ch (stored .signers) → f Rd ⦃ Q ⦄) :
        (do let v ← rounds.stored .Signers; let r ← channel.Round.silent v; f r) ⦃ Q ⦄ :=
      spec_bind ((fixed_fields w a.chan.fine).2.2.2.2.2 .Signers) fun v hv => spec_bind (first_round w (x := []) hv rfl (by simp)
        fun _ => .cons (fun _ _ => by simp [echo, Field.entryOf, Wire.len]) .nil) go
  swap
  · rw [if_neg (a.chan.party ▸ p), bind_tc_ok]
    refine close fun Rd hR => (spec_ok _).2 ⟨_, _, _, rfl, rfl, rfl, { a.chan with party := by simpa using p }, hR,
      a.seated, a.parties, a.crs, rfl, a.com, a.ctx, a.placement, a.layout, a.params, a.coins, a.points, a.task, seed, rfl, ⟨_, rfl, G⟩,
      fun h => absurd h p, rfl⟩
  rw [if_pos (a.chan.party ▸ p), (group_facts w G).1]
  simp only [bind_tc_ok, (com_numbers w com).2.2.2.2.2.2, LawfulMonad.bind_assoc, secret_deref]
  have sg : ch.parties.signers = new.indices := by rw [a.parties]
  have lt : ch.place < new.N := by simpa [sg, Com.indices] using old.2.1
  have at' : ch.parties.index ch.place = ch.place + 1 := by
    rw [Parties.index, if_neg old.1, sg, Com.indices, List.getD_eq_getElem _ _ (by simpa using lt)]; simp [add_comm]
  refine spec_bind (Pₘ := fun i : U8 => i.val = ch.parties.index ch.place) ?_ fun ix hix => ?_
  · have pa : PartiesAre s.channel.parties ch.parties := ⟨a.chan.parties, a.chan.fine⟩
    unfold channel.Channel.index parties.Parties.index
    refine spec_bind (is_new_spec pa _) fun b hb => ?_
    rw [if_neg (by rw [hb, a.chan.place]; exact old.1)]
    have := pa.signers; have := a.chan.place; have := old.2.1
    step as ⟨z, hz⟩
    rw [Parties.index, if_neg old.1, ← a.chan.parties, ← a.chan.place, hz]
    simp only [partiesOf, nats]
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map]
  have plen := pts'.1.length; have qlen := pts'.2.length
  step as ⟨p0, hp0, _⟩
  have points : Below P p0.val (authValues (authOf (List.ofFn pts.1))) := by
    rw [auth_of, hp0, hP]; exact first_of (.of pts'.1) (by omega)
  refine spec_bind (sharings.1.1 _ _ s.delta.deref _ _ (show Below P (p0.val.take 5895) _ by rwa [List.take_of_length_le points.length.le])
    (by rw [deref_val]; exact late.1)) fun sp hsp => ?_
  rw [show share.SHARE_Q = ok 1280#usize by simp [share.SHARE_Q, len_1280], bind_tc_ok]
  step as ⟨v, hv', _⟩
  have pq : Below q (v.val.take (5 * 256)) (wideOf pts.2).1 := Upto.below ⟨by simp [hv', List.slice]; omega, fun j _ => by
    have := j.isLt
    have e := pts'.2.upto.2 ⟨j, by omega⟩ (by simp; omega)
    rw [getElem!_pos _ _ (by simp [hv', List.slice]; omega)]
    rw [getElem!_pos _ _ (by simp; omega)] at e
    simpa [hv', List.slice, wideOf, Fin.castLE] using e⟩
  refine spec_bind (sharings.2.1 _ _ dq.deref _ _ pq (by rw [deref_val]; exact hdq)) fun sq hsq => ?_
  refine spec_bind (stored_keys_spec w a.chan p .Signers (by simpa [sideOf, Parties.places] using old.2.1)) ?_
  rintro ks ⟨hks, klen⟩
  have made : ShareIs ⟨⟨nm, s.channel.digest, key, s.prep.next_seed⟩, s.committee, ix, sp, sq, ks⟩
      ⟨⟨new.hash calls, ch.dg, sd.rho, expand sd.rho, reduceQ (tildeOf (chunk 1536 ((y.values P 0).drop 24) 0)), prep.seed⟩, new,
        ch.parties.index ch.place, authOf (List.ofFn pts.1) + x.2, (wideOf pts.2).1 + modq (dqOf u.D u.a),
        storedKeys calls ch .signers⟩ := by
    refine ⟨G, com, hix, authValues_add _ _ ▸ hsp, hsq, hks, ⟨?_, ?_, ?_⟩, com.2, rfl, at' ▸ Nat.le_add_left .., at' ▸ lt, ?_⟩
    · rw [← hnm]; simp
    · rw [← a.chan.dg]; simp
    · rw [← show _ = prep.seed from seed]; simp
    · rw [← show _ = storedKeys calls ch .signers from hks, ← size.2]; simpa [sideOf] using klen
  refine spec_bind (share_write w made) fun z hz => ?_
  exact close fun Rd hR => (spec_ok _).2 ⟨_, _, _, rfl, hz ▸ rfl, rfl, { a.chan with party := p.symm }, hR,
    a.seated, a.parties, a.crs, rfl, a.com, a.ctx, a.placement, a.layout, a.params, a.coins, a.points, a.task, seed, rfl, ⟨_, rfl, G⟩,
    fun _ => .some made, rfl⟩
include hx
theorem gen_reveal_key {x u sd c l₀} (ph : st.phase = .seedOpen x u sd c l₀) :
    keygen.Keygen.reveal_key I s L ⦃ y => Made expand B k R s ch y (st.next calls expand K En ch l) ⦄ := by
  obtain ⟨old, new, ctx, kem, coins, prep, fourth, pts, wide, phase⟩ := st
  obtain rfl : old = none := a.old
  obtain rfl : phase = _ := ph
  have big := usize_big
  have old := a.seated.old
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, seed, -, late, ⟨⟨af, eaf, haf⟩, rev, hw⟩, hc, hf⟩ := h
  unfold keygen.Keygen.reveal_key
  simp only [Making.next, Making.gen, Option.isNone_none, if_true]
  refine spec_bind (check_settle w a.chan (fun _ => old.2.1) hc (hf ▸ hl)) ?_
  rintro ⟨r, mc⟩ hr
  rcases Ends.split hr with ⟨z, e', e⟩ | ⟨_, _, e', e, -⟩ <;> dsimp only at e' <;> subst e' <;>
    simp only [e, asks, bind_tc_ok, ok_bind, err_bind, Std.uncurry_apply_pair]
  · exact (spec_ok _).2 rfl
  refine matrix_spec hx (by rw [deref_val]; exact rev) fun m hm => ?_
  simp only [show s.after_seed = some af from eaf, asks, bind_tc_ok, Std.uncurry_apply_pair]
  refine spec_bind (keyEnd.2.2.1 af _ x.1 m _ _ _ _ _ u.a u.db haf hm hw (by rw [deref_val]; exact late.2.1)) ?_
  rintro cl ⟨o₀, o₁, o₂, ecl, h₀, h₁, h₂⟩
  rw [← late.2.2] at h₁
  let v := x.1.opened true (weightsOf calls ch.sid sd) (expand sd.rho) .opened
  refine spec_bind (reveal_spec w (s := { s with after_seed := none, check := mc }) a.chan old.1 (xs := [List.ofFn (coords v.2.1),
    List.ofFn (ungroup (m := 21) (v.1 + if ch.party ∧ ch.place = 0 then fun ι : Fin 7 =>
      group (shift (weightsOf calls ch.sid sd) u.D u.db) ι else 0)),
    List.ofFn (ungroup (m := 1536) fun r : Fin (256 * 2) => v.2.2 (finProdFinEquiv.symm r))]) ?_ (by
      simp only [List.flatten_cons, List.flatten_nil, List.length_append, List.length_ofFn, List.length_nil]; norm_num)) ?_
  · rw [ecl]
    refine .cons (spec_mono (shown _ _ _ _ _ _ _ _ _ h₀ (by omega)).1 fun _ h => Holding.of ?_)
      (.cons (spec_mono (shown _ _ _ _ _ _ _ _ _ h₁ (by omega)).1 fun _ h => Holding.of ?_)
      (.cons (spec_mono (shown _ _ _ _ _ _ _ _ _ h₂ (by omega)).1 fun _ h => Holding.of ?_) .nil))
    · convert h using 1
      funext c
      have := ungroup_at (m := 3 * 1) ((openings (fun _ : Fin 1 => x.1.2.2.2.2.1) (fun _ => bitsClaim 0) +
        if (roleOf ch).2 then 0 else 0) ∘ (Equiv.refl (Fin 1)).symm) one_pos c (by omega)
      simpa [v, KeyingShare.opened, openings, Field.of] using this.symm
    · have e : v.1 = openings x.1.2.2.1 (convClaim (weightsOf calls ch.sid sd) 0) := by simp [v, KeyingShare.opened, Field.of]
      rw [e]
      simp only [roleOf, decide_eq_true_eq] at h
      exact h
    · simpa [v, KeyingShare.opened, Function.comp_def, Field.of] using h
  rintro ⟨Rd, s'⟩ ⟨hR, one, one', es⟩
  obtain rfl : s' = _ := es
  dsimp only at hR one one'
  simp only [Std.uncurry_apply_pair, secret_deref, bind_tc_ok]
  refine spec_bind ((fixed_fields w a.chan.fine).2.2.2.2.1 .Signers) fun f hf' => ?_
  refine spec_bind (alloc.vec.Vec.push_spec _ f (by omega)) fun fs' hfs => ?_
  refine spec_bind (converts.2.2.2.1 _ _ _ (wideOf pts.2) hw (by rw [deref_val, wide_of]; exact a.points.2)) fun y hy => ?_
  refine spec_bind (write_values_q (v := List.ofFn (listing _ (wideOf pts.2))) (by rw [deref_val]; exact .of hy) (by simp; omega)) fun z hz => ?_
  refine spec_bind (alloc.vec.Vec.push_spec _ z (by omega)) fun d hd => (spec_ok _).2 ?_
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, ← List.append_assoc] at hR
  refine ⟨⟨⟨by rw [hfs, List.map_append, hR.fields.eq]; exact congrArg _ hf'.eq, show 2 ≤ 1024 by norm_num, fun g hg => ?_, fun g hg => ?_⟩,
    by rw [hd, owned, List.map_append, ← owned, hR.data, ← hz]; rfl, List.rel_append hR.sized (.cons (fun _ c => ?_) .nil)⟩,
    ⟨a.seated, a.parties, a.crs, rfl, a.com, a.ctx, a.placement, a.layout, a.params, a.coins, a.points, a.task, seed, rfl, late, hw, ⟨_, rfl, hm⟩, ⟨_, _, _, ecl, h₀, h₁, h₂⟩, ?_⟩, rfl⟩
  · exact (List.mem_append.1 hg).elim (hR.fields.fine g) (hf'.fine g)
  · exact (List.mem_append.1 (hfs ▸ hg)).elim (hR.fields.digit g) (hf'.digit g)
  · simp only [listedQ, plain] at c
    simp [listedQ, plain, Field.sent, c, Field.entryOf, len, Form.len, Form.mod, packMod, -List.ofFn_succ]
  · simp only [Making.reveal, withFirst, List.length_append, List.length_ofFn]; rfl
end
variable (hrun : KeygenRuns pl B k R) (placed : placement.Placement.keygen .Fips204 = ok pl) {ctx ok}
  (m : Meets (·.channel) (fun s c => { s with channel := c }) (fun s ch st fs => KeygenIs expand pl B k R s ch st fs ∧ (ch.party → ok))
    (keygenCode I) calls (making calls expand K En R) ctx ShareIs GroupIs) {c C} (hc : ComIs c C) (h0 : C.set ∈ [0, 5, 6]) (hk : k = sizeFor C.T)
include w hrun placed m hc h0 hk
omit m in
theorem gen_new (n : channel.Channel) (co) (ch : Chan) : keygen.Keygen.new I n c co ⦃ r => ∃ s, r = .Ok s ∧ s.channel = n ∧ s.coins = co ∧
    s.phase = .Nonces ∧ s.committee = c ∧ s.placement = pl ∧ ParamsAre s.params k ∧ PointsIs s.points 0 ∧ PrepIs B ch 0 s.prep .start ∧
    Began pl.layout s.prep.program none ⦄ := by
  unfold keygen.Keygen.new
  refine spec_bind (com_numbers w hc).1 fun t ht => spec_bind (com_key_params w hc h0 ht) ?_
  rintro _ ⟨p, rfl, hp, key⟩
  simp only [asks, bind_tc_ok, key, placed, (com_numbers w hc).2.2.2.2.2.2, placement.Placement.impl.layout]
  refine spec_bind (prep_new w B (ch := ch) hrun.1) fun pr hpr => ?_
  simp only [secret_new, deal.Encapsulated.none, bind_tc_ok]
  refine spec_bind (points_zero w) fun z hz => ?_
  simp only [check.MacCheck.idle, secret_new, bind_tc_ok]
  exact (spec_ok _).2 ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, by rw [hk, ← ht]; exact hp, hz, hpr.1, hpr.2⟩
omit hrun placed m h0 hk in
theorem gen_task : keygen.task_of c ⦃ t => jobOf t = C.job calls ∧ t.design = labels.NAME ∧ t.kind = .KeyGen ∧ t.signers.val.length = C.N ⦄ :=
  spec_bind (com_numbers w hc).2.2.2.2.1 fun _ h => spec_bind (com_numbers w hc).2.2.2.2.2.1 fun v hv => (spec_ok _).2
    ⟨by simp [jobOf, Com.job, h, hv], rfl, rfl, by simpa [nats, Com.indices] using congrArg List.length hv⟩
omit X w hrun placed m hc h0 hk in
theorem seated_all {C : Com} (hC : C.Valid) {i} (hi : i < C.N) {ch : Chan} (e : ch.seat = ⟨C.indices, i, none⟩) :
    Seated ch ⟨C.indices, i, none⟩ :=
  ⟨e, by simpa [Com.indices] using hi, List.isChain_iff_pairwise.2 List.pairwise_lt_range', fun j hj => by
    have := List.mem_range'_1.1 hj; have := hC.2.2.2.1; omega⟩
theorem gen_party (r) {id d} (y : Slice U8) (fresh) (hd : IdentityIs id d) (seat : ∀ i, C.place d.pub = .ok i → σ = ⟨C.indices, i, none⟩) :
    keygen.Keygen.party I r id c y fresh ⦃ x => Ends (fun x z => PartyIs (·.channel) (KeygenIs expand pl B k R) x.1 (some z.1) ∧
      bytes x.2.val = z.2) x (keygenParty calls (Serves r pl.layout none) d C (bytes y.val) (bytes fresh.val)) ⦄ := by
  have big := usize_big
  have few := hc.2.2.2.2.1
  refine erased ?_ _
  unfold keygen.Keygen.start keygenParty
  refine spec_bind (com_numbers w hc).2.2.2.1 fun o ho => ?_
  have first : o = 0#u64 ↔ C.order = le 8 0 := ⟨fun e => by rw [← ho, e]; rfl, fun e => UScalar.eq_of_val_eq (by
    have := congrArg number (ho.trans e)
    rw [le_eq, le_eq, number_le, number_le, Nat.mod_eq_of_lt (by scalar_tac)] at this; exact this)⟩
  simp only [check_eq, decide_eq_true_eq, first, bind_tc_ok]
  by_cases zero : C.order = le 8 0
  swap
  · rw [if_neg zero, show check .Task (C.order = le 8 0) = .error .Task from if_neg zero]
    simp only [asks, bind_tc_ok, err_bind]; exact (spec_ok _).2 rfl
  rw [if_pos zero, show check .Task (C.order = le 8 0) = .ok () from if_pos zero]
  simp only [asks, bind_tc_ok, ok_bind]
  refine spec_bind (gen_task w hc) ?_
  rintro t ⟨ej, dm, kind, len⟩
  simp only [secret_deref, secret_new, bind_tc_ok]
  refine spec_bind (coins_new _ _) fun co hco => spec_bind (task_is w (by omega) dm y) fun o ho => ?_
  rw [deref_val, hd.2.1] at hco
  rw [ej] at ho
  rcases ho.split with ⟨z, rfl, e⟩ | ⟨_, _, rfl, e, -⟩ <;> simp only [e, asks, bind_tc_ok, ok_bind, err_bind]
  · exact (spec_ok _).2 rfl
  have fine : Parties.Fine ⟨false, C.indices, 0⟩ := ⟨by simpa [Com.indices] using few, by simp, fun _ => rfl⟩
  refine spec_bind (nonces_spec w fine _) fun fs hfs => spec_bind (nonce_spec hco nofun (by omega)) fun v ⟨hv, lv⟩ => ?_
  rw [partsOf_eq t dm, ej] at hv
  simp only [Std.lift, bind_tc_ok, channel.Round.new]
  refine spec_bind (com_place w hc hd) fun o ho => ?_
  rcases ho.split with ⟨z, rfl, e⟩ | ⟨i, _, rfl, e, rfl, hi⟩ <;> simp only [e, asks, bind_tc_ok, ok_bind, err_bind]
  · exact (spec_ok _).2 rfl
  obtain rfl := seat _ e
  refine spec_bind (com_numbers w hc).2.1 fun n hn => ?_
  have key : channel.PAIR_KEY.val = 32 := by simp [channel.PAIR_KEY]
  step as ⟨n', hn'⟩
  refine spec_bind (alloc.vec.from_elem_spec _ _ n' rfl) fun z hz => ?_
  refine spec_bind (channel_party w (by omega) dm (by omega) (m := 0#usize) (by simp) (by simpa [len] using hi) (key := noKey)
    ⟨by rw [hz.1, List.length_replicate, hn', key, hn, len]; rfl, fun j hj => ?_⟩ none fun _ => by simp [kind]) fun cn hcn => ?_
  · have : j < C.N := by simpa [len] using hj
    rw [hz.1, bytes, List.map_replicate, List.drop_replicate, List.take_replicate, min_eq_left (by rw [hn', key, hn]; omega)]; rfl
  rw [ej] at hcn
  refine spec_bind (gen_new w hrun placed hc h0 hk cn co ((C.job calls).channel 0 i.val noKey true none)) ?_
  rintro _ ⟨b, rfl, b1, b2, b3, b4, b5, b6, b7, b8, b9⟩
  simp only [asks, bind_tc_ok, prep.Prep.impl.layout, b8.1, b1]
  refine spec_bind (holds_spec' w r none _ _ (C.job calls) (by simpa [partiesOf, Job.channel] using congrArg (·.signers) hcn.parties)) fun f hf => ?_
  simp only [Option.map_none] at hf
  simp only [check_eq, check, hf, bind_tc_ok]
  split_ifs with serves <;> simp only [asks, bind_tc_ok, ok_bind, err_bind]
  swap
  · exact (spec_ok _).2 rfl
  refine spec_bind (to_vec_spec' _ (fun _ => rfl) _) fun km hkm => ?_
  simp only [hv, ok_bind]
  refine begin_of w m (b1 ▸ hcn) rfl ⟨hfs, by simp [owned, alloc.slice.Slice.into_vec], .cons (fun _ c => ?_) .nil⟩
    fun _ => ⟨seated_all hc.2 hi rfl, rfl, rfl, rfl, b4 ▸ hc, rfl, b5, b8.1, b6, b2 ▸ hco, b7, b3, b8, rfl, b9,
      fun _ => ⟨nofun, by rw [Seeds, hkm, deref_val]; exact hd.1⟩, rfl⟩
  simp only [plain] at c
  simp [plain, Field.sent, c, Field.entryOf, lv]
theorem gen_coordinator (seat : σ = ⟨C.indices, 0, none⟩) : keygen.Keygen.coordinator I c ⦃ x => Ends (fun x z =>
    CoordinatorIs (·.channel) (KeygenIs expand pl B k R) x.1 z.1 ∧ bytes x.2.val = z.2) x (keygenCoordinator calls C) ⦄ := by
  have few := hc.2.2.2.2.1
  subst seat
  unfold keygen.Keygen.coordinator keygenCoordinator
  refine spec_bind (com_numbers w hc).2.2.2.1 fun o ho => ?_
  have first : o = 0#u64 ↔ C.order = le 8 0 := ⟨fun e => by rw [← ho, e]; rfl, fun e => UScalar.eq_of_val_eq (by
    have := congrArg number (ho.trans e)
    rw [le_eq, le_eq, number_le, number_le, Nat.mod_eq_of_lt (by scalar_tac)] at this; exact this)⟩
  simp only [check_eq, decide_eq_true_eq, first, bind_tc_ok]
  by_cases zero : C.order = le 8 0
  swap
  · rw [if_neg zero, show check .Task (C.order = le 8 0) = .error .Task from if_neg zero]
    simp only [asks, bind_tc_ok, err_bind]; exact (spec_ok _).2 rfl
  rw [if_pos zero, show check .Task (C.order = le 8 0) = .ok () from if_pos zero]
  simp only [asks, bind_tc_ok, ok_bind]
  refine spec_bind (gen_task w hc) ?_
  rintro t ⟨ej, dm, kind, len⟩
  refine spec_bind (task_write w (by omega) dm) fun y hy => spec_bind (channel_coordinator w (by omega) dm (by omega) (m := 0#usize) (by simp)
    noKey none fun _ => by simp [kind]) fun cn hcn => spec_bind coins_none fun co hco => ?_
  rw [ej] at hy hcn
  refine spec_bind (gen_new w hrun placed hc h0 hk cn co ((C.job calls).channel 0 0 noKey false none)) ?_
  rintro _ ⟨b, rfl, b1, b2, b3, b4, b5, b6, b7, b8, b9⟩
  simp only [asks, bind_tc_ok]
  refine spec_bind (nonces_spec w hcn.fine _) fun fs hfs => spec_bind (first_round w (x := []) hfs rfl (by simp) nofun) fun Rd hR => ?_
  exact spec_bind (opens_of w m (st := .fresh none C (C.hash calls) [] .empty) (b1 ▸ hcn) (by simp [Job.channel]) hR
    ⟨seated_all hc.2 (by have := hc.2.2.1; have := hc.2.2.2.1; omega) rfl, rfl, rfl, rfl, b4 ▸ hc, rfl, b5, b8.1, b6, b2 ▸ hco, b7, b3, b8,
      rfl, b9, nofun, rfl⟩) fun c h => (spec_ok _).2 ⟨h, hy⟩
end Refine.MoulinUnaided.Wire
