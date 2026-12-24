import Gyre.Async.Proof.Fallback.Agree
import Gyre.Async.Proof.Keys.AgreeOut
import Gyre.Async.Proof.Signing.Agree
open Gyre.Async.Dealing Gyre.Async.Output Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Coupling
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Gyre.Async.Game Classical Gyre.Async.Coupling.Ag
open Gyre.Async.Fallback (got_joined mulOn_run mulSend_facts check_hashes held_true sum_moved vec_getD mulVals_len SameAt₂)
variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L} {E : Env L} {ω ω' : Ω I} {a : Foe L} {n : ℕ}
variable {σ σf : State ℕ (V L)} {ms msf : List (Sd L × ℕ × ℕ)} {Δ : Shift L} {m : Rec L} {g : ISt}

namespace Ag
theorem move_names : E.p.Names (E.move ω Δ).toMove₂ := fun _ _ => rfl
theorem hon_iff {s : Sd L} {j : ℕ} : (E.move ω Δ).hon s j = true ↔ (E.c ω).honest s j = true := by
  rw [move_names, decide_eq_true_eq, pair_iff (ω := ω), and_self]
theorem params_weight (p : Game.Setup L) (u τ υ π circ strm) {s ds st j hs hs'} (h : p.veiled s j hs' = p.veiled s j hs) :
    (p.params u τ υ π circ strm).weight s ds st j hs' = (p.params u τ υ π circ strm).weight s ds st j hs := by
  simp only [Setup.params, Ctx.withBoxPOn, Ctx.withBoxP, h]
theorem weight_move (s ds st j hs) : (E.c ω).weight s ds st j ((E.move ω Δ).hashes s st j hs) = (E.c ω).weight s ds st j hs :=
  params_weight _ _ _ _ _ _ _ (veiled_hashes move_names s st j hs)
theorem sum₃ {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P] {c c' : Ctx K A P}
    {μ : Both.Move₂ K A P} {s pub n j pt pt'} (hS : Both.Same₃ c c')
    (hw : ∀ hs, c.weight s pub.deals (.pre n) j (μ.hashes s (.pre n) j hs) = c.weight s pub.deals (.pre n) j hs)
    {salts salts' : List ℕ} {pf : Proof P A} (h : pf = c.proofOn .none s pub (.pre n) j pt salts)
    (h' : c'.proofOn .none s pub (.pre n) j pt' salts' = μ.proof s (.pre n) j pf) {k : ℕ} (hk : 1 ≤ k) {xs salt}
    (hx : pf.hashes[k - 1]? = some (xs, salt)) :
    let w := c.weight s pub.deals (.pre n) j pf.hashes; let xs' := μ.vec s (.pre n) j k xs
    weighted w xs'.dropLast + xs'.getLastD 0 = weighted w xs.dropLast + xs.getLastD 0 :=
  sum_moved (c := lift c c') hS hw (h.trans (lift_proof _).symm) h' hk hx
theorem obj_of_ack {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P] {c : Ctx K A P}
    {au x s r} (hr : c.act .none au x (.out (.ack s)) = some r) : ∃ z, .obj x.party (.ack s x.life z) ∈ r.facts := by
  obtain ⟨_, _, -, -, -, h⟩ := Output.actAck_some (show c.actAck Faults.none x s = some r from hr)
  obtain rfl := Output.signObj_some h
  exact ⟨_, List.mem_cons_self ..⟩
theorem give_facts {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P] {c : Ctx K A P}
    {au x s j r pub} (hr : c.act .none au x (.out (.give s j)) = some r) (hg : c.gate .none x s .give 1 = some pub) :
    .used s .give 1 pub ∈ r.facts ∧ j ∈ s.positions' := by
  obtain ⟨_, pub', q, -, h1, h2, rfl⟩ := Output.actGive_some (show c.actGive Faults.none x s j = some r from hr)
  obtain rfl := Option.some.inj (h1.symm.trans hg)
  exact ⟨List.mem_cons_self .., position'_mem h2⟩
theorem show_coms {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P] (c : Ctx K A P)
    (au) {x s r} : ¬ c.act .none au x (.arith (.showPts s .coms)) = some r := by
  simp [Ctx.act, Ctx.actCalc, Ctx.actShowPts, Ctx.modeOn, Ctx.mode, Faults.none]
theorem at_eq (s D j) : E.at ω ω' Δ m s D j = Env.simWith E ω' m s (E.new ω Δ s D) (E.p.lag s j) false := rfl
theorem move_lay : (E.move ω Δ).lay = (E.c ω).layout := rfl
end Ag
attribute [local irreducible] Setup.game Setup.own Setup.circuit

theorem same_own (h : OnRun E ω ω' σ σf msf Δ) : Both.Same₃ (E.c ω) (E.own ω' (E.p.circuit E.u ω'.H)) := same_log h
theorem mine_eq (h : OnRun E ω ω' σ σf msf Δ) {x} (hx : x ∈ σ.procs) {s D} (hD : x.heldDec s (.deal 1) = some (.deal s 1 D)) :
    mine (E.own ω' (E.p.circuit E.u ω'.H)) ((E.move ω Δ).proc x) s = E.new ω Δ s D := mine_held h hx hD
theorem agrees (h : OnRun E ω ω' σ σf msf Δ) {σ'} (h' : OnRun E ω ω' σ' σf msf Δ) (hb : Below σ σ')
    (hf : Follows E ω ω' σ' ms m g) {x} (hx : x ∈ σ.procs) (b) :
    Both.Agrees₃ (E.c ω) (E.simFor ω' m ((E.move ω Δ).proc x) b) (E.move ω Δ) x := by
  have hc := simCtx (E := E) (ω' := ω') (m := m) (x := (E.move ω Δ).proc x) b
  generalize E.simFor ω' m ((E.move ω Δ).proc x) b = c' at hc
  have hs := sim_same h hc
  obtain ⟨circ, e⟩ := sim_own hc
  have hr : circ.rows = (E.c ω).circ.rows := own_rows (e ▸ hs)
  have hG := good h
  have hR := from_reach h.now.reach
  have hI := Dealing.inv_reachF hG hR
  have hP := Rows.premises hG hR (luck h)
  have lagc := @lag_corrupt L _ _ E.p.toSetup (E.c ω)
  refine ⟨hs, move_lay, fun z hz s k => ?_, fun s j sh hl => (Dealing.members_bounds (position_facts hI hx hl).1).1,
    fun s st j pf k hj => check_hashes hP hx k (hon_iff.1 hj), e ▸ join_deal h hx, e ▸ pass_deal h hx hr,
    e ▸ point_deal h hx hr, e ▸ agree_deal h hx hr, e ▸ keyed_deal h hx hr, e ▸ failed_deal h hx, relayed_deal h hx,
    lag_deal h hx, pub_sim h hx hc, outcome_sim h hx hc, len_sim h hc, weight_move,
    fun s k sh st pub j pf xs salt hl hm hp hs => ?_, fun s q hq => ?_, fun s j ha hk hj => ?_,
    fun q s v k => marks_mem h.now.reach hx k, fun s ha => ?_, fun s j v hj hv => ack_sim h hx hj hv, fun s j sh hl => ?_,
    fun s j v hj hv ho => e ▸ encrypt_sim h hx hj hv (h.below.had ⟨x, hx, of_decide_eq_true ho⟩) circ⟩
  · have hL := (Basic.loc_reachF _ σ hR x hx).1
    obtain ⟨j, sh, hj⟩ : ∃ j sh, Fact.joined s j sh ∈ x.mem := by
      cases z <;> first | exact k.elim | subst k
      · exact (hL _ hz).1
      · exact (hL _ (hL _ hz)).1
      · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hx
        exact got_joined _ σ hR i x hi _ _ _ hz
      · obtain ⟨-, j, sh, hj, -⟩ := hI.facts x hx _ hz
        exact ⟨j, sh, hj⟩
    exact List.findSome?_isSome_iff.2 ⟨_, hj, by simp⟩
  · by_cases hj : (E.c ω).honest s j = true
    swap
    · have : (E.move ω Δ).hon s j = false := by simpa using mt hon_iff.1 hj
      simp only [Both.Move₂.vec, this, Bool.false_and, Bool.false_eq_true, if_false]
    obtain ⟨h1, h2⟩ := mulOn_run hm
    obtain ⟨n, rfl⟩ := pre_of_mul h2
    have hu : σ.Had _ := ⟨x, hx, Opening.startedOn_mem h1⟩
    have hM := ((Top.usedPrescribed _ hG σ h.now.reach (luck h) _ _ _ _ hu).resolve_left fun k => absurd k.1 (by decide)).2
    obtain ⟨salts, e⟩ := Fallback.held_true hP hx hM hp hj
    exact sum₃ (same_sim h _ _ _ _) (weight_move _ _ _ _) e (h.link.proof s n pub m j pf (h.below.had hu) (wants h' hf (hb.had hu))
      (h.below.had (Opening.held_proved hP.inv ⟨x, hx, Opening.heldProof_mem hp⟩ hj)))
      (Dealing.members_bounds (position_facts hI hx hl).1).1 hs
  · by_cases ha : x.approvesTask s = true
    swap
    · exact .inr (.inr ha)
    by_cases hq' : q ∈ s.committee.ps
    swap
    · exact .inr (.inl hq')
    obtain ⟨j, hj⟩ : ∃ j, positionIn s.committee q = some j := ⟨_, if_pos hq'⟩
    have hp := party_positionIn hj
    rw [hj]
    exact .inl (lagc game_nodes.1 game_nodes.2 (committee_ok h.now.reach hx ha).1 (party_position hp)
      (by simp [Ctx.honest, hp, hq]))
  · exact positionIn_of_party (Output.committeeOk_spec _ ((committee_ok h.now.reach hx ha).2 hk)).1 hj
  · have hro := (committee_ok h.now.reach hx ha).1
    exact ⟨lag_at_zero game_nodes.1 game_nodes.2 hro, lag_poly game_nodes.1 game_nodes.2 hro, Dealing.le_N hro le_rfl,
      (Output.committeeOk_spec _ hro).1⟩
  · have hj := (Basic.live_some hl).2
    exact ⟨positionIn_of_party (Output.committeeOk_spec _ (live_committee h hx hl)).1 (hI.facts x hx _ hj).1,
      marks_mem h.now.reach hx hj⟩
theorem values (h : OnRun E ω ω' σ σf msf Δ) {σ' pid x b r} (h' : OnRun E ω ω' σ' σf msf Δ) (hf : Follows E ω ω' σ' ms m g)
    (hm : ∀ z, z ∈ ms ↔ z ∈ pairs E σ') (hx : σ.running pid = some x)
    (hr : (E.c ω).act .none ((E.c ω).auth σ) x b = some r) (he : σ' = σ.add pid x r) :
    Both.Values₃ (E.c ω) (E.simFor ω' m ((E.move ω Δ).proc x) ((E.move ω Δ).toMove₂.act x b)) (E.move ω Δ) x b := by
  subst he
  have hx' : x ∈ σ.procs := List.mem_of_getElem? (Option.filter_eq_some_iff.1 hx).1
  have hb : Below σ (σ.add pid x r) := below_step (c := E.c ω) (act := .loc pid b) (by
    generalize E.c ω = c at hr
    simp only [Ctx.step, hx, hr, Option.bind_some, Option.map_some])
  have hG := good h
  have hR := from_reach h.now.reach
  have hI := Dealing.inv_reachF hG hR
  have hP := Rows.premises hG hR (luck h)
  have sa (s D j) : Both.Same₃ (E.c ω) (E.at ω ω' Δ m s D j) := same_sim h ..
  have atm {s j sh st run pub} {a : Calc ℕ (V L)} (h1 : (a matches .toKings _ .coms) = false)
      (e : (E.move ω Δ).toMove₂.act x b = .arith a) (h2 : a.sid = s) (hl : (E.c ω).live x s = some (j, sh))
      (hg : (E.c ω).gate .none x s st run = some pub ∨ x.startedOn s st run = some pub) :
      E.simFor ω' m ((E.move ω Δ).proc x) ((E.move ω Δ).toMove₂.act x b) = E.at ω ω' Δ m s pub.deal j := by
    rw [e, sim_at h hx' hl hg h1 h2, at_eq]
  refine ⟨fun s j sh n keys N prev e hl hp => ?_, fun s j sh st pub e hl hg hmd hng => ?_,
    fun s j sh st pub k e hl hg hmd hj hk hh => ?_, fun s j sh st pub dg e hl hmu hd => ?_,
    fun s j sh st run pub i pf e hl hmu hp => ?_, fun s j sh st pub salts e hl hg => ?_,
    fun s k sh st pub js n zs e hl hmu hz u hu => ?_, fun s i sh j pub e hl hg => ?_, fun s j v e hj hv => ?_⟩
  · subst e
    exact deal_deal h' hx (own_rows (same_log h)) hr hl hp
  · have hu := had_add hx (used_of_act (e.imp_right .inl) hr hl hg)
    have ha := atStep h hx' hl (.inl hg)
    obtain ⟨b', hb', hc⟩ : ∃ b', (st = .coms → b' = true) ∧ E.simFor ω' m ((E.move ω Δ).proc x) ((E.move ω Δ).toMove₂.act x b) =
        Env.simWith E ω' m s (E.new ω Δ s pub.deal) (E.p.lag s j) b' := by
      rcases e with rfl | rfl
      · exact ⟨_, fun e => by subst e; rfl, sim_at h hx' hl (.inl hg) rfl rfl⟩
      · refine ⟨_, fun e => ?_, sim_at h hx' hl (.inl hg) rfl rfl⟩
        subst e
        exact absurd hr (show_coms _ _)
    rcases step_kind ha.one.1 with ⟨k, rfl⟩ | ⟨k1, k2⟩ | ⟨rfl | rfl | rfl | rfl, -⟩
    · refine vals_sign h h' hf hx' hl hg hmd hu (by_contra fun k => hmd ?_) (.inl ⟨_, rfl⟩) _ hc
      show (E.c ω).circ.mode _ _ _ = _
      rw [gameCirc, circuit_mode _ _ _ _ _ k]
    · exact vals_sign h h' hf hx' hl hg hmd hu k2 (.inr k1) _ hc
    · exact vals_coms_sim h h' hf hm hx' hl hg hu (hb' rfl ▸ hc)
    · exact vals_key_sim h h' hf hx' hl hg hu (.inl rfl) _ hc
    · exact vals_key_sim h h' hf hx' hl hg hu (.inr rfl) _ hc
    · exact absurd rfl hng
  · have hu := had_add hx (used_of_act (.inr (.inr e)) hr hl hg)
    subst e
    obtain ⟨n, rfl⟩ := pre_of_mul hmd
    have ha := atStep h hx' hl (.inl hg)
    have hk' : ∀ y ∈ padPairs .none s.f (Ctx.dealersOn .none s pub) k j,
        (Ctx.keyHere .none x s pub j (y.1, y.2)).getD 0 = (E.c ω).trueKey .none s pub.deal y.1 y.2 := fun y hy => by
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (List.all_eq_true.1 hh y hy)
      rw [hz, Option.getD_some]
      exact Opening.keyHere_true hP hx' (Basic.live_some hl).2 (List.mem_of_mem_take hk) hy hz
    intro key
    rw [atm (a := .part s _) rfl rfl rfl hl (.inl hg), vals_wires (at_wires (sa ..) hl ha),
      vals_wires ha.agree, partVals_keys (key' := key) hk', partVals_keys (key' := key) hk']
    exact h.link.parts s n pub m (h'.below.had hu) hmd (wants h' hf hu) k j hj (position_facts hI hx' hl).2
  · subst e
    obtain ⟨h1, h2⟩ := mulOn_run hmu
    obtain ⟨n, rfl⟩ := pre_of_mul h2
    have ha := atStep h hx' hl (.inr h1)
    have hu : σ.Had _ := ⟨x, hx', Opening.startedOn_mem h1⟩
    obtain ⟨d1, d2, d3⟩ := heldDigest_some hd
    obtain ⟨pf, hpf⟩ := proved_of_act hr hl hmu
    rw [atm (a := .check s _) rfl rfl rfl hl (.inr h1),
      SameAt.refl.checkOn (at_wires (sa ..) hl ha), SameAt.refl.checkOn ha.agree]
    exact h.link.check s n pub m dg (h.below.had hu) h2 (wants h' hf (hb.had hu)) (h.below.had ⟨x, hx', d1⟩) d2 d3 j
      (position_facts hI hx' hl).1 (position_facts hI hx' hl).2 ⟨pf, h'.below.had (had_add hx hpf)⟩
  · subst e
    obtain ⟨h1, h2⟩ := mulOn_run hmu
    obtain ⟨n, rfl⟩ := pre_of_mul h2
    have ha := atStep h hx' hl (.inr h1)
    have hu : σ.Had _ := ⟨x, hx', Opening.startedOn_mem h1⟩
    rw [atm (a := .endsShow s _ _ _) rfl rfl rfl hl (.inr h1),
      SameAt₂.refl.endsOn (at_wires (sa ..) hl ha), SameAt₂.refl.endsOn ha.agree]
    exact h.link.ends s n run pub m i pf (h.below.had hu) h2 (wants h' hf (hb.had hu))
      (h.below.had ⟨x, hx', Opening.heldProof_mem hp⟩) j (position_facts hI hx' hl).1 (position_facts hI hx' hl).2
  · subst e
    have ha := atStep h hx' hl (.inl hg)
    obtain ⟨n, rfl⟩ := Opening.pre_of_mul ((ha.pres.resolve_left fun k => absurd k.1 (by decide)).2.1.2)
    obtain ⟨f1, f2⟩ := mulSend_facts hr hl hg
    have hu := had_add hx f1
    have hp := had_add hx f2
    have hs := h'.now.salts _ _ _ _ hp
    have hs' : ∀ l ∈ s.positions, salts.getD (l - 1) 0 = ω.ς (s, .pre n, j, l) := by
      generalize E.c ω = c at hs
      simp only [Ctx.proofOn, Ctx.mkProof, List.map_map] at hs
      exact List.map_inj_left.1 hs
    rw [← h.link.proof s n pub m j _ (h'.below.had hu) (wants h' hf hu) (h'.below.had hp),
      atm (a := .mulSend s _ _) rfl rfl rfl hl (.inl hg)]
    refine SameAt₂.refl.proofOn (at_wires (sa ..) hl ha) n j fun l hl => ?_
    obtain ⟨l1, l2⟩ := mem_positions.1 hl
    have e1 : (s.positions.map fun l => E.p.open ω.ς (s, .pre n, j, l)).getD (l - 1) 0 = E.p.open ω.ς (s, .pre n, j, l) := by
      simp [Sid.positions, show l - 1 < s.n by omega, show 1 + (l - 1) = l by omega]
    rw [e1, Setup.open, ← hs' l hl, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_mapIdx,
      show l - 1 + 1 = l by omega]
    simp only [both_iff move_names]
    split_ifs <;> cases salts[l - 1]? <;> rfl
  · subst e
    obtain ⟨h1, h2⟩ := mulOn_run hmu
    obtain ⟨i, rfl⟩ := pre_of_mul h2
    obtain ⟨j1, j2⟩ := Fallback.mulKing_positions hr hl hmu hz
    have hs : σ.Had _ := ⟨x, hx', Opening.startedOn_mem h1⟩
    have hM := ((Top.usedPrescribed _ hG σ h.now.reach (luck h) _ _ _ _ hs).resolve_left fun k => absurd k.1 (by decide)).2
    obtain ⟨-, hlook⟩ := Opening.takes_spec hz
    obtain ⟨h0, h0j, h0h⟩ := Opening.exists_honest _ (live_committee h hx' hl) j1 j2.ge
    obtain ⟨z0, -, hz0⟩ := hlook h0 h0j
    obtain ⟨⟨salt0, hg0, -⟩, -, hl0, -⟩ := Opening.takeVec_spec hz0
    obtain ⟨pub1, hp1, e1⟩ := Opening.got_true hP (Option.filter_eq_some_iff.1 hx).1 (Basic.live_some hl).2 hg0 rfl h0h
    rw [Opening.prescM_unique hG hP.oneDec hp1 hM] at e1
    rw [e1, mulVals_len] at hl0
    have hk := h.link.king s i pub k js (h.below.had hs) j1 j2 (fun j hj hp => by
      obtain ⟨z, -, hz⟩ := hlook j hj
      exact ⟨_, h.below.had (Opening.held_proved hP.inv ⟨x, hx', Opening.heldProof_mem
        (Option.filter_eq_some_iff.1 (Opening.takeVec_spec hz).2.1).1⟩ ((pair_iff (ω := ω)).1 hp).1)⟩) u (by omega)
    rw [game_nodes.1]
    refine .trans ?_ (((interp_add nodes js _ _ 0).trans (congrArg _ hk)).trans (add_zero _))
    refine congrFun (interp_congr nodes fun j hj => ?_) 0
    obtain ⟨z, e, hz⟩ := hlook j hj
    rw [e, Option.map_some, Option.map_some, Option.getD_some, Option.getD_some,
      vec_getD (by rw [(Opening.takeVec_spec hz).2.2.1]; omega)]
    simp only [both_iff move_names]
    rfl
  · subst e
    obtain ⟨f1, f2⟩ := give_facts hr hg
    exact give_sim h hx' hl hg (h'.below.had (had_add hx f1)) f2
  · subst e
    obtain ⟨z, hz⟩ := obj_of_ack hr
    exact encrypt_sim h hx' hj hv (h'.below.had (had_add hx hz)) _
end Gyre.Async.Coupling
