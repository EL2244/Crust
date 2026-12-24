import Gyre.Async.Proof.Fallback.AgreeDeal
import Gyre.Async.Proof.Fallback.AgreeDealCore
import Gyre.Async.Proof.Keys.AgreeDealNear
import Gyre.Async.Proof.Keys.TrueKey
import Gyre.Async.Proof.Signing.Stage
open Gyre.Async.Basic Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Coupling
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Gyre.Async.Game Classical Gyre.Async.Dealing
variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L} {E : Env L} {ω ω' : Ω I}
variable {σ σ' σf : State ℕ (V L)} {ms msf : List (Sd L × ℕ × ℕ)} {Δ : Shift L} {x : Proc ℕ (V L)}

variable {circ : Circ Fq (V L) ℕ}
def Env.streams (E : Env L) (ω' : Ω I) : Streams L := fun s b i l key u =>
  E.p.draw (if E.p.pair s i l then ω'.τ' (.stream s b i l 0 u) else ω'.τ (.stream s b i l key u)) u
theorem pair_iff {s : Sd L} {i l : ℕ} : E.p.pair s i l ↔ (E.c ω).honest s i = true ∧ (E.c ω).honest s l = true := by
  simp only [Setup.pair, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  rfl
theorem game_strm (s b i l key u) : (E.c ω).strm s b i l key u = E.p.draw (ω.τ (.stream s b i l
    (if E.p.pair s i l then key + diag (ω.τ (.offset s b i l) 0) else key) u)) u := rfl
theorem own_eq (hL : Linked E ω ω' σf msf Δ) (hr : circ.rows = (E.c ω).circ.rows) :
    let e := E.p.excused (onS (E.c ω) (E.streams ω'))
    (E.own ω' circ).pass = e.pass ∧ (E.own ω' circ).ptFrom = e.ptFrom ∧ (E.own ω' circ).mkHeader = e.mkHeader ∧
      (E.own ω' circ).mkItem = e.mkItem ∧ (E.own ω' circ).dealPt = e.dealPt ∧ atZero (E.own ω' circ) = atZero e ∧
      (E.own ω' circ).agree = e.agree :=
  (params_near (fun _ _ _ _ => hL.rest _ fun _ _ _ _ _ _ => nofun) hr _ _).excused
theorem streams_off (hL : Linked E ω ω' σf msf Δ) {s i l} (h : ¬ E.p.pair s i l) (b key u) :
    E.streams ω' s b i l key u = (E.c ω).strm s b i l key u := by
  rw [game_strm, Env.streams, if_neg h, if_neg h, hL.rest]
  intro s' b' i' l' u' hp e
  cases e
  exact h hp
theorem moves (h : OnRun E ω ω' σ σf msf Δ) (hx : x ∈ σ.procs) {s i sh ks H} (h1 : .joined s i sh ∈ x.mem)
    (h2 : .dealt s ks H ∈ x.mem) :
    Moves₂ E.p.toSetup (E.c ω) (E.streams ω') s i H ks sh ((E.move ω Δ).share s i sh) (Δ.val s H.b i) := by
  have hG := (Env.good h.fit (ω := ω)).1
  have hR := reach_from h.now.reach
  have hI := Dealing.inv_reachF hG hR
  have hd : DealtBy σ s i ks H := ⟨x, hx, ⟨sh, h1⟩, h2⟩
  obtain ⟨e2, -⟩ := h.now.dealt _ _ _ _ hd
  have hf := Fallback.Below.dealtBy h.below hd
  have hL := h.link
  have hsz := (h.now.sizes h.fit (h.below.noLuck h.luck) ⟨i, sh, x, hx, h1⟩).2.2.2.2.1 i ks H hd
  have hlen := joined_length hR hx h1
  obtain ⟨-, j, sh', hj, hw⟩ := hI.facts x hx _ h2
  obtain ⟨rfl, rfl⟩ := (hI.once x hx).2 _ _ _ _ _ hj h1
  have hh : (E.c ω).honest s j = true := by
    simp only [Ctx.honest, (hI.facts x hx _ h1).1, Option.any_some, hI.honest x hx, Bool.not_false]
  refine ⟨hG, rfl, rfl, hw, hh, fun h => ?_, fun hp k hk => ?_, fun l hl hli v hv => ?_,
    fun _ _ h => params_masked_on _ _ h, (hL.head _ _ _ _ hf).1, (hL.head _ _ _ _ hf).2.1, (hL.head _ _ _ _ hf).2.2⟩
  · generalize E.c ω = c at h hsz
    simp only [Ctx.layout, List.mem_append, List.mem_map, List.mem_range, reduceCtorEq, and_false, exists_false,
      false_or, Val.mask.injEq, exists_eq_right] at h
    split_ifs at h <;> simp at h <;> omega
  · have hb1 : H.b = 1 := by simp [Header.b, hp]
    have hk' : k < sh'.length := hlen ▸ hk
    rw [hb1]
    simp only [Both.Move₂.share, List.getD_eq_getElem?_getD, List.getElem?_mapIdx, List.getElem?_eq_getElem hk',
      Option.map_some, Option.getD_some]
    rfl
  · show E.streams ω' s H.b j l _ _ = (E.c ω).strm s H.b j l _ _ + _
    by_cases hp : E.p.pair s j l
    · simp only [game_strm, Env.streams, if_pos hp, e2]
      exact hL.strm _ _ _ _ hf l hl hli hp v hv
    · rw [streams_off hL hp, lag_corrupt (c := E.c ω) rfl rfl hw.ros (members_positions hl)
        fun h => hp (pair_iff.2 ⟨hh, h⟩), zero_smul, add_zero]
theorem tests_dealt (h : OnRun E ω ω' σ σf msf Δ) (hx : x ∈ σ.procs) {s i H} (ht : Both.Tests x s i H)
    (hh : (E.c ω).honest s i = true) : Dealt σ s i H := by
  have hR := reach_from h.now.reach
  have hI := Dealing.inv_reachF (Env.good h.fit (ω := ω)).1 hR
  rcases ht with ⟨key, item, h⟩ | h
  · exact (hI.facts x hx _ (got_first _ _ hR x hx _ _ _ _ _ (Opening.frame_mem h).1)).2 hh
  · obtain ⟨sts, hd, hro, hc⟩ := countedHere_spec hI hx h
    obtain ⟨q, hq, -⟩ := (Option.any_eq_true _ _).1 hh
    exact counted_dealt hI hd hro (mem_positions.1 (party_position hq)).1 hc hh
theorem corrupt_own (hL : Linked E ω ω' σf msf Δ) {s i} (hh : ¬ (E.c ω).honest s i) :
    let e := E.p.excused (onS (E.c ω) (E.streams ω'))
    e.ptFrom s i = (E.c ω).ptFrom s i ∧ e.pass s i = (E.c ω).pass s i ∧ atZero e s i = (E.c ω).truePt s 0 i ∧
      e.agree s i = (E.c ω).agree s i :=
  corrupt_same hh fun _ _ _ _ => streams_off hL (fun h => hh (pair_iff.1 h).1) ..
theorem join_deal (h : OnRun E ω ω' σ σf msf Δ) (hx : x ∈ σ.procs) (s j) (hj : positionIn s.committee x.party = some j)
    (_ha : x.approvesTask s) :
    (E.own ω' circ).shareFor (.only .joinAnyShare) ((E.move ω Δ).proc x) s j =
      ((E.c ω).shareFor .none x s j).map ((E.move ω Δ).share s j) := by
  have hp := Dealing.party_positionIn hj
  have hc := Basic.proc_honestF _ _ (reach_from h.now.reach) hx
  have hh : (E.c ω).honest s j = true := by simp only [Ctx.honest, hp, Option.any_some, hc, Bool.not_false]
  have r4 (o) : ((E.move ω Δ).proc x).has (.holds o) = x.has (.holds o) := by
    simp only [Proc.has, decide_eq_decide]
    show Fact.holds o ∈ x.mem.map _ ↔ _
    rw [List.mem_map]
    exact ⟨fun ⟨y, hy, e⟩ => by cases y <;> cases e; exact hy, fun h => ⟨_, h, rfl⟩⟩
  have r5 : ((E.move ω Δ).proc x).party = x.party := rfl
  have f1 : Faults.only Flag.joinAnyShare Flag.joinUnheld = false := by decide
  have f2 : Faults.only Flag.joinAnyShare Flag.signBlank = false := by decide
  have f3 : Faults.only Flag.joinAnyShare Flag.joinAnyShare = true := by decide
  have key (o) (ho : s.out = some o) (hm : x.has (.holds o) = true) : ∃ sh, (E.c ω).readShare x.party o j = some sh ∧
      (E.c ω).sharePass .none o j sh = true ∧ (E.own ω' circ).readShare x.party o j = some ((E.move ω Δ).share s j sh) := by
    obtain ⟨sh, a1, a2, a3⟩ := read_moved (c' := E.own ω' circ) (Γ := Δ.out o.sid j) (Env.good h.fit).1 (Env.good h.fit).2
      h.last.reach h.luck (h.below.had ⟨x, hx, of_decide_eq_true hm⟩) (Output.committee_of_out ho ▸ hp) hc
      (fun r v hs hq k hk => (congrFun (congrFun (congrFun (congrFun (congrFun (own_pad _ _ _ _ _ _) _) _) _) _) _).trans
        (h.link.encrypted _ _ r v hs j hq k hk))
      fun acks h1 h2 => h.link.still _ _ (.inr (.inr ⟨acks, h1, h2⟩))
    refine ⟨sh, a1, a2, a3.trans (congrArg some ?_)⟩
    refine List.ext_getElem (by simp [Both.Move₂.share]) fun k k1 _ => ?_
    have k2 : k < sh.length := by simpa using k1
    obtain ⟨b1, b2⟩ := h.link.share s o j k ho hh
    simp only [Both.Move₂.share, List.getElem_mapIdx]
    exact Prod.ext (congrArg (sh[k].1 + ·) b1.symm) (congrArg (sh[k].2 + ·) b2.symm)
  generalize E.own ω' circ = c' at key
  generalize E.c ω = c at key
  unfold Ctx.shareFor
  cases ho : s.out with
  | none => rfl
  | some o =>
    by_cases hm : x.has (.holds o) = true
    · obtain ⟨sh, r1, r2, r3⟩ := key o ho hm
      simp only [r5, r1, r3, r4, Option.filter_some, r2, f1, f2, f3, Faults.none, Bool.false_or, Bool.true_or, Bool.and_true]
      split_ifs <;> rfl
    · simp only [r4, Bool.eq_false_iff.2 hm, f1, Faults.none, Bool.false_or, Bool.false_and]
      cases c'.readShare _ o j <;> cases c.readShare _ o j <;> rfl
theorem pass_deal (h : OnRun E ω ω' σ σf msf Δ) (hx : x ∈ σ.procs) (hr : circ.rows = (E.c ω).circ.rows)
    (s j sh i H l key item) (_hl : (E.c ω).live x s = some (j, sh)) (ht : Both.Tests x s i H) :
    (E.own ω' circ).pass s i H l key item = (E.c ω).pass s i H l key item := by
  rw [(own_eq h.link hr).1]
  by_cases hh : (E.c ω).honest s i
  · obtain ⟨z, hz, ks, sh, h1, h2⟩ := tests_dealt h hx ht hh
    exact (moves h hz h1 h2).pass ..
  · rw [(corrupt_own h.link hh).2.1]
theorem point_deal (h : OnRun E ω ω' σ σf msf Δ) (hx : x ∈ σ.procs) (hr : circ.rows = (E.c ω).circ.rows)
    (s j sh i H l key item) (_hl : (E.c ω).live x s = some (j, sh)) (ht : Both.Tests x s i H)
    (hp : (E.c ω).pass s i H l key item) : ∀ v ∈ (E.c ω).layout s H.prev, (E.own ω' circ).ptFrom s i H l key item v =
      (E.c ω).ptFrom s i H l key item v + (E.move ω Δ).lag s l • (E.move ω Δ).Δ s H.b i v := by
  intro v hv
  rw [(own_eq h.link hr).2.1]
  by_cases hh : (E.c ω).honest s i
  · obtain ⟨z, hz, ks, sh, h1, h2⟩ := tests_dealt h hx ht hh
    exact (moves h hz h1 h2).point hp hv
  · have e : (E.move ω Δ).Δ s H.b i v = 0 := congrFun (h.link.corrupt s H.b i hh) v
    rw [(corrupt_own h.link hh).1, e, smul_zero, add_zero]
theorem agree_deal (h : OnRun E ω ω' σ σf msf Δ) (hx : x ∈ σ.procs) (hr : circ.rows = (E.c ω).circ.rows)
    (s j sh i H l k) (_hl : (E.c ω).live x s = some (j, sh)) (ht : Both.Tests x s i H) (hm : l ∈ s.members) (hli : l ≠ i) :
    (E.own ω' circ).agree s i H l k = (E.c ω).agree s i H l k := by
  rw [(own_eq h.link hr).2.2.2.2.2.2]
  by_cases hh : (E.c ω).honest s i
  · obtain ⟨z, hz, ks, sh, h1, h2⟩ := tests_dealt h hx ht hh
    exact (moves h hz h1 h2).agree hm hli k
  · rw [(corrupt_own h.link hh).2.2.2]
theorem keyed_deal (h : OnRun E ω ω' σ σf msf Δ) (hx : x ∈ σ.procs) (hr : circ.rows = (E.c ω).circ.rows)
    (s j sh i H l key item) (_hl : (E.c ω).live x s = some (j, sh)) (ht : Both.Tests x s i H) (hm : l ∈ s.members)
    (hli : l ≠ i) (ha : (E.c ω).agree s i H l (List.headD key 0)) : ∀ v ∈ (E.c ω).layout s H.prev,
    (E.own ω' circ).ptFrom s i H l key item v =
      (E.c ω).ptFrom s i H l key item v + (E.move ω Δ).lag s l • (E.move ω Δ).Δ s H.b i v := by
  intro v hv
  rw [(own_eq h.link hr).2.1]
  by_cases hh : (E.c ω).honest s i
  · obtain ⟨z, hz, ks, sh, h1, h2⟩ := tests_dealt h hx ht hh
    exact (moves h hz h1 h2).keyed hm hli item ha hv
  · have e : (E.move ω Δ).Δ s H.b i v = 0 := congrFun (h.link.corrupt s H.b i hh) v
    rw [(corrupt_own h.link hh).1, e, smul_zero, add_zero]
theorem failed_deal (h : OnRun E ω ω' σ σf msf Δ) (hx : x ∈ σ.procs) (s b i q) (hf : .failed s b i q ∈ x.mem)
    (hq : s.party i = some q) (l key u) : (E.own ω' circ).strm s b i l key u = (E.c ω).strm s b i l key u := by
  have hh : (E.c ω).honest s i = false :=
    not_honest hq ((Top.neverFails _ (Env.good h.fit (ω := ω)).1 σ h.now.reach).1 s b i q ⟨x, hx, hf⟩).1
  refine Eq.trans (if_neg fun k => ?_) (streams_off h.link (fun k => ?_) b key u)
  · exact absurd (hh.symm.trans k.1) nofun
  · exact absurd (hh.symm.trans (pair_iff.1 k).1) nofun
theorem relayed_deal (h : OnRun E ω ω' σ σf msf Δ) (hx : x ∈ σ.procs) (s j sh b i hs)
    (hl : (E.c ω).live x s = some (j, sh)) (h1 : memberSet s hs) (h2 : hs.length = 2 * s.f + 1)
    (h3 : ∀ r ∈ hs, (Ctx.relayFrom x s b i r).isSome) : (E.move ω Δ).Δ s b i = 0 := by
  have hr := (joined_committeeOkF _ (reach_from h.now.reach) hx (Basic.live_some hl).2).1
  obtain ⟨a1, a2⟩ := memberSet_spec.1 h1
  refine h.link.corrupt s b i fun hh => ?_
  have := corrupt_le hr a1 (fun r k => members_positions (a2 r k)) fun r k => by
    obtain ⟨xs, e⟩ := Option.isSome_iff_exists.1 (h3 r k)
    obtain ⟨pay, e1, e2⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨m1, m2⟩ := frame_mem e1
    cases pay <;> simp only [reduceCtorEq] at e2
    obtain ⟨-, -, rfl, rfl⟩ : _ ∧ _ ∧ _ ∧ _ := by simpa only [Pay.name, Prod.mk.injEq] using m2
    by_contra hn
    have := got_relay_corrupt (inv_reach (Env.good h.fit (ω := ω)).1 h.now.reach)
      (Top.oneDecision _ (Env.good h.fit (ω := ω)).1) hx m1 (by simpa using hn)
    exact absurd (this.symm.trans hh) nofun
  omega
theorem lag_deal (h : OnRun E ω ω' σ σf msf Δ) (hx : x ∈ σ.procs) (s j sh hs) (hl : (E.c ω).live x s = some (j, sh))
    (h1 : memberSet s hs) (h2 : hs.length = s.f + 1) (a : V L) :
    (E.c ω).I.interp hs (fun h => (E.move ω Δ).lag s h • a) j = (E.move ω Δ).lag s j • a := by
  have hr := (joined_committeeOkF _ (reach_from h.now.reach) hx (Basic.live_some hl).2).1
  obtain ⟨a1, a2⟩ := memberSet_spec.1 h1
  exact interp_of_isPoly _ a1 (fun l hl => le_N hr (members_bounds (a2 l hl)).2) (lag_poly (c := E.c ω) rfl rfl hr a)
    (by omega) j
theorem deal_deal {pid r au} (h : OnRun E ω ω' (σ.add pid x r) σf msf Δ) (hx : σ.running pid = some x)
    (hr : circ.rows = (E.c ω).circ.rows) {s j sh n keys N prev}
    (ha : (E.c ω).act .none au x (.deal (.deal s n keys N)) = some r) (hl : (E.c ω).live x s = some (j, sh))
    (hp : (E.c ω).prevFor .none x s n = some prev) :
    (E.own ω' circ).mkHeader s j prev N keys ((E.move ω Δ).share s j sh) = (E.c ω).mkHeader s j prev N keys sh ∧
    (∀ l ∈ s.members, l ≠ j →
      (E.own ω' circ).mkItem s j prev N keys ((E.move ω Δ).share s j sh) l = (E.c ω).mkItem s j prev N keys sh l) ∧
    ∀ v ∈ (E.c ω).layout s prev, (E.own ω' circ).dealPt s j prev N keys ((E.move ω Δ).share s j sh) v j =
      (E.c ω).dealPt s j prev N keys sh v j + (E.move ω Δ).lag s j • (E.move ω Δ).Δ s (prev.length + 1) j v := by
  have hj := (Basic.live_some hl).2
  have hm : .dealt s keys ((E.c ω).mkHeader s j prev N keys sh) ∈ r.facts := by
    generalize E.c ω = c at ha hl hp
    simp only [Ctx.act, Ctx.actDealing, Ctx.actDeal, hl, hp, Option.bind_some, Option.ite_none_right_eq_some,
      Option.some.injEq] at ha
    obtain ⟨-, rfl⟩ := ha
    exact List.mem_cons_self
  have k := moves h (List.mem_of_getElem? (Basic.add_self r hx)) (List.mem_append_right _ hj) (List.mem_append_left _ hm)
  obtain ⟨-, -, e1, e2, e3, -⟩ := own_eq h.link hr
  rw [e1, e2, e3]
  exact ⟨k.mkHeader, fun l hl hli => k.mkItem hl hli, fun v hv => k.dealPt hv j⟩
theorem atZero_deal (h : OnRun E ω ω' σ σf msf Δ) (hr : circ.rows = (E.c ω).circ.rows) {s i H}
    (hd : (E.c ω).honest s i → Dealing.Dealt σ s i H) :
    ∀ v ∈ (E.c ω).layout s H.prev, atZero (E.own ω' circ) s i H v = E.moved ω Δ s 0 i H v := by
  intro v hv
  rw [(own_eq h.link hr).2.2.2.2.2.1, Env.moved]
  by_cases hh : (E.c ω).honest s i
  · obtain ⟨z, hz, ks, sh, h1, h2⟩ := hd hh
    have k := moves h hz h1 h2
    have hh' : (E.p.excused (onS (E.c ω) (E.streams ω'))).honest s i = true := hh
    rw [k.zero, one_smul, k.truePt hv, ← k.atZero rfl rfl rfl hv, atZero, atZero, if_pos hh',
      if_pos (show (onS (E.c ω) (E.streams ω')).honest s i = true from hh)]
    exact congrFun (interp_congr _ fun l _ => ptFrom_off (k.ne60 hv) ..) 0
  · rw [(corrupt_own h.link hh).2.2.1, h.link.corrupt s H.b i hh, Pi.zero_apply, smul_zero, add_zero]
end Gyre.Async.Coupling
