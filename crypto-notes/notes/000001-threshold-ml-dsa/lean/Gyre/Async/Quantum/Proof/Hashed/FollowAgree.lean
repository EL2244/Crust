import Gyre.Async.Proof.Keys.LuckMulGame
import Gyre.Async.Quantum.Proof.Hashed.FollowMine
open Gyre.Async.Base Gyre.Async.Coupling Gyre.Async.Dealing Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Hashed.Follow
open Gyre.Async.Arith Gyre.Async Gyre.Async.Ctx Gyre.Async.Base Gyre.Async.Game Gyre.Async.Rename Gyre.Async.Digests Classical
open Gyre.Async.Base.Luck (rp)
open Gyre.Async.Luck.Vec (setMul)
variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L} {Z : Pairing I}

theorem roots_off {p : Base.Setup L} {c : Ctx Fq (V L) ℕ} {s i prev} (h : Val.mask 60 ∉ c.layout s prev) (N ks sh) :
    positionRoots (p.excused c) s i prev N ks sh = positionRoots c s i prev N ks sh := by
  have e (l) : (p.excused c).mkItem s i prev N ks sh l = c.mkItem s i prev N ks sh l := by
    refine List.map_congr_left fun v hv => ?_
    have hv : v ≠ .mask 60 := fun e => h (e ▸ (List.mem_filter.1 hv).1)
    have a : (p.excused c).strPt s i prev ks v = c.strPt s i prev ks v := funext fun l => strm_off hv ..
    have b : (p.excused c).freePt s i prev N ks v = c.freePt s i prev N ks v := by funext x; simp only [Ctx.freePt, a]; rfl
    have d : (p.excused c).dealTot s i prev N ks sh v = c.dealTot s i prev N ks sh v := by
      cases v <;> simp only [Ctx.dealTot, b]
    simp only [Ctx.dealPt, a, b, d]
    rfl
  simp only [positionRoots, e]
  rfl
theorem zero_positions {c : Ctx Fq (V L) ℕ} {s i prev N ro ro' ms} (hh : c.honest s i) (h : List.take s.n ro = List.take s.n ro') :
    Base.atZero c s i ⟨prev, N, ro, ms, []⟩ = Base.atZero c s i ⟨prev, N, ro', ms, []⟩ := by
  funext v
  rw [Base.atZero, Base.atZero, if_pos hh, if_pos hh]
  refine congrFun (interp_congr _ fun l hl => ?_) 0
  have hb := Dealing.members_bounds (List.mem_of_mem_erase (List.mem_of_mem_take hl))
  have e : rootOf (⟨prev, N, ro, ms, []⟩ : Header ℕ (V L)) l = rootOf ⟨prev, N, ro', ms, []⟩ l := by
    have := congrArg (·[l - 1]?) h
    simp only [List.getElem?_take, if_pos (show l - 1 < s.n by omega)] at this
    simp only [rootOf, List.getD_eq_getElem?_getD, this]
  simp only [Ctx.boundPt, Ctx.boundKey, Ctx.headLeaves, e]
  rfl
theorem act_mid {c : Ctx Fq (V L) ℕ} {F W l au X} {b : Async.Local ℕ (V L)} :
    let e := setMul (rp c F c.masked c.digestW c.chkForms c.chkMasked c.colW c.coefW) W l
    (∀ d ∈ (Luck.readsAct c X b).d5, d.Agree c e) →
    (∀ s st salts y pub, b = .arith (.mulSend s st salts) → (c.actMulSend .none X s st salts).isSome → c.live X s = some y →
      c.gate .none X s st 2 = some pub →
      e.proofOn .none s pub st y.1 (c.myPt X s) salts = c.proofOn .none s pub st y.1 (c.myPt X s) salts) →
    (∀ s st run j pub pf, run ≠ 1 → X.startedOn s st run = some pub → X.heldProof s st run j = some pf →
      e.weight s pub.deals st j pf.hashes = c.weight s pub.deals st j pf.hashes ∧
        ∀ η, e.mulForms s η pub st j pf = c.mulForms s η pub st j pf) →
    e.act .none au X b = c.act .none au X b := by
  intro e hD hS hE
  by_cases hn : ∃ s st salts, b = .arith (.mulSend s st salts) ∧ ¬ (c.actMulSend .none X s st salts).isSome
  · obtain ⟨s, st, salts, rfl, hn⟩ := hn
    have k : (e.actMulSend .none X s st salts).isSome = (c.actMulSend .none X s st salts).isSome :=
      Luck.mulSend_isSome.trans (congrArg Option.isSome (Luck.act_rp (au := au) (b := .arith (.mulSend s st salts))
        ⟨fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ h => nomatch h⟩))
    exact (Option.not_isSome_iff_eq_none.1 (by rw [← k] at hn; exact hn)).trans (Option.not_isSome_iff_eq_none.1 hn).symm
  refine (Luck.Mul.act_set (fun s st salts y pub k h1 h2 => ?_) fun s st run j pub pf h1 h2 h3 => ?_).trans
    (Luck.act_rp ⟨fun d hd => ?_, fun _ _ => rfl, fun d _ => ?_⟩)
  · rw [Luck.gate_rp] at h2
    refine (hS s st salts y pub k (by_contra fun g => hn ⟨_, _, _, k, g⟩) h1 h2).trans ?_
    simp only [Ctx.proofOn, Luck.colsOn_rp, Luck.masksOn_rp, Luck.wires_rp]
    rfl
  · exact (hE s st run j pub pf h1 (Basic.filter_some h2) h3).imp id fun h => h _
  · have := hD d hd
    cases d <;> exact this
  · cases d
    exacts [fun _ => rfl, fun _ => rfl]
theorem near_trees {p : Base.Setup L} {c d : Ctx Fq (V L) ℕ} (n : Base.Near c d) : (p.excused d).mkRoot = c.mkRoot ∧
    (p.excused d).itemVals = c.itemVals ∧ (p.excused d).total = c.total ∧ (p.excused d).itemAt = c.itemAt ∧
      (p.excused d).colW = c.colW := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := n
  cases d with | mk I cor line dealTag nmask pad strm colW coefW b1 b2 masked forms digestW chkMasked chkForms weight mulMasked mulForms circ =>
  cases circ
  simp only at h1 h2 h3 h4 h5 h6 h7 h8
  subst h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem roots_congr {c d : Ctx Fq (V L) ℕ} (h1 : d.mkRoot = c.mkRoot) (h2 : d.itemVals = c.itemVals) (h3 : d.total = c.total)
    (h4 : d.itemAt = c.itemAt) (h5 : d.colW = c.colW) {s i prev N ks sh sh'}
    (h : ∀ l ∈ s.members, l ≠ i → d.mkItem s i prev N ks sh' l = c.mkItem s i prev N ks sh l) :
    (d.mkHeader s i prev N ks sh').roots = (c.mkHeader s i prev N ks sh).roots := by
  have e : positionRoots d s i prev N ks sh' = positionRoots c s i prev N ks sh :=
    List.map_congr_left fun l _ => by
      split_ifs with g
      · rw [h l g.1 g.2, h1]
      · rfl
  rw [Dealing.roots_mkHeader, Dealing.roots_mkHeader, e, h2, h3, h4, h5]
  refine congrArg (_ ++ [·]) (List.map_congr_left fun l hl => ?_)
  split_ifs with g
  · rfl
  · rw [h l hl (not_or.1 g).1]
def shareIn (σ : State ℕ (V L)) (s : Sd L) (i : ℕ) : Share (V L) :=
  (σ.procs.findSome? fun x => (x.joinedAt s).filter (·.1 = i)).elim [] (·.2)
variable (B : Z.Base) {k : ℕ} (hk : k ≤ Z.n) {circ : Circ Fq (V L) ℕ}
include B
theorem keys_eq : keys Z.τ = keys Z.ω.τ := by
  funext s b i
  simp only [keys, B.ok.keys, fun l => B.ok.linked.rest (.key s b i l) fun _ _ _ _ _ _ e => nomatch e]
theorem forms_at {σ s i prev N} (ro : List (List (Leaf ℕ (V L)))) (h : (Z.tag circ).honest s i → (ro.map Z.O.G).take s.n =
    positionRoots (low Z circ) s i prev N (keys Z.τ s (prev.length + 1) i) (shareIn σ s i)) (ms e) :
    (mid Z σ circ).forms s i prev N (ro.map Z.O.G) ms e = (Z.tag circ).forms s i prev N (ro.map Z.O.G) ms e := by
  have a := (deal_low (circ := circ) B s i prev N ro).2
  have b := (akin_t (circ := circ) B).eq.2.2.2.2.1 s i
  have hc := (akin_t (circ := circ) B).cor
  refine (congrFun (congrFun ((rel_mid B).forms s i prev N ro) ms) e).trans ?_
  rw [tag_eq] at h ⊢
  show (if e = 2 ∧ (low Z circ).honest s i then (let φ := (low Z circ).forms s i prev N ro ms
    let y := Base.atZero (low Z circ) s i ⟨prev, N, ((low Z circ).mkHeader s i prev N (keys Z.τ s (prev.length + 1) i)
      (shareIn σ s i)).roots, ms, []⟩
    ⟨(φ 2).lin + ((φ 0).ev y * (φ 1).ev y - (φ 2).ev y) • .proj (.mask 60), (φ 2).cst⟩) else
      (low Z circ).forms s i prev N ro ms e) = _
  generalize low Z circ = c at *
  generalize high Z Z.τt Z.S.υN circ = d at *
  have hh : d.honest s i = c.honest s i := by simp only [Ctx.honest, hc]
  simp only [Setup.excused, a, hh]
  split_ifs with g
  · rw [b g.2, zero_positions g.2 (Dealing.take_roots_mkHeader.trans (h (hh.trans g.2)).symm)]
  · rfl
theorem akin_star : Akin (Z.E.c Z.ω) (star Z) := by
  have a (x) (h : ¬ Luck.IsChain x) : τs Z x = Z.ω.τ x := if_neg h
  rw [Env.c, show Z.ω.H = Z.S.H from B.ok.hash, star, game_eq, game_eq]
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  funext s b i l key v
  simp only [params_strm, strmOf, a (.stream ..) id, a (.offset ..) id]
include hk
theorem share_eq {z} (hz : z ∈ (Z.S.N (Z.σ k)).procs) {s i sh} (h : .joined s i sh ∈ z.mem) :
    shareIn (Z.σ' k) s i = Z.sh.μ.share s i sh := by
  have := inj B
  have on := B.on k hk
  have hP := Top.oneProcess _ (Ag.good on) _ on.now.reach
  have hI := Dealing.inv_reach (Ag.good on) on.now.reach
  have e : shareIn (Z.σ' k) s i = shareIn (Z.O.state (Z.σ' k)) s i := by
    simp only [shareIn, Opn.state, List.findSome?_map, Function.comp_def, Keep.joinedAt_proc]
  rw [e, opened B hk]
  generalize Z.S.N (Z.σ k) = σ at *
  simp only [shareIn, Both.Move₃.state, List.findSome?_map, Function.comp_def, Both.Move₃.joinedAt_proc]
  obtain ⟨y, hy⟩ : ∃ y, z.joinedAt s = some y := Option.isSome_iff_exists.1 (List.findSome?_isSome_iff.2 ⟨_, h, by simp⟩)
  have some : (σ.procs.findSome? fun x => ((x.joinedAt s).map fun y => (y.1, Z.sh.μ.share s y.1 y.2)).filter
      (·.1 = i)).isSome := List.findSome?_isSome_iff.2
    ⟨z, hz, by simp [hy, ((hI.once z hz).2 _ _ _ _ _ (Opening.joinedAt_mem hy) h).1]⟩
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 some
  rw [hw]
  obtain ⟨x, hx, hf⟩ := List.exists_of_findSome?_eq_some hw
  obtain ⟨hf, hi⟩ := Option.filter_eq_some_iff.1 hf
  obtain ⟨y', hy', rfl⟩ := Option.map_eq_some_iff.1 hf
  obtain rfl : y'.1 = i := of_decide_eq_true hi
  obtain ⟨a, ha⟩ := List.mem_iff_getElem?.1 hx
  obtain ⟨b, hb⟩ := List.mem_iff_getElem?.1 hz
  obtain ⟨rfl, -, -⟩ := hP a b x z ha hb s _ _ _ _ (Opening.joinedAt_mem hy') h (.inl rfl)
  obtain rfl : x = z := Option.some.inj (ha.symm.trans hb)
  rw [Option.elim_some, ((hI.once x hx).2 _ _ _ _ _ (Opening.joinedAt_mem hy') h).2]
theorem own_roots (hr : circ.rows = (Z.E.c Z.ω).circ.rows) {z} (hz : z ∈ (Z.S.N (Z.σ k)).procs) {s i sh ks H}
    (h1 : .joined s i sh ∈ z.mem) (h2 : .dealt s ks H ∈ z.mem) : ks = keys Z.τ s H.b i ∧
      H.roots = ((Z.tag circ).mkHeader s i H.prev H.N ks (Z.sh.μ.share s i sh)).roots ∧
      H.roots.take s.n = positionRoots (low Z circ) s i H.prev H.N ks (Z.sh.μ.share s i sh) := by
  have on := B.on k hk
  have m := moves on hz h1 h2
  have e : H.roots = ((Z.tag circ).mkHeader s i H.prev H.N ks (Z.sh.μ.share s i sh)).roots := by
    obtain ⟨g1, g2, -⟩ := star_run B hk
    have hI := Dealing.inv_reach g1 g2
    obtain ⟨-, j, sh', hj, hw⟩ := hI.facts z hz _ h2
    obtain ⟨rfl, rfl⟩ := (hI.once z hz).2 _ _ _ _ _ hj h1
    have n := params_near (p := Z.S.q) (u := Z.S.u) (τ := τs Z) (τ' := Z.τt) (υ := Z.S.υN) (υ' := Z.S.υN) (π := Z.S.π)
      (π' := Z.ω'.π) (fun _ _ _ _ => (if_pos trivial).trans (if_pos trivial).symm) (circ := Z.S.q.circuit Z.S.u Z.S.H)
      (circ' := circ) (hr.trans (by rw [game_circ B.ok, circ_q])) (strmOf Z.S.q (τs Z))
      fun s b i l key v => if Z.S.q.pair s i l then Z.ω'.τ' (.stream s b i l 0 v) else Z.τt (.stream s b i l key v)
    obtain ⟨a1, a2, a3, a4, a5⟩ := near_trees (p := Z.S.q.toSetup) n
    refine (congrArg Header.roots hw.hd).trans (roots_congr a1 a2 a3 a4 a5 fun l hl hi => ?_).symm
    refine .trans ?_ (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (akin_star B).eq.2.1
      _) _) _) _) _) _) _).symm
    rw [← m.mkItem hl hi, ← (own_eq B.ok.linked hr).2.2.2.1, (akin_own B circ).eq.2.1]
    rfl
  refine ⟨keys_eq B ▸ (on.now.dealt _ _ _ _ ⟨z, hz, ⟨sh, h1⟩, h2⟩).1, e, ?_⟩
  have lay : (high Z Z.τt Z.S.υN circ).layout = (Z.E.c Z.ω).layout := by
    have n := (params_near (p := Z.S.q) (u := Z.S.u) (τ := Z.ω.τ) (τ' := Z.ω.τ) (υ := Z.ω.υ) (υ' := Z.ω.υ) (π := Z.ω.π)
      (π' := Z.ω.π) (fun _ _ _ _ => rfl) (circ := (Z.E.c Z.ω).circ) hr 0 0).nmask
    funext s prev
    simp only [Ctx.layout, ← hr]
    exact congrArg₂ _ rfl (by rw [show (high Z Z.τt Z.S.υN circ).nmask = (Z.E.c Z.ω).nmask from n])
  rw [e, Dealing.take_roots_mkHeader, tag_eq, roots_off (lay ▸ m.out), (akin_t B).eq.2.2.2.1]
theorem forms_dealt (hr : circ.rows = (Z.E.c Z.ω).circ.rows) {s i H}
    (ht : (Z.E.c Z.ω).honest s i → Dealing.Dealt (Z.S.N (Z.σ k)) s i (Z.O.hd H)) :
    Luck.HdAgree (Z.tag circ) (mid Z (Z.σ' k) circ) s i H.prev H.N (Z.O.hd H).roots H.masked := by
  refine ⟨forms_at B H.roots (fun hh => ?_) _, rfl, rfl⟩
  obtain ⟨z, hz, ks, sh, h1, h2⟩ := ht hh
  obtain ⟨e1, -, e2⟩ := own_roots B hk hr hz h1 h2
  rw [share_eq B hk hz h1, ← show ks = keys Z.τ s (H.prev.length + 1) i from e1]
  exact e2
theorem forms_tested (hr : circ.rows = (Z.E.c Z.ω).circ.rows) {x} (hx : x ∈ (Z.σ k).procs) {s i H}
    (ht : Both.Tests (Z.O.proc (Z.sh.proc x)) s i (Z.O.hd H)) :
    Luck.HdAgree (Z.tag circ) (mid Z (Z.σ' k) circ) s i H.prev H.N (Z.O.hd H).roots H.masked := by
  refine forms_dealt B hk hr fun hh => ?_
  rw [opened_proc B hk hx] at ht
  have ht' : Both.Tests (Z.sh.m.proc (Z.S.O.proc x)) s i (Z.O.hd H) := by
    unfold Both.Tests at ht ⊢
    rwa [(Both.Move₃.frame_proc ..).1, Both.Move₃.countedHere_proc] at ht
  exact tests_dealt (B.on k hk) (mem_N B hk hx) ht' hh
theorem mid_act (hr : circ.rows = (Z.E.c Z.ω).circ.rows) {x} (hx : x ∈ (Z.σ k).procs) (au) (b : Async.Local ℕ (V L)) :
    let X := Z.O.proc (Z.sh.proc x); let c := Z.tag circ
    (∀ s n ks N y prev, b = .deal (.deal s n ks N) → c.live X s = some y → c.prevFor .none X s n = some prev →
      (c.actDeal .none X s n ks N).isSome → ∀ ms e, (mid Z (Z.σ' k) circ).forms s y.1 prev N (c.mkHeader s y.1 prev N ks y.2).roots ms e =
        c.forms s y.1 prev N (c.mkHeader s y.1 prev N ks y.2).roots ms e) →
    (∀ s st salts y pub, b = .arith (.mulSend s st salts) → (c.actMulSend .none X s st salts).isSome → c.live X s = some y → c.gate .none X s st 2 = some pub →
      (mid Z (Z.σ' k) circ).proofOn .none s pub st y.1 (c.myPt X s) salts = c.proofOn .none s pub st y.1 (c.myPt X s) salts) →
    (mid Z (Z.σ' k) circ).act .none au X (Z.O.local x.party b) = c.act .none au X (Z.O.local x.party b) := by
  intro X c hD hS
  have := inj B
  refine act_mid (fun d hd => ?_) (fun s st salts y pub e => hS s st salts y pub ?_) fun s st run j pub pf h1 h2 h3 => ?_
  · have counted {s n i} (hd : d ∈ (((Ctx.countedHere .none X s n i).map (Luck.Reads.atHd s i)).getD .empty).d5) :
        d.Agree c (mid Z (Z.σ' k) circ) := by
      cases e : Ctx.countedHere .none X s n i with
      | none => rw [e] at hd; cases hd
      | some H' =>
        obtain ⟨H, e', rfl⟩ := Option.map_eq_some_iff.1 ((Keep.countedHere_proc ..).symm.trans e)
        rw [e] at hd
        cases hd
        have hb : H.b = n := (Dealing.countedAt_spec (Option.bind_eq_some_iff.1 e').choose_spec.2).1
        exact forms_tested B hk hr hx (H := H) (.inr (by rw [show (Z.O.hd H).b = n from hb]; exact e))
    cases b with
    | deal a =>
      cases a with
      | deal s n ks N =>
        simp only [Opn.local, Luck.readsAct] at hd
        split at hd
        · split_ifs at hd with g
          · cases hd
            exact ⟨rfl, hD s n ks N _ _ rfl ‹_› ‹_› g _, rfl, rfl⟩
          · cases hd
        · cases hd
      | good s i H =>
        simp only [Opn.local, Luck.readsAct] at hd
        split_ifs at hd with g
        · cases hd
          exact forms_tested B hk hr hx (H := H) g
        · cases hd
      | rebuild => exact counted hd
      | confirm => exact counted hd
      | relay => exact counted hd
      | forward s n i l =>
        simp only [Opn.local, Luck.readsAct, X, Keep.firstHd_proc, Mir.firstHd_proc] at hd
        cases e : x.firstHd s n i with
        | none => rw [e] at hd; cases hd
        | some H =>
          rw [e] at hd
          cases hd
          refine forms_dealt B hk hr (H := H) fun hh => ?_
          have on := B.on k hk
          rw [hd_eq]
          exact ((Dealing.inv_reach (Ag.good on) on.now.reach).facts _ (mem_N B hk hx) _
            (List.mem_map_of_mem (List.mem_map_of_mem (Dealing.firstHd_mem e).1))).2 hh
      | _ => cases hd
    | arith a =>
      simp only [Opn.local] at hd
      unfold Luck.readsAct at hd
      split at hd <;> (try split at hd) <;> (try split at hd) <;> simp_all [Luck.Reads.empty]
    | _ => cases hd
  · unfold Opn.local at e
    split at e <;> first | exact e | cases e
  · obtain ⟨pub₀, -, rfl⟩ := Option.map_eq_some_iff.1 ((Keep.startedOn_proc ..).symm.trans h2)
    rw [Keep.heldProof_proc, Mir.heldProof_proc] at h3
    obtain ⟨_, h4, rfl⟩ := Option.map_eq_some_iff.1 h3
    obtain ⟨⟨dg, hs, ts, ms⟩, h5, rfl⟩ := Option.map_eq_some_iff.1 h4
    have m := mul_low (σ := Z.σ' k) (circ := circ) B (B.filled k hk x hx s st run j _ h1 (.inl (Opening.heldProof_mem h5)))
    rw [Sh.pf, if_neg h1, Keep.pf_ne h1]
    exact ⟨((rel_mid B).weight s pub₀.deals st j hs).trans (m [] pub₀).1.symm,
      fun η => ((rel_mid B).mulForms s η pub₀ st j _).trans ((m η pub₀).2.2 _ _ _ _).symm⟩
end Gyre.Async.Hashed.Follow
