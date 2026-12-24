import Gyre.Async.Proof.Keys.TrueKey
import Gyre.Async.Proof.Keys.TrueSignAt
open Gyre.Async.Game Common
noncomputable section
namespace Gyre.Async.Coupling
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Gyre.Async.Game.Sg.Sign Gyre.Async.Game Classical
variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L} {E : Env L} {ω ω' : Ω I}
variable {σ σf : State ℕ (V L)} {ms msf : List (Sd L × ℕ × ℕ)} {Δ : Shift L} {m : Rec L} {g : ISt}

section General
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
variable {c : Ctx K A P} {σ : State P A} {s : Sid P A} {st : Step} {r run : ℕ} {pub : Pub P A}
theorem sign_of_attempt (hp : c.Prescribed .none σ s st pub) (hr : st.attemptNo = some r) : s.hd.kind = .sign := by
  have h := hp.2.2.2.2.1
  rw [Ctx.hasStep_none, decide_eq_true_eq, Ctx.steps] at h
  rcases h with h | ⟨rfl, -⟩
  · rcases List.mem_append.1 h with h | h
    · obtain ⟨_, -, rfl⟩ := List.mem_map.1 h
      cases hr
    · cases e : s.hd.kind with
      | sign => rfl
      | reshare =>
        simp only [e] at h
        split_ifs at h <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        · rcases h with rfl | rfl | rfl <;> cases hr
        · subst h; cases hr
      | keygen =>
        simp only [e, List.mem_cons, List.not_mem_nil, or_false] at h
        subst h; cases hr
  · cases hr
theorem attempt_presc (hU : c.UsedPrescribed .none σ) (hu : σ.Had (.used s st run pub)) (hr : st.attemptNo = some r) :
    run = 1 ∧ c.Prescribed .none σ s st pub :=
  (hU s st run pub hu).resolve_right fun h => by
    obtain ⟨k, rfl⟩ := Opening.pre_of_mul h.2.1.2
    cases hr
theorem start_of_attempt (hG : c.Good) (hR : c.Reachable .none σ) (hL : c.NoLuck σ) (hu : σ.Had (.used s st run pub))
    (hr : st.attemptNo = some r) : ∃ pub', σ.Had (.used s (.w r) 1 pub') ∧ pub'.msgs = pub.msgs := by
  have hU := Top.usedPrescribed c hG σ hR hL
  have hC := Top.oneChallenge c hG σ hR hL
  by_cases e : st = .w r
  · subst e
    exact ⟨pub, (attempt_presc hU hu hr).1 ▸ hu, rfl⟩
  · obtain ⟨xs, hxs⟩ := (hC s r st st run run pub pub hr hr hu hu).2.2.2.1 e
    obtain ⟨x, hx, hm⟩ := id hu
    have ho := (Top.afterHold c hG σ hR x hx s st run pub hm).2.2.2.2.2 _ hxs
    obtain ⟨run', pub', h'⟩ : ∃ run' pub', σ.Had (.used s (.w r) run' pub') := by
      rcases (Whole.Mem.inv_reach c σ hR x hx).ok _ ho with ⟨p', h'⟩ | ⟨p', h'⟩
      · exact ⟨1, p', x, hx, h'⟩
      · exact ⟨2, p', x, hx, h'⟩
    exact ⟨pub', (attempt_presc hU h' (r := r) rfl).1 ▸ h', (hC s r _ _ _ _ _ _ rfl hr h' hu).2.1⟩
end General

theorem chunk_s1 (b : Blank) : b.chunk 0 = b.s1 := funext fun i => by
  have h : i.val < (List.ofFn b.s1).length := by rw [List.length_ofFn]; exact i.2
  rw [Blank.chunk, Nat.mul_zero, Nat.zero_add, List.append_assoc, List.getD_append _ _ _ _ h, List.getD_eq_getElem _ _ h,
    List.getElem_ofFn]
theorem OnRun.signGood (h : OnRun E ω ω' σ σf msf Δ) : (E.c ω).Good := (Env.good h.fit).1
theorem OnRun.signLuck (h : OnRun E ω ω' σ σf msf Δ) : (E.c ω).NoLuck σ := h.below.noLuck' h.luck
theorem OnRun.signJoined (h : OnRun E ω ω' σ σf msf Δ) {s st pub} (hp : (E.c ω).Prescribed .none σ s st pub) : σ.Joined s :=
  Output.held_joined (Output.inv_reach _ h.now.reach) (Output.presc_held hp)
theorem OnRun.signKey (h : OnRun E ω ω' σ σf msf Δ) {s st pub} (hp : (E.c ω).Prescribed .none σ s st pub)
    (hs : s.hd.kind = .sign) : E.p.keyAt E.u s = keyOf E ω' (Game.origin s) ∧
      trueW (E.c ω) s pub.deal (.key 0) = vec (ω'.β (Game.origin s)).s1 := by
  have hj := h.signJoined hp
  have hk := (Top.joinedOk _ h.signGood σ h.now.reach s hj).2.2.2.2 hs
  refine ⟨(keyAt_true h hj hk).1, ?_⟩
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hk
  obtain ⟨o, ho, hy⟩ := Option.bind_eq_some_iff.1 hy
  have hsrc : s.src ≠ [] := fun e => by simp [Output.out_nil e] at ho
  rw [← chunk_s1]
  exact key_true h hj hsrc (Output.presc_held hp) 0 (by simp [Sid.chunks, ho, Body.chunks, hy])
theorem OnRun.signTape (h : OnRun E ω ω' σ σf msf Δ) {s st pub} (hp : (E.c ω).Prescribed .none σ s st pub)
    (hs : s.hd.kind = .sign) {r} (hr : r < E.p.sizes.tau s ((E.c ω).shape .none s 1 pub.deal)) : ∀ u < 137077,
    ω'.t (Game.origin s) (attemptNo s r) u =
      Sc.ev (scal E.p.toSetup (trueW (E.c ω) s pub.deal)) (own ((E.c ω).shape .none s 1 pub.deal) r u) := fun u hu => by
  rw [h.link.tape s _ hs (h.below.had (Output.presc_held hp)) r hr u hu, own, Sc.ev_coord]
  rfl
theorem live_of_presc {s st r pub} (hp : (E.c ω).Prescribed .none σ s st pub) (hr : st.attemptNo = some r) :
    ∃ rd, E.p.ready ω.H (E.p.keyAt E.u s) s ((E.c ω).shape .none s 1 pub.deal) pub.vals r = some rd := by
  have h := hp.2.2.2.2.2
  rw [Ctx.runsOn, (signAt E ω (sign_of_attempt hp hr)).runs, shape_of (Output.presc_deals hp)] at h
  cases st <;> cases hr <;>
  · simp only [Faults.none, Bool.false_or, Setup.circ, Plan.circ, Setup.base, Step.attemptNo,
      Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at h
    exact Option.isSome_iff_exists.1 h.2.2
theorem finOf_length {H k sup rd} (h : (preOf H k sup).2.1 = .ret (some rd)) (s1 m) : (finOf H k s1 sup m).length = 4 := by
  rw [finOf_ret h]
  exact stepsOn_length ..
theorem wants_presc (h : OnRun E ω ω' σ σf msf Δ) (hf : Follows E ω ω' σ ms m g) {s st pub}
    (hp : (E.c ω).Prescribed .none σ s st pub) (hs : s.hd.kind = .sign)
    (hfin : ∀ r ∈ st.attemptNo, ∀ msg ∈ pub.msg, m.fin (attemptNo s r) =
      finOf ω'.H (keyOf E ω' (Game.origin s)) (ω'.β (Game.origin s)).s1 (ω'.t (Game.origin s) (attemptNo s r)) (E.p.enc msg) ++
        [List.ofFn (muVals (E.p.mu ω'.H (E.p.keyAt E.u s) msg))]) :
    E.Wants ω m s pub st := by
  have hj := h.signJoined hp
  have hH := h.link.hash
  have h64 := (h.now.sizes h.fit h.signLuck hj).2.2.2.1
  obtain ⟨hkey, hk⟩ := h.signKey hp hs
  have hc := signAt E ω hs
  have ht := @OnRun.signTape _ _ _ _ _ _ _ _ _ _ _ h _ _ _ hp hs
  have hpre := fun r hr => (hf.pre s hj hs r hr).1
  have live := fun r => live_of_presc (r := r) hp
  rw [hkey] at hc hfin live
  generalize keyOf E ω' (Game.origin s) = k at hc hfin hpre live
  obtain ⟨hd, hst, hpr, hv⟩ := Sg.Sign.prescribed hc hp hs rfl rfl
  generalize hφ : Sc.ev (scal E.p.toSetup (trueW (E.c ω) s pub.deal)) = φ at hv hpr ht
  generalize hη : (E.c ω).shape .none s 1 pub.deal = η at hv hpr hst ht live
  have h1 : φ 1 = 1 := hφ ▸ Sc.ev_one _
  have fin r (hr : st.attemptNo = some r) (hr' : r < E.p.sizes.tau s η) :
      let mu := E.p.mu ω.H k (pub.msg.getD 0)
      (∀ i < 4, (m.fin (attemptNo s r)).getD i [] = (tFin ω.H k φ η r mu).getD i []) ∧
        (m.fin (attemptNo s r)).getD 4 [] = List.ofFn (muVals mu) ∧ (tReady ω.H k φ η r).isSome := by
    obtain ⟨msg, hm⟩ : ∃ msg, pub.msg = some msg := by
      have := hp.2.1.2.1
      rw [if_pos (Opening.needs_msg_iff.2 ⟨r, hr⟩)] at this
      exact ⟨_, List.getLast?_eq_some_getLast this.1⟩
    obtain ⟨rd, hrd⟩ := live r hr
    rw [Sg.ready_eq (hpr (by simp [hr])) hr'] at hrd
    rw [hfin r hr msg hm, hH, finOf_congr _ _ (ht hr'), hm]
    obtain ⟨-, z, hz, he⟩ := preOf_true ω.H k φ η h1 r
    unfold tFin
    unfold tReady at hrd ⊢
    rw [hz] at hrd ⊢
    obtain rfl : z = some rd := hrd
    rw [Option.map_some] at he
    have hl := finOf_length he (ω'.β (Game.origin s)).s1 (E.p.enc msg)
    simp only [Option.bind_some, id, Option.elim_some, Option.isSome_some, and_true, Option.getD_some]
    refine ⟨fun i hi => ?_, by rw [List.getD_append_right _ _ _ _ hl.le, hl]; rfl⟩
    rw [List.getD_append _ _ _ _ (hl ▸ hi)]
    refine finOf_true ω.H k φ η h1 _ (fun c => ?_) r _ hz _ i hi
    rw [← hφ, keyS1, Sc.ev_coord, scal, hk, vec, sc_alg, nth]
    exact dif_pos c.2
  have e : m.opened s (E.p.sizes.tau s η) st = tStep ω.H k φ η (E.p.sizes.tau s η) (E.p.mu ω.H k (pub.msg.getD 0)) st := by
    cases st with
    | pre i =>
      simp only [Rec.opened, tStep, tCalls, List.flatMap_assoc]
      refine List.flatMap_congr fun r hr => ?_
      have hr := List.mem_range.1 hr
      rw [← flatMap_calls _ fun i hi => (mem_group.1 hi).1, hpre r (hr.trans_le (h64 η)), hH, preOf_congr _ _ (ht hr)]
      exact List.flatMap_congr fun i hi => (preOf_true ω.H k φ η h1 r).1 i (mem_group.1 hi).1
    | w r =>
      obtain ⟨h0, h4, hrd⟩ := fin r rfl hst
      obtain ⟨rd, hrd⟩ := Option.isSome_iff_exists.1 hrd
      simp only [Rec.opened, tStep, hrd, Option.elim_some]
      exact congrArg₂ _ (h0 0 (by omega)) h4
    | psi r => exact congrArg₂ _ ((fin r rfl hst).1 1 (by omega)) ((fin r rfl hst).1 2 (by omega))
    | lam r => exact (fin r rfl hst).1 3 (by omega)
    | _ => cases hst
  intro _ u hu
  have e2 : (E.c ω).circ.nattempts s ((E.c ω).shapeOn .none s pub) = E.p.sizes.tau s η := by
    rw [shape_of hd, hη, hc.nattempts]; rfl
  rw [e2, e, List.getElem_of_eq hv hu]
  rw [hv] at hu
  simp only [lifted, List.length_map] at hu
  simp only [lifted, List.getElem_map, List.getD_eq_getElem _ _ hu]
theorem wants_sign (h : OnRun E ω ω' σ σf msf Δ) (hf : Follows E ω ω' σ ms m g) {s st run pub}
    (hu : σ.Had (.used s st run pub)) (hs : s.hd.kind = .sign) : E.Wants ω m s pub st := by
  rcases Top.usedPrescribed _ h.signGood σ h.now.reach h.signLuck s st run pub hu with ⟨-, hp⟩ | ⟨-, hp⟩
  · refine wants_presc h hf hp hs fun r hr msg hm => ?_
    obtain ⟨pub', h', e⟩ := start_of_attempt h.signGood h.now.reach h.signLuck hu hr
    exact (hf.fin s r pub' msg h' (by rw [Pub.msg, e]; exact hm)).1
  · obtain ⟨k, rfl⟩ := Opening.pre_of_mul hp.1.2
    have := wants_presc h hf hp.1.1 hs fun r hr => by cases hr
    unfold Env.Wants at this ⊢
    simpa only [Opening.stepVals_first, Opening.shapeOn_first] using this
theorem ready_ideal (h : OnRun E ω ω' σ σf msf Δ) {s st r pub rd} (hp : (E.c ω).Prescribed .none σ s st pub)
    (hr : st.attemptNo = some r)
    (hrd : E.p.ready ω.H (E.p.keyAt E.u s) s ((E.c ω).shape .none s 1 pub.deal) pub.vals r = some rd) :
    let z := preOf ω'.H (keyOf E ω' (Game.origin s)) (ω'.t (Game.origin s) (attemptNo s r))
    r < E.p.sizes.tau s ((E.c ω).shape .none s 1 pub.deal) ∧ ∃ rd, z.2.1 = .ret (some rd) := by
  have hs := sign_of_attempt hp hr
  have hc := signAt E ω hs
  rw [(h.signKey hp hs).1] at hc hrd
  generalize keyOf E ω' (Game.origin s) = k at hc hrd ⊢
  obtain ⟨-, hst, hpr, -⟩ := Sg.Sign.prescribed hc hp hs rfl rfl
  have hlt : r < E.p.sizes.tau s ((E.c ω).shape .none s 1 pub.deal) := by
    cases st <;> first | (obtain rfl := Option.some.inj hr; exact hst) | cases hr
  obtain ⟨-, z, hz, he⟩ := preOf_true ω.H k _ ((E.c ω).shape .none s 1 pub.deal)
    (Sc.ev_one (scal E.p.toSetup (trueW (E.c ω) s pub.deal))) r
  rw [Sg.ready_true_of (hpr (by simp [hr])) hlt, hz] at hrd
  obtain rfl : z = some rd := hrd
  rw [h.link.hash, preOf_congr _ _ (h.signTape hp hs hlt)]
  rw [Option.map_some] at he
  exact ⟨hlt, Ready.map (Sc.ev (scal E.p.toSetup (trueW (E.c ω) s pub.deal))) rd, by rw [he]⟩
theorem ready_sign (h : OnRun E ω ω' σ σf msf Δ) {s r pub} (hu : σ.Had (.used s (.w r) 1 pub)) :
    r < 64 ∧ ∃ rd, (preOf ω'.H (keyOf E ω' (Game.origin s)) (ω'.t (Game.origin s) (attemptNo s r))).2.1 = .ret (some rd) := by
  have hp := (attempt_presc (Top.usedPrescribed _ h.signGood σ h.now.reach h.signLuck) hu (r := r) rfl).2
  obtain ⟨rd, hrd⟩ := live_of_presc hp (r := r) rfl
  obtain ⟨h1, h2⟩ := ready_ideal h hp rfl hrd
  exact ⟨h1.trans_le ((h.now.sizes h.fit h.signLuck (h.signJoined hp)).2.2.2.1 _), h2⟩
end Gyre.Async.Coupling
