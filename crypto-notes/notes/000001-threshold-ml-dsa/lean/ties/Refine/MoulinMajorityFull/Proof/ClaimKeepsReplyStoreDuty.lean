import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyChain
open Refine.MoulinMajorityFull.Send Moulin.Proof Moulin.Proof.Box MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type}

def traceHeard (X : Tables) (τ : Trace G) (cm pr : Bytes) : Trace G := { τ with
  r := if τ.makes ∧ τ.n = 24 then { τ.r with rho := rhoOf fun l => (τ.fitted cm pr 0 l).1 }
    else if τ.makes ∧ τ.n = 26 then { τ.r with t := Moulin.Proof.reduced fun c =>
      (τ.fitted cm pr (c % (G.f (G.committee τ.party) + 1)) (c / (G.f (G.committee τ.party) + 1))).1 } else τ.r,
  n := τ.n + 1,
  digest := hashAtX X "view" [if τ.n = 0 then hashAtX X "rid" (τ.parts ++ pieces (.replicate (cm.length / 64) 64) cm)
        else τ.digest, cm] }

theorem wait_long {γ : Type} {X : Tables} {view : γ → Ending} {dL : Duty G} {tL : MoulinMajority.Task G} {rn : RunOf G} {kk : Cont G γ}
    (hP : RoundPlan X view dL tL rn kk) {cm pr : Bytes} {n : ℕ} {h1 : Host} (hs : h1.sound = true) {m k' l'}
    (he : next X (kk (some (cm, pr, n))) (stepLine h1) = .wait m k' l') (hSt : rn.Stores) : 1 < (m.getD []).length := by
  obtain ⟨I, hI, hall⟩ := hP
  have hT := (hall rn kk hI).2 cm pr n h1 hs
  simp only [Turn, he] at hT
  obtain ⟨-, -, h1', h0, -⟩ := hT
  have := List.length_pos_iff.2 (h0 (Or.inr (Or.inl hSt)))
  omega

theorem disk_long {γ : Type} {k : Kit G} {X : Tables} {view : γ → Ending} {dL : Duty G} {tL : MoulinMajority.Task G} {rn : RunOf G}
    {kk : Cont G γ} (hP : RoundPlan X view dL tL rn kk) {cm pr : Bytes} {n : ℕ} {h1 : Host} (hs : h1.sound = true) {l'}
    (he : next X (kk (some (cm, pr, n))) (stepLine h1) = .done (.error .disk) l') (hn : ¬ h1.Refuses rn.storedUnder)
    {out tries M D} {g : Moved G}
    (hA : Agree k out tries { h1 with fault := fun _ => true } M D g
      (next X (kk (some (cm, pr, n))) (stepLine { h1 with fault := fun _ => true }))) :
    rn.Stores ∧ ∃ mm, g.1 = some mm ∧ 1 < mm.length := by
  have hP' := hP
  obtain ⟨I, hI, hall⟩ := hP
  have hT := (hall rn kk hI).2 cm pr n h1 hs
  simp only [Turn, he] at hT
  obtain ⟨hSt, hr⟩ := hT
  obtain ⟨-, ⟨m, k', l'', hw⟩, -⟩ := hr hn
  rw [hw] at hA
  exact ⟨hSt, _, hA.1, wait_long hP' (h1 := { h1 with fault := fun _ => true }) hs hw hSt⟩

section
variable {k : Kit G} {last : LayerOutput G β → State G → Box.X Bool} {X : Tables}

theorem respond_store {c : ℕ} {cm pr mm : Bytes} {d d' : Hosts G} {b b' : Lower k last} {l l' : List Point}
    (hrp : RespondPost k last X c cm pr d b l (some mm) d' b' l') {τ : Trace G} (hτ : d.traces[c]? = some τ)
    (hlive : τ.live = true) (hst : τ.Stores) (hread : d.read k (k.host τ.party) τ.new = none) (hmm : 1 < mm.length) :
    d'.traces = d.traces.set c (traceHeard X τ cm pr) ∧ d'.disk = (τ.party, ⟨τ.new, (traceHeard X τ cm pr).digest,
      (traceHeard X τ cm pr).r.rho, (traceHeard X τ cm pr).r.t, (traceHeard X τ cm pr).r.name⟩) :: d.disk := by
  obtain ⟨-, -, -, -, -, -, -, hm⟩ := hrp
  simp only [hτ] at hm
  rw [if_neg (by simp [hlive]), if_neg (fun hh => hh.2 hread)] at hm
  obtain ⟨htr, q0, y0, l2, -, hcase⟩ := hm
  refine ⟨htr, ?_⟩
  rcases y0 with _ | m'
  · exact absurd hcase.1 (by simp)
  · obtain ⟨e, -, hdk⟩ := hcase
    obtain rfl := Option.some_inj.mp e
    rw [hdk, if_pos ⟨hst, hmm⟩]
    rfl

theorem TraceOf.stores {τ : Trace G} {rn : RunOf G} (h : TraceOf τ rn) (hSt : rn.Stores) : τ.Stores := by
  obtain ⟨-, -, -, hnot5, -, -⟩ := h
  obtain ⟨hk, hf⟩ := hSt
  obtain ⟨-, hn1, -, hmk, hjn⟩ := hnot5 (by omega)
  rw [reply_wire_k14 hk] at hn1
  refine ⟨hjn.2 hk, ?_⟩
  unfold storesAt at hf
  rcases hk with e | e <;> simp [hmk, e] at hf ⊢ <;> omega

theorem TraceOf.heard {τ : Trace G} {rn : RunOf G} (h : TraceOf τ rn) (hk : rn.kind = 1 ∨ rn.kind = 4) (cm pr : Bytes) :
    (traceHeard X τ cm pr).digest = (rn.heard X cm pr).transcript ∧ (traceHeard X τ cm pr).r.rho = (rn.heard X cm pr).rho ∧
      (traceHeard X τ cm pr).r.t = (rn.heard X cm pr).t ∧ (traceHeard X τ cm pr).r.name = rn.origin := by
  obtain ⟨-, hseat, -, hnot5, h14, -⟩ := h
  have hk5 : rn.kind ≠ 5 := by omega
  obtain ⟨hpa, hn1, hdg, hmk, -⟩ := hnot5 hk5
  rw [reply_wire_k14 hk] at hn1
  obtain ⟨-, hrho, hT, hname⟩ := h14 hk
  obtain ⟨-, -, -, hHr, hHT⟩ := heard_heard (X := X) (c := cm) (p := pr) hk5
  have hfit : τ.fitted cm pr = fittedOf rn cm pr := by
    unfold fittedOf Trace.fitted
    rw [hseat, show τ.n = rn.round - 1 by omega]
  have hd : (rn.heard X cm pr).transcript = List.ofFn (X.hashOf "view" [if rn.round = 1 then
      List.ofFn (X.hashOf "rid" (rn.parts ++ pieces (.replicate (cm.length / 64) 64) cm)) else rn.transcript, cm]) := by
    unfold RunOf.heard RunOf.keyed
    rw [if_neg hk5]
    dsimp only
    split_ifs <;> rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hd]
    show hashAtX X "view" _ = _
    simp only [hashAtX, Tables.hashOf]
    by_cases hz : τ.n = 0
    · rw [if_pos hz, if_pos (by omega), hpa]
    · rw [if_neg hz, if_neg (by omega), hdg]
  · rw [hHr]
    show (if τ.makes ∧ τ.n = 24 then _ else if τ.makes ∧ τ.n = 26 then _ else τ.r).rho = _
    by_cases e25 : rn.kind = 1 ∧ rn.round = 25
    · have : τ.makes ∧ τ.n = 24 := ⟨by rw [hmk]; simp [e25.1], by omega⟩
      simp only [if_pos this, if_pos e25, hfit]
    · have : ¬ (τ.makes ∧ τ.n = 24) := by
        rintro ⟨a, b⟩; apply e25; refine ⟨?_, by omega⟩; rw [hmk] at a; simpa using a
      simp only [if_neg this, if_neg e25]
      split_ifs <;> exact hrho
  · rw [hHT]
    show (if τ.makes ∧ τ.n = 24 then _ else if τ.makes ∧ τ.n = 26 then _ else τ.r).t = _
    by_cases e27 : rn.kind = 1 ∧ rn.round = 27
    · have h24 : ¬ (τ.makes ∧ τ.n = 24) := by omega
      have : τ.makes ∧ τ.n = 26 := ⟨by rw [hmk]; simp [e27.1], by omega⟩
      simp only [if_neg h24, if_pos this, if_pos e27, hfit, hseat]
    · have : ¬ (τ.makes ∧ τ.n = 26) := by
        rintro ⟨a, b⟩; apply e27; refine ⟨?_, by omega⟩; rw [hmk] at a; simpa using a
      simp only [if_neg this, if_neg e27]
      split_ifs <;> exact hT
  · show (if τ.makes ∧ τ.n = 24 then _ else if τ.makes ∧ τ.n = 26 then _ else τ.r).name = _
    split_ifs <;> exact hname
end

theorem heard_stores {X : Tables} {rn : RunOf G} {cm pr : Bytes} (h : (rn.heard X cm pr).Stores) :
    rn.Stores ∧ (rn.heard X cm pr).party = rn.party ∧ (rn.heard X cm pr).storedUnder = rn.storedUnder := by
  by_cases hk5 : rn.kind = 5
  · have e : rn.heard X cm pr = rn := by unfold RunOf.heard; rw [if_pos hk5]
    rw [e] at h ⊢; exact ⟨h, rfl, rfl⟩
  have hh : (rn.heard X cm pr).kind = rn.kind ∧ (rn.heard X cm pr).round = rn.round ∧ (rn.heard X cm pr).party = rn.party ∧
      (rn.heard X cm pr).committee = rn.committee ∧ (rn.heard X cm pr).new = rn.new := by
    unfold RunOf.heard RunOf.keyed
    rw [if_neg hk5]
    dsimp only
    split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨a, b, c, d, e⟩ := hh
  refine ⟨?_, c, by unfold RunOf.storedUnder; rw [a, d, e]⟩
  unfold RunOf.Stores at h ⊢
  rw [a, b] at h; exact h
theorem stores_heard {X : Tables} {rn : RunOf G} {cm pr : Bytes} (h : rn.Stores) : (rn.heard X cm pr).Stores := by
  obtain ⟨a, -, b, -⟩ := heard_heard (X := X) (c := cm) (p := pr) (r := rn) (by have := h.1; omega)
  unfold RunOf.Stores at h ⊢
  rw [a, b]; exact h

section
variable {k : Kit G} {N : ℕ} {fin : α → St G → Dn G β} {out : β → Approvals.D G (Bool × Win)}
  {last : LayerOutput G β → State G → Box.X Bool} {pq : QParts B W} {r : Rest} {M : ℕ}
  {d : Drawn} {h : Party G} {y : Handle} {cm pr : Bytes} {n : ℕ}
  {f : Fault} {c m0 : ℕ} {w : World (partyQ (G := G) pq) (Tables.of k r d)} {t : Beside k N fin out last}
  {hist : List Point} {u : Fin 3 → Sixty} {q : SignerQ B W} {p : Proc G} {rn : RunOf G}
  {shown : Shown} {s' : St G} {d' : Hosts G} {b' : Lower k last} {pts : List Point} {ch : Chain (DutyQ B W)}
  {γ : Type} {P : Prg (γ × Here G)} {pp : Paused G γ}
  {R : Aeneas.Std.core.result.Result (DoneQ B) EndQ → Line → γ × Here G → Prop}
  {view : γ → Ending} {dL : Duty G} {tL : MoulinMajority.Task G} {ch0 : Chooser} {key : Bytes}
  (ha : ReplyAt k N fin out last pq r M d h y cm pr n f c m0 w t hist q p rn)
  (hfr : FrameAt k N fin out last pq (Tables.of k r d) h y cm pr n t u p rn ch (q.party.host.enter ⟨u, f, w.disk h, c⟩) c
    shown s' d' b' pts P pp R view dL tL ch0 key)
include hfr

theorem wait_sends (hkL : tL.slots = 0) (hs : q.party.host.sound = true) {m k' l'}
    (he : next (Tables.of k r d) (pp.prog (some (cm, pr, n))) (stepLine (q.party.host.enter ⟨u, f, w.disk h, c⟩)) = .wait m k' l')
    (hSt : (rn.heard (Tables.of k r d) cm pr).Stores) :
    (replyMove k (Tables.of k r d) ch0 rn cm pr t u p.hedge (upTo 3 c)).1 = some (m.getD []) ∧ 1 < (m.getD []).length := by
  have hA := hfr.agree
  rw [he] at hA
  exact ⟨hA.1, wait_long (RoundPlanAll.k0 hkL hfr.plan) (h1 := q.party.host.enter ⟨u, f, w.disk h, c⟩) hs he (heard_stores hSt).1⟩

include ha
theorem disk_sends (hs : q.party.host.sound = true) {l'}
    (he : next (Tables.of k r d) (pp.prog (some (cm, pr, n))) (stepLine (q.party.host.enter ⟨u, f, w.disk h, c⟩)) =
      .done (.error .disk) l') (hn : ¬ (q.party.host.enter ⟨u, f, w.disk h, c⟩).Refuses rn.storedUnder) :
    rn.Stores ∧ ∃ mm, (replyMove k (Tables.of k r d) ch0 rn cm pr t u p.hedge (upTo 3 c)).1 = some mm ∧ 1 < mm.length := by
  have hmem : (y.2, rn) ∈ p.runs := mem_of_lookup ha.hlk
  obtain ⟨hpt, -⟩ := (ha.ht.procs h).2 q p ha.hwq ha.hp
  have hseat : pp.H.l.party = rn.party := hfr.place.2.1
  have hhost : k.host rn.party = h := (ha.ht.hosted h p ha.hp).1 (y.2, rn) hmem
  have hH : HostIs k (q.party.host.enter ⟨u, f, w.disk h, c⟩) pp.H.l.party
      ((t.below.hedged p.hedge (upTo 3 c)).1.2.2, (t.below.hedged p.hedge (upTo 3 c)).2) ⟨List.ofFn u, 0⟩ := by
    refine hostIs_at_reply k q u f (w.disk h) c pp.H.l.party _ _ _ ?_ ?_
    · rw [hseat, hhost]; exact hpt.seeded.1
    · show (p.hedge, upTo 3 c) = (q.party.host.hedge, upTo 3 c); rw [hpt.seeded.2]
  have hH' : HostIs k { q.party.host.enter ⟨u, f, w.disk h, c⟩ with fault := fun _ => true } pp.H.l.party
      ((t.below.hedged p.hedge (upTo 3 c)).1.2.2, (t.below.hedged p.hedge (upTo 3 c)).2) ⟨List.ofFn u, 0⟩ := ⟨hH.seed, hH.hedge, hH.reads⟩
  have hkL : tL.slots = 0 := by
    rcases hfr.form with h0 | ⟨hk2, -⟩
    · exact h0
    · have := RoundPlanAll.turn hfr.plan cm pr n (q.party.host.enter ⟨u, f, w.disk h, c⟩) hs
      unfold TurnAll at this; dsimp only at this; rw [he] at this
      rcases this.1.1 with e | e <;> omega
  have hk0 : pp.H.l.task.slots = 0 := hfr.place.1 ▸ hkL
  exact disk_long (RoundPlanAll.k0 hkL hfr.plan) (h1 := q.party.host.enter ⟨u, f, w.disk h, c⟩) hs he hn
    (Joined.reply k (Tables.of k r d) (fun i _ p => ch0 i p) ⟨rfl⟩ hfr.joined ha.ht.coreBare cm pr n
      { q.party.host.enter ⟨u, f, w.disk h, c⟩ with fault := fun _ => true } ⟨List.ofFn u, 0⟩ hH' (by simp) ha.hpass.2 none hk0)

theorem store_duty {mm : Bytes} (hg : (replyMove k (Tables.of k r d) ch0 rn cm pr t u p.hedge (upTo 3 c)).1 = some mm)
    (hmm : 1 < mm.length) {τ : Trace G} (hτ : t.held.traces[rn.c]? = some τ) (hTO : TraceOf τ rn)
    (hSt : (rn.heard (Tables.of k r d) cm pr).Stores) (hlack : w.disk h (digOf rn.storedUnder) = none)
    {key0 : KeyInfo} {share0 : Vals} {H0 : Here G}
    (hrh0 : (storedAt (Tables.of k r d) dL key0 share0 H0).rh = (rn.heard (Tables.of k r d) cm pr).storedUnder)
    {r0 : Saved} (hroster : r0.committee = dL.committee) (hcalled : r0.called = (rn.heard (Tables.of k r d) cm pr).transcript)
    (hrho : r0.rho = (rn.heard (Tables.of k r d) cm pr).rho) (hT : r0.t = (rn.heard (Tables.of k r d) cm pr).t)
    (horigin : r0.origin = rn.origin) :
    d'.disk = ((rn.heard (Tables.of k r d) cm pr).party, r0.clear.report (Tables.of k r d)) :: t.held.disk ∧
      d'.traces.length = t.held.traces.length ∧ (∀ c', c' ≠ rn.c → d'.traces[c']? = t.held.traces[c']?) ∧
      d'.traces[rn.c]? = some (traceHeard (Tables.of k r d) τ cm pr) := by
  obtain ⟨hS, hseat, hhome⟩ := heard_stores hSt
  have hmem : (y.2, rn) ∈ p.runs := mem_of_lookup ha.hlk
  have hnew : τ.new = rn.storedUnder := (hTO.2.2.2.2.1 hS.1).1
  have hread : t.held.read k (k.host τ.party) τ.new = none := by
    by_contra hr
    rw [hTO.2.1, (ha.ht.hosted h p ha.hp).1 (y.2, rn) hmem, hnew] at hr
    have hhas := (has_iff_disk k (ha.ht.disks h) rn.storedUnder (ha.ht.homes h p ha.hp (y.2, rn) hmem hS.1)).1
      ((read_iff_has k (ha.ht.disks h) rn.storedUnder).1 hr)
    rw [show Rust.fix 64 rn.storedUnder = digOf rn.storedUnder from rfl, hlack] at hhas
    cases hhas
  obtain ⟨l2, hrp⟩ := hfr.respond
  rw [hg] at hrp
  obtain ⟨htr, hdk⟩ := respond_store hrp hτ hTO.1 (hTO.stores hS) hread hmm
  obtain ⟨e1, e2, e3, e4⟩ := hTO.heard (X := Tables.of k r d) hS.1 cm pr
  have hc : rn.c < t.held.traces.length := (List.getElem?_eq_some_iff.1 hτ).1
  refine ⟨?_, by rw [htr, List.length_set], fun c' hne => by rw [htr, List.getElem?_set_ne (Ne.symm hne)],
    by rw [htr, List.getElem?_set_self hc]⟩
  rw [hdk, e1, e2, e3, e4, hnew, hTO.2.1, hseat, ← hhome, ← hrh0, ← hcalled, ← hrho, ← hT, ← horigin]
  show _ = (rn.party, (⟨(Tables.of k r d).hashed "cohort" [r0.committee], r0.called, r0.rho, r0.t, r0.origin⟩ : Report)) :: _
  rw [hroster]
  rfl
end
end Refine.MoulinMajorityFull
