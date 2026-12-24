import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyChainDoneReadyDrop
import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyChainDoneReadyRec
import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyChainDoneReadyTie
import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyPackedDone
import Refine.MoulinMajorityFull.Proof.JoinShort
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type}
variable (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → D G (Bool × Win))
  (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (pq : QParts B W) (r : Rest) (M : ℕ)

theorem respond_trace_kept {X : Tables} {c : ℕ} {cm pr : Bytes} {d d' : Hosts G} {b b' : Lower k last} {l l' : List Point}
    {y : Option Bytes} (hrp : RespondPost k last X c cm pr d b l y d' b' l') {τ : Trace G} (hτ : d.traces[c]? = some τ)
    (hl : τ.live = true) (hns : ¬ τ.Stores) (hm : τ.makes = false) :
    ∃ τ' ∈ d'.traces[c]?, τ'.live = true ∧ τ'.joins = τ.joins ∧ τ'.party = τ.party ∧ τ'.r = τ.r := by
  obtain ⟨-, -, -, -, -, -, -, h⟩ := hrp
  rw [hτ] at h
  simp only [hl, not_true_eq_false, if_false, hns, false_and, hm, Bool.false_eq_true] at h
  have hc : c < d.traces.length := (List.getElem?_eq_some_iff.1 hτ).1
  rw [h.1, List.getElem?_set_self hc]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩

theorem reply_done_ready (hG : G.Ok) (hk : k.Ok) (hw64 : System.Platform.numBits = 64) (hpq : pq.Sound) (hR : Reach k M)
    {d : Drawn} {h : Party G} {y : Handle} {cm pr : Bytes} {n : ℕ}
    {f : Fault} {c m0 : ℕ} {w : World (partyQ (G := G) pq) (Tables.of k r d)} {t : Beside k N fin out last}
    {hist : List Point} {u : Fin 3 → Sixty} {q : SignerQ B W} {p : Proc G} {rn : RunOf G}
    (ha : ReplyAt k N fin out last pq r M d h y cm pr n f c m0 w t hist q p rn)
    (hns : ¬ ((rn.kind = 1 ∨ rn.kind = 4) ∧ n = storesAt rn.kind ∧
      (f.taken = true ∨ ¬ f.writes = true ∨ (t.st.put h { p with calls := p.calls + 1 }).Has h rn.storedUnder)))
    {shown : Shown} {s' : St G} {d' : Hosts G} {b' : Lower k last} {pts : List Point}
    (hfw : Forwarded N fin out k last (Tables.of k r d) t u h y cm pr n f c p rn shown s' d' b' pts)
    (hstop : ¬ Stop (Tables.of k r d) (.ask h (.step y cm pr n) f c) u hist pts)
    {o : ℕ} {ch : Chain (DutyQ B W)} (hwq' : q.party.waiting y.2 = some (o, n, ch))
    {γ : Type} {P : Prg (γ × Here G)} {pp : Paused G γ}
    {R : Aeneas.Std.core.result.Result (DoneQ B) EndQ → Line → γ × Here G → Prop}
    {view : γ → Ending} {dL : Duty G} {tL : MoulinMajority.Task G} {ch0 : Chooser} {key : Bytes}
    (hfr : FrameAt k N fin out last pq (Tables.of k r d) h y cm pr n t u p rn ch (q.party.host.enter ⟨u, f, w.disk h, c⟩) c
      shown s' d' b' pts P pp R view dL tL ch0 key)
    {v : γ} {H' : Here G} {l' : Line}
    (he : next (Tables.of k r d) (pp.prog (some (cm, pr, n))) (stepLine (q.party.host.enter ⟨u, f, w.disk h, c⟩)) = .done (.ok (v, H')) l')
    (hview : ViewOf pq (Tables.of k r d) rn R view)
    (hmax : n < Aeneas.Std.Usize.max)
    {rb : B} (hRo : R (.Ok (.batch rb)) l' (v, H'))
    (hstep : ch.step (pq.run (Tables.of k r d)) (q.party.host.enter ⟨u, f, w.disk h, c⟩) (some (cm, pr, n)) =
      .ok (.done (.batch rb), { ch with tape := ch.tape ++ .got (cm, pr, n) :: l'.made, left := l'.left }, q.party.host.enter ⟨u, f, w.disk h, c⟩)) :
    ReplyGoal k N fin out last pq r d h y cm pr n f c m0 w hist u q shown pts (s', d', unfeed b') := by
  have ht := ha.ht
  have hside := ha.side
  have hS := hfr.settles
  rw [he] at hS
  obtain ⟨hhost, hcase⟩ := hS
  obtain ⟨pool, keep, hvw, hras, hrid, hrec, dR, hris⟩ := hview (.batch rb) l' (v, H') hRo
  have hvw' : view v = .ready pool keep := hvw
  rw [hvw'] at hcase
  obtain ⟨hk2', hrid', hbound, hss, hRt, hRs, hRold, hRn, hRk⟩ := hcase
  obtain ⟨-, hhc, hparts, hkind, hseat⟩ := heard_same (Tables.of k r d) rn cm pr
  have hk2 : rn.kind = 2 := hkind ▸ hk2'
  rw [hhc, hparts, hseat] at hss
  obtain ⟨hsl', hw', hpa'⟩ := heard_pack (Tables.of k r d) rn cm pr
  rw [hsl', hw', hpa'] at hss
  rw [hseat] at hRs hRold
  have hfit := reply_fits hfr.short hfr.noSpent hfr.at' hfr.meets1 hfr.good1 hstep
  obtain ⟨hpt, hcalls, hkg1, hkg2, hfiles⟩ := (ht.procs h).2 q p ha.hwq ha.hp
  have hn' : y.1 = q.number := ha.hlive.2.trans hpt.number.symm
  have hs : q.party.host.sound = true := by
    have h1 := hpt.mem.dead
    cases e : q.party.host.sound with
    | true => rfl
    | false => rw [ha.hlive.1, e] at h1; exact absurd h1 (by decide)
  have hcall := q_call_settled pq (Tables.of k r d) y cm pr n ⟨u, f, w.disk h, c⟩ q ha.hqc hn' hs hwq' hmax hstep hfit hs
  have hmem : (y.2, rn) ∈ p.runs := mem_of_lookup ha.hlk
  have hF := Joined.stores k (Tables.of k r d) (fun i _ p => ch0 i p) hfr.joined ht.coreBare cm pr n
    (q.party.host.enter ⟨u, f, w.disk h, c⟩) ⟨List.ofFn u, 0⟩ none
  rw [show (⟨[], some (q.party.host.enter ⟨u, f, w.disk h, c⟩), [], none, none, false⟩ : Line) =
    stepLine (q.party.host.enter ⟨u, f, w.disk h, c⟩) from rfl, he] at hF
  have hbelow : ∀ s₁ : St G, Beside.below ((s₁, d', unfeed b') : Beside k N fin out last) =
      joined (replyMove k (Tables.of k r d) ch0 rn cm pr t u p.hedge (upTo 3 c)).2.1 := fun s₁ => by rw [hfr.below]; rfl
  have hnor : ∀ s₁ : St G, (Beside.below ((s₁, d', unfeed b') : Beside k N fin out last)).1.2.2.2.stored = t.below.1.2.2.2.stored ∧
      (Beside.below ((s₁, d', unfeed b') : Beside k N fin out last)).1.1.stored = t.below.1.1.stored := fun s₁ => by
    rw [hbelow]; exact filed_none_of_done hF hhost
  have hA := hfr.agree
  rw [he] at hA
  have hE := hA.2 pool keep hvw'
  obtain ⟨l2, hrp⟩ := hfr.respond
  obtain ⟨τ0, hτ0, t1, t2, -, t4, -, t6⟩ := hpt.traced (y.2, rn) hmem (by simp [hwq'])
  obtain ⟨-, -, -, tm, tj⟩ := t4 (by show rn.kind ≠ 5; omega)
  have hj : τ0.joins = false := by
    cases e : τ0.joins
    · rfl
    · have : rn.kind = 1 ∨ rn.kind = 4 := tj.1 e
      omega
  have hns0 : ¬ τ0.Stores := fun hst => by have := hst.1; rw [hj] at this; exact absurd this (by decide)
  obtain ⟨τ1, hτ1, u1, u2, u3, u4⟩ := respond_trace_kept k last hrp hτ0 t1 hns0 (by rw [tm]; simp [hk2])
  have hkL : tL.slots = 0 := hRt ▸ endedL_k0 hE
  obtain ⟨hsp, S, tkey, K, hT, ⟨x0, hx0, x01, x02⟩⟩ := listedAll_ready hfr.listed hk2 hkL
  have hpk : (rn.parts.getD 1 [] = [4] ↔ rn.slots ≠ 0) ∧ (rn.slots ≠ 0 → rn.w = ((rn.parts.getD 6 []).getD 1 0).val) ∧
      (rn.slots ≠ 0 → ∀ x ∈ t.st.committees, x.2.2 = rn.parts.getD 3 [] → (rn.parts.getD 4 []).tail =
        ((((G.members x.1).filter fun i => (rn.parts.getD 4 []).tail.contains (.ofNat 256 (G.point i))).sort (· ≤ ·)).map
          fun i => (.ofNat 256 (G.point i) : Fin 256))) := by
    have rp := (hside.packs h p ha.hp).1 (y.2, rn) hmem
    refine ⟨rp.1 (Or.inl hk2), fun hs => congrArg Prod.snd (rp.2.2.2.2.2.2 hs).1, fun hs x hx hx3 => ?_⟩
    obtain ⟨-, -, x', hx', e3, hl⟩ := rp.2.2.2.2.2.2 hs
    obtain rfl : x = x' := ht.committees.inj x hx x' hx' (hx3.trans e3.symm)
    exact hl
  obtain ⟨d0, hd0, hdec⟩ := hside.log.batch h p ha.hp (y.2, rn) hmem (.inr (.inl hk2))
  obtain ⟨xs, hxs, s1, s2, s3, s4⟩ := hside.relay.batch h p ha.hp (y.2, rn) hmem hk2
  obtain ⟨l0, hl0, hsame, -⟩ := hfr.joined0.link
  obtain ⟨yw, hyw, w1, w2⟩ := hside.keyed rn.c l0 S tkey K hl0 (hsame.t.trans (hfr.place.1.trans hT))
    (by rw [hsame.party, hfr.place.2.1]; rw [hT] at hRold; exact hRold)
  obtain ⟨z, hz, z1, z2⟩ := ht.below.recs yw hyw
  obtain ⟨a', rec, hRec, ha', hcalled, hplace⟩ := rec_at_place ht hside.relay hxs (by rw [s1]; exact ha.hpass.1.1) hz
    (by rw [z1, w1, hsame.party, hfr.place.2.1]; exact s2.symm)
  rw [s1] at hRec hplace
  obtain ⟨hlb, hl1, hl2⟩ := ht.linksOnce
  have hT1 := ready_dropped k N fin out last pq r M ha hstop hwq' hfr (hnor _)
    (fun τ hτ => by obtain rfl : τ0 = τ := Option.some_inj.mp (hτ0.symm.trans hτ); exact hns0)
  rw [take_keep w h _ _ _ rfl (ht.fit h)] at hT1
  have hlg : ∀ q₁ : SignerQ B W, ({ w with
      proc := update w.proc h (some q₁)
      calls := update w.calls h (w.calls h + 1)
      log := ⟨h, (w.started h).1, (w.started h).2, .step y cm pr n, .sent none, w.disk h⟩ :: w.log } :
        World (partyQ pq) (Tables.of k r d)).ledger.runs = w.ledger.runs := fun q₁ => by
    rw [ledger_cons w _ _ rfl]; rfl
  have hT2 := tied_addReady (b0 := y.2) (rb0 := rb)
    (rd0 := ⟨rn.c, (rn.heard (Tables.of k r d) cm pr).sid, rn.parts.getD 5 [], rn.party, rn.parts, rn.slots, rn.w, rn.passed⟩)
    (q := q.unwaited ⟨u, f, w.disk h, c⟩ y.2) (p := { p with calls := p.calls + 1, runs := drop' p.runs y.2 }) (h := h)
    hT1 (update_self _ _ _) (update_self _ _ _) hs ((ht.bounded h q ha.hwq).2.1 y.2 (by simp [hwq']))
    (fun e he hw => by
      simp only [drop', List.mem_filter, decide_eq_true_eq] at he
      have hw' : q.party.waiting e.1 = none := (update_of_ne he.2 _ _).symm.trans hw
      exact ((hpt.closed e he.1 hw').2.1 y.2 o n ch hwq').1.symm)
    ⟨hrid'.symm.trans hrid.symm, hrec.symm, ⟨H', keep, pool, by rw [hbelow]; exact hE, hRs, hrid', hras,
      ⟨S, tkey, K, hRt.trans hT⟩, fun S' key' K' e' => (hRk S' key' K' (hRt.symm.trans e')).symm,
      by rw [hRs, hRt]; exact hRold, hbound, dR, hris⟩,
      τ1, hτ1, u1, u2.trans hj, u3.trans t2, by rw [u4]; exact t6 hk2⟩
    ((ht.hosted h p ha.hp).1 _ hmem) ((ht.honestParties h p ha.hp).1 _ hmem) ((hlb h p ha.hp).1 _ hmem)
    (fun h' p' hp' e he hc => by
      rcases procs_put hp' with ⟨rfl, rfl⟩ | ⟨hne, hp0⟩
      · simp only [drop', List.mem_filter, decide_eq_true_eq] at he
        exact he.2 (congrArg Prod.fst (hl1 h' p h' p ha.hp ha.hp e he.1 _ hmem hc).2)
      · exact hne (hl1 h' p' h p hp0 ha.hp e he _ hmem hc).1)
    (fun h' p' hp' b rd hb hc => by
      rcases procs_put hp' with ⟨rfl, rfl⟩ | ⟨-, hp0⟩
      · exact hl2 h' p h' p ha.hp ha.hp _ hmem b rd hb hc.symm
      · exact hl2 h p h' p' ha.hp hp0 _ hmem b rd hb hc.symm)
    ⟨d0, by rw [hlg]; exact hd0, hdec, fun d1 h1 => by rw [hlg] at h1; exact hside.log.once _ _ _ _ _ h1 hd0, rfl, by
      obtain ⟨v0, hv0, v1, v2⟩ := hside.relay.homes xs hxs
      exact ⟨v0, hv0, by rw [v1, s2], v2.trans s3⟩⟩
    (fun H kp pl hE' => by
      rw [hbelow] at hE'
      obtain ⟨e1, e2, rfl⟩ := endedL_one hE' hE
      rw [e1, e2, hRt]
      refine ⟨⟨d0, by rw [hlg]; exact hd0, partiesOf_listedAll hG ht hk2 hfr.listed hsp hdec hpk.1 hpk.2.1 hpk.2.2, a', rec, hRec, ha'.trans s3,
        hcalled.trans s4, z, ?_, by rw [z2, w2, hRk S tkey K hT]⟩, hRn, hfr.listed.congr rfl rfl rfl rfl (fun _ => Or.inl hk2)⟩
      show (Beside.below _).1.2.2.2.stored[_]? = _
      rw [(hnor _).1]; exact hplace)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hss
  have hcall' : SignerQ.call pq (Tables.of k r d) (.step y cm pr n) ⟨u, f, w.disk h, c⟩ q =
      .ok (.sent none, (q.unwaited ⟨u, f, w.disk h, c⟩ y.2).readied y.2 rb) := hcall
  unfold ReplyGoal
  rw [hcall']
  refine ⟨take_keep_fst _ _ _ _ _ rfl (ht.fit h), ?_⟩
  erw [take_keep w h _ _ ((q.unwaited ⟨u, f, w.disk h, c⟩ y.2).readied y.2 rb) rfl (ht.fit h)]
  rw [put_put']
  simp only [update_idem, Beside.st] at hT2
  erw [put_put'] at hT2
  exact hT2
end Refine.MoulinMajorityFull
