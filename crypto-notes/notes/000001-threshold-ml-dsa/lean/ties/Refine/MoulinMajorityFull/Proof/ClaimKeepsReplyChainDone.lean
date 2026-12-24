import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyChainDoneReady
import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyChainDoneReport
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type}
variable (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → D G (Bool × Win))
  (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (pq : QParts B W) (r : Rest) (M : ℕ)

theorem dropSteps_waiting_isSome (m : PartyQ (DutyQ B W) B ApprovalsQ) (n0 o c : ℕ)
    (h : ((({ m with waiting := Function.update m.waiting n0 none } : PartyQ (DutyQ B W) B ApprovalsQ).dropSteps o).waiting c).isSome) :
    (m.waiting c).isSome := by
  cases hc : m.waiting c with
  | some _ => rfl
  | none =>
    exfalso
    simp only [PartyQ.dropSteps] at h
    by_cases e : c = n0
    · subst e; simp at h
    · simp [Function.update_of_ne e, hc] at h

theorem reshared_kind3 {X : Tables} {rn : RunOf G} {cm pr : Bytes} {rs : List (ℕ × Bytes × Bytes)} {tL : MoulinMajority.Task G}
    (hl : rn.ListedAll rs tL) (hkeeps : tL.slots ≠ 0 → rn.party ∈ tL.signers)
    (h : (rn.heard X cm pr).kind = 3 ∨ (rn.heard X cm pr).kind = 2 ∧ (rn.heard X cm pr).slots ≠ 0 ∧
      (rn.heard X cm pr).passed = false ∧ (rn.heard X cm pr).round + 1 = packedPassAt ∧ (rn.heard X cm pr).party ∉ tL.signers) :
    rn.kind = 3 := by
  obtain ⟨-, -, -, hkind, hseat⟩ := heard_same X rn cm pr
  obtain ⟨hsl, -, hpa⟩ := heard_pack X rn cm pr
  rw [hkind, hseat, hsl, hpa] at h
  rcases h with e | ⟨hk2, hs, hp, -, hn⟩
  · exact e
  · refine absurd (hkeeps ?_) hn
    obtain ⟨S, key, K, e, -, -, hK⟩ := hl (Or.inl hk2)
    rw [hp, if_neg (by decide)] at e
    rw [if_neg hs] at hK
    rw [e, hK]; exact hs

theorem reply_done_of (hG : G.Ok) (hk : k.Ok) (hw64 : System.Platform.numBits = 64) (hpq : pq.Sound) (hR : Reach k M)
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
    (hmax : n < Aeneas.Std.Usize.max) :
    ReplyGoal k N fin out last pq r d h y cm pr n f c m0 w hist u q shown pts (s', d', unfeed b') := by
  have hS := hfr.settles
  rw [he] at hS
  obtain ⟨hhost, hcase⟩ := hS
  have hQ := hfr.qstep
  rw [he] at hQ
  obtain ⟨o', hstep, hRo⟩ := hQ
  rw [hhost] at hstep
  simp only [Option.getD_some] at hstep
  have hfit := reply_fits hfr.short hfr.noSpent hfr.at' hfr.meets1 hfr.good1 hstep
  obtain ⟨hpt, hcalls, hkg1, hkg2, hfiles⟩ := (ha.ht.procs h).2 q p ha.hwq ha.hp
  have hn' : y.1 = q.number := ha.hlive.2.trans hpt.number.symm
  have hs : q.party.host.sound = true := by
    have h1 := hpt.mem.dead
    cases e : q.party.host.sound with
    | true => rfl
    | false => rw [ha.hlive.1, e] at h1; exact absurd h1 (by decide)
  have hcall := q_call_settled pq (Tables.of k r d) y cm pr n ⟨u, f, w.disk h, c⟩ q ha.hqc hn' hs hwq' hmax hstep hfit hs
  have hv := hview o' l' (v, H') hRo
  have hfM : ∀ m : PartyQ (DutyQ B W) B ApprovalsQ, m.host = q.party.host.enter ⟨u, f, w.disk h, c⟩ →
      ({ q.entered ⟨u, f, w.disk h, c⟩ with party := m } : SignerQ B W).party.host.files = w.disk h :=
    fun m hm => by rw [show ({ q.entered ⟨u, f, w.disk h, c⟩ with party := m } : SignerQ B W).party.host = m.host from rfl, hm]; rfl
  have hmem : (y.2, rn) ∈ p.runs := mem_of_lookup ha.hlk
  obtain ⟨rr, hrr, r1, r2, r3, -⟩ := hpt.runs y.2 o n ch hwq'
  obtain rfl : rr = (y.2, rn) := eq_of_fst_nodup hpt.nodup hrr hmem r1
  have hF := Joined.stores k (Tables.of k r d) (fun i _ p => ch0 i p) hfr.joined ha.ht.coreBare cm pr n
    (q.party.host.enter ⟨u, f, w.disk h, c⟩) ⟨List.ofFn u, 0⟩ none
  rw [show (⟨[], some (q.party.host.enter ⟨u, f, w.disk h, c⟩), [], none, none, false⟩ : Line) =
    stepLine (q.party.host.enter ⟨u, f, w.disk h, c⟩) from rfl, he] at hF
  have hnor := filed_none_of_done hF hhost
  have hbelow : Beside.below ((s', d', unfeed b') : Beside k N fin out last) =
      joined (wireAt k (Tables.of k r d) (fun i _ p => ch0 i p) (.reply rn.c cm pr) (t.below.hedged p.hedge (upTo 3 c)).1.1
        ((t.below.hedged p.hedge (upTo 3 c)).1.2.2, (t.below.hedged p.hedge (upTo 3 c)).2) ⟨List.ofFn u, 0⟩).2.1 := by
    rw [hfr.below]; rfl
  obtain ⟨hshare, hstate, hmet, hwl, hwrecs, hbt⟩ := replyMove_frame ha.ht hbelow (by rw [hbelow]; exact hnor)
  cases o' with
  | key rep =>
    exact reply_done_report k N fin out last pq r M hG hk hw64 hpq hR ha hns hfw hstop hwq' hfr he hview hmax hRo hstep
  | reshared l =>
    unfold ReplyGoal
    rw [hcall]
    have hvw : view v = .reshared l := hv
    rw [hvw] at hcase
    obtain ⟨hk3, hss⟩ := hcase
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hss
    refine ⟨(take_keep_fst _ _ _ _ _ (hfM _ rfl) (ha.ht.fit h)).trans rfl, ?_⟩
    have ht := ha.ht
    obtain ⟨hlb, hl1, hl2⟩ := ht.linksOnce
    have hone : ∀ e ∈ p.runs, e ≠ (y.2, rn) → e.2.c ≠ rn.c := fun e he hne hc =>
      hne (hl1 h p h p ha.hp ha.hp e he (y.2, rn) hmem hc).2
    have hyc : ∀ b rd, p.ready.lookup b = some rd → rd.c ≠ rn.c := fun b rd hrd hc =>
      hl2 h p h p ha.hp ha.hp (y.2, rn) hmem b rd hrd hc.symm
    have hlt : ∀ e ∈ p.runs, e.2.c < t.below.1.1.links.length := fun e he => by
      have := (hlb h p ha.hp).1 e he
      show e.2.c < t.wires.links.length
      rw [ht.wire.links]; exact this
    have hrk3 : rn.kind = 3 := reshared_kind3 hfr.listed hfr.keeps hk3
    obtain ⟨l2, hrp⟩ := hfr.respond
    obtain ⟨τ0, hτ0, hTO⟩ := hpt.traced (y.2, rn) hmem (by simp [hwq'])
    have hnst : ∀ τ, t.held.traces[rn.c]? = some τ → ¬ τ.Stores := by
      intro τ hτ hst
      have hτ0' : t.held.traces[rn.c]? = some τ0 := hτ0
      rw [hτ0'] at hτ
      obtain rfl := Option.some_inj.mp hτ
      have hj := (hTO.2.2.2.1 (by rw [show (y.2, rn).2.kind = rn.kind from rfl, hrk3]; decide)).2.2.2.2
      have h1 := hj.1 hst.1
      rw [show (y.2, rn).2.kind = rn.kind from rfl, hrk3] at h1
      rcases h1 with h1 | h1 <;> exact absurd h1 (by decide)
    obtain ⟨hd, hlen, hother⟩ := respond_fixed_ns k last hrp hnst
    have hA0 : Apart (t.below.hedged p.hedge (upTo 3 c)) := ht.apart
    have hN0 : NamesIn (t.below.hedged p.hedge (upTo 3 c)) := ht.runsIn
    obtain ⟨-, -, hF⟩ := wire_framed k (Tables.of k r d) (fun i _ p => ch0 i p) hA0 hN0 (.reply rn.c cm pr) ⟨List.ofFn u, 0⟩
    rw [← hbelow] at hF
    obtain ⟨hPT, hRT, hAP⟩ := err_drop_carry k pq (hist' := hist ++ pts) (box := ⟨u, f, w.disk h, c⟩)
      (s' := t.st.put h (({ p with calls := p.calls + 1 } : Proc G).dropOwner o)) (d' := d')
      hpt (ht.ready h q p ha.hwq ha.hp) (ht.approvals h q p ha.hwq ha.hp) (fun z hz => List.mem_append_left _ hz)
      hfiles.symm hwq' hmem r2 hone hyc hF hN0 hstate.1 hlt hd.2.2.1 hd.2.2.2.1 hother ⟨rfl, rfl, rfl⟩ le_rfl
    have hgood : ∀ z ∈ hist ++ pts, ¬ Bad (Tables.of k r d) z := by
      intro z hz hb
      rcases List.mem_append.1 hz with hz | hz
      · exact ht.good z hz hb
      · exact hstop ⟨rfl, Or.inr (Or.inl ⟨z, hz, hb⟩)⟩
    have htk := takes_call _ q pq _ _ (ht.takes h q ha.hwq) _ hcall
    have hbd := bounded_call pq _ _ _ q (ht.bounded h q ha.hwq) _ hcall
    have hown' : (rn.heard (Tables.of k r d) cm pr).owner = o := (heard_same (Tables.of k r d) rn cm pr).1.trans r2
    exact tied_reply (t' := (((t.st.put h { p with calls := p.calls + 1 }).put h
        (({ p with calls := p.calls + 1 } : Proc G).dropOwner (rn.heard (Tables.of k r d) cm pr).owner)), d', unfeed b'))
      (p' := (({ p with calls := p.calls + 1 } : Proc G).dropOwner o))
      (by rw [hown', put_put']) ht (fun z hz => List.mem_append_left _ hz) hgood ha.hwq ha.hp (hfM _ rfl) rfl
      ⟨by show q.keyGens ≤ m0 + 1; omega, by show q.party.keyGens ≤ m0 + 1; omega⟩ htk hbd rfl rfl rfl rfl (fun _ h => h)
      (fun e he => Or.inl (by simp only [Proc.dropOwner, List.mem_filter] at he; exact he.1))
      (fun b rd hb => by
        simp only [Proc.dropOwner] at hb; rw [lookup_drop'] at hb; split_ifs at hb; exact hb)
      ⟨(y.2, rn), hmem, rfl⟩ rfl hbelow hshare hstate hmet hwl hwrecs hbt hd hlen hother hPT hRT hAP
      (by intro y0 v0 hv0; cases hv0) (Or.inl (by intro rb hb; cases hb))
      (fun e he hc _ => by
        simp only [Proc.dropOwner, List.mem_filter, decide_eq_true_eq] at he
        obtain ⟨he, h1, h2⟩ := he
        exact absurd hc (hone e he (fun h0 => by subst h0; exact h2 r2)))
      (fun e he _ hw => dropSteps_waiting_isSome ({ q.party with host := q.party.host.enter ⟨u, f, w.disk h, c⟩ } :
        PartyQ (DutyQ B W) B ApprovalsQ) y.2 o e.1 hw)
      (fun L e he => by simp only [Ledger.step, he])
  | online l =>
    unfold ReplyGoal
    rw [hcall]
    have hvw : view v = .online l := hv
    rw [hvw] at hcase
    obtain ⟨hk5, hss⟩ := hcase
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hss
    refine ⟨(take_keep_fst _ _ _ _ _ (hfM _ rfl) (ha.ht.fit h)).trans ?_, ?_⟩
    · cases l <;> rfl
    · have ht := ha.ht
      obtain ⟨hlb, hl1, hl2⟩ := ht.linksOnce
      have hone : ∀ e ∈ p.runs, e ≠ (y.2, rn) → e.2.c ≠ rn.c := fun e he hne hc =>
        hne (hl1 h p h p ha.hp ha.hp e he (y.2, rn) hmem hc).2
      have hyc : ∀ b rd, p.ready.lookup b = some rd → rd.c ≠ rn.c := fun b rd hrd hc =>
        hl2 h p h p ha.hp ha.hp (y.2, rn) hmem b rd hrd hc.symm
      have hlt : ∀ e ∈ p.runs, e.2.c < t.below.1.1.links.length := fun e he => by
        have := (hlb h p ha.hp).1 e he
        show e.2.c < t.wires.links.length
        rw [ht.wire.links]; exact this
      have hrk5 : rn.kind = 5 := by rw [← (heard_same (Tables.of k r d) rn cm pr).2.2.2.1]; exact hk5
      obtain ⟨l2, hrp⟩ := hfr.respond
      obtain ⟨τ0, hτ0, hTO⟩ := hpt.traced (y.2, rn) hmem (by simp [hwq'])
      have hnst : ∀ τ, t.held.traces[rn.c]? = some τ → ¬ τ.Stores := by
        intro τ hτ hst
        have hτ0' : t.held.traces[rn.c]? = some τ0 := hτ0
        rw [hτ0'] at hτ
        obtain rfl := Option.some_inj.mp hτ
        have hj := hTO.2.2.1 hrk5
        have h1 := hst.1
        rw [hj] at h1
        exact absurd h1 (by decide)
      obtain ⟨hd, hlen, hother⟩ := respond_fixed_ns k last hrp hnst
      have hA0 : Apart (t.below.hedged p.hedge (upTo 3 c)) := ht.apart
      have hN0 : NamesIn (t.below.hedged p.hedge (upTo 3 c)) := ht.runsIn
      obtain ⟨-, -, hF⟩ := wire_framed k (Tables.of k r d) (fun i _ p => ch0 i p) hA0 hN0 (.reply rn.c cm pr) ⟨List.ofFn u, 0⟩
      rw [← hbelow] at hF
      have hbox : (⟨u, f, w.disk h, c⟩ : Box).disk = q.party.host.files := hfiles.symm
      have hw' : ({ q.party with host := q.party.host.enter ⟨u, f, w.disk h, c⟩ } : PartyQ (DutyQ B W) B ApprovalsQ).waiting y.2 =
          some (o, n, ch) := hwq'
      have hE := procTied_enter hpt ⟨u, f, w.disk h, c⟩ hbox ⟨rfl, rfl, rfl⟩ (p.calls + 1)
      have hD := procTied_dropRun hE y.2 hw'
      have hav : ∀ e ∈ ({ ({ p with calls := p.calls + 1 } : Proc G) with runs := drop' p.runs y.2 } : Proc G).runs,
          some rn.c ≠ some e.2.c := by
        intro e he hc
        simp only [drop', List.mem_filter, decide_eq_true_eq] at he
        exact hone e he.1 (fun h0 => he.2 (by rw [h0])) (Option.some_inj.mp hc).symm
      have hltd : ∀ e ∈ ({ ({ p with calls := p.calls + 1 } : Proc G) with runs := drop' p.runs y.2 } : Proc G).runs,
          e.2.c < (t.below.hedged p.hedge (upTo 3 c)).1.1.links.length := fun e he =>
        hlt e (by simp only [drop', List.mem_filter] at he; exact he.1)
      have hb := procTied_held hD hd.2.2.1 (fun e he hwe => by
        obtain ⟨τ, hτ, hT⟩ := hD.traced e he hwe
        refine ⟨τ, ?_, hT⟩
        rw [hother e.2.c (fun h0 => hav e he (by rw [h0]))]; exact hτ)
      have hPT := procTied_congr (rf_procTied_framed hF hN0 hstate.1 (procTied_hedged hb p.hedge (upTo 3 c)) hav hltd)
        (s' := t.st.put h ({ ({ p with calls := p.calls + 1 } : Proc G) with runs := drop' p.runs y.2 } : Proc G)) ⟨rfl, rfl, rfl⟩
      have hR0 := ht.ready h q p ha.hwq ha.hp
      have hRT :=
        readyTied_moved hF hN0 (fun b rd hb h0 => hyc b rd hb (Option.some_inj.mp h0).symm)
          (readyTied_hedged (readyTied_traces_at hR0 (fun b rd hb => hother rd.c (hyc b rd hb))) p.hedge (upTo 3 c))
      have hAP := (approvedTied_dropRun (approvedTied_enter (ht.approvals h q p ha.hwq ha.hp) ⟨u, f, w.disk h, c⟩ (p.calls + 1))
        y.2).mono (fun z hz => List.mem_append_left pts hz) hd.2.2.2.1
      have hgood : ∀ z ∈ hist ++ pts, ¬ Bad (Tables.of k r d) z := by
        intro z hz hb
        rcases List.mem_append.1 hz with hz | hz
        · exact ht.good z hz hb
        · exact hstop ⟨rfl, Or.inr (Or.inl ⟨z, hz, hb⟩)⟩
      have htk := takes_call _ q pq _ _ (ht.takes h q ha.hwq) _ hcall
      have hbd := bounded_call pq _ _ _ q (ht.bounded h q ha.hwq) _ hcall
      exact tied_reply (t' := (((t.st.put h { p with calls := p.calls + 1 }).put h
          ({ ({ p with calls := p.calls + 1 } : Proc G) with runs := drop' p.runs y.2 } : Proc G)), d', unfeed b'))
        (p' := ({ ({ p with calls := p.calls + 1 } : Proc G) with runs := drop' p.runs y.2 } : Proc G))
        (by rw [put_put']) ht (fun z hz => List.mem_append_left _ hz) hgood ha.hwq ha.hp (hfM _ rfl) rfl
        ⟨by show q.keyGens ≤ m0 + 1; omega, by show q.party.keyGens ≤ m0 + 1; omega⟩ htk hbd rfl rfl rfl rfl (fun _ h => h)
        (fun e he => Or.inl (by simp only [drop', List.mem_filter] at he; exact he.1))
        (fun b rd hb => hb)
        ⟨(y.2, rn), hmem, rfl⟩ rfl hbelow hshare hstate hmet hwl hwrecs hbt hd hlen hother hPT hRT hAP
        (by intro y0 v0 hv0; cases l <;> cases hv0) (Or.inl (by intro rb hb; cases l <;> cases hb))
        (fun e he hc _ => by
          simp only [drop', List.mem_filter, decide_eq_true_eq] at he
          exact absurd hc (hone e he.1 (fun h0 => he.2 (by rw [h0]))))
        (fun e he _ hw => by
          have hw' : ((Function.update q.party.waiting y.2 none) e.1).isSome := hw
          by_cases hn : e.1 = y.2
          · rw [hn, Function.update_self] at hw'; cases hw'
          · rwa [Function.update_of_ne hn] at hw')
        (fun L e he => by simp only [Ledger.step, he])
  | helped l =>
    unfold ReplyGoal
    rw [hcall]
    have hvw : view v = .reshared l := hv
    rw [hvw] at hcase
    obtain ⟨hk3, hss⟩ := hcase
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hss
    refine ⟨(take_keep_fst _ _ _ _ _ (hfM _ rfl) (ha.ht.fit h)).trans rfl, ?_⟩
    have ht := ha.ht
    obtain ⟨hlb, hl1, hl2⟩ := ht.linksOnce
    have hone : ∀ e ∈ p.runs, e ≠ (y.2, rn) → e.2.c ≠ rn.c := fun e he hne hc =>
      hne (hl1 h p h p ha.hp ha.hp e he (y.2, rn) hmem hc).2
    have hyc : ∀ b rd, p.ready.lookup b = some rd → rd.c ≠ rn.c := fun b rd hrd hc =>
      hl2 h p h p ha.hp ha.hp (y.2, rn) hmem b rd hrd hc.symm
    have hlt : ∀ e ∈ p.runs, e.2.c < t.below.1.1.links.length := fun e he => by
      have := (hlb h p ha.hp).1 e he
      show e.2.c < t.wires.links.length
      rw [ht.wire.links]; exact this
    have hrk3 : rn.kind = 3 := reshared_kind3 hfr.listed hfr.keeps hk3
    obtain ⟨l2, hrp⟩ := hfr.respond
    obtain ⟨τ0, hτ0, hTO⟩ := hpt.traced (y.2, rn) hmem (by simp [hwq'])
    have hnst : ∀ τ, t.held.traces[rn.c]? = some τ → ¬ τ.Stores := by
      intro τ hτ hst
      have hτ0' : t.held.traces[rn.c]? = some τ0 := hτ0
      rw [hτ0'] at hτ
      obtain rfl := Option.some_inj.mp hτ
      have hj := (hTO.2.2.2.1 (by rw [show (y.2, rn).2.kind = rn.kind from rfl, hrk3]; decide)).2.2.2.2
      have h1 := hj.1 hst.1
      rw [show (y.2, rn).2.kind = rn.kind from rfl, hrk3] at h1
      rcases h1 with h1 | h1 <;> exact absurd h1 (by decide)
    obtain ⟨hd, hlen, hother⟩ := respond_fixed_ns k last hrp hnst
    have hA0 : Apart (t.below.hedged p.hedge (upTo 3 c)) := ht.apart
    have hN0 : NamesIn (t.below.hedged p.hedge (upTo 3 c)) := ht.runsIn
    obtain ⟨-, -, hF⟩ := wire_framed k (Tables.of k r d) (fun i _ p => ch0 i p) hA0 hN0 (.reply rn.c cm pr) ⟨List.ofFn u, 0⟩
    rw [← hbelow] at hF
    obtain ⟨hPT, hRT, hAP⟩ := err_drop_carry k pq (hist' := hist ++ pts) (box := ⟨u, f, w.disk h, c⟩)
      (s' := t.st.put h (({ p with calls := p.calls + 1 } : Proc G).dropOwner o)) (d' := d')
      hpt (ht.ready h q p ha.hwq ha.hp) (ht.approvals h q p ha.hwq ha.hp) (fun z hz => List.mem_append_left _ hz)
      hfiles.symm hwq' hmem r2 hone hyc hF hN0 hstate.1 hlt hd.2.2.1 hd.2.2.2.1 hother ⟨rfl, rfl, rfl⟩ le_rfl
    have hgood : ∀ z ∈ hist ++ pts, ¬ Bad (Tables.of k r d) z := by
      intro z hz hb
      rcases List.mem_append.1 hz with hz | hz
      · exact ht.good z hz hb
      · exact hstop ⟨rfl, Or.inr (Or.inl ⟨z, hz, hb⟩)⟩
    have htk := takes_call _ q pq _ _ (ht.takes h q ha.hwq) _ hcall
    have hbd := bounded_call pq _ _ _ q (ht.bounded h q ha.hwq) _ hcall
    have hown' : (rn.heard (Tables.of k r d) cm pr).owner = o := (heard_same (Tables.of k r d) rn cm pr).1.trans r2
    exact tied_reply (t' := (((t.st.put h { p with calls := p.calls + 1 }).put h
        (({ p with calls := p.calls + 1 } : Proc G).dropOwner (rn.heard (Tables.of k r d) cm pr).owner)), d', unfeed b'))
      (p' := (({ p with calls := p.calls + 1 } : Proc G).dropOwner o))
      (by rw [hown', put_put']) ht (fun z hz => List.mem_append_left _ hz) hgood ha.hwq ha.hp (hfM _ rfl) rfl
      ⟨by show q.keyGens ≤ m0 + 1; omega, by show q.party.keyGens ≤ m0 + 1; omega⟩ htk hbd rfl rfl rfl rfl (fun _ h => h)
      (fun e he => Or.inl (by simp only [Proc.dropOwner, List.mem_filter] at he; exact he.1))
      (fun b rd hb => by
        simp only [Proc.dropOwner] at hb; rw [lookup_drop'] at hb; split_ifs at hb; exact hb)
      ⟨(y.2, rn), hmem, rfl⟩ rfl hbelow hshare hstate hmet hwl hwrecs hbt hd hlen hother hPT hRT hAP
      (by intro y0 v0 hv0; cases hv0) (Or.inl (by intro rb hb; cases hb))
      (fun e he hc _ => by
        simp only [Proc.dropOwner, List.mem_filter, decide_eq_true_eq] at he
        obtain ⟨he, h1, h2⟩ := he
        exact absurd hc (hone e he (fun h0 => by subst h0; exact h2 r2)))
      (fun e he _ hw => dropSteps_waiting_isSome ({ q.party with host := q.party.host.enter ⟨u, f, w.disk h, c⟩ } :
        PartyQ (DutyQ B W) B ApprovalsQ) y.2 o e.1 hw)
      (fun L e he => by simp only [Ledger.step, he])
  | batch rb =>
    exact reply_done_ready k N fin out last pq r M hG hk hw64 hpq hR ha hns hfw hstop hwq' hfr he hview hmax hRo hstep

theorem reply_done (hG : G.Ok) (hk : k.Ok) (hw64 : System.Platform.numBits = 64) (hpq : pq.Sound) (hR : Reach k M)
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
    (he : next (Tables.of k r d) (pp.prog (some (cm, pr, n))) (stepLine (q.party.host.enter ⟨u, f, w.disk h, c⟩)) = .done (.ok (v, H')) l') :
    ReplyGoal k N fin out last pq r d h y cm pr n f c m0 w hist u q shown pts (s', d', unfeed b') := by
  exact reply_done_of k N fin out last pq r M hG hk hw64 hpq hR ha hns hfw hstop hwq' hfr he hfr.viewOf hfr.hmax
end Refine.MoulinMajorityFull
