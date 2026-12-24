import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyChain
import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyChainDoneReportNamed
import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyEnds
import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyTie
import Refine.MoulinMajorityFull.Proof.JoinReport
import Refine.MoulinMajorityFull.Proof.JoinShort
import Refine.MoulinMajorityFull.Proof.PartyBoundsAll
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type}
variable (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → D G (Bool × Win))
  (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (pq : QParts B W) (r : Rest) (M : ℕ)

theorem reply_done_report (hG : G.Ok) (hk : k.Ok) (hw64 : System.Platform.numBits = 64) (hpq : pq.Sound) (hR : Reach k M)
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
    {rep : Bytes} (hRo : R (.Ok (.key rep)) l' (v, H'))
    (hstep : ch.step (pq.run (Tables.of k r d)) (q.party.host.enter ⟨u, f, w.disk h, c⟩) (some (cm, pr, n)) =
      .ok (.done (.key rep), { ch with tape := ch.tape ++ .got (cm, pr, n) :: l'.made, left := l'.left }, q.party.host.enter ⟨u, f, w.disk h, c⟩)) :
    ReplyGoal k N fin out last pq r d h y cm pr n f c m0 w hist u q shown pts (s', d', unfeed b') := by
  have ht := ha.ht
  have hS := hfr.settles
  rw [he] at hS
  obtain ⟨hhost, hcase⟩ := hS
  have hvw : view v = .report rep := hview _ l' (v, H') hRo
  rw [hvw] at hcase
  obtain ⟨hk14, hss⟩ := hcase
  rw [(heard_same (Tables.of k r d) rn cm pr).2.2.2.1] at hk14
  have hfit := reply_fits hfr.short hfr.noSpent hfr.at' hfr.meets1 hfr.good1 hstep
  obtain ⟨hpt0, hc0, hk1, hk2, hf0⟩ := (ht.procs h).2 q p ha.hwq ha.hp
  have hn' : y.1 = q.number := ha.hlive.2.trans hpt0.number.symm
  have hs : q.party.host.sound = true := by
    have h1 := hpt0.mem.dead
    cases e : q.party.host.sound with
    | true => rfl
    | false => rw [ha.hlive.1, e] at h1; exact absurd h1 (by decide)
  have hcall : SignerQ.call pq (Tables.of k r d) (.step y cm pr n) ⟨u, f, w.disk h, c⟩ q =
      .ok (if f.confirms then .report rep else .sent none, errQ q ⟨u, f, w.disk h, c⟩ y.2 o) := by
    rw [q_call_settled pq (Tables.of k r d) y cm pr n ⟨u, f, w.disk h, c⟩ q ha.hqc hn' hs hwq' hmax hstep hfit hs]
    show Aeneas.Std.Result.ok (SignerQ.stepShown (if f.confirms = true then .ok (.report rep) else .error .disk), _) = _
    split <;> rfl
  have hmem : (y.2, rn) ∈ p.runs := mem_of_lookup ha.hlk
  obtain ⟨rr, hrr, r1, r2, r3, -⟩ := hpt0.runs y.2 o n ch hwq'
  obtain rfl : rr = (y.2, rn) := eq_of_fst_nodup hpt0.nodup hrr hmem r1
  obtain ⟨hRep, hb⟩ : rn.Reports ∧ rep = (rn.heard (Tables.of k r d) cm pr).report.write := by
    obtain ⟨I, hI, hstepI⟩ := RoundPlanAll.k0 (hfr.form.resolve_right fun z => by omega) hfr.plan
    have hT := (hstepI rn pp.prog hI).2 cm pr n (q.party.host.enter ⟨u, f, w.disk h, c⟩) hs
    unfold Turn at hT
    simp only [he] at hT
    have := hT.2.2.2
    rw [hvw] at this
    exact this
  rw [heard_report hRep] at hb
  have hown : (rn.heard (Tables.of k r d) cm pr).owner = o := (heard_same _ rn cm pr).1.trans r2
  rw [hown, put_put'] at hss
  obtain ⟨hsh, rfl⟩ := Prod.mk.inj hss
  obtain rfl : shown = if f.confirms then .report rep else .sent none := hsh
  obtain ⟨hlb, hl1, hl2⟩ := ht.linksOnce
  have hone : ∀ e ∈ p.runs, e ≠ (y.2, rn) → e.2.c ≠ rn.c := fun e he hne hc =>
    hne (hl1 h p h p ha.hp ha.hp e he (y.2, rn) hmem hc).2
  have hyc : ∀ b rd, p.ready.lookup b = some rd → rd.c ≠ rn.c := fun b rd hrd hc =>
    hl2 h p h p ha.hp ha.hp (y.2, rn) hmem b rd hrd hc.symm
  have hlt : ∀ e ∈ p.runs, e.2.c < t.below.1.1.links.length := fun e he => by
    have := (hlb h p ha.hp).1 e he
    show e.2.c < t.wires.links.length
    rw [ht.wire.links]; exact this
  have hF0 := Joined.stores k (Tables.of k r d) (fun i _ p => ch0 i p) hfr.joined ht.coreBare cm pr n
    (q.party.host.enter ⟨u, f, w.disk h, c⟩) ⟨List.ofFn u, 0⟩ none
  rw [show (⟨[], some (q.party.host.enter ⟨u, f, w.disk h, c⟩), [], none, none, false⟩ : Line) =
    stepLine (q.party.host.enter ⟨u, f, w.disk h, c⟩) from rfl, he] at hF0
  have hnor := filed_none_of_done hF0 hhost
  have hbelow : Beside.below ((t.st.put h (({ p with calls := p.calls + 1 } : Proc G).dropOwner o), d', unfeed b') :
      Beside k N fin out last) = joined (wireAt k (Tables.of k r d) (fun i _ p => ch0 i p) (.reply rn.c cm pr)
        (t.below.hedged p.hedge (upTo 3 c)).1.1 ((t.below.hedged p.hedge (upTo 3 c)).1.2.2, (t.below.hedged p.hedge (upTo 3 c)).2) ⟨List.ofFn u, 0⟩).2.1 := by
    rw [hfr.below]; rfl
  obtain ⟨hshare, hstate, hmet, hwl, hwrecs, hbt⟩ := replyMove_frame ht hbelow (by rw [hbelow]; exact hnor)
  obtain ⟨l2, hrp⟩ := hfr.respond
  obtain ⟨τ0, hτ0, hTO⟩ := hpt0.traced (y.2, rn) hmem (by simp [hwq'])
  have hnst : ∀ τ, t.held.traces[rn.c]? = some τ → ¬ τ.Stores := by
    intro τ hτ hst
    have hτ0' : t.held.traces[rn.c]? = some τ0 := hτ0
    rw [hτ0'] at hτ
    obtain rfl := Option.some_inj.mp hτ
    obtain ⟨hk14, hfl⟩ := hRep
    obtain ⟨-, e1, -, e2, -⟩ := hTO.2.2.2.1 (by show rn.kind ≠ 5; omega)
    have e3 := hst.2
    have e1' : τ0.n + 1 = rn.round := e1.trans (RunOf.wire_of_not rn (fun z => by have := z.1; omega))
    have e2' : τ0.makes = decide (rn.kind = 1) := e2
    rw [e2'] at e3
    unfold storesAt at hfl
    rcases hk14 with u | u <;> simp [u] at e3 hfl <;> omega
  obtain ⟨hd, hlen, hother⟩ := respond_fixed_ns k last hrp hnst
  have hA0 : Apart (t.below.hedged p.hedge (upTo 3 c)) := ht.apart
  have hN0 : NamesIn (t.below.hedged p.hedge (upTo 3 c)) := ht.runsIn
  obtain ⟨-, -, hF⟩ := wire_framed k (Tables.of k r d) (fun i _ p => ch0 i p) hA0 hN0 (.reply rn.c cm pr) ⟨List.ofFn u, 0⟩
  rw [← hbelow] at hF
  obtain ⟨hpt, hready, happ⟩ := err_drop_carry k pq (hist' := hist ++ pts) (box := ⟨u, f, w.disk h, c⟩) (s' := t.st.put h (({ p with calls := p.calls + 1 } : Proc G).dropOwner o)) (d' := d')
    hpt0 (ht.ready h q p ha.hwq ha.hp) (ht.approvals h q p ha.hwq ha.hp) (fun z hz => List.mem_append_left _ hz)
    hf0.symm hwq' hmem r2 hone hyc hF hN0 hstate.1 hlt hd.2.2.1 hd.2.2.2.1 hother ⟨rfl, rfl, rfl⟩ le_rfl
  unfold ReplyGoal
  rw [hcall]
  refine ⟨take_keep_fst _ _ _ _ _ rfl (ht.fit h), ?_⟩
  have hgood : ∀ z ∈ hist ++ pts, ¬ Bad (Tables.of k r d) z := by
    intro z hz hb
    rcases List.mem_append.1 hz with hz | hz
    · exact ht.good z hz hb
    · exact hstop ⟨rfl, Or.inr (Or.inl ⟨z, hz, hb⟩)⟩
  have hfiles : (errQ q ⟨u, f, w.disk h, c⟩ y.2 o).party.host.files = w.disk h := by
    simp [errQ, PartyQ.dropSteps, Host.enter]
  have htk : (errQ q ⟨u, f, w.disk h, c⟩ y.2 o).Takes (Tables.of k r d) :=
    takes_call _ q pq _ _ (ht.takes h q ha.hwq) _ hcall
  have hbd : (errQ q ⟨u, f, w.disk h, c⟩ y.2 o).party.Bounded :=
    bounded_call pq _ _ _ q (ht.bounded h q ha.hwq) _ hcall
  have hrn : RunNamed t.below t.held rn := ht.named h q p ha.hwq ha.hp (y.2, rn) hmem (by simp [hwq'])
  have hreads : rn.report.Reads := by
    obtain ⟨key0, keys, -, -, hdk, -⟩ := hrn.2.2 hRep
    obtain ⟨a, r0, hr0, e0⟩ := ht.ledger.dutyRec _ _ hdk
    exact e0 ▸ rec_report_reads hr0
  have hnamed : ReportsNamed k (Beside.below ((t.st.put h (({ p with calls := p.calls + 1 } : Proc G).dropOwner o), d', unfeed b') :
      Beside k N fin out last)) d' (w.take h (.step y cm pr n) (.ok (.report rep, errQ q ⟨u, f, w.disk h, c⟩ y.2 o))).2 := by
    rw [take_keep w h _ _ _ hfiles (ht.fit h)]
    refine reportsNamed_report ht.reports hrn hRep hreads _ rfl (by rw [← hb]) ((ht.hosted h p ha.hp).1 (y.2, rn) hmem)
      (fun key0 hA => ?_) hwrecs hstate.2.2.2 hd.2.2.2.2.1
    rw [hbelow, ← hfr.place.2.1]
    exact Joined.reports k (Tables.of k r d) (fun i _ p => ch0 i p) hfr.joined cm pr ⟨List.ofFn u, 0⟩ hA n _ none he
  have hav : ∀ e ∈ (({ p with calls := p.calls + 1 } : Proc G).dropOwner o).runs, e.2.c ≠ rn.c := by
    intro e he hc
    simp only [Proc.dropOwner, List.mem_filter, decide_eq_true_eq] at he
    by_cases e0 : e = (y.2, rn)
    · subst e0; exact he.2.2 r2
    · exact hone e he.1 e0 hc
  have hwt : ∀ c0, ((errQ q ⟨u, f, w.disk h, c⟩ y.2 o).party.waiting c0).isSome → (q.party.waiting c0).isSome := by
    intro c0 hc
    by_contra hn
    rw [Option.not_isSome_iff_eq_none] at hn
    by_cases e0 : c0 = y.2
    · rw [e0, hwq'] at hn; cases hn
    · simp [errQ, PartyQ.dropSteps, Function.update_of_ne e0, hn] at hc
  exact tied_reply rfl ht (fun z hz => List.mem_append_left _ hz) hgood ha.hwq ha.hp hfiles rfl
    ⟨by show q.keyGens ≤ m0 + 1; omega, by show q.party.keyGens ≤ m0 + 1; omega⟩ htk hbd rfl rfl rfl rfl (fun _ h => h)
    (fun e he => Or.inl (by simp only [Proc.dropOwner, List.mem_filter] at he; exact he.1))
    (fun b rd hb => by
      simp only [Proc.dropOwner] at hb; rw [lookup_drop'] at hb; split_ifs at hb; exact hb)
    ⟨(y.2, rn), hmem, rfl⟩ rfl hbelow hshare hstate hmet hwl hwrecs hbt hd hlen hother hpt hready happ
    (fun _ _ e => by split at e <;> cases e) (by split; exacts [Or.inr hnamed, Or.inl nofun])
    (fun e he hc => absurd hc (hav e he)) (fun e _ _ => hwt e.1) (fun L e he => by simp only [Ledger.step, he])
end Refine.MoulinMajorityFull
