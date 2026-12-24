import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyChain
import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyEnds
import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyTie
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type}
variable (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → D G (Bool × Win))
  (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (pq : QParts B W) (r : Rest) (M : ℕ)

def SignerQ.unwaited (q : SignerQ B W) (box : Box) (n0 : ℕ) : SignerQ B W :=
  { q.entered box with party := { (q.entered box).party with waiting := update (q.entered box).party.waiting n0 none } }

theorem ready_dropped {d : Drawn} {h : Party G} {y : Handle} {cm pr : Bytes} {n : ℕ}
    {f : Fault} {c m0 : ℕ} {w : World (partyQ (G := G) pq) (Tables.of k r d)} {t : Beside k N fin out last}
    {hist : List Point} {u : Fin 3 → Sixty} {q : SignerQ B W} {p : Proc G} {rn : RunOf G}
    (ha : ReplyAt k N fin out last pq r M d h y cm pr n f c m0 w t hist q p rn)
    {shown : Shown} {s' : St G} {d' : Hosts G} {b' : Lower k last} {pts : List Point}
    (hstop : ¬ Stop (Tables.of k r d) (.ask h (.step y cm pr n) f c) u hist pts)
    {o : ℕ} {ch : Chain (DutyQ B W)} (hwq' : q.party.waiting y.2 = some (o, n, ch))
    {γ : Type} {P : Prg (γ × Here G)} {pp : Paused G γ}
    {R : Aeneas.Std.core.result.Result (DoneQ B) EndQ → Line → γ × Here G → Prop}
    {view : γ → Ending} {dL : Duty G} {tL : MoulinMajority.Task G} {ch0 : Chooser} {key : Bytes}
    (hfr : FrameAt k N fin out last pq (Tables.of k r d) h y cm pr n t u p rn ch (q.party.host.enter ⟨u, f, w.disk h, c⟩) c
      shown s' d' b' pts P pp R view dL tL ch0 key)
    (hnor : (Beside.below ((s', d', unfeed b') : Beside k N fin out last)).1.2.2.2.stored = t.below.1.2.2.2.stored ∧
      (Beside.below ((s', d', unfeed b') : Beside k N fin out last)).1.1.stored = t.below.1.1.stored)
    (hnst : ∀ τ, t.held.traces[rn.c]? = some τ → ¬ τ.Stores) :
    Tied k N fin out last (Tables.of k r d) pq (m0 + 1) (hist ++ pts)
      (w.take h (.step y cm pr n) (.ok (.sent none, q.unwaited ⟨u, f, w.disk h, c⟩ y.2))).2
      ((t.st.put h { p with calls := p.calls + 1, runs := drop' p.runs y.2 }, d', unfeed b') : Beside k N fin out last) := by
  have ht := ha.ht
  obtain ⟨hpt, hcalls, hkg1, hkg2, hfiles⟩ := (ht.procs h).2 q p ha.hwq ha.hp
  have hmem : (y.2, rn) ∈ p.runs := mem_of_lookup ha.hlk
  have hbelow : Beside.below ((t.st.put h { p with calls := p.calls + 1, runs := drop' p.runs y.2 }, d', unfeed b') :
      Beside k N fin out last) =
      joined (wireAt k (Tables.of k r d) (fun i _ p => ch0 i p) (.reply rn.c cm pr) (t.below.hedged p.hedge (upTo 3 c)).1.1
        ((t.below.hedged p.hedge (upTo 3 c)).1.2.2, (t.below.hedged p.hedge (upTo 3 c)).2) ⟨List.ofFn u, 0⟩).2.1 := by
    rw [hfr.below]; rfl
  obtain ⟨hshare, hstate, hmet, hwl, hwrecs, hbt⟩ := replyMove_frame ht hbelow hnor
  obtain ⟨hlb, hl1, hl2⟩ := ht.linksOnce
  have hyc : ∀ b rd, p.ready.lookup b = some rd → rd.c ≠ rn.c := fun b rd hrd hc =>
    hl2 h p h p ha.hp ha.hp (y.2, rn) hmem b rd hrd hc.symm
  obtain ⟨l2, hrp⟩ := hfr.respond
  obtain ⟨hd, hlen, hother⟩ := respond_fixed_ns k last hrp hnst
  have hA0 : Apart (t.below.hedged p.hedge (upTo 3 c)) := ht.apart
  have hN0 : NamesIn (t.below.hedged p.hedge (upTo 3 c)) := ht.runsIn
  obtain ⟨-, -, hF⟩ := wire_framed k (Tables.of k r d) (fun i _ p => ch0 i p) hA0 hN0 (.reply rn.c cm pr) ⟨List.ofFn u, 0⟩
  rw [← hbelow] at hF
  have hw' : ({ q.party with host := q.party.host.enter ⟨u, f, w.disk h, c⟩ } : PartyQ (DutyQ B W) B ApprovalsQ).waiting y.2 =
      some (o, n, ch) := hwq'
  have hD := procTied_dropRun (procTied_enter hpt ⟨u, f, w.disk h, c⟩ hfiles.symm ⟨rfl, rfl, rfl⟩ (p.calls + 1)) y.2 hw'
  have hin : ∀ e ∈ drop' p.runs y.2, e ∈ p.runs ∧ e.1 ≠ y.2 := fun e he => by
    simpa only [drop', List.mem_filter, decide_eq_true_eq] using he
  have hav : ∀ e ∈ drop' p.runs y.2, some rn.c ≠ some e.2.c := fun e he hc =>
    (hin e he).2 (congrArg Prod.fst (hl1 h p h p ha.hp ha.hp e (hin e he).1 _ hmem (Option.some_inj.mp hc).symm).2)
  have hltd : ∀ e ∈ drop' p.runs y.2, e.2.c < (t.below.hedged p.hedge (upTo 3 c)).1.1.links.length := fun e he => by
    show e.2.c < t.wires.links.length
    rw [ht.wire.links]; exact (hlb h p ha.hp).1 e (hin e he).1
  have hb := procTied_held hD hd.2.2.1 (fun e he hwe => by
    obtain ⟨τ, hτ, hT⟩ := hD.traced e he hwe
    refine ⟨τ, ?_, hT⟩
    rw [hother e.2.c (fun h0 => hav e he (by rw [h0]))]; exact hτ)
  have hPT := procTied_congr (rf_procTied_framed hF hN0 hstate.1 (procTied_hedged hb p.hedge (upTo 3 c)) hav hltd)
    (s' := t.st.put h { p with calls := p.calls + 1, runs := drop' p.runs y.2 }) ⟨rfl, rfl, rfl⟩
  have hRT := readyTied_moved hF hN0 (fun b rd hb h0 => hyc b rd hb (Option.some_inj.mp h0).symm)
    (readyTied_hedged (readyTied_traces_at (ht.ready h q p ha.hwq ha.hp) (fun b rd hb => hother rd.c (hyc b rd hb))) p.hedge (upTo 3 c))
  have hAP := (approvedTied_dropRun (approvedTied_enter (ht.approvals h q p ha.hwq ha.hp) ⟨u, f, w.disk h, c⟩ (p.calls + 1))
    y.2).mono (fun z hz => List.mem_append_left pts hz) hd.2.2.2.1
  have hgood : ∀ z ∈ hist ++ pts, ¬ Bad (Tables.of k r d) z := by
    intro z hz hb
    rcases List.mem_append.1 hz with hz | hz
    · exact ht.good z hz hb
    · exact hstop ⟨rfl, Or.inr (Or.inl ⟨z, hz, hb⟩)⟩
  have hback : ∀ x, ((q.unwaited ⟨u, f, w.disk h, c⟩ y.2).party.waiting x).isSome → (q.party.waiting x).isSome := fun x hx => by
    by_cases e : x = y.2
    · rw [e, hwq']; rfl
    · rw [← update_of_ne e none q.party.waiting]; exact hx
  have hbd : (q.unwaited ⟨u, f, w.disk h, c⟩ y.2).party.Bounded := by
    obtain ⟨a, b, c', e⟩ := ht.bounded h q ha.hwq
    exact ⟨a, fun x hx => b x (hback x hx), c', e⟩
  exact tied_reply (p' := { p with calls := p.calls + 1, runs := drop' p.runs y.2 }) (q' := q.unwaited ⟨u, f, w.disk h, c⟩ y.2)
    rfl ht (fun z hz => List.mem_append_left _ hz) hgood ha.hwq ha.hp rfl rfl
    ⟨by show q.keyGens ≤ m0 + 1; omega, by show q.party.keyGens ≤ m0 + 1; omega⟩ (ht.takes h q ha.hwq) hbd rfl rfl rfl rfl
    (fun _ h => h) (fun e he => Or.inl (hin e he).1) (fun b rd hb => hb)
    ⟨(y.2, rn), hmem, rfl⟩ rfl hbelow hshare hstate hmet hwl hwrecs hbt hd hlen hother hPT hRT hAP
    (by intro y0 v0 hv0; cases hv0) (Or.inl (by intro rb hb; cases hb))
    (fun e he hc => absurd (congrArg some hc.symm) (hav e he)) (fun e _ _ hw => hback e.1 hw)
    (fun L e he => by simp only [Ledger.step, he])
end Refine.MoulinMajorityFull
