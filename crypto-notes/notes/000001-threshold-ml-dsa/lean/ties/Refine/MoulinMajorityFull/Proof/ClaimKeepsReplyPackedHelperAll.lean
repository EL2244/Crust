import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyPackedHelperDone
import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyPackedHelperErr
import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyPackedHelperWait
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type}
variable (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → D G (Bool × Win))
  (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (pq : QParts B W) (r : Rest) (M : ℕ)

theorem reply_chain_helper (hG : G.Ok) (hk : k.Ok) (hw64 : System.Platform.numBits = 64) (hpq : pq.Sound) (hR : Reach k M)
    {d : Drawn} {h : Party G} {y : Handle} {cm pr : Bytes} {n : ℕ}
    {f : Fault} {c m0 : ℕ} {w : World (partyQ (G := G) pq) (Tables.of k r d)} {t : Beside k N fin out last}
    {hist : List Point} {u : Fin 3 → Sixty} {q : SignerQ B W} {p : Proc G} {rn : RunOf G}
    (ha : ReplyAt k N fin out last pq r M d h y cm pr n f c m0 w t hist q p rn)
    (hns : ¬ ((rn.kind = 1 ∨ rn.kind = 4) ∧ n = storesAt rn.kind ∧
      (f.taken = true ∨ ¬ f.writes = true ∨ (t.st.put h { p with calls := p.calls + 1 }).Has h rn.storedUnder)))
    {shown : Shown} {s' : St G} {d' : Hosts G} {b' : Lower k last} {pts : List Point}
    (hfw : Forwarded N fin out k last (Tables.of k r d) t u h y cm pr n f c p rn shown s' d' b' pts)
    (hstop : ¬ Stop (Tables.of k r d) (.ask h (.step y cm pr n) f c) u hist pts)
    {o : ℕ} {ch : Chain (DutyQ B W)} (hwq' : q.party.waiting y.2 = some (o, n, ch)) (hOA : OwnersApart t.st)
    {γ : Type} {P : Prg (γ × Here G)} {pp : Paused G γ}
    {R : Aeneas.Std.core.result.Result (DoneQ B) EndQ → Line → γ × Here G → Prop}
    {view : γ → Ending} {dL : Duty G} {tL : MoulinMajority.Task G}
    (hR' : ∀ t L b, R t L b → ∃ o, t = .Ok o)
    (hmeet : ∀ past h, ShortPast (Line.start past (some h)) →
      Meets (Tables.of k r d) id endKindQ (pq.run (Tables.of k r d) ch.duty (Line.start past (some h))) P (Line.start past (some h)) R)
    (hC : ChainAt (Tables.of k r d) P ch pp) (hJ : JoinedH k.K (outOf view) t.below rn.c pp)
    (hhelp : Linking.Helper pp.H.l.task pp.H.l.party)
    (hrisky : ∀ z ∈ pointsAsked (Tables.of k r d) P.run (Line.start ch.tape none), Risky z → ¬ Bad (Tables.of k r d) z)
    (hnsp : NoSpent P.run) (hsw : ShortWords P.run) (hfp : RoundPlanAll (Tables.of k r d) view dL tL rn pp.prog)
    (hat : rn.At tL pp.H) (hls : rn.ListedAll t.st.committees tL) (htape : ShortPast (Line.start ch.tape none))
    (hview : ViewOf pq (Tables.of k r d) rn R view) (hwrites : rn.Writes t.st.committees dL tL)
    (hhf : rn.kind = 2 ∧ rn.slots ≠ 0 ∧ rn.passed = false ∧ rn.round + 1 ≤ packedPassAt) :
    ReplyGoal k N fin out last pq r d h y cm pr n f c m0 w hist u q shown pts (s', d', unfeed b') := by
  obtain ⟨ch0, key, hfr⟩ := chain_frame_helper k N fin out last pq r M hG hk hw64 hpq hR ha hns hfw hstop hwq' hR' hmeet hC hJ
    hhelp hrisky hnsp hsw hfp hat hls htape hview hwrites hhf
  have hq := hfr.qstep
  rcases he : next (Tables.of k r d) (pp.prog (some (cm, pr, n))) (stepLine (q.party.host.enter ⟨u, f, w.disk h, c⟩))
    with ⟨v, l'⟩ | ⟨m, k', l'⟩ | l' | _
  · rcases v with e' | ⟨v, H'⟩
    · exact reply_err_helper k N fin out last pq r M hG hk hw64 hpq hR ha hns hfw hstop hwq' hfr hOA he
    · exact reply_done_helper k N fin out last pq r M hG hk hw64 hpq hR ha hns hfw hstop hwq' hfr he
  · exact reply_wait_helper k N fin out last pq r M hG hk hw64 hpq hR ha hns hfw hstop hwq' hfr he
  · rw [he] at hq; exact hq.elim
  · rw [he] at hq; exact hq.elim
end Refine.MoulinMajorityFull
