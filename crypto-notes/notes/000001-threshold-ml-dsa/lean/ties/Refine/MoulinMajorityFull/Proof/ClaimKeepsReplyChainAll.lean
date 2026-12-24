import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyChainDone
import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyPackedHelperAll
import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyPackedWaitChain
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type}
variable (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → D G (Bool × Win))
  (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (pq : QParts B W) (r : Rest) (M : ℕ)

theorem reply_chain (hG : G.Ok) (hk : k.Ok) (hw64 : System.Platform.numBits = 64) (hpq : pq.Sound) (hR : Reach k M)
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
    (hOA : OwnersApart t.st) :
    ReplyGoal k N fin out last pq r d h y cm pr n f c m0 w hist u q shown pts (s', d', unfeed b') := by
  have hmem : (y.2, rn) ∈ p.runs := mem_of_lookup ha.hlk
  obtain ⟨hpt, -, -, -, -⟩ := (ha.ht.procs h).2 q p ha.hwq ha.hp
  obtain ⟨rr, hrr, r1, -, -, hCT⟩ := hpt.runs y.2 o n ch hwq'
  obtain rfl : rr = (y.2, rn) := eq_of_fst_nodup hpt.nodup hrr hmem r1
  obtain ⟨γ, P, pp, R, view, dL, tL, hR', hmeet, hC, hJA, hhelp, hrisky, hnsp, hsw, hfpA, hat, hst, hls, htape, hview, hwrites⟩ := hCT
  have hpack : RunPack t.st rn := (ha.side.packs h p ha.hp).1 (y.2, rn) hmem
  rcases hJA with ⟨hnh, hJ⟩ | ⟨hH, rest, hM, hq, hrest⟩
  swap
  ·
    exact reply_chain_helper k N fin out last pq r M hG hk hw64 hpq hR ha hns hfw hstop hwq' hOA hR' hmeet hC
      ⟨rest, hM, hq, hrest⟩ hH hrisky hnsp hsw hfpA hat hls htape hview hwrites (hhelp hH)
  obtain ⟨ch0, key, hfr⟩ := chain_frame k N fin out last pq r M hG hk hw64 hpq hR ha hns hfw hstop hwq'
    hR' hmeet hC hJ hnh hrisky hnsp hsw hfpA hat hst hls htape hview hwrites
    (fun a b c => (hpack.2.2.2.2.1 a b c).1) hpack.2.2.2.2.2.1
  have hq := hfr.qstep
  rcases he : next (Tables.of k r d) (pp.prog (some (cm, pr, n))) (stepLine (q.party.host.enter ⟨u, f, w.disk h, c⟩))
    with ⟨v, l'⟩ | ⟨m, k', l'⟩ | l' | _
  · rcases v with e' | ⟨v, H'⟩
    · exact reply_err k N fin out last pq r M hG hk hw64 hpq hR ha hns hfw hstop hwq' hfr hOA he
    · exact reply_done k N fin out last pq r M hG hk hw64 hpq hR ha hns hfw hstop hwq' hfr he
  · rcases hfr.form with hk0 | hpk
    · exact reply_wait k N fin out last pq r M hG hk hw64 hpq hR ha hns hfw hstop hwq' hfr he hk0
    · exact reply_wait_packed k N fin out last pq r M hG hk hw64 hpq hR ha hns hfw hstop hwq' hfr he hpk
  · rw [he] at hq; exact hq.elim
  · rw [he] at hq; exact hq.elim
end Refine.MoulinMajorityFull
