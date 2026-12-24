import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyEnds
import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyStore
import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyStoreDuty
import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyStoreKeyShare
import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyStoreLast
import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyStorePairs
import Refine.MoulinMajorityFull.Proof.JoinShort
import Refine.MoulinMajorityFull.Proof.KeyShareSaved
import Refine.MoulinMajorityFull.Proof.PartyBoundsAll
open Moulin.Proof.Box MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type}

def StoreGot (k : Kit G) (X : Tables) {N : ℕ} {fin : α → St G → Dn G β} {out : β → Approvals.D G (Bool × Win)}
    {last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool} {P : Program G} (t : Beside k N fin out last) (w : World P X)
    (h : Party G) (e : KeptShare G) (og : Bytes) (y0 : Handle) (hist' : List Point) (os' : OnState G) (d' : Hosts G)
    (files : Dig → Option Bytes) : Prop :=
  ∃ (bytes : Bytes) (r0 : Saved) (zc : Party G × KeyInfo × Vals) (yw : Party G × Bytes × KeyInfo × (Party G → ℕ)),
    files = update (w.disk h) (digOf e.committee) (some bytes) ∧
    os'.1.2.2.2.stored = zc :: t.below.1.2.2.2.stored ∧ os'.1.1.stored = yw :: t.below.1.1.stored ∧
    StoreAdds k X t w h e bytes r0 zc yw hist' ∧ d'.disk = (e.party, r0.report X) :: t.held.disk ∧ r0.origin = og ∧
    (r0.origin = [] → ∀ x ∈ w.committees, x.2 = r0.committee → ∃ e ∈ os'.1.2.2.2.runs, e.transcript.task = .keygen x.1) ∧
    (r0.origin ≠ [] → ∀ p y dd, (h, p, y, dd) ∈ w.ledger.runs → p = (w.started h).1 → y = y0 →
      ∃ e ∈ os'.1.2.2.2.runs, ∃ S key ρ, e.transcript.task = .reshare S key ρ ∧ (∀ j, j ∈ S ↔ w.SignsIn dd j) ∧
        key.rho = r0.rho ∧ key.t = r0.t ∧ (∃ x ∈ w.committees, x.1 = key.committee ∧ ∃ q ∈ decodeParts dd, hashOf X x.2 = q.getD 3 []) ∧
        ∃ x ∈ w.committees, x.1 = ρ ∧ x.2 = r0.committee)

theorem respond_traces {k : Kit G} {last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool} {X : Tables} {c : ℕ} {cm pr : Bytes}
    {d d' : Hosts G} {b b' : Lower k last} {l l' : List Point} {y : Option Bytes}
    (hrp : RespondPost k last X c cm pr d b l y d' b' l') :
    d'.traces.length = d.traces.length ∧ ∀ c', c' ≠ c → d'.traces[c']? = d.traces[c']? := by
  obtain ⟨-, -, -, -, -, -, -, hm⟩ := hrp
  have fin : (d'.traces = d.traces ∨ ∃ τ, d'.traces = d.traces.set c τ) →
      d'.traces.length = d.traces.length ∧ ∀ c', c' ≠ c → d'.traces[c']? = d.traces[c']? := fun htr =>
    ⟨by rcases htr with h | ⟨τ, h⟩ <;> simp [h],
      fun c' hc' => by rcases htr with h | ⟨τ, h⟩ <;> simp [h, List.getElem?_set_ne (Ne.symm hc')]⟩
  cases hτ : d.traces[c]? with
  | none => rw [hτ] at hm; exact fin (Or.inl hm.2.1)
  | some τ =>
    rw [hτ] at hm
    simp only at hm
    split_ifs at hm
    all_goals first
      | exact fin (Or.inl hm.2.1)
      | exact fin (Or.inr ⟨_, hm.2.1⟩)
      | exact fin (Or.inr ⟨_, hm.1⟩)

def diskQ (q : SignerQ B W) (h₁ : Host) (n0 o : ℕ) : SignerQ B W :=
  { q with party := ({ q.party with host := h₁, waiting := Function.update q.party.waiting n0 none } : PartyQ (DutyQ B W) B ApprovalsQ).dropSteps o, calls := q.calls + 1 }

theorem diskQ_waiting (q : SignerQ B W) (h₁ : Host) (n0 o c : ℕ) (h : ((diskQ q h₁ n0 o).party.waiting c).isSome) :
    (q.party.waiting c).isSome := by
  unfold diskQ PartyQ.dropSteps at h
  simp only at h
  by_cases e : c = n0
  · subst e; simp at h
  · rw [Function.update_of_ne e] at h
    cases hq : q.party.waiting c with
    | none => rw [hq] at h; simp at h
    | some x => rfl

theorem disk_call (pq : QParts B W) (X : Tables) (y : Handle) (cm pr : Bytes) (n : ℕ) (box : Box) (q : SignerQ B W)
    (hc : q.calls < 2 ^ 39) (hn : y.1 = q.number) (hs : q.party.host.sound = true) {o : ℕ} {ch : Chain (DutyQ B W)}
    (hw : q.party.waiting y.2 = some (o, n, ch)) (hmax : n < Aeneas.Std.Usize.max) {y' : EndQ} {c' : Chain (DutyQ B W)}
    {h₁ : Host} (hstep : ch.step (pq.run X) (q.party.host.enter box) (some (cm, pr, n)) = .ok (.ended y', c', h₁))
    (hy : y' = .disk ∨ y' = .failed 11) (hfit : PartyQ.Fits (D := DutyQ B W) (B := B) (.ended y') c') (hs1 : h₁.sound = true) :
    SignerQ.call pq X (.step y cm pr n) box q = .ok (.sent none, diskQ q h₁ y.2 o) := by
  have hafter : ∀ (m : PartyQ (DutyQ B W) B ApprovalsQ), m.afterStep (.ended y') h₁ = { m with host := h₁ } := by
    intro m; rcases hy with rfl | rfl <;> rfl
  rw [q_call_settled pq X y cm pr n box q hc hn hs hw hmax hstep hfit (by rw [hafter]; exact hs1), marking_ended]
  have hsh : SignerQ.stepShown (stepSettled q box y o n c' (.ended y') h₁).1 = .sent none := by
    unfold stepSettled PartyQ.settle
    rcases hy with rfl | rfl <;> simp [SignerQ.stepShown]
  rw [hsh]
  congr 2
  unfold stepSettled diskQ SignerQ.entered
  rw [hafter, settle_ended_snd]

section
variable (k : Kit G) (pq : QParts B W)
theorem disk_carry {X : Tables} {hist hist' : List Point} {s s' : St G} {d d' : Hosts G} {os os' : OnState G} {h : Party G}
    {p : Proc G} {q : SignerQ B W} {box : Box} {hedge : Bytes} {cnt : ℕ} {n0 o f : ℕ} {ch : Chain (DutyQ B W)}
    {rn : RunOf G} (hpt : ProcTied pq k.K X s d os h p q) (hready : ReadyTied X pq d os p q)
    (happ : ApprovedTied X hist d h p q) (hh : ∀ z ∈ hist, z ∈ hist') (hbox : box.disk = q.party.host.files)
    (hw : q.party.waiting n0 = some (o, f, ch)) (hown : rn.owner = o)
    (hone : ∀ e ∈ p.runs, e ≠ (n0, rn) → e.2.c ≠ rn.c) (hyc : ∀ b rd, p.ready.lookup b = some rd → rd.c ≠ rn.c)
    (hF : Framed (some rn.c) (os.hedged hedge cnt) os') (hN : NamesIn (os.hedged hedge cnt))
    (hsh : ∀ tk j v, (os.hedged hedge cnt).1.2.2.2.share tk j = some v → os'.1.2.2.2.share tk j = some v)
    (hlt : ∀ e ∈ p.runs, e.2.c < os.1.1.links.length)
    (hdg : d'.grants = d.grants) (hda : d'.approved = d.approved) (hdtr : ∀ c, c ≠ rn.c → d'.traces[c]? = d.traces[c]?)
    {e : KeptShare G} {r0 : Saved} (hs' : s'.committees = s.committees ∧ s'.stored = e :: s.stored ∧ s'.pk = s.pk)
    (hsl : s'.links = s.links) (hhost : e.host = h) (hlen : e.committee.length = 64)
    (hlack : q.party.host.files (digOf e.committee) = none) (hsv : savedIn X e.called (r0.bytes X) = some r0)
    (hread : diskKeyShare X (s.pk h) (update q.party.host.files (digOf e.committee) (some (r0.bytes X))) e.committee e.called =
      some (r0, r0.bytes X))
    (hval : r0.party = G.point e.party ∧ r0.rho = e.rho ∧ r0.t = e.t) (hros : ∃ ρ, s.committeeBy e.committee = some (ρ, r0.committee)) :
    let h₁ : Host := { q.party.host.enter box with
      files := update q.party.host.files (digOf e.committee) (some (r0.bytes X)) }
    ProcTied pq k.K X s' d' os' h (({ p with calls := p.calls + 1 } : Proc G).dropOwner o) (diskQ q h₁ n0 o) ∧
      ReadyTied X pq d' os' (({ p with calls := p.calls + 1 } : Proc G).dropOwner o) (diskQ q h₁ n0 o) ∧
      ApprovedTied X hist' d' h (({ p with calls := p.calls + 1 } : Proc G).dropOwner o) (diskQ q h₁ n0 o) := by
  intro h₁
  obtain ⟨hfit, -, hcalled, -⟩ := savedIn_eq_some.1 hsv
  have hclr : r0.clear = r0 := savedIn_same (savedIn_bytes X hfit) hsv
  have hw' : ({ q.party with host := h₁ } : PartyQ (DutyQ B W) B ApprovalsQ).waiting n0 = some (o, f, ch) := hw
  have heq : diskQ q h₁ n0 o = { q with party := ({ q.party with host := h₁ } : PartyQ (DutyQ B W) B ApprovalsQ).dropSteps o, calls := q.calls + 1 } := by
    unfold diskQ
    rw [show ({ q.party with host := h₁, waiting := Function.update q.party.waiting n0 none } : PartyQ (DutyQ B W) B ApprovalsQ) = { ({ q.party with host := h₁ } : PartyQ (DutyQ B W) B ApprovalsQ) with waiting := Function.update q.party.waiting n0 none } from rfl, dropSteps_cleared _ hw']
  rw [heq]
  have hav : ∀ e ∈ (({ p with calls := p.calls + 1 } : Proc G).dropOwner o).runs, some rn.c ≠ some e.2.c := by
    intro e he hc
    simp only [Proc.dropOwner, List.mem_filter, decide_eq_true_eq] at he
    obtain ⟨he, h1, h2⟩ := he
    by_cases e0 : e = (n0, rn)
    · subst e0; exact h2 hown
    · exact hone e he e0 (Option.some_inj.mp hc).symm
  have hltd : ∀ e ∈ (({ p with calls := p.calls + 1 } : Proc G).dropOwner o).runs, e.2.c < (os.hedged hedge cnt).1.1.links.length := by
    intro e he
    simp only [Proc.dropOwner, List.mem_filter] at he
    exact hlt e he.1
  have ha := procTied_drop (procTied_enter hpt box hbox ⟨rfl, rfl, rfl⟩ (p.calls + 1)) o
  refine ⟨?_, ?_, ?_⟩
  · have hb := procTied_held ha hdg (fun e he hwe => by
      obtain ⟨τ, hτ, hT⟩ := ha.traced e he hwe
      refine ⟨τ, ?_, hT⟩
      rw [hdtr e.2.c (fun h0 => hav e he (by rw [h0]))]; exact hτ)
    have hc := rfs_procTied_framed hF hN hsh (procTied_hedged hb hedge cnt) hav hltd
    refine { hc with mem := ?_, runs := hs'.1 ▸ hc.runs, startedLe := hsl ▸ hc.startedLe }
    refine partyTie_stored hc.mem hs' hhost ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ rfl hc.mem.keygens ⟨rfl, rfl, rfl⟩ hfit ?_ ?_ hcalled hlen ?_
      (by rw [hclr]; exact hval) (by rw [hclr]; exact hros)
    · show update q.party.host.files _ _ = update box.disk _ _; rw [hbox]
    · show box.disk _ = none; rw [hbox]; exact hlack
    · rw [hclr, keyShareOf_disk]
      have hek : (s.pk h) = q.party.host.ek X := hpt.mem.own.symm
      rw [hek] at hread
      exact hread
  · have hr := readyTied_drop (pq := pq) (q := { q with party := { q.party with host := h₁ }, calls := q.calls + 1 })
      (p := { p with calls := p.calls + 1 }) hready o
    refine readyTied_moved hF hN (fun b rd hb => ?_) (readyTied_hedged (readyTied_traces_at hr (fun b rd hb => ?_)) hedge cnt)
    · simp only [Proc.dropOwner] at hb; rw [lookup_drop'] at hb; split_ifs at hb
      exact fun h0 => hyc b rd hb (Option.some_inj.mp h0).symm
    · simp only [Proc.dropOwner] at hb; rw [lookup_drop'] at hb; split_ifs at hb
      exact hdtr rd.c (hyc b rd hb)
  · have hA := approvedTied_drop (approvedTied_enter happ box (p.calls + 1)) (procTied_enter hpt box hbox ⟨rfl, rfl, rfl⟩ (p.calls + 1)).runs
      hpt.nodup o
    have hB := hA.mono hh hda
    exact { hB with }
end

variable (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → Approvals.D G (Bool × Win))
  (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (pq : QParts B W) (r : Rest) (M : ℕ)

theorem store_got (hG : G.Ok) (hk : k.Ok) (hw64 : System.Platform.numBits = 64) (hpq : pq.Sound) (hR : Reach k M)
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
    (hSt : rn.Stores) {L : Line} {h₁ : Host}
    (hL : L ∈ (next (Tables.of k r d) (pp.prog (some (cm, pr, n))) (stepLine (q.party.host.enter ⟨u, f, w.disk h, c⟩))).line)
    (hl1 : L.host = some h₁)
    (hW : Wrote (Tables.of k r d) dL (rn.heard (Tables.of k r d) cm pr) (q.party.host.enter ⟨u, f, w.disk h, c⟩) h₁)
    (hst : s'.stored = ((t.st.storing h (rn.heard (Tables.of k r d) cm pr) key).stored))
    {mm : Bytes} (hg : (replyMove k (Tables.of k r d) ch0 rn cm pr t u p.hedge (upTo 3 c)).1 = some mm) (hmm : 1 < mm.length) :
    StoreGot k (Tables.of k r d) t w h ⟨(rn.heard (Tables.of k r d) cm pr).party, (rn.heard (Tables.of k r d) cm pr).storedUnder,
      (rn.heard (Tables.of k r d) cm pr).transcript, h, (rn.heard (Tables.of k r d) cm pr).rho, (rn.heard (Tables.of k r d) cm pr).t, key⟩
      rn.origin y (hist ++ pts) (joined (replyMove k (Tables.of k r d) ch0 rn cm pr t u p.hedge (upTo 3 c)).2.1) d' h₁.files := by
  obtain ⟨hnref, key0, share0, H0, hk0r, hk0T, hH0dg, hH0seat, hrh0, hh1eq⟩ := hW
  obtain ⟨hpt, -, -, -, hfiles⟩ := (ha.ht.procs h).2 q p ha.hwq ha.hp
  have hStH : (rn.heard (Tables.of k r d) cm pr).Stores := stores_heard hSt
  set rh := rn.heard (Tables.of k r d) cm pr with hrhdef
  have hf1 : h₁.files = update (w.disk h) (digOf rh.storedUnder) (some (storedAt (Tables.of k r d) dL key0 share0 H0).keyShare) := by
    rw [hh1eq]; rfl
  have hmem : (y.2, rn) ∈ p.runs := mem_of_lookup ha.hlk
  have hlen : rn.storedUnder.length = 64 := ha.ht.homes h p ha.hp (y.2, rn) hmem hSt.1
  have hhome : rh.storedUnder = rn.storedUnder := heard_home_eq _ rn cm pr
  have hseat : rh.party = rn.party := (heard_keeps _ rn cm pr).2.2.1
  have hlack : w.disk h (digOf rn.storedUnder) = none := by
    have hn0 := hnref
    unfold Host.Refuses at hn0
    simp only [not_or, Bool.not_eq_false] at hn0
    have hlk := hn0.1
    simp only [Host.lacks, Host.enter, Bool.and_eq_true, Option.isNone_iff_eq_none] at hlk
    rw [← hhome]; exact hlk.1
  have hFiled := Joined.stores k (Tables.of k r d) (fun i _ p => ch0 i p) hfr.joined ha.ht.coreBare cm pr n
    (q.party.host.enter ⟨u, f, w.disk h, c⟩) ⟨List.ofFn u, 0⟩ none
  rw [show (⟨[], some (q.party.host.enter ⟨u, f, w.disk h, c⟩), [], none, none, false⟩ : Line) =
    stepLine (q.party.host.enter ⟨u, f, w.disk h, c⟩) from rfl] at hFiled
  have hrhEq : ∀ key' share' (H' : Here G), (storedAt (Tables.of k r d) dL key' share' H').rh =
      (storedAt (Tables.of k r d) dL key0 share0 H0).rh :=
    have named (key' share') (H' : Here G) : (storedAt (Tables.of k r d) dL key' share' H').rh =
      List.ofFn ((Tables.of k r d).hashOf "cohort" [dL.committee]) := rfl
    fun _ _ _ => (named ..).trans (named ..).symm
  rcases hFiled with ⟨-, -, hfs⟩ | ⟨keyR, share, l, H, hl, hrecC, hrecW, hnh, hHs, hHk, hHdg, hw⟩
  · exfalso
    obtain ⟨h', hh', hfe⟩ := hfs L hL
    rw [hl1] at hh'; obtain rfl := Option.some_inj.mp hh'
    have h0 := congrFun (hf1.symm.trans hfe) (digOf rh.storedUnder)
    simp only [update_self, Host.enter] at h0
    rw [hhome, hlack] at h0; cases h0
  simp only at hw
  rw [if_neg (by rw [hrhEq, hrh0]; exact hnref)] at hw
  obtain ⟨L', hL', hLh⟩ := hw
  obtain rfl : L' = L := Option.some_inj.mp ((Option.mem_def.1 hL').symm.trans (Option.mem_def.1 hL))
  rw [hl1] at hLh
  have hrec1 : (storedAt (Tables.of k r d) dL keyR share H).keyShare = (storedAt (Tables.of k r d) dL key0 share0 H0).keyShare := by
    have h0 := congrFun (congrArg Host.files (Option.some_inj.mp hLh)) (Rust.fix 64 (storedAt (Tables.of k r d) dL key0 share0 H0).rh)
    rw [hh1eq] at h0
    simp only [hrhEq] at h0
    rw [hrh0] at h0
    simp only [update_self] at h0
    exact (Option.some_inj.mp h0).symm
  have hSR := store_ready hG ha.ht ha.side.long hStH hfr.joined0 hfr.place hfr.writes hl hnh hHs hHk
  have hcalledLen : H.l.digest.length = 64 := by rw [hHdg]; exact List.length_ofFn
  obtain ⟨r0, hr0fit, hr0At, hr0called, hr0roster, hr0seat, hr0rho, hr0T, hr0origin, hr0share, hst0, hsv0⟩ :=
    exists_saved (X := Tables.of k r d) hG hk.2.1 keyR share (H := H) hSR.laid hSR.point hcalledLen hSR.origin hSR.keys
  have hbytes : (storedAt (Tables.of k r d) dL keyR share H).keyShare = r0.bytes (Tables.of k r d) := by rw [hst0]
  have hq1 : h₁.files = update (w.disk h) (digOf rh.storedUnder) (some (r0.bytes (Tables.of k r d))) := by
    rw [hf1, ← hrec1, hbytes]
  have hfitb : (r0.bytes (Tables.of k r d)).length < 2 ^ 64 := (Saved.bytes_length hr0fit).trans (by norm_num)
  have hdorigin : dL.origin = rn.origin := hSR.originIs
  have hRB := store_keyShare (key := key) ha hfr hStH hSR.home hSR.new hk0r hk0T hH0dg hrecC hnh hHs hHdg hrec1 hr0fit hr0called
    hr0roster hr0seat hr0rho hr0T hr0share (h₁ := h₁) (by rw [hh1eq]; rfl) (by rw [← hhome]; exact hq1)
  have hdg : H.l.digest = rh.transcript := hRB.wireRec.2.1
  have hkeyR : keyR.rho = rh.rho ∧ keyR.t = rh.t := ⟨hRB.wireRec.2.2.1, hRB.wireRec.2.2.2.1⟩
  have hdr : (G.committee rh.party, rh.storedUnder) ∈ t.held.committees := by rw [hseat, hhome]; exact hSR.dutyCommittee
  obtain ⟨τ, hτ, hTO⟩ := hpt.traced (y.2, rn) hmem (by simp [hwq'])
  obtain ⟨hdisk, -, -, -⟩ := store_duty ha hfr hg hmm hτ hTO hStH hlack hrh0 hr0roster (hr0called.trans hdg)
    (hr0rho.trans hkeyR.1) (hr0T.trans hkeyR.2) (hr0origin.trans hdorigin)
  obtain ⟨hsf1, hsf2⟩ := store_partyFresh ha hns hStH hdr
  have hrep : ∀ y ∈ t.held.disk, y.2.name = (r0.clear.report (Tables.of k r d)).name → y.2 = r0.clear.report (Tables.of k r d) :=
    report_same ha.ht ha.names hfw (fun hc => hstop ⟨rfl, Or.inr (Or.inr hc)⟩) hdisk
      (show (G.committee rh.party, hashOf (Tables.of k r d) r0.clear.committee) ∈ _ by rw [hRB.committee.1]; exact hdr)
  obtain ⟨-, -, -, hruns, -⟩ := wire_reply_keeps k (Tables.of k r d) (fun i _ p => ch0 i p) (s := t.below.hedged p.hedge (upTo 3 c))
    ha.ht.coreBare rn.c cm pr ⟨List.ofFn u, 0⟩
  have hMH := store_made_reshared ha hfr hSt.1 hrecC hruns (r0 := r0.clear) hr0roster (hr0origin.trans hdorigin)
    ⟨hr0rho.trans hkeyR.1, hr0T.trans hkeyR.2⟩
  refine ⟨r0.bytes (Tables.of k r d), r0.clear, (pp.H.l.party, keyR, share), (pp.H.l.party, H.l.digest, keyR, l.keys), hq1, hrecC, hrecW,
    ?_, hdisk, hr0origin.trans hdorigin, hMH.1, hMH.2⟩
  exact {
      host := rfl
      partyHost := store_partyHost ha
      honest := store_honest ha
      key := store_key hfw ha.hfl hStH hst
      fresh := store_fresh ha hns hStH
      lack := by show w.disk h (digOf rh.storedUnder) = none; rw [hhome]; exact hlack
      len := by show rh.storedUnder.length = 64; rw [hhome]; exact hlen
      fit := hfitb
      saved := hRB.saved
      bytesOf := ⟨Saved.clear_fits hr0fit, Saved.clear_bytes hr0fit⟩
      read := hRB.read
      pt := hRB.val.1
      committeeBy := hRB.ros
      committee := hRB.committee
      rhoT := hRB.val.2
      wireRec := hRB.wireRec
      coreRec := ⟨rfl, rfl, hRB.coreRec⟩
      pairs := fun i hi hne => hSR.pairs r0 hr0fit hr0At i hi (fun e0 => hne (e0.trans hfr.place.2.1.symm))
      kh := ha.hwpass.1
      dutyCommittee := hdr
      reportSame := hrep
      recSame := rec_same ha.ht hrep
      partyFresh := hsf1
      coreFresh := fun z hz e1 => absurd (e1.trans hfr.place.2.1) (hsf2 z hz)
      keySeen := store_keySeen hfw ha.hfl hStH hist }

theorem reply_disk (hG : G.Ok) (hk : k.Ok) (hw64 : System.Platform.numBits = 64) (hpq : pq.Sound) (hR : Reach k M)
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
    {l' : Line}
    (he : next (Tables.of k r d) (pp.prog (some (cm, pr, n))) (stepLine (q.party.host.enter ⟨u, f, w.disk h, c⟩)) =
      .done (.error .disk) l') :
    ReplyGoal k N fin out last pq r d h y cm pr n f c m0 w hist u q shown pts (s', d', unfeed b') := by
  have ht := ha.ht
  have hS := hfr.settles
  have hQ := hfr.qstep
  rw [he] at hS hQ
  obtain ⟨y', hstep, hkind⟩ := hQ
  obtain ⟨⟨h₁, hl1, hW⟩, hss⟩ := hS
  obtain ⟨hpt0, hc0, hk1, hk2, hf0⟩ := (ht.procs h).2 q p ha.hwq ha.hp
  have hn' : y.1 = q.number := ha.hlive.2.trans hpt0.number.symm
  have hs : q.party.host.sound = true := by
    have h1 := hpt0.mem.dead
    cases e : q.party.host.sound with
    | true => rfl
    | false => rw [ha.hlive.1, e] at h1; exact absurd h1 (by decide)
  have hmem : (y.2, rn) ∈ p.runs := mem_of_lookup ha.hlk
  obtain ⟨rr, hrr, r1, r2, -, -⟩ := hpt0.runs y.2 o n ch hwq'
  have hrr' : rr = (y.2, rn) := eq_of_fst_nodup hpt0.nodup hrr hmem r1
  subst hrr'
  have hown : (rn.heard (Tables.of k r d) cm pr).owner = o := (heard_same _ rn cm pr).1.trans r2
  have hhome : (rn.heard (Tables.of k r d) cm pr).storedUnder = rn.storedUnder := heard_home_eq _ rn cm pr
  obtain ⟨hSt, mm, hg, hmm⟩ := disk_sends ha hfr hs he (by rw [← hhome]; exact hW.1)
  obtain ⟨e1, e2⟩ := Prod.mk.inj hss
  obtain ⟨bytes, r0, zc, yw, hfl, hrc, hrw, hsf, hdisk, -, hmade, hhanded⟩ :=
    store_got k N fin out last pq r M hG hk hw64 hpq hR ha hns hfw hstop hwq' hfr hSt (L := l') (by rw [he]; rfl) hl1 hW
      (by rw [e2]; rfl) hg hmm
  set e : KeptShare G := ⟨(rn.heard (Tables.of k r d) cm pr).party, (rn.heard (Tables.of k r d) cm pr).storedUnder,
    (rn.heard (Tables.of k r d) cm pr).transcript, h, (rn.heard (Tables.of k r d) cm pr).rho, (rn.heard (Tables.of k r d) cm pr).t, key⟩
    with hedef
  obtain ⟨-, hbytes⟩ := hsf.bytesOf
  subst hbytes
  have hh1 : h₁ = { q.party.host.enter ⟨u, f, w.disk h, c⟩ with
      files := update q.party.host.files (digOf e.committee) (some (r0.bytes (Tables.of k r d))) } := by
    obtain ⟨-, key0, share0, H0, -, -, -, -, -, hh⟩ := hW
    rw [hf0, ← hfl, hh]
  rw [hl1] at hstep
  simp only [Option.getD_some] at hstep
  have hy : y' = .disk ∨ y' = .failed 11 := by
    unfold endKindQ at hkind
    split at hkind <;> simp_all
  have hfit := reply_fits hfr.short hfr.noSpent hfr.at' hfr.meets1 hfr.good1 hstep
  have hcall := disk_call pq (Tables.of k r d) y cm pr n ⟨u, f, w.disk h, c⟩ q ha.hqc hn' hs hwq' hfr.hmax hstep hy hfit
    (by rw [hh1]; exact hs)
  obtain ⟨hlb, hl1', hl2⟩ := ht.linksOnce
  have hone : ∀ e ∈ p.runs, e ≠ (y.2, rn) → e.2.c ≠ rn.c := fun e he hne hc =>
    hne (hl1' h p h p ha.hp ha.hp e he (y.2, rn) hmem hc).2
  have hyc : ∀ b rd, p.ready.lookup b = some rd → rd.c ≠ rn.c := fun b rd hrd hc =>
    hl2 h p h p ha.hp ha.hp (y.2, rn) hmem b rd hrd hc.symm
  have hlt : ∀ e ∈ p.runs, e.2.c < t.below.1.1.links.length := fun e he => by
    have := (hlb h p ha.hp).1 e he
    show e.2.c < t.wires.links.length
    rw [ht.wire.links]; exact this
  have hsd : s' = ({ t.st with stored := e :: t.st.stored } : St G).put h
      (({ p with calls := p.calls + 1 } : Proc G).dropOwner o) := by
    rw [e2, hown, show ((t.st.put h { p with calls := p.calls + 1 }).storing h (rn.heard (Tables.of k r d) cm pr) key) =
      (({ t.st with stored := e :: t.st.stored } : St G).put h { p with calls := p.calls + 1 }) from rfl, put_put']
  subst hsd
  have hbelow : Beside.below ((({ t.st with stored := e :: t.st.stored } : St G).put h
      (({ p with calls := p.calls + 1 } : Proc G).dropOwner o), d', unfeed b') :
      Beside k N fin out last) = joined (wireAt k (Tables.of k r d) (fun i _ p => ch0 i p) (.reply rn.c cm pr)
        (t.below.hedged p.hedge (upTo 3 c)).1.1 ((t.below.hedged p.hedge (upTo 3 c)).1.2.2, (t.below.hedged p.hedge (upTo 3 c)).2) ⟨List.ofFn u, 0⟩).2.1 := by
    rw [hfr.below]; rfl
  obtain ⟨hshare, hstate, hmet, hwl, hwrecs, hbt⟩ := replyMove_frame_store (zc := zc) (yw := yw) ht hbelow
    (by rw [hbelow]; exact hrc) (by rw [hbelow]; exact hrw) ⟨hsf.coreRec.1, hsf.coreRec.2.1⟩ hsf.coreFresh
  obtain ⟨l2, hrp⟩ := hfr.respond
  obtain ⟨hlen, hother⟩ := respond_traces hrp
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, -⟩ := hrp
  have hA0 : Apart (t.below.hedged p.hedge (upTo 3 c)) := ht.apart
  have hN0 : NamesIn (t.below.hedged p.hedge (upTo 3 c)) := ht.runsIn
  obtain ⟨-, -, hF⟩ := wire_framed k (Tables.of k r d) (fun i _ p => ch0 i p) hA0 hN0 (.reply rn.c cm pr) ⟨List.ofFn u, 0⟩
  rw [← hbelow] at hF
  obtain ⟨hpt, hready, happ⟩ := disk_carry k pq (hist' := hist ++ pts) (box := ⟨u, f, w.disk h, c⟩)
    (s' := ({ t.st with stored := e :: t.st.stored } : St G).put h (({ p with calls := p.calls + 1 } : Proc G).dropOwner o))
    (d' := d') (e := e) (r0 := r0)
    hpt0 (ht.ready h q p ha.hwq ha.hp) (ht.approvals h q p ha.hwq ha.hp) (fun z hz => List.mem_append_left _ hz)
    hf0.symm hwq' r2 hone hyc hF hN0 hshare hlt d3 d4 hother ⟨rfl, rfl, rfl⟩ rfl hsf.host hsf.len
    (by rw [hf0]; exact hsf.lack) hsf.saved (by rw [hf0]; exact hsf.read) ⟨hsf.pt, hsf.rhoT⟩ hsf.committeeBy
  rw [← hh1] at hpt hready happ
  have hav0 : ∀ e ∈ (({ p with calls := p.calls + 1 } : Proc G).dropOwner o).runs, some rn.c ≠ some e.2.c := by
    intro e he hc
    simp only [Proc.dropOwner, List.mem_filter, decide_eq_true_eq] at he
    obtain ⟨he, h1, h2⟩ := he
    by_cases e0 : e = (y.2, rn)
    · subst e0; exact h2 r2
    · exact hone e he e0 (Option.some_inj.mp hc).symm
  unfold ReplyGoal
  rw [hcall]
  have hfiles : (diskQ q h₁ y.2 o).party.host.files = update (w.disk h) (digOf e.committee) (some (r0.bytes (Tables.of k r d))) := hfl
  refine ⟨(take_store_fst w h _ _ _ hfiles hsf.lack (ht.fit h) hsf.fit).trans e1.symm, ?_⟩
  have hgood : ∀ z ∈ hist ++ pts, ¬ Bad (Tables.of k r d) z := by
    intro z hz hb
    rcases List.mem_append.1 hz with hz | hz
    · exact ht.good z hz hb
    · exact hstop ⟨rfl, Or.inr (Or.inl ⟨z, hz, hb⟩)⟩
  have htk : (diskQ q h₁ y.2 o).Takes (Tables.of k r d) := takes_call _ q pq _ _ (ht.takes h q ha.hwq) _ hcall
  have hbd : (diskQ q h₁ y.2 o).party.Bounded := bounded_call pq _ _ _ q (ht.bounded h q ha.hwq) _ hcall
  exact tied_reply_store rfl ht (fun z hz => List.mem_append_left _ hz) hgood ha.hwq ha.hp hfiles rfl
    ⟨by show q.keyGens ≤ m0 + 1; omega, by show q.party.keyGens ≤ m0 + 1; omega⟩ htk hbd rfl rfl rfl rfl (fun _ h => h)
    (fun e he => Or.inl (by simp only [Proc.dropOwner, List.mem_filter] at he; exact he.1))
    (fun b rd hb => by
      simp only [Proc.dropOwner] at hb; rw [lookup_drop'] at hb; split_ifs at hb; exact hb)
    ⟨(y.2, rn), hmem, rfl⟩ rfl hbelow hshare hstate hmet hwl hwrecs hbt ⟨d1, d2, d3, d4, hdisk, d5, d6, d7⟩ hlen hother
    hpt hready happ (fun y0 v hv => by cases hv) (Or.inl fun rb hb => by cases hb)
    (fun e1 he1 hc _ => absurd (by rw [hc]) (hav0 e1 he1)) (fun e1 _ _ hw1 => diskQ_waiting q h₁ y.2 o e1.1 hw1)
    (fun L e he => by simp only [Ledger.step, he]) hsf ⟨cm, pr, n, rfl⟩
    (by show y.2 ≤ q.party.started; rw [hpt0.started]; exact hpt0.fresh (y.2, rn) hmem)
    (by unfold Beside.state; rw [hbelow]; exact hmade) (by unfold Beside.state; rw [hbelow]; exact hhanded)
end Refine.MoulinMajorityFull
