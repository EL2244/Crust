import Refine.MoulinMajorityFull.Proof.ClaimKeepsRunBase
import Refine.MoulinMajorityFull.Proof.JoinLinkedPacked
open Moulin.Proof.Box MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {β : Type}

def Lower.hedged {k : Kit G} {last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool} (b : Lower k last) (y : Bytes) (n : ℕ) :
    Lower k last := (b.1, ({ b.2.1.1 with hedge := (y, n) }, b.2.1.2), b.2.2)

theorem lowerProg_hedge (k : Kit G) (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (y : Bytes) (n : ℕ) (b : Lower k last) :
    ∃ r, (Hop.raise ((onBytesFed k last).host (.hedge y n) b)).via (toPointB k last) = Prog.ret (r, b.hedged y n) := by
  obtain ⟨⟨ws, ⟨⟩, w⟩, ⟨sf, l⟩, rg⟩ := b
  exact ⟨_, rfl⟩

theorem lowerAct_hedge {k : Kit G} {last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool} {X : Tables} {y : Bytes} {n : ℕ}
    {b b' : Lower k last} {l l' : List Point} {r : ByteMove.Reply (G := G) (.hedge y n)}
    (h : LowerAct k last X (.hedge y n) (b, l) r (b', l')) : b' = b.hedged y n ∧ l' = l := by
  obtain ⟨pts, hm, hl⟩ := h
  obtain ⟨r0, e⟩ := lowerProg_hedge k last y n b
  have hm2 := tracedAt_mem_of_eq X.pt e _ _ hm
  rw [tracedAt_ret, PMF.support_pure, Set.mem_singleton_iff] at hm2
  obtain ⟨e1, rfl⟩ := Prod.mk.inj hm2
  obtain ⟨-, rfl⟩ := Prod.mk.inj e1
  exact ⟨rfl, by simpa using hl⟩

theorem gateRun_hedged {k : Kit G} {last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool} {X : Tables} {y : Bytes} {n : ℕ}
    {d d' : Hosts G} {b b' : Lower k last} {l l' : List Point} {r}
    (h : GateRun k last X (.inl (.inr (.hedge y n))) (d, b, l) r (d', b', l')) : d' = d ∧ b' = b.hedged y n ∧ l' = l := by
  obtain ⟨y', ⟨b1, l1⟩, hact, e1, e2⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e2
  exact ⟨rfl, lowerAct_hedge hact⟩

def Beside.hedged {k : Kit G} {N : ℕ} {α : Type} {fin : α → St G → Dn G β} {out : β → D G (Bool × Win)}
    {last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool} (t : Beside k N fin out last) (y : Bytes) (n : ℕ) :
    Beside k N fin out last := (t.1, t.2.1, (t.2.2.1, { t.2.2.2.1 with hedge := (y, n) }, t.2.2.2.2))

theorem secrets_hedged {s : Safe G} {l : Link G} {H : Here G} (h : Secrets s l H) (y : Bytes) (c : ℕ) :
    Secrets { s with hedge := (y, c) } l H :=
  ⟨h.sent, h.seeds, h.seedsIn, h.audited, h.keys, h.runs⟩

def OnState.hedged (os : OnState G) (y : Bytes) (c : ℕ) : OnState G := (os.1, ({ os.2.1 with hedge := (y, c) }, os.2.2))

theorem mirrorE_hedged {K : Kem} {os : OnState G} {c : ℕ} {γ : Type} {p : Paused G γ} {rest : Last (PrepResult G) → Run G γ}
    (h : MirrorE K os c p rest) (y : Bytes) (n : ℕ) : MirrorE K (os.hedged y n) c p rest := by
  obtain ⟨l, e, a, kf, lock, h1, h2, h3, h4⟩ := h
  exact ⟨l, e, a, kf, lock, h1, h2, secrets_hedged h3 y n, h4⟩

theorem joinedH_hedged {K : Kem} {os : OnState G} {c : ℕ} {γ : Type} {p : Paused G γ} {o : γ → Option Bytes}
    (h : JoinedH K o os c p) (y : Bytes) (n : ℕ) : JoinedH K o (os.hedged y n) c p := by
  obtain ⟨rest, ⟨l, e, a, kf, lock, h1, h2, h3, h4⟩, hr⟩ := h
  exact ⟨rest, ⟨l, e, a, kf, lock, h1, h2, secrets_hedged h3 y n, h4⟩, hr⟩

theorem mirrorL_hedged {K : Kem} {os : OnState G} {c : ℕ} {γ δ : Type} {p : Paused G γ} {keep : OutputShares}
    {serve : (x : Ask) → Run G x.Ans} {fin : δ → PostCommit G (Option ReadyBatch)} {rest : Last δ → Run G γ}
    (h : MirrorL K os c p keep serve fin rest) (y : Bytes) (n : ℕ) : MirrorL K (os.hedged y n) c p keep serve fin rest := by
  obtain ⟨l, e, a, kf, lock, h1, h2, h3, h4⟩ := h
  exact ⟨l, e, a, kf, lock, h1, h2, secrets_hedged h3 y n, h4⟩

theorem endedL_hedged {os : OnState G} {c : ℕ} {H : Here G} {keep : OutputShares} {x : Option ReadyBatch} (h : EndedL os c H keep x)
    (y : Bytes) (n : ℕ) : EndedL (os.hedged y n) c H keep x := by
  obtain ⟨l, e, a, h1, h2, h3, h4⟩ := h
  exact ⟨l, e, a, h1, h2, secrets_hedged h3 y n, h4⟩

section
variable {B W : Type}
theorem chainTied_hedged {pq : QParts B W} {rs : List (ℕ × Bytes × Bytes)} {K : Kem} {X : Tables} {os : OnState G}
    {r : RunOf G} {ch : Chain (DutyQ B W)} (h : ChainTied pq K X rs os r ch) (y : Bytes) (n : ℕ) :
    ChainTied pq K X rs (os.hedged y n) r ch := by
  obtain ⟨γ, P, p, R, view, d, t, hR, hm, hc, hmir, hr, hns, hsw, hfp, hat, hst, hls, htp⟩ := h
  refine ⟨γ, P, p, R, view, d, t, hR, hm, hc, ?_, hr, hns, hsw, hfp, hat, hst, hls, htp⟩
  exact hmir.imp (.imp_right fun a => a.frame (fun rest hE => mirrorE_hedged hE y n)
    (fun _ keep serve fin rest hL => mirrorL_hedged hL y n) (fun _ e => e))
    (.imp_right fun a => joinedH_hedged (o := fun v => some (view v).shown) a y n)

theorem runsTied_hedged {rs} {pq : QParts B W} {K : Kem} {X : Tables} {os : OnState G} {p : Proc G}
    {q : PartyQ (DutyQ B W) B ApprovalsQ} (h : RunsTied pq K X rs os p q) (y : Bytes) (n : ℕ) : RunsTied pq K X rs (os.hedged y n) p q :=
  fun c o f ch hw => let ⟨r, hr, e1, e2, e3, e4⟩ := h c o f ch hw; ⟨r, hr, e1, e2, e3, chainTied_hedged e4 y n⟩

theorem procTied_hedged {pq : QParts B W} {K : Kem} {X : Tables} {s : St G} {d : Hosts G} {os : OnState G}
    {h : Party G} {p : Proc G} {q : SignerQ B W} (hp : ProcTied pq K X s d os h p q) (y : Bytes) (n : ℕ) :
    ProcTied pq K X s d (os.hedged y n) h p q :=
  { hp with runs := runsTied_hedged hp.runs y n, closed := hp.closed }

theorem readyTied_hedged {X : Tables} {pq : QParts B W} {d : Hosts G} {os : OnState G} {p : Proc G} {q : SignerQ B W}
    (h : ReadyTied X pq d os p q) (y : Bytes) (n : ℕ) : ReadyTied X pq d (os.hedged y n) p q := by
  refine ⟨fun b rb hb => ?_, h.2⟩
  obtain ⟨rd, h1, h2, h3, ⟨H, keep, pool, h4, h5⟩, h6⟩ := h.1 b rb hb
  exact ⟨rd, h1, h2, h3, ⟨H, keep, pool, endedL_hedged h4 y n, h5⟩, h6⟩

theorem tied_hedged {k : Kit G} {N : ℕ} {α : Type} {fin : α → St G → Dn G β} {out : β → D G (Bool × Win)}
    {last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool} {X : Tables} {pq : QParts B W} {n : ℕ} {hist : List Point}
    {w : World (partyQ (G := G) pq) X} {t : Beside k N fin out last} (ht : Tied k N fin out last X pq n hist w t) (y : Bytes)
    (c : ℕ) : Tied k N fin out last X pq n hist w (t.hedged y c) :=
  { ht with
    below := ⟨ht.below.runs, ht.below.leads, ht.below.recs, ht.below.ring, ht.below.pk⟩
    procs := fun h => ⟨(ht.procs h).1, fun q p hq hp => let x := (ht.procs h).2 q p hq hp
      ⟨procTied_hedged x.1 y c, x.2⟩⟩
    ready := fun h q p hq hp => readyTied_hedged (ht.ready h q p hq hp) y c
    readyPhases := fun h p b rd hp hl l e a pool h1 h2 h3 h4 => ht.readyPhases h p b rd hp hl l e a pool h1 h2 h3 h4 }

theorem tied_seen {k : Kit G} {N : ℕ} {α : Type} {fin : α → St G → Dn G β} {out : β → D G (Bool × Win)}
    {last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool} {X : Tables} {pq : QParts B W} {n : ℕ} {hist : List Point}
    {w : World (partyQ (G := G) pq) X} {t : Beside k N fin out last} (ht : Tied k N fin out last X pq n hist w t)
    (x : List Bytes) : Tied k N fin out last X pq n hist w ((t.1, { t.2.1 with seen := x }, t.2.2) : Beside k N fin out last) :=
  { ht with
    committees := { ht.committees with }
    procs := fun h => ⟨(ht.procs h).1, fun q p hq hp => let y := (ht.procs h).2 q p hq hp; ⟨{ y.1 with }, y.2⟩⟩
    ready := fun h q p hq hp => ht.ready h q p hq hp
    disks := fun h => { ht.disks h with }
    ledger := { ht.ledger with }
    wire := { ht.wire with }
    approvals := fun h q p hq hp => { ht.approvals h q p hq hp with } }
end
end Refine.MoulinMajorityFull
