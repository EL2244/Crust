import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordTie
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type}

theorem procTied_held {pq : QParts B W} {K : Kem} {X : Tables} {s : St G} {d d' : Hosts G} {os : OnState G}
    {h : Party G} {p : Proc G} {q : SignerQ B W} (hpt : ProcTied pq K X s d os h p q) (hg : d'.grants = d.grants)
    (htr : ∀ e ∈ p.runs, (q.party.waiting e.1).isSome → ∃ τ ∈ d'.traces[e.2.c]?, TraceOf τ e.2) :
    ProcTied pq K X s d' os h p q :=
  { hpt with
    grants := hg ▸ hpt.grants
    traced := htr
    keyed := by rw [hg]; exact hpt.keyed
    joinRep := by rw [hg]; exact hpt.joinRep }

theorem readyTied_live {X : Tables} {pq : QParts B W} {d d' : Hosts G} {os : OnState G} {p : Proc G} {q : SignerQ B W}
    (hr : ReadyTied X pq d os p q)
    (hlive : ∀ (c : ℕ) (τ : Trace G), d.traces[c]? = some τ → τ.live = true → τ.joins = false →
      ∃ τ' ∈ d'.traces[c]?, τ'.live = true ∧ τ'.joins = false ∧ τ'.party = τ.party ∧ τ'.r.name = τ.r.name) :
    ReadyTied X pq d' os p q := by
  refine ⟨fun b rb hb => ?_, hr.2⟩
  obtain ⟨rd, h1, h2, h3, h4, τ, hτ, l1, j1, s1, n1⟩ := hr.1 b rb hb
  obtain ⟨τ', hτ', l2, j2, s2, n2⟩ := hlive rd.c τ hτ l1 j1
  exact ⟨rd, h1, h2, h3, h4, τ', hτ', l2, j2, s2.trans s1, n2.trans n1⟩

theorem wireTied_len {s : St G} {d d' : Hosts G} {ws : Wires G} (hw : WireTied s d ws)
    (hl : d'.traces.length = d.traces.length) : WireTied s d' ws :=
  { hw with traces := hl.trans hw.traces }

theorem tied_traces {k : Kit G} {N : ℕ} {fin : α → St G → Dn G β} {out : β → D G (Bool × Win)}
    {last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool} {X : Tables} {pq : QParts B W} {n : ℕ} {hist : List Point}
    {w : World (partyQ (G := G) pq) X} {t : Beside k N fin out last} (ht : Tied k N fin out last X pq n hist w t)
    (d' : Hosts G) (hpk : d'.pk = t.held.pk) (hro : d'.committees = t.held.committees) (hgr : d'.grants = t.held.grants)
    (hap : d'.approved = t.held.approved) (hdk : d'.disk = t.held.disk) (hsp : d'.spent = t.held.spent)
    (hop : d'.opened = t.held.opened) (hvo : d'.vouched = t.held.vouched)
    (hlen : d'.traces.length = t.held.traces.length)
    (hlive : ∀ (c : ℕ) (τ : Trace G), t.held.traces[c]? = some τ → τ.live = true → τ.joins = false →
      ∃ τ' ∈ d'.traces[c]?, τ'.live = true ∧ τ'.joins = false ∧ τ'.party = τ.party ∧ τ'.r.name = τ.r.name)
    (htraced : ∀ h q p, w.proc h = some q → t.st.procs h = some p → ∀ e ∈ p.runs, (q.party.waiting e.1).isSome →
      ∃ τ ∈ d'.traces[e.2.c]?, TraceOf τ e.2) :
    Tied k N fin out last X pq n hist w ((t.st, d', t.2.2) : Beside k N fin out last) := by
  have hap2 := aprr_of (s' := t.st) (w' := w) ht.ledger
    (fun h p hp => ⟨p, hp, fun _ hx => hx, fun _ _ hx => hx, rfl⟩) rfl rfl rfl
  refine { ht with
    pk := ⟨ht.pk.1, hpk.trans ht.pk.2.1, ht.pk.2.2⟩
    committees := ht.committees.congr rfl hro (fun _ hz => hz)
    procs := fun h => ⟨(ht.procs h).1, fun q p hq hp => ?_⟩
    ready := fun h q p hq hp => readyTied_live (ht.ready h q p hq hp) hlive
    disks := fun h => (ht.disks h).congr rfl rfl rfl hdk
    count := ⟨by show d'.traces.length ≤ 2 * n; rw [hlen]; exact ht.count.1, ht.count.2⟩
    ledger := ht.ledger.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hop hsp hvo hdk hro
      (fun h hh => by simp only [Beside.held]; rw [hgr]; exact ht.ledger.grants h hh) hap2.1 hap2.2
    wire := wireTied_len ht.wire hlen
    titles := fun g hg => ht.titles g (hgr ▸ hg)
    grantBytes := ht.grantBytes.mono (fun _ hz => hz) fun _ hg _ => hgr ▸ hg
    grantFacts := by show GrantFacts k t.st.committees d'.grants d'.disk; rw [hgr, hdk]; exact ht.grantFacts
    reports := ht.reports.mono (fun _ u => u) (fun _ u => u) (fun _ u => hdk ▸ u) (fun _ u => Or.inl u)
    named := fun h q p hq hp e he hw => (ht.named h q p hq hp e he hw).mono rfl (fun _ u => u) (fun _ u => u) (fun _ u => hdk ▸ u)
    approvals := fun h q p hq hp => (ht.approvals h q p hq hp).mono (fun _ hz => hz) hap }
  obtain ⟨a, b, c, e, f⟩ := (ht.procs h).2 q p hq hp
  exact ⟨procTied_held a hgr (htraced h q p hq hp), b, c, e, f⟩
end Refine.MoulinMajorityFull
