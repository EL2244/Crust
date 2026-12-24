import Refine.MoulinMajorityFull.Proof.ClaimKeepsDrop
import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordTie
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type}
variable {k : Kit G} {N : ℕ} {fin : α → St G → Dn G β} {out : β → D G (Bool × Win)}
  {last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool} {pq : QParts B W} {X : Tables}

def SignerQ.readied (q : SignerQ B W) (b : ℕ) (rb : B) : SignerQ B W :=
  { q with party := { q.party with ready := update q.party.ready b (some rb) } }
def Proc.readied (p : Proc G) (b : ℕ) (rd : ReadyOf G) : Proc G := { p with ready := (b, rd) :: p.ready }

theorem lookup_readied {p : Proc G} {b0 b : ℕ} {rd0 rd : ReadyOf G} (h : (p.readied b0 rd0).ready.lookup b = some rd) :
    (b = b0 ∧ rd = rd0) ∨ (b ≠ b0 ∧ p.ready.lookup b = some rd) := by
  simp only [Proc.readied, List.lookup_cons] at h
  by_cases e : b = b0
  · subst e; simp only [beq_self_eq_true] at h; exact Or.inl ⟨rfl, (Option.some_inj.mp h).symm⟩
  · rw [show (b == b0) = false by simp [e]] at h; exact Or.inr ⟨e, h⟩
theorem procs_put {s : St G} {h h' : Party G} {p p' : Proc G} (e : (s.put h p).procs h' = some p') :
    (h' = h ∧ p' = p) ∨ (h' ≠ h ∧ s.procs h' = some p') := by
  by_cases c : h' = h
  · subst c; left; exact ⟨rfl, by simpa [St.put] using e.symm⟩
  · right; exact ⟨c, by simpa [St.put, update_of_ne c] using e⟩
theorem proc_update {σ : Type} {f : Party G → Option σ} {h h' : Party G} {q q' : σ} (e : update f h (some q) h' = some q') :
    (h' = h ∧ q' = q) ∨ (h' ≠ h ∧ f h' = some q') := by
  by_cases c : h' = h
  · subst c; left; exact ⟨rfl, by simpa using e.symm⟩
  · right; exact ⟨c, by simpa [update_of_ne c] using e⟩

theorem tied_addReady {n : ℕ} {hist : List Point} {w : World (partyQ (G := G) pq) X} {t : Beside k N fin out last}
    {h : Party G} {q : SignerQ B W} {p : Proc G} {b0 : ℕ} {rd0 : ReadyOf G} {rb0 : B}
    (ht : Tied k N fin out last X pq n hist w t) (hq : w.proc h = some q) (hp : t.st.procs h = some p)
    (hsound : q.party.host.sound = true) (hrange : q.party.InRange b0)
    (hown : ∀ e ∈ p.runs, q.party.waiting e.1 = none → e.2.owner ≠ b0)
    (hnew : rd0.sid = (pq.ops X).sid rb0 ∧ rd0.named = List.ofFn ((pq.ops X).keyShare rb0) ∧
      (∃ H keep pool, EndedL t.below rd0.c H keep (some pool) ∧ H.l.party = rd0.party ∧
        H.l.sid = rd0.sid ∧ ReadyAs (pq.ops X) rb0 pool ∧ (∃ S key K, H.l.task = .batch S key K) ∧
        (∀ S key K, H.l.task = .batch S key K → key = pool.key) ∧ H.l.party ∈ H.l.task.parties ∧
        (∀ τ, 32 ≤ τ → pool.image τ = none) ∧ ∃ dL : Duty G, pq.readyIs X rb0 H keep dL pool) ∧
      ∃ τ ∈ t.held.traces[rd0.c]?, τ.live = true ∧ τ.joins = false ∧ τ.party = rd0.party ∧ τ.r.name = rd0.named)
    (hhost : k.host rd0.party = h) (hhon : rd0.party ∉ G.corrupt) (hlt : rd0.c < t.st.links)
    (hruns : ∀ h' p', t.st.procs h' = some p' → ∀ e ∈ p'.runs, e.2.c ≠ rd0.c)
    (hrdy : ∀ h' p', t.st.procs h' = some p' → ∀ b rd, p'.ready.lookup b = some rd → rd.c ≠ rd0.c)
    (hled : ∃ d, (h, (w.started h).1, (p.number, b0), d) ∈ w.ledger.runs ∧ decodeParts d = some rd0.parts ∧
      (∀ d', (h, (w.started h).1, (p.number, b0), d') ∈ w.ledger.runs → d' = d) ∧ rd0.named = rd0.parts.getD 5 [] ∧
      ∃ x ∈ t.st.committees, x.1 = G.committee rd0.party ∧ x.2.2 = rd0.parts.getD 3 [])
    (hwaves : ∀ H keep pool, EndedL t.below rd0.c H keep (some pool) →
      (∃ d0, (h, (w.started h).1, (p.number, b0), d0) ∈ w.ledger.runs ∧ (∀ j, w.SignsIn d0 j ↔ j ∈ H.l.task.parties) ∧
        ∃ a' rec, w.HoldsShare k h a' rec ∧ List.ofFn a' = rd0.parts.getD 3 [] ∧ rec.called = rd0.parts.getD 5 [] ∧
          ∃ z : Party G × KeyInfo × Vals, t.state.stored[t.st.placeOf h a']? = some z ∧ z.2.1.keyNo = pool.key.keyNo) ∧
      3 ≤ H.l.n ∧ (onlineRunOf rd0).ListedAll t.st.committees H.l.task) :
    Tied k N fin out last X pq n hist ({ w with proc := update w.proc h (some (q.readied b0 rb0)) } : World (partyQ pq) X)
      ((t.st.put h (p.readied b0 rd0), t.held, t.2.2) : Beside k N fin out last) := by
  obtain ⟨hpt, hc, hk1, hk2, hf⟩ := (ht.procs h).2 q p hq hp
  obtain ⟨hlb, hl1, hl2⟩ := ht.linksOnce
  have hpp : ∀ h₁ p₁, (t.st.put h (p.readied b0 rd0)).procs h₁ = some p₁ → ∃ p₀, t.st.procs h₁ = some p₀ ∧ p₁.runs = p₀.runs ∧
      p₁.number = p₀.number ∧ p₁.approved = p₀.approved ∧ ∀ b rd, p₁.ready.lookup b = some rd →
        (h₁ = h ∧ b = b0 ∧ rd = rd0 ∧ p₀ = p) ∨ p₀.ready.lookup b = some rd := by
    intro h₁ p₁ e
    rcases procs_put e with ⟨rfl, rfl⟩ | ⟨-, e'⟩
    · exact ⟨p, hp, rfl, rfl, rfl, fun b rd hb => (lookup_readied hb).elim (fun u => Or.inl ⟨rfl, u.1, u.2, rfl⟩) fun u => Or.inr u.2⟩
    · exact ⟨p₁, e', rfl, rfl, rfl, fun _ _ hb => Or.inr hb⟩
  have hqq : ∀ h₁ q₁, update w.proc h (some (q.readied b0 rb0)) h₁ = some q₁ → ∃ q₀, w.proc h₁ = some q₀ ∧
      q₁.party.approvals = q₀.party.approvals ∧ q₁.party.committee = q₀.party.committee ∧ q₁.party.started = q₀.party.started ∧
      q₁.party.waiting = q₀.party.waiting := by
    intro h₁ q₁ e
    rcases proc_update e with ⟨rfl, rfl⟩ | ⟨-, e'⟩
    · exact ⟨q, hq, rfl, rfl, rfl, rfl⟩
    · exact ⟨q₁, e', rfl, rfl, rfl, rfl⟩
  have hlive : ∀ h', update w.proc h (some (q.readied b0 rb0)) h' ≠ none → w.proc h' ≠ none := by
    intro h' hne
    obtain ⟨q₁, e⟩ := Option.ne_none_iff_exists'.1 hne
    obtain ⟨q₀, e0, -⟩ := hqq h' q₁ e
    rw [e0]; exact Option.some_ne_none _
  have hled' : LedgerTied k X (t.st.put h (p.readied b0 rd0)) t.held t.state
      ({ w with proc := update w.proc h (some (q.readied b0 rb0)) } : World (partyQ pq) X) := by
    refine LedgerTied.congr ht.ledger rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (fun h' hne => ht.ledger.grants h' (hlive h' hne)) (fun h₁ p₁ e nm m hm => ?_) (fun h₁ p₁ e b rd hb => ?_)
    · obtain ⟨p₀, e0, -, -, ea, -⟩ := hpp h₁ p₁ e
      exact ht.ledger.approved h₁ p₀ e0 nm m (ea ▸ hm)
    · obtain ⟨p₀, e0, -, en, -, er⟩ := hpp h₁ p₁ e
      rw [en]
      rcases er b rd hb with ⟨rfl, rfl, rfl, rfl⟩ | u
      · exact hled
      · exact ht.ledger.readyRuns h₁ p₀ e0 b rd u
  have hpt' : ProcTied pq k.K X (t.st.put h (p.readied b0 rd0)) t.held t.below h (p.readied b0 rd0) (q.readied b0 rb0) := by
    have h0 := procTied_congr hpt (s' := t.st.put h (p.readied b0 rd0)) ⟨rfl, rfl, rfl⟩
    refine { h0 with
      mem := PartyTie.moved' h0.mem _ ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ rfl rfl h0.mem.keygens ⟨rfl, rfl, rfl⟩
      closed := fun e he hw => ?_
      cleared := fun hs => absurd (hsound.symm.trans hs) (by decide) }
    obtain ⟨a, b, c⟩ := h0.closed e he hw
    exact ⟨a, b, (update_of_ne (hown e he hw) _ _).trans c⟩
  have hrd' : ReadyTied X pq t.held t.below (p.readied b0 rd0) (q.readied b0 rb0) := by
    obtain ⟨r1, r2⟩ := ht.ready h q p hq hp
    refine ⟨fun b rb hb => ?_, fun b rd hd hb => ?_⟩
    · by_cases e : b = b0
      · subst e
        obtain rfl : rb0 = rb := by simpa [SignerQ.readied] using hb
        exact ⟨rd0, by simp [Proc.readied], hnew⟩
      · obtain ⟨rd, u, v⟩ := r1 b rb ((update_of_ne e _ _).symm.trans hb)
        exact ⟨rd, by simp only [Proc.readied, List.lookup_cons, show (b == b0) = false by simp [e]]; exact u, v⟩
    · rcases lookup_readied hb with ⟨rfl, -⟩ | ⟨e, u⟩
      · simp [SignerQ.readied]
      · show (update q.party.ready b0 (some rb0) b).isSome
        rw [update_of_ne e]; exact r2 b rd hd u
  refine { ht with
    committees := ht.committees.congr rfl rfl (fun _ h => h)
    procs := fun h' => ⟨?p1, fun q₁ p₁ h1 h2 => ?p2⟩
    ready := fun h' q₁ p₁ h1 h2 => ?ready
    disks := fun h' => (ht.disks h').congr rfl rfl rfl rfl
    ledger := hled'
    stored := ⟨ht.stored.keys, ht.stored.once, ht.stored.honest⟩
    wire := ht.wire.congr rfl rfl rfl rfl
    below := ⟨ht.below.runs, ht.below.leads, ht.below.recs, ht.below.ring, ht.below.pk⟩
    joinSeen := fun h' q₁ h1 a e ha => let ⟨q₀, e0, ea, _⟩ := hqq h' q₁ h1; ht.joinSeen h' q₀ e0 a e (ea ▸ ha)
    named := fun h' q₁ p₁ h1 h2 e he hw => let ⟨q₀, e0, _, _, _, ew⟩ := hqq h' q₁ h1
      let ⟨p₀, f0, er, _⟩ := hpp h' p₁ h2; ht.named h' q₀ p₀ e0 f0 e (er ▸ he) (ew ▸ hw)
    numbered := ⟨ht.numbered.1, fun h' hne => ht.numbered.2 h' (hlive h' hne)⟩
    hosted := fun h' p₁ h2 => ?hosted
    honestParties := fun h' p₁ h2 => ?honest
    takes := fun h' q₁ h1 => let ⟨q₀, e0, ea, er, _⟩ := hqq h' q₁ h1
      ⟨er ▸ (ht.takes h' q₀ e0).1, ea ▸ (ht.takes h' q₀ e0).2⟩
    approvalBytes := fun h' q₁ h1 => let ⟨q₀, e0, ea, _⟩ := hqq h' q₁ h1; ea ▸ ht.approvalBytes h' q₀ e0
    started := fun h' q₁ h1 => let ⟨q₀, e0, _, er, _⟩ := hqq h' q₁ h1; (ht.started h' q₀ e0).trans er.symm
    approvals := fun h' q₁ p₁ h1 h2 => ?approvals
    linksOnce := ⟨fun h₁ p₁ e => ?l1, fun h₁ p₁ h₂ p₂ e1 e2 e he e' he' hcc => ?l2, fun h₁ p₁ h₂ p₂ e1 e2 e he b rd hb => ?l3⟩
    readyOnce := fun h₁ p₁ h₂ p₂ b rd b' rd' e1 e2 hb hb' hcc => ?once
    readyPhases := fun h₁ p₁ b rd e hb l e' a pool hl he ha hk => ?waves
    bounded := fun h' q₁ h1 => ?bounded
    wroteFresh := fun h' q₁ a P y h1 hw hP => let ⟨q₀, e0, _, _, es, _⟩ := hqq h' q₁ h1
      es ▸ ht.wroteFresh h' q₀ a P y e0 hw hP
    homes := fun h' p₁ h2 e he hk => let ⟨p₀, f0, er, _⟩ := hpp h' p₁ h2; ht.homes h' p₀ f0 e (er ▸ he) hk }
  case p1 =>
    by_cases e : h' = h
    · subst e; simp [Beside.st, St.put]
    · simp only [update_of_ne e, Beside.st, St.put]; exact (ht.procs h').1
  case p2 =>
    rcases proc_update h1 with ⟨rfl, rfl⟩ | ⟨e, h1'⟩ <;> rcases procs_put h2 with ⟨e', rfl⟩ | ⟨e', h2'⟩
    · exact ⟨hpt', hc, hk1, hk2, hf⟩
    · exact absurd rfl e'
    · exact absurd e' e
    · obtain ⟨a, b⟩ := (ht.procs h').2 q₁ p₁ h1' h2'
      exact ⟨procTied_congr a ⟨rfl, rfl, rfl⟩, b⟩
  case ready =>
    rcases proc_update h1 with ⟨rfl, rfl⟩ | ⟨e, h1'⟩ <;> rcases procs_put h2 with ⟨e', rfl⟩ | ⟨e', h2'⟩
    · exact hrd'
    · exact absurd rfl e'
    · exact absurd e' e
    · exact ht.ready h' q₁ p₁ h1' h2'
  case hosted =>
    obtain ⟨p₀, f0, er, -, -, ey⟩ := hpp h' p₁ h2
    refine ⟨fun e he => (ht.hosted h' p₀ f0).1 e (er ▸ he), fun b rd hb => ?_⟩
    rcases ey b rd hb with ⟨rfl, -, rfl, -⟩ | u
    exacts [hhost, (ht.hosted h' p₀ f0).2 b rd u]
  case honest =>
    obtain ⟨p₀, f0, er, -, -, ey⟩ := hpp h' p₁ h2
    refine ⟨fun e he => (ht.honestParties h' p₀ f0).1 e (er ▸ he), fun b rd hb => ?_⟩
    rcases ey b rd hb with ⟨-, -, rfl, -⟩ | u
    exacts [hhon, (ht.honestParties h' p₀ f0).2 b rd u]
  case approvals =>
    rcases proc_update h1 with ⟨rfl, rfl⟩ | ⟨e, h1'⟩ <;> rcases procs_put h2 with ⟨e', rfl⟩ | ⟨e', h2'⟩
    · exact { ht.approvals h' q p hq hp with }
    · exact absurd rfl e'
    · exact absurd e' e
    · exact ht.approvals h' q₁ p₁ h1' h2'
  case l1 =>
    obtain ⟨p₀, f0, er, -, -, ey⟩ := hpp h₁ p₁ e
    refine ⟨fun x hx => (hlb h₁ p₀ f0).1 x (er ▸ hx), fun b rd hb => ?_⟩
    rcases ey b rd hb with ⟨-, -, rfl, -⟩ | u
    exacts [hlt, (hlb h₁ p₀ f0).2 b rd u]
  case l2 =>
    obtain ⟨p₀, f0, er, -⟩ := hpp h₁ p₁ e1
    obtain ⟨p₀', f0', er', -⟩ := hpp h₂ p₂ e2
    exact hl1 h₁ p₀ h₂ p₀' f0 f0' e (er ▸ he) e' (er' ▸ he') hcc
  case l3 =>
    obtain ⟨p₀, f0, er, -⟩ := hpp h₁ p₁ e1
    obtain ⟨p₀', f0', -, -, -, ey⟩ := hpp h₂ p₂ e2
    rcases ey b rd hb with ⟨-, -, rfl, -⟩ | u
    exacts [hruns h₁ p₀ f0 e (er ▸ he), hl2 h₁ p₀ h₂ p₀' f0 f0' e (er ▸ he) b rd u]
  case once =>
    obtain ⟨p₀, f0, -, -, -, ey⟩ := hpp h₁ p₁ e1
    obtain ⟨p₀', f0', -, -, -, ey'⟩ := hpp h₂ p₂ e2
    rcases ey b rd hb with ⟨a1, a2, rfl, -⟩ | u <;> rcases ey' b' rd' hb' with ⟨b1, b2, b3, -⟩ | u'
    · exact ⟨b1.trans a1.symm, b2.trans a2.symm⟩
    · exact absurd hcc (hrdy h₂ p₀' f0' b' rd' u')
    · exact absurd (hcc.symm.trans (congrArg ReadyOf.c b3)) (hrdy h₁ p₀ f0 b rd u)
    · exact ht.readyOnce h₁ p₀ h₂ p₀' b rd b' rd' f0 f0' u u' hcc
  case waves =>
    obtain ⟨p₀, f0, -, en, -, ey⟩ := hpp h₁ p₁ e
    rw [en]
    rcases ey b rd hb with ⟨rfl, rfl, rfl, rfl⟩ | u
    · obtain ⟨-, -, ⟨H, keep, pool0, hE, -⟩, -⟩ := hnew
      obtain ⟨u1, u2, u3⟩ := hwaves H keep pool0 hE
      obtain ⟨l0, e0, a0, hl0, hS, -, hat, ha0, -, -, hdt, hk0, -⟩ := hE
      obtain rfl : l0 = l := Option.some_inj.mp (hl0.symm.trans hl)
      obtain rfl : e0 = e' := Sum.inr.inj (hat.symm.trans he)
      obtain rfl : a0 = a := Option.some_inj.mp (ha0.symm.trans ha)
      obtain rfl : pool0 = pool := by simpa using hk0.symm.trans hk
      rw [hdt]; exact ⟨u1, le_of_le_of_eq u2 hS.n.symm, u3⟩
    · exact ht.readyPhases h₁ p₀ b rd f0 u l e' a pool hl he ha hk
  case bounded =>
    rcases proc_update h1 with ⟨rfl, rfl⟩ | ⟨-, h1'⟩
    · obtain ⟨a, b, c, d⟩ := ht.bounded h' q hq
      refine ⟨a, b, c, fun r hr => ?_⟩
      by_cases e : r = b0
      · subst e; exact hrange
      · exact d r (by rw [← update_of_ne e (some rb0) q.party.ready]; exact hr)
    · exact ht.bounded h' q₁ h1'
end Refine.MoulinMajorityFull
