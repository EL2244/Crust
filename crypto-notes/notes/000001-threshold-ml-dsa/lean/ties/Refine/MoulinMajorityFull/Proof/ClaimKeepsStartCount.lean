import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordTie
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type}
variable {k : Kit G} {N : ℕ} {fin : α → St G → Dn G β} {out : β → D G (Bool × Win)}
  {last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool} {X : Tables} {pq : QParts B W}

theorem tied_counted {n : ℕ} {hist hist' : List Point} {w : World (partyQ (G := G) pq) X} {t : Beside k N fin out last} {h : Party G} {q q' : SignerQ B W}
    {p p' : Proc G} {x : Public} {z : Shown} {d' : Hosts G} {new : Bool} {dd : Bytes}
    (hxs : x = if new then .join dd else .start dd) (hpass : w.Passes k N h x) (ht : Tied k N fin out last X pq n hist w t)
    (hh : ∀ z ∈ hist, z ∈ hist') (hq : w.proc h = some q) (hp : t.st.procs h = some p) (hf : q'.party.host.files = w.disk h)
    (hro : q'.party.committee = q.party.committee) (hready : ReadyTied X pq d' t.below p' q')
    (happ : ApprovedTied X hist' d' h p' q')
    (hoapp : ∀ h', h' ≠ h → ∀ q₁ p₁, w.proc h' = some q₁ → t.st.procs h' = some p₁ →
      ApprovedTied X hist t.held h' p₁ q₁ → ApprovedTied X hist' d' h' p₁ q₁)
    (hcalls : p'.calls = p.calls + 1) (hkg : q'.keyGens ≤ n + 1 ∧ q'.party.keyGens ≤ n + 1)
    (hpt : ProcTied pq k.K X (t.st.put h p') d' t.below h p' q')
    (hoth : ∀ h', h' ≠ h → ∀ q₁ p₁, w.proc h' = some q₁ → t.st.procs h' = some p₁ →
      ProcTied pq k.K X t.st t.held t.below h' p₁ q₁ → ProcTied pq k.K X (t.st.put h p') d' t.below h' p₁ q₁)
    (hd : d'.pk = t.held.pk ∧ d'.committees = t.held.committees ∧ d'.disk = t.held.disk ∧ d'.traces = t.held.traces)
    (hled : LedgerTied k X (t.st.put h p') d' t.state (w.take h x (.ok (z, q'))).2)
    (hgood : ∀ z ∈ hist', ¬ Bad X z) (hz : ∀ y v, z ≠ .started (some y) v)
    (htitles : ∀ g ∈ d'.grants, g.r.name ≠ [] → ∀ x ∈ t.st.committees, ∀ y ∈ t.st.committees, x.2.2 = g.r.committee →
      y.2.2 = g.new → titleOf x.2.1 = titleOf y.2.1)
    (hzr : ∀ rb, z ≠ .report rb)
    (hhost : (∀ e ∈ p'.runs, k.host e.2.party = h) ∧ ∀ b rd, p'.ready.lookup b = some rd → k.host rd.party = h)
    (htakes : q'.Takes X)
    (hgf : GrantFacts k t.st.committees d'.grants d'.disk := by exact ht.grantFacts)
    (hgb : ∀ g ∈ d'.grants, g.r.name ≠ [] → g ∈ t.held.grants ∨ GrantFrom X hist' t.st.committees g := by
      exact fun _ hg _ => Or.inl hg)
    (hab : q'.party.approvals = q.party.approvals ∨ ApprovalBytes X hist' q'.party.approvals := by exact Or.inl rfl)
    (hlinks : (∀ e ∈ p'.runs, e ∈ p.runs) ∧ ∀ b rd, p'.ready.lookup b = some rd → p.ready.lookup b = some rd := by
      exact ⟨fun _ h => h, fun _ _ h => h⟩)
    (hbd : (q'.party.started = q.party.started ∧ q'.party.waiting = q.party.waiting ∧ q'.party.phases = q.party.phases ∧
      q'.party.ready = q.party.ready) ∨ q'.party.Bounded := by exact Or.inl ⟨rfl, rfl, rfl, rfl⟩)
    (hsq : q.party.started ≤ q'.party.started := by exact le_rfl)
    (hpn : p'.number = p.number := by first | rfl | simp)
    (hwait : ∀ c, (q'.party.waiting c).isSome → (q.party.waiting c).isSome := by exact fun _ h => h)
    (hjs : q'.party.approvals.new = q.party.approvals.new ∨ ∀ a e, q'.party.approvals.new a = some e →
      ∃ (rho : Shared.Gauss.Key) (T : Vec 6 Fq), e.1.key = List.ofFn rho ++ packT T ∧
        (Sum.inr (Fun.hash (encode (label "key" :: [List.ofFn rho, packT T, X.imageOf rho T]))) : Point) ∈ hist' := by
      exact Or.inl rfl) :
    Tied k N fin out last X pq (n + 1) hist' (w.take h x (.ok (z, q'))).2 ((St.count k h new dd z (t.st.put h p'), d', t.2.2) : Beside k N fin out last) := by
  rw [take_keep w h x z q' hf (ht.fit h)] at hled ⊢
  refine { ht with
    pk := ⟨ht.pk.1, hd.1.trans ht.pk.2.1, ht.pk.2.2⟩
    committees := ?_
    procs := fun h' => ?_
    ready := fun h' q₁ p₁ h1 h2 => ?_
    disks := fun h' => (ht.disks h').congr rfl rfl rfl hd.2.2.1
    count := ⟨?_, ?_, by show t.state.attemptsSpent ≤ 32 * (n + 1); have := ht.count.2.2; omega⟩
    ledger := { hled with }
    stored := ⟨fun e he => ht.stored.keys e he, fun e he e' he' => ht.stored.once e he e' he', fun e he => ht.stored.honest e he⟩
    below := by
      have hcaps := hpass.2.2.2.2.2.2.2
      have hkc : 256 * (St.count k h new dd z (t.st.put h p')).keygen ≤ k.m := by
        show 256 * ((t.st.put h p').keygen + if taskKind dd = [1] ∨ taskKind dd = [3] then 1 else 0) ≤ k.m
        split_ifs with hk
        · have e1 := (hcaps dd (by subst hxs; cases new <;> simp)).1 hk
          rw [← ht.caps.1] at e1
          exact e1
        · simpa [St.put] using ht.below.ring.2
      refine ⟨ht.below.runs, fun c => (ht.below.leads c).trans ?_, ht.below.recs,
        ⟨ht.below.ring.1.trans (Nat.mul_le_mul_left _
          (show t.st.keygen ≤ t.st.keygen + _ from Nat.le_add_right _ _)), hkc⟩, ht.below.pk⟩
      split_ifs <;> simp only [St.count, St.put] <;> first | exact le_rfl | exact Nat.le_add_right _ _
    wire := ht.wire.congr rfl rfl rfl hd.2.2.2
    started := fun h' q₁ h1 => ?_
    approvals := fun h' q₁ p₁ h1 h2 => ?_
    good := hgood
    titles := htitles
    grantFacts := hgf
    caps := by
      have hc3 := St.count_caps k w (t.st.put h p') (fun d j => by exact lists_iff ht.committees d j) ht.caps.1 ht.caps.2.1 ht.caps.2.2 h new dd z
        ⟨h, (w.started h).1, (w.started h).2, x, z, w.disk h⟩ hxs rfl
      obtain ⟨c1, c2, c3⟩ := hc3
      refine ⟨c1, c2.trans ?_, c3.trans ?_⟩ <;> rfl
    reports := ht.reports.cons _ rfl (fun rb hb => hzr rb hb) hd.2.2.1
    numbered := by
      refine ⟨fun e he => ?_, fun h' hh' => ?_⟩
      · rcases List.mem_cons.1 he with rfl | he
        · exact ht.numbered.2 h (by rw [hq]; exact Option.some_ne_none _)
        · exact ht.numbered.1 e he
      · by_cases e : h' = h
        · subst e; exact ht.numbered.2 h' (by rw [hq]; exact Option.some_ne_none _)
        · exact ht.numbered.2 h' (by simpa [update_of_ne e] using hh')
    hosted := fun h' p₁ hp₁ => by
      by_cases e : h' = h
      · subst e
        have : p₁ = p' := by simpa [Beside.st, St.count, St.put] using hp₁.symm
        subst this; exact hhost
      · exact ht.hosted h' p₁ (by simpa [Beside.st, St.count, St.put, update_of_ne e] using hp₁)
    honestParties := fun h' p₁ hp₁ => by
      by_cases e : h' = h
      · subst e
        have : p₁ = p' := by simpa [Beside.st, St.count, St.put] using hp₁.symm
        subst this
        obtain ⟨a, b⟩ := ht.honestParties h' p hp
        exact ⟨fun e' he => a e' (hlinks.1 e' he), fun b' rd hb => b b' rd (hlinks.2 b' rd hb)⟩
      · exact ht.honestParties h' p₁ (by simpa [Beside.st, St.count, St.put, update_of_ne e] using hp₁)
    wired := ht.wired
    linksOnce := by
      have hpp : ∀ h₁ p₁, (t.st.put h p').procs h₁ = some p₁ → ∃ p₀, t.st.procs h₁ = some p₀ ∧
          (∀ e ∈ p₁.runs, e ∈ p₀.runs) ∧ ∀ b rd, p₁.ready.lookup b = some rd → p₀.ready.lookup b = some rd := by
        intro h₁ p₁ hp₁
        by_cases e : h₁ = h
        · subst e
          have : p₁ = p' := by simpa [St.put] using hp₁.symm
          subst this; exact ⟨p, hp, hlinks⟩
        · exact ⟨p₁, by simpa [St.put, update_of_ne e] using hp₁, fun _ h => h, fun _ _ h => h⟩
      obtain ⟨hb, hd1, hd2⟩ := ht.linksOnce
      refine ⟨fun h₁ p₁ hp₁ => ?_, fun h₁ p₁ h₂ p₂ hp₁ hp₂ e he e' he' hc => ?_, fun h₁ p₁ h₂ p₂ hp₁ hp₂ e he b rd hrd => ?_⟩
      · obtain ⟨p₀, h0, hr, hy⟩ := hpp h₁ p₁ hp₁
        exact ⟨fun e he => (hb h₁ p₀ h0).1 e (hr e he), fun b rd hrd => (hb h₁ p₀ h0).2 b rd (hy b rd hrd)⟩
      · obtain ⟨p₀, h0, hr, -⟩ := hpp h₁ p₁ hp₁
        obtain ⟨p₀', h0', hr', -⟩ := hpp h₂ p₂ hp₂
        exact hd1 h₁ p₀ h₂ p₀' h0 h0' e (hr e he) e' (hr' e' he') hc
      · obtain ⟨p₀, h0, hr, -⟩ := hpp h₁ p₁ hp₁
        obtain ⟨p₀', h0', -, hy'⟩ := hpp h₂ p₂ hp₂
        exact hd2 h₁ p₀ h₂ p₀' h0 h0' e (hr e he) b rd (hy' b rd hrd)
    grantBytes := fun g hg hn => (hgb g hg hn).elim (fun u => (ht.grantBytes g u hn).mono hh) id
    approvalBytes := fun h' q₁ hq₁ => by
      by_cases e : h' = h
      · subst e; simp only [update_self] at hq₁; obtain rfl := Option.some_inj.mp hq₁
        exact hab.elim (fun u => u ▸ (ht.approvalBytes h' q hq).mono hh) id
      · simp only [update_of_ne e] at hq₁; exact (ht.approvalBytes h' q₁ hq₁).mono hh
    startsHeld := fun e he d hc => by
      rcases List.mem_cons.1 he with rfl | he
      · have hadm := hpass.2.2.2.2.2.1
        rw [show x = .start d from hc] at hadm
        obtain ⟨p₀, hp₀, hh₀, -⟩ := hadm
        exact ⟨p₀, hp₀, hh₀⟩
      · exact ht.startsHeld e he d hc
    takes := fun h' q₁ hq₁ => by
      by_cases e : h' = h
      · subst e; simp only [update_self] at hq₁; obtain rfl := Option.some_inj.mp hq₁; exact htakes
      · simp only [update_of_ne e] at hq₁; exact ht.takes h' q₁ hq₁
    bounded := fun h' q₁ hq₁ => by
      by_cases e : h' = h
      · subst e; simp only [update_self] at hq₁; obtain rfl := Option.some_inj.mp hq₁
        exact hbd.elim (fun ⟨e1, e2, e3, e4⟩ => by
          have hb := ht.bounded h' q hq
          unfold PartyQ.Bounded PartyQ.InRange at hb ⊢; rw [e1, e2, e3, e4]; exact hb) id
      · simp only [update_of_ne e] at hq₁; exact ht.bounded h' q₁ hq₁
    wroteFresh := fun h' q₁ a P y hq₁ hwr hP => by
      rw [ledger_cons w _ _ rfl, step_wrote _ _ (by show w.ledger.disks h = w.disk h; rw [ht.ledger.disks])] at hwr
      by_cases e : h' = h
      · subst e; simp only [update_self] at hq₁; obtain rfl := Option.some_inj.mp hq₁
        exact (ht.wroteFresh h' q a P y hq hwr hP).trans hsq
      · simp only [update_of_ne e] at hq₁; exact ht.wroteFresh h' q₁ a P y hq₁ hwr hP
    homes := fun h' p₁ hp₁ e he hk => by
      by_cases e' : h' = h
      · subst e'
        have : p₁ = p' := by simpa [Beside.st, St.count, St.put] using hp₁.symm
        subst this; exact ht.homes h' p hp e (hlinks.1 e he) hk
      · exact ht.homes h' p₁ (by simpa [Beside.st, St.count, St.put, update_of_ne e'] using hp₁) e he hk
    keysSeen := fun e he => hh _ (ht.keysSeen e he)
    named := fun h₁ q₁ p₁ hq₁ hp₁ e he hwt => by
      by_cases e' : h₁ = h
      · subst e'; simp only [update_self] at hq₁; obtain rfl := Option.some_inj.mp hq₁
        have : p₁ = p' := by simpa [Beside.st, St.count, St.put] using hp₁.symm
        subst this
        exact (ht.named h₁ q p hq hp e (hlinks.1 e he) (hwait _ hwt)).mono rfl (fun _ a => a) (fun _ a => a)
          (fun y hy => by show y ∈ d'.disk; rw [hd.2.2.1]; exact hy)
      · simp only [update_of_ne e'] at hq₁
        exact (ht.named h₁ q₁ p₁ hq₁ (by simpa [Beside.st, St.count, St.put, update_of_ne e'] using hp₁) e he hwt).mono rfl
          (fun _ a => a) (fun _ a => a) (fun y hy => by show y ∈ d'.disk; rw [hd.2.2.1]; exact hy)
    readyOnce := by
      have hpp : ∀ h₁ p₁, (t.st.put h p').procs h₁ = some p₁ → ∃ p₀, t.st.procs h₁ = some p₀ ∧
          ∀ b rd, p₁.ready.lookup b = some rd → p₀.ready.lookup b = some rd := by
        intro h₁ p₁ hp₁
        by_cases e : h₁ = h
        · subst e
          have : p₁ = p' := by simpa [St.put] using hp₁.symm
          subst this; exact ⟨p, hp, hlinks.2⟩
        · exact ⟨p₁, by simpa [St.put, update_of_ne e] using hp₁, fun _ _ h => h⟩
      intro h₁ p₁ h₂ p₂ b rd b' rd' hp₁ hp₂ hb hb' hc
      obtain ⟨p₀, h0, hy⟩ := hpp h₁ p₁ hp₁
      obtain ⟨p₀', h0', hy'⟩ := hpp h₂ p₂ hp₂
      exact ht.readyOnce h₁ p₀ h₂ p₀' b rd b' rd' h0 h0' (hy b rd hb) (hy' b' rd' hb') hc
    readyPhases := fun h₁ p₁ b rd hp₁ hb l e a pool hl he ha hk => by
      obtain ⟨p₀, h0, hy, hnum⟩ : ∃ p₀, t.st.procs h₁ = some p₀ ∧
          (∀ b rd, p₁.ready.lookup b = some rd → p₀.ready.lookup b = some rd) ∧ p₁.number = p₀.number := by
        by_cases e : h₁ = h
        · subst e
          have : p₁ = p' := by simpa [Beside.st, St.count, St.put] using hp₁.symm
          subst this; exact ⟨p, hp, hlinks.2, hpn⟩
        · exact ⟨p₁, by simpa [Beside.st, St.count, St.put, update_of_ne e] using hp₁, fun _ _ h => h, rfl⟩
      obtain ⟨⟨d0, hr, hs, a', rec, hrec, e3, e5, z0, hz0, hk⟩, hn, hl⟩ :=
        ht.readyPhases h₁ p₀ b rd h0 (hy b rd hb) l e a pool hl he ha hk
      refine ⟨⟨d0, ?_, hs, a', rec, hrec, e3, e5, z0, hz0, hk⟩, hn, hl⟩
      rw [ledger_cons w _ _ rfl, hnum]; exact step_runs_mono _ _ _ hr
    joinSeen := fun h' q₁ hq₁ a e he => by
      by_cases e' : h' = h
      · subst e'; simp only [update_self] at hq₁; obtain rfl := Option.some_inj.mp hq₁
        exact hjs.elim (fun hj => by
          rw [hj] at he; obtain ⟨rho, T, e1, e2⟩ := ht.joinSeen h' q hq a e he; exact ⟨rho, T, e1, hh _ e2⟩) (fun hj => hj a e he)
      · simp only [update_of_ne e'] at hq₁
        obtain ⟨rho, T, e1, e2⟩ := ht.joinSeen h' q₁ hq₁ a e he
        exact ⟨rho, T, e1, hh _ e2⟩ }
  · exact ht.committees.congr rfl hd.2.1 hh
  · by_cases e : h' = h
    · subst e
      refine ⟨by simp [Beside.st, St.count, St.put], fun q₁ p₁ h1 h2 => ?_⟩
      simp only [update_self] at h1
      simp only [Beside.st, St.count, St.put, update_self] at h2
      obtain rfl := Option.some_inj.mp h1
      obtain rfl := Option.some_inj.mp h2
      obtain ⟨-, hc, -, -, -⟩ := (ht.procs h').2 q p hq hp
      refine ⟨{ hpt with mem := { hpt.mem with } }, ?_, hkg.1, hkg.2, hf⟩
      simp only [update_self]; rw [hc, hcalls]
    · refine ⟨?_, fun q₁ p₁ h1 h2 => ?_⟩
      · simp only [update_of_ne e, Beside.st, St.count, St.put]; exact (ht.procs h').1
      · simp only [update_of_ne e] at h1
        have h2' : t.st.procs h' = some p₁ := by simpa [Beside.st, St.count, St.put, update_of_ne e] using h2
        obtain ⟨a, b, c, d, f⟩ := (ht.procs h').2 q₁ p₁ h1 h2'
        exact ⟨let hx := hoth h' e q₁ p₁ h1 h2' a; { hx with mem := { hx.mem with } }, by simp only [update_of_ne e]; exact b, by omega,
          by omega, f⟩
  · by_cases e : h' = h
    · subst e
      simp only [update_self] at h1
      have h2' : p₁ = p' := by simpa [Beside.st, St.count, St.put] using h2.symm
      obtain rfl := Option.some_inj.mp h1; subst h2'; exact hready
    · simp only [update_of_ne e] at h1
      have h2' : t.st.procs h' = some p₁ := by simpa [Beside.st, St.count, St.put, update_of_ne e] using h2
      exact readyTied_traces (ht.ready h' q₁ p₁ h1 h2') hd.2.2.2
  · show d'.traces.length ≤ 2 * (n + 1); rw [hd.2.2.2]; have := ht.count.1; omega
  · show t.st.links ≤ 2 * (n + 1); have := ht.count.2; omega
  · by_cases e : h' = h
    · subst e; simp only [update_self] at h1; obtain rfl := Option.some_inj.mp h1
      show (w.started h').2 = q'.party.committee; rw [hro]; exact ht.started h' q hq
    · simp only [update_of_ne e] at h1; exact ht.started h' q₁ h1
  · by_cases e : h' = h
    · subst e
      simp only [update_self] at h1
      have h2' : p₁ = p' := by simpa [Beside.st, St.count, St.put] using h2.symm
      obtain rfl := Option.some_inj.mp h1; subst h2'; exact happ
    · simp only [update_of_ne e] at h1
      have h2' : t.st.procs h' = some p₁ := by simpa [Beside.st, St.count, St.put, update_of_ne e] using h2
      exact hoapp h' e q₁ p₁ h1 h2' (ht.approvals h' q₁ p₁ h1 h2')

end Refine.MoulinMajorityFull
