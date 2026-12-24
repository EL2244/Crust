import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordBridge
import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordS1Proc
import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordTie
import Refine.MoulinMajorityFull.Proof.PartyBoundsAll
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type}
variable {k : Kit G} {N : ℕ} {fin : α → St G → Dn G β} {out : β → D G (Bool × Win)}
  {last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool} {X : Tables} {pq : QParts B W}

def World.spawned {P : Program G} (w : World P X) (h : Party G) (ro : Bytes) (s : P.σ X) : World P X := { w with
  proc := update w.proc h (some s), calls := update w.calls h 0, made := w.made + 1, started := update w.started h (w.made, ro) }
theorem spawn_some {P : Program G} (w : World P X) (h : Party G) (ro : Bytes) (s : P.σ X) :
    w.spawn h ro (.ok (some s)) = (true, w.spawned h ro s) := by
  unfold World.spawn; rw [returned_of_ok]; rfl
theorem spawn_none {P : Program G} (w : World P X) (h : Party G) (ro : Bytes) : w.spawn h ro (.ok none) = (false, w) := by
  unfold World.spawn; rw [returned_of_ok]

theorem spawned_procs {s : St G} {h h' : Party G} {ro hedge : Bytes} {c : ℕ} {p : Proc G}
    (hp : (s.spawned h ro hedge c).procs h' = some p) :
    h' = h ∧ p = spawnProc ro hedge c ∨ h' ≠ h ∧ s.procs h' = some p := by
  change update s.procs h (some (spawnProc ro hedge c)) h' = some p at hp
  by_cases e : h' = h
  · subst e; rw [update_self] at hp; exact Or.inl ⟨rfl, (Option.some_inj.1 hp).symm⟩
  · rw [update_of_ne e] at hp; exact Or.inr ⟨e, hp⟩
theorem spawned_proc {P : Program G} {w : World P X} {h h' : Party G} {ro : Bytes} {s q : P.σ X}
    (hq : (w.spawned h ro s).proc h' = some q) : h' = h ∧ q = s ∨ h' ≠ h ∧ w.proc h' = some q := by
  change update w.proc h (some s) h' = some q at hq
  by_cases e : h' = h
  · subst e; rw [update_self] at hq; exact Or.inl ⟨rfl, (Option.some_inj.1 hq).symm⟩
  · rw [update_of_ne e] at hq; exact Or.inr ⟨e, hq⟩

theorem ledgerTied_spawn {P : Program G} {s : St G} {d : Hosts G} {st : State G} {w : World P X}
    (hL : LedgerTied k X s d st w) (hnum : ∀ e ∈ w.log, e.proc < w.made) (h : Party G) (ro hedge : Bytes) (c : ℕ) (q : P.σ X) :
    LedgerTied k X (s.spawned h ro hedge c) (restartOf k d h) st (w.spawned h ro q) := by
  have hst : ∀ h', h' ≠ h → (w.spawned h ro q).started h' = w.started h' := fun h' e => update_of_ne e _ _
  refine hL.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun h' hp => ?_) (fun h' p hp nm m hm => ?_)
    fun h' p hp b rd hb => ?_
  · show (w.ledger.grants.filter _).map _ = (((d.grants.filter (·.host ≠ h))).filter _).map _
    by_cases e : h' = h
    · subst e
      have e1 : ((w.spawned h' ro q).started h').1 = w.made := by simp [World.spawned]
      rw [List.filter_eq_nil_iff.2, List.filter_eq_nil_iff.2]
      · rfl
      · intro g hg; simpa using (List.mem_filter.1 hg).2
      · intro x hx
        obtain ⟨e', he', u⟩ := grants_numbered w x hx
        have := hnum e' he'
        simp only [e1, decide_eq_true_eq, not_and]
        omega
    · have hp' : w.proc h' ≠ none := by
        change update w.proc h (some q) h' ≠ none at hp; rwa [update_of_ne e] at hp
      rw [hst h' e, hL.grants h' hp', List.filter_filter]
      congr 1
      refine List.filter_congr fun g _ => ?_
      by_cases u : g.host = h' <;> simp [u, e]
  · rcases spawned_procs hp with ⟨-, rfl⟩ | ⟨e, hp'⟩
    · cases hm
    · rw [hst h' e]; exact hL.approved h' p hp' nm m hm
  · rcases spawned_procs hp with ⟨-, rfl⟩ | ⟨e, hp'⟩
    · cases hb
    · rw [hst h' e]; exact hL.readyRuns h' p hp' b rd hb

theorem wrote_lt {g : Tables} (M : ℕ) : ∀ (es : List (Logged G)) (L : Ledger G),
    (∀ h a P y, L.wrote h a = some (P, y) → P < M) → (∀ e ∈ es, e.proc < M) →
    ∀ h a P y, (es.foldl (Ledger.step g) L).wrote h a = some (P, y) → P < M := by
  intro es
  induction es with
  | nil => intro L hL _; exact hL
  | cons e es ih =>
    intro L hL he
    apply ih _ _ (fun x hx => he x (List.mem_cons_of_mem _ hx))
    have hs : ∀ (L' : Ledger G) h p j nm new, (L'.spend h p j nm new).wrote = L'.wrote := by
      intro L' h p j nm new; unfold Ledger.spend; split <;> rfl
    have hw : (Ledger.step g L e).wrote = (L.files e).wrote := by
      unfold Ledger.step
      dsimp only
      split <;> (repeat' split) <;> first | rfl | (rw [hs]) | (rw [hs]; rfl)
    intro h a P y hy
    rw [hw] at hy
    simp only [Ledger.files] at hy
    by_cases e0 : h = e.host
    · subst e0; simp only [Function.update_self] at hy
      split at hy
      · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some_inj.mp hy); exact he e (by simp)
      · exact hL _ a P y hy
    · simp only [Function.update_of_ne e0] at hy; exact hL h a P y hy

theorem tied_spawn {n : ℕ} {hist hist' : List Point} {w : World (partyQ (G := G) pq) X} {t : Beside k N fin out last}
    (ht : Tied k N fin out last X pq n hist w t) (hK : X.K = k.K) (hh : ∀ z ∈ hist, z ∈ hist')
    (hgood : ∀ z ∈ hist', ¬ Bad X z) {h : Party G} {ro : Bytes} (hro : ∃ x ∈ t.st.committees, x.2.1 = ro) (hedge : Bytes) (c : ℕ)
    (box : Box) (hbox : box.disk = w.disk h) (htakes : Words.committeeTakes X ro) :
    Tied k N fin out last X pq (n + 1) hist' (w.spawned h ro (SignerQ.fresh X (freshHost (w.seeds h) hedge c box) ro))
      ((t.st.spawned h ro hedge c, restartOf k t.held h, t.2.2) : Beside k N fin out last) := by
  have hek : (X.K.gen (w.seeds h)).1 = t.st.pk h := by rw [hK, ht.pk.2.2 h, ht.pk.1]
  have hD : DiskTied k X t.st t.held h box.disk := hbox ▸ ht.disks h
  have both : ∀ h' q p, (w.spawned h ro (SignerQ.fresh X (freshHost (w.seeds h) hedge c box) ro)).proc h' = some q →
      (t.st.spawned h ro hedge c).procs h' = some p →
      (h' = h ∧ q = SignerQ.fresh X (freshHost (w.seeds h) hedge c box) ro ∧ p = spawnProc ro hedge c) ∨
        (h' ≠ h ∧ w.proc h' = some q ∧ t.st.procs h' = some p) := by
    intro h' q p hq hp
    rcases spawned_proc hq with ⟨e, u⟩ | ⟨e, u⟩ <;> rcases spawned_procs hp with ⟨e', v⟩ | ⟨e', v⟩
    · exact Or.inl ⟨e, u, v⟩
    · exact absurd e e'
    · exact absurd e' e
    · exact Or.inr ⟨e, u, v⟩
  refine { ht with
    committees := ht.committees.congr rfl rfl hh
    procs := fun h' => ⟨?_, fun q p hq hp => ?_⟩
    ready := fun h' q p hq hp => ?_
    disks := fun h' => (ht.disks h').congr rfl rfl rfl rfl
    made := congrArg (· + 1) ht.made
    count := ⟨?_, ?_, ?_⟩
    ledger := ledgerTied_spawn ht.ledger ht.numbered.1 h ro hedge c _
    stored := ⟨ht.stored.keys, ht.stored.once, ht.stored.honest⟩
    wire := { ht.wire with traces := (List.length_map _).trans ht.wire.traces }
    below := ⟨ht.below.runs, ht.below.leads, ht.below.recs, ht.below.ring, ht.below.pk⟩
    honestParties := fun h' p hp => by
      rcases spawned_procs hp with ⟨-, rfl⟩ | ⟨-, hp'⟩
      · exact ⟨fun e he => by simp [spawnProc] at he, fun b rd hb => by simp [spawnProc] at hb⟩
      · exact ht.honestParties h' p hp'
    titles := fun g hg => ht.titles g (List.mem_filter.1 hg).1
    grantFacts := ht.grantFacts.mono fun g hg _ => (List.mem_filter.1 hg).1
    grantBytes := ht.grantBytes.mono hh fun g hg _ => (List.mem_filter.1 hg).1
    approvalBytes := fun h' q hq => by
      rcases spawned_proc hq with ⟨-, rfl⟩ | ⟨-, u⟩
      exacts [ApprovalBytes.empty _, (ht.approvalBytes h' q u).mono hh]
    numbered := ⟨fun e he => Nat.lt_succ_of_lt (ht.numbered.1 e he), fun h' hq => ?_⟩
    hosted := fun h' p hp => ?_
    takes := fun h' q hq => ?_
    started := fun h' q hq => ?_
    approvals := fun h' q p hq hp => ?_
    good := hgood
    linksOnce := by
      obtain ⟨hb, hd1, hd2⟩ := ht.linksOnce
      refine ⟨fun h' p hp => ?_, fun h₁ p₁ h₂ p₂ hp₁ hp₂ e he e' he' hc => ?_, fun h₁ p₁ h₂ p₂ hp₁ hp₂ e he b rd hrd => ?_⟩
      · rcases spawned_procs hp with ⟨-, rfl⟩ | ⟨-, hp'⟩
        · exact ⟨fun e he => by simp [spawnProc] at he, fun b rd hb => by simp [spawnProc] at hb⟩
        · exact hb h' p hp'
      · rcases spawned_procs hp₁ with ⟨-, rfl⟩ | ⟨-, hp₁'⟩
        · simp [spawnProc] at he
        · rcases spawned_procs hp₂ with ⟨-, rfl⟩ | ⟨-, hp₂'⟩
          · simp [spawnProc] at he'
          · exact hd1 h₁ p₁ h₂ p₂ hp₁' hp₂' e he e' he' hc
      · rcases spawned_procs hp₁ with ⟨-, rfl⟩ | ⟨-, hp₁'⟩
        · simp [spawnProc] at he
        · rcases spawned_procs hp₂ with ⟨-, rfl⟩ | ⟨-, hp₂'⟩
          · simp [spawnProc] at hrd
          · exact hd2 h₁ p₁ h₂ p₂ hp₁' hp₂' e he b rd hrd
    keysSeen := fun e he => hh _ (ht.keysSeen e he)
    bounded := fun h' q hq => by
      rcases spawned_proc hq with ⟨-, rfl⟩ | ⟨-, u⟩
      · exact bounded_fresh X _ ro
      · exact ht.bounded h' q u
    wroteFresh := fun h' q a P y hq hwr hP => by
      rcases spawned_proc hq with ⟨rfl, rfl⟩ | ⟨e, u⟩
      · exfalso
        have hlt := wrote_lt (g := X) w.made w.log.reverse {} (fun _ _ _ _ h => by simp at h)
          (fun e he => ht.numbered.1 e (List.mem_reverse.1 he)) h' a P (some y) hwr
        rw [hP] at hlt; simp [World.spawned] at hlt
      · have hst : (w.spawned h ro (SignerQ.fresh X (freshHost (w.seeds h) hedge c box) ro)).started h' = w.started h' := by
          simp [World.spawned, Function.update_of_ne e]
        rw [hst] at hP
        exact ht.wroteFresh h' q a P y u hwr hP
    homes := fun h' p hp e he hk => by
      rcases spawned_procs hp with ⟨-, rfl⟩ | ⟨-, hp'⟩
      · simp [spawnProc] at he
      · exact ht.homes h' p hp' e he hk
    joinSeen := fun h' q hq a e he => by
      rcases spawned_proc hq with ⟨-, rfl⟩ | ⟨-, u⟩
      · simp [SignerQ.fresh] at he
      · obtain ⟨rho, T, e1, e2⟩ := ht.joinSeen h' q u a e he; exact ⟨rho, T, e1, hh _ e2⟩
    readyOnce := fun h₁ p₁ h₂ p₂ b rd b' rd' hp₁ hp₂ hb hb' hc => by
      rcases spawned_procs hp₁ with ⟨-, rfl⟩ | ⟨-, hp₁'⟩
      · simp [spawnProc] at hb
      · rcases spawned_procs hp₂ with ⟨-, rfl⟩ | ⟨-, hp₂'⟩
        · simp [spawnProc] at hb'
        · exact ht.readyOnce h₁ p₁ h₂ p₂ b rd b' rd' hp₁' hp₂' hb hb' hc
    readyPhases := fun h' p b rd hp hb l e₀ a pool h1 h2 h3 h4 => by
      rcases spawned_procs hp with ⟨-, rfl⟩ | ⟨e, hp'⟩
      · simp [spawnProc] at hb
      · obtain ⟨⟨d0, hr0, hs0, a', rec, hrec, e3, e5, z0, hz0, hk0⟩, hn, hl⟩ := ht.readyPhases h' p b rd hp' hb l e₀ a pool h1 h2 h3 h4
        refine ⟨⟨d0, ?_, hs0, a', rec, hrec, e3, e5, z0, hz0, hk0⟩, hn, hl⟩
        have hst : (w.spawned h ro (SignerQ.fresh X (freshHost (w.seeds h) hedge c box) ro)).started h' = w.started h' := by
          simp [World.spawned, Function.update_of_ne e]
        rw [hst]; exact hr0
    named := fun h' q p hq hp e he hw => by
      rcases both h' q p hq hp with ⟨rfl, rfl, rfl⟩ | ⟨e', hq', hp'⟩
      · simp [spawnProc] at he
      · exact (ht.named h' q p hq' hp' e he hw).mono rfl (fun _ a => a) (fun _ a => a) (fun _ a => a)
    reports := ht.reports.mono (fun _ a => a) (fun _ a => a) (fun _ a => a) (fun e he => Or.inl he) }
  · show update w.proc h _ h' = none ↔ update t.st.procs h _ h' = none
    by_cases e : h' = h
    · subst e; rw [update_self, update_self]; exact ⟨nofun, nofun⟩
    · rw [update_of_ne e, update_of_ne e]; exact (ht.procs h').1
  · rcases both h' q p hq hp with ⟨rfl, rfl, rfl⟩ | ⟨e, hq', hp'⟩
    · exact ⟨procTied_spawn ht.committees hD hek hro hedge c (congrFun ht.ringSeeds _).symm, update_self _ _ _, Nat.zero_le _, Nat.zero_le _, hbox⟩
    · obtain ⟨a, b, c₁, c₂, f⟩ := (ht.procs h').2 q p hq' hp'
      exact ⟨procTied_restart e a (ht.hosted h' p hp').1 ro hedge c, (update_of_ne e _ _).trans b, by omega, by omega, f⟩
  · rcases both h' q p hq hp with ⟨rfl, rfl, rfl⟩ | ⟨e, hq', hp'⟩
    · exact readyTied_spawn pq _ _ _ ro hedge c
    · exact readyTied_restart (ht.ready h' q p hq' hp') fun b rd hb => by rw [(ht.hosted h' p hp').2 b rd hb]; exact e
  · show (t.held.traces.map _).length ≤ _; rw [List.length_map]; have := ht.count.1; omega
  · show t.st.links ≤ _; have := ht.count.2.1; omega
  · show t.state.attemptsSpent ≤ _; have := ht.count.2.2; omega
  · show (update w.started h (w.made, ro) h').1 < w.made + 1
    by_cases e : h' = h
    · subst e; rw [update_self]; exact Nat.lt_succ_self _
    · change update w.proc h _ h' ≠ none at hq
      rw [update_of_ne e] at hq ⊢; exact Nat.lt_succ_of_lt (ht.numbered.2 h' hq)
  · rcases spawned_procs hp with ⟨-, rfl⟩ | ⟨-, hp'⟩
    · exact ⟨fun e he => (by cases he), fun b rd hb => (by cases hb)⟩
    · exact ht.hosted h' p hp'
  · rcases spawned_proc hq with ⟨-, rfl⟩ | ⟨-, hq'⟩
    · exact takes_spawn _ htakes
    · exact ht.takes h' q hq'
  · rcases spawned_proc hq with ⟨rfl, rfl⟩ | ⟨e, hq'⟩
    · show (update w.started h' (w.made, ro) h').2 = ro; rw [update_self]
    · show (update w.started h (w.made, ro) h').2 = _; rw [update_of_ne e]; exact ht.started h' q hq'
  · rcases both h' q p hq hp with ⟨rfl, rfl, rfl⟩ | ⟨e, hq', hp'⟩
    · exact approvedTied_spawn hist' t.held h' _ ro hedge c
    · exact approvedTied_restart e (ht.approvals h' q p hq' hp') hh

theorem spawn_step (r : Rest) (hG : G.Ok) (d : Drawn) (h : Party G) (ro hedge : Bytes) (c : ℕ) (f : Fault) {n : ℕ}
    {w : World (partyQ (G := G) pq) (Tables.of k r d)} {t : Beside k N fin out last} {hist : List Point} (u : Fin 3 → Sixty)
    (ht : Tied k N fin out last (Tables.of k r d) pq n hist w t) :
    ∀ res ∈ ((fedQ k N fin out last).step (Tables.of k r d) (.spawn h ro hedge c f) u t).support,
      ¬ Stop (Tables.of k r d) (Move.spawn (G := G) h ro hedge c f) u hist res.2.2 →
      (World.move k N (partyQ pq) (Tables.of k r d) u (.spawn h ro hedge c f) w).1 = res.1 ∧
        Tied k N fin out last (Tables.of k r d) pq (n + 1) ((Move.spawn (G := G) h ro hedge c f).keep hist res.2.2)
          (World.move k N (partyQ pq) (Tables.of k r d) u (.spawn h ro hedge c f) w).2 res.2.1 := by
  intro res hres hst
  have hkeep : ∀ z ∈ hist, z ∈ (Move.spawn (G := G) h ro hedge c f).keep hist res.2.2 := fun z hz => List.mem_append_left _ hz
  have hgood := good_keep ht.good _ u _ hst
  obtain ⟨s', d', hpath, hres2⟩ := fedSpawn k N fin out last (Tables.of k r d) h ro hedge c f u t res hres
  have hpost := relay_spawnAt k N (Tables.of k r d) t.st t.held h ro hedge c f _ _ hpath
  have hros : (∃ x ∈ w.committees, x.2 = ro) ↔ ∃ x ∈ t.st.committees, x.2.1 = ro := by
    rw [← ht.committees.world]; simp only [List.mem_map]
    exact ⟨fun ⟨_, ⟨x, hx, e⟩, e'⟩ => ⟨x, hx, by rw [← e', ← e]⟩, fun ⟨x, hx, e⟩ => ⟨_, ⟨x, hx, rfl⟩, e⟩⟩
  have refused : ¬ t.st.Spawns k h ro hedge c →
      World.move k N (partyQ pq) (Tables.of k r d) u (.spawn h ro hedge c f) w = (false, w) →
      (World.move k N (partyQ pq) (Tables.of k r d) u (.spawn h ro hedge c f) w).1 = res.1 ∧
        Tied k N fin out last (Tables.of k r d) pq (n + 1) ((Move.spawn (G := G) h ro hedge c f).keep hist res.2.2)
          (World.move k N (partyQ pq) (Tables.of k r d) u (.spawn h ro hedge c f) w).2 res.2.1 := by
    intro hn hm
    obtain ⟨e1, e2⟩ := hpost.2 hn
    obtain ⟨e3, e4⟩ := Prod.mk.inj e1
    rw [hm, hres2, e4, e2]
    exact ⟨e3.symm, ht.succ hkeep hgood⟩
  by_cases hw : k.host h = h ∧ (∃ x ∈ w.committees, x.2 = ro) ∧ hedge.length = 64 ∧ c < 2 ^ 64
  swap
  · exact refused (fun ⟨a, b, c₁, c₂, _⟩ => hw ⟨a, hros.2 b, c₁, c₂⟩) (if_neg hw)
  obtain ⟨x, hx, rfl⟩ := hros.1 hw.2.1
  have hm : World.move k N (partyQ pq) (Tables.of k r d) u (.spawn h x.2.1 hedge c f) w = w.spawn h x.2.1
      (SignerQ.first (Tables.of k r d) (List.ofFn (w.seeds h)) hedge x.2.1 c ⟨u, f, w.disk h, c⟩) := if_pos hw
  rw [first_spawn _ _ _ hw.2.2.2 (laid_short hG (ht.committees.bytes x hx)) hw.2.2.1] at hm
  by_cases hk : KeysOk k x.2.1
  · rw [if_pos ((takes_iff k r d _).2 hk)] at hm
    replace hm := hm.trans (spawn_some w h _ _)
    obtain ⟨e1, e2⟩ := hpost.1 ⟨hw.1, ⟨x, hx, rfl⟩, hw.2.2.1, hw.2.2.2, hk⟩
    obtain ⟨e3, e4⟩ := Prod.mk.inj e1
    rw [hm, hres2, e4, e2]
    exact ⟨e3.symm, tied_spawn ht rfl hkeep hgood ⟨x, hx, rfl⟩ hedge c _ rfl ((takes_iff k r d _).2 hk)⟩
  · rw [if_neg (mt (takes_iff k r d _).1 hk)] at hm
    exact refused (fun u => hk u.2.2.2.2) (hm.trans (spawn_none w h _))
end Refine.MoulinMajorityFull
