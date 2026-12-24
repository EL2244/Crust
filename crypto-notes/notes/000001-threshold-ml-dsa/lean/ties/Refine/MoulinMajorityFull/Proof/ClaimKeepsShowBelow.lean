import Refine.MoulinMajorityFull.Proof.ClaimKeepsStopBelow
import Refine.MoulinMajorityFull.Proof.JoinFrame
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type}

theorem Framed.mirrorEH {s s' : OnState G} {o : Option ℕ} {c : ℕ} (hF : Framed o s s') (hN : NamesIn s) (hc : o ≠ some c)
    {K : Kem} {p : Paused G β} {rest} (h : MirrorEH K s c p rest) : MirrorEH K s' c p rest := by
  obtain ⟨l, e, a, kf, lock, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := h
  have u := hF.links c l hc h1
  exact ⟨l, e, a, kf, lock, u.1, h2, hF.secrets hN h1 h3, h4, (u.2.1 e h4).trans h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
    h15, h16, h17, fun hn j hj => hF.kem (h18 hn j hj)⟩
theorem Framed.joinedAny {s s' : OnState G} {o : Option ℕ} {c : ℕ} (hF : Framed o s s') (hN : NamesIn s) (hc : o ≠ some c)
    {K : Kem} {view : β → Ending} {d : Duty G} {p : Paused G β} (h : JoinedAny K view d s c p)
    (hs : ∀ v, s.1.2.2.2.share p.H.l.task p.H.l.party = some v → s'.1.2.2.2.share p.H.l.task p.H.l.party = some v) :
    JoinedAny K view d s' c p := by
  rcases h with ⟨hh, hJ⟩ | ⟨hh, rest, hM, hR⟩
  · exact .inl ⟨hh, hF.joined hN hc hJ hs⟩
  · exact .inr ⟨hh, rest, hF.mirrorEH hN hc hM, hR⟩

theorem chainTied_below {pq : QParts B W} {K : Kem} {X : Tables} {rs : List (ℕ × Bytes × Bytes)} {os os' : OnState G}
    {c : ℕ} {r : RunOf G} {ch : Chain (DutyQ B W)} (h : ChainTied pq K X rs os r ch) (hF : Framed (some c) os os')
    (hN : NamesIn os) (hlate : os'.1.2.2.2 = os.1.2.2.2) (hc : r.c ≠ c) : ChainTied pq K X rs os' r ch := by
  have hc' : some c ≠ some r.c := fun e => hc (Option.some_inj.1 e).symm
  obtain ⟨γ, P, p, R, view, d, t, hR, hm, hat, hJ, rest⟩ := h
  exact ⟨γ, P, p, R, view, d, t, hR, hm, hat, hF.joinedAny hN hc' hJ (fun v hv => by rw [hlate]; exact hv), rest⟩

theorem procTied_below {pq : QParts B W} {K : Kem} {X : Tables} {s : St G} {d : Hosts G} {os os' : OnState G}
    {h : Party G} {p : Proc G} {q : SignerQ B W} (hpt : ProcTied pq K X s d os h p q) {c : ℕ}
    (hF : Framed (some c) os os') (hN : NamesIn os) (hlate : os'.1.2.2.2 = os.1.2.2.2)
    (hlen : os'.1.1.links.length = os.1.1.links.length)
    (hclose : ∀ l, os'.1.1.links[c]? = some l → l.isOpen = false) (hnot : ∀ e ∈ p.runs, e.2.c ≠ c) :
    ProcTied pq K X s d os' h p q := by
  refine { hpt with
    runs := fun c0 o f ch hw => ?_
    closed := fun e he hw => ⟨fun l hl => ?_, (hpt.closed e he hw).2⟩
    seeded := by rw [hF.seeds]; exact hpt.seeded }
  · obtain ⟨rr, hrr, e1, e2, e3, hct⟩ := hpt.runs c0 o f ch hw
    exact ⟨rr, hrr, e1, e2, e3, chainTied_below hct hF hN hlate (hnot rr hrr)⟩
  · by_cases e0 : e.2.c = c
    · rw [e0] at hl; exact hclose l hl
    · have hc' : some c ≠ some e.2.c := fun e' => e0 (Option.some_inj.1 e').symm
      cases hl0 : os.1.1.links[e.2.c]? with
      | none =>
        rw [List.getElem?_eq_none_iff] at hl0
        rw [List.getElem?_eq_none_iff.2 (by omega)] at hl
        cases hl
      | some l0 =>
        have u := (hF.links e.2.c l0 hc' hl0).1
        rw [u] at hl
        obtain rfl := Option.some_inj.1 hl
        exact (hpt.closed e he hw).1 l0 hl0

theorem readyTied_below {X : Tables} {pq : QParts B W} {d : Hosts G} {os os' : OnState G} {p : Proc G}
    {q : SignerQ B W} (hr : ReadyTied X pq d os p q) {c : ℕ} (hF : Framed (some c) os os') (hN : NamesIn os)
    (hnot : ∀ b rd, p.ready.lookup b = some rd → rd.c ≠ c) : ReadyTied X pq d os' p q := by
  refine ⟨fun b rb hb => ?_, hr.2⟩
  obtain ⟨rd, h1, h2, h3, ⟨H, keep, pool, hE, h4⟩, h5⟩ := hr.1 b rb hb
  have hc' : some c ≠ some rd.c := fun e' => hnot b rd h1 (Option.some_inj.1 e').symm
  exact ⟨rd, h1, h2, h3, ⟨H, keep, pool, hF.endedL hN hc' hE, h4⟩, h5⟩

section
variable {k : Kit G} {N : ℕ} {fin : α → St G → Dn G β} {out : β → D G (Bool × Win)}
  {last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool} {X : Tables} {pq : QParts B W}

theorem tied_below {n : ℕ} {hist : List Point} {w : World (partyQ (G := G) pq) X} {t : Beside k N fin out last}
    (ht : Tied k N fin out last X pq n hist w t) (L' : (above k last).σ × Safe G × KemState G) (c : ℕ)
    (hF : Framed (some c) t.below (Beside.below ((t.st, t.held, L') : Beside k N fin out last)))
    (hN' : NamesIn (Beside.below ((t.st, t.held, L') : Beside k N fin out last)))
    (hlen : L'.1.1.links.length = t.wires.links.length)
    (hclose : ∀ l, L'.1.1.links[c]? = some l → l.isOpen = false)
    (hnot : ∀ h p, t.st.procs h = some p → (∀ e ∈ p.runs, e.2.c ≠ c) ∧ ∀ b rd, p.ready.lookup b = some rd → rd.c ≠ c)
    (hwire : WireTied t.st t.held L'.1.1) (hstate : L'.1.2.2.2 = t.state)
    (hC : CoreBare (Beside.below ((t.st, t.held, L') : Beside k N fin out last)))
    (hA : Apart (Beside.below ((t.st, t.held, L') : Beside k N fin out last)))
    (hruns : (Beside.below ((t.st, t.held, L') : Beside k N fin out last)).1.2.2.1.runs = t.below.1.2.2.1.runs ∨
      ∃ e a, t.below.1.2.2.1.runs[e]? = some a ∧
        (Beside.below ((t.st, t.held, L') : Beside k N fin out last)).1.2.2.1.runs = t.below.1.2.2.1.runs.set e { a with wait := none })
    (hrecs : (Beside.below ((t.st, t.held, L') : Beside k N fin out last)).1.1.stored = t.below.1.1.stored)
    (hring : (Beside.below ((t.st, t.held, L') : Beside k N fin out last)).2.2.2 = t.below.2.2.2)
    (hpk : (Beside.below ((t.st, t.held, L') : Beside k N fin out last)).2.1.pk = t.below.2.1.pk)
    (hlinks : L'.1.1.links = t.wires.links.modify c ({ · with isOpen := false }))
    (hsafe : L'.2 = t.below.2) :
    Tied k N fin out last X pq n hist w ((t.st, t.held, L') : Beside k N fin out last) := by
  have hN : NamesIn t.below := ht.runsIn
  have hst : (Beside.state ((t.st, t.held, L') : Beside k N fin out last)) = t.state := hstate
  refine { ht with
    procs := fun h => ⟨(ht.procs h).1, fun q p hq hp => ?_⟩
    ready := fun h q p hq hp => readyTied_below (ht.ready h q p hq hp) hF hN (hnot h p hp).2
    count := ⟨ht.count.1, ht.count.2.1, by rw [hst]; exact ht.count.2.2⟩
    ledger := by rw [hst]; exact ht.ledger
    wire := hwire
    reports := ht.reports.mono (fun y hy => by
        have hr : (Beside.wires ((t.st, t.held, L') : Beside k N fin out last)).stored = t.wires.stored := hrecs
        show y ∈ (Beside.wires ((t.st, t.held, L') : Beside k N fin out last)).stored
        rw [hr]; exact hy)
      (fun x hx => by
        show x ∈ (Beside.state ((t.st, t.held, L') : Beside k N fin out last)).reports
        rw [hst]; exact hx) (fun _ u => u) (fun e he => Or.inl he)
    named := fun h q p hq hp e he hw => by
      have hp' : t.st.procs h = some p := hp
      refine (ht.named h q p hq hp' e he hw).framed hF ?_ ?_ ?_ (fun _ u => u)
      · intro hc; exact (hnot h p hp').1 e he (Option.some_inj.1 hc).symm
      · have := (ht.linksOnce.1 h p hp').1 e he
        have hl2 : t.below.1.1.links.length = t.st.links := ht.wire.links
        omega
      · intro y hy
        have hr : (Beside.wires ((t.st, t.held, L') : Beside k N fin out last)).stored = t.wires.stored := hrecs
        show y ∈ (Beside.wires ((t.st, t.held, L') : Beside k N fin out last)).stored
        rw [hr]; exact hy
    wired := by
      obtain ⟨e1, -, e3⟩ := hF.wire rfl
      exact ⟨e1.trans ht.wired.1, e3.trans ht.wired.2⟩
    runsIn := hN'
    ringSeeds := hF.seeds.trans ht.ringSeeds
    coreBare := hC
    apart := hA
    below := by rw [hst]; exact belowTied_stop k ht.below hruns hrecs hring hpk
    readyPhases := fun h p b rd hp hl l e a pool h1 h2 h3 h4 => by
      have hp' : t.st.procs h = some p := hp
      have hne : rd.c ≠ c := (hnot h p hp').2 b rd hl
      have h1' : t.wires.links[rd.c]? = some l := by
        have e1 : (Beside.below ((t.st, t.held, L') : Beside k N fin out last)).1.1.links = L'.1.1.links := rfl
        rw [e1, hlinks, List.getElem?_modify] at h1
        simpa [show c ≠ rd.c from fun e => hne e.symm] using h1
      have h3' : t.below.1.2.2.2.runs[e]? = some a := by
        have e2 : (Beside.below ((t.st, t.held, L') : Beside k N fin out last)).1.2.2.2 = t.below.1.2.2.2 := hstate
        rw [e2] at h3; exact h3
      have := ht.readyPhases h p b rd hp' hl l e a pool (by exact h1') h2 h3' h4
      rw [hst]; exact this
    recShare := by
      intro y hy z hz
      have hr : (Beside.wires ((t.st, t.held, L') : Beside k N fin out last)).stored = t.wires.stored := hrecs
      rw [hr] at hy
      rw [hst] at hz
      exact ht.recShare y hy z hz
    recPairs := by
      intro y hy e he h1 h2 a b' rc hd ha hs i hi hne
      have hy' : y ∈ t.wires.stored := by
        have : (Beside.wires ((t.st, t.held, L') : Beside k N fin out last)).stored = t.wires.stored := hrecs
        rw [← this]; exact hy
      obtain ⟨g1, g2⟩ := ht.recPairs y hy' e he h1 h2 a b' rc hd ha hs i hi hne
      obtain ⟨l, hl⟩ := hF.pairs
      refine ⟨?_, ?_⟩
      · show (Beside.below ((t.st, t.held, L') : Beside k N fin out last)).2.1.pairs.getD _ [] = _
        rw [← hl, List.getD_append _ _ _ _ g2]; exact g1
      · show _ < (Beside.below ((t.st, t.held, L') : Beside k N fin out last)).2.1.pairs.length
        rw [← hl, List.length_append]; omega }
  obtain ⟨a, b, c1, d1, e1⟩ := (ht.procs h).2 q p hq hp
  exact ⟨procTied_below a hF hN hstate hlen hclose (hnot h p hp).1, b, c1, d1, e1⟩
end
end Refine.MoulinMajorityFull
