import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordR1Ledger
import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordR1Proc
import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordTie
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Function Shared.Games Common
variable {G : Setup} {α β B W : Type} {X : Tables}
variable {k : Kit G} {N : ℕ} {fin : α → St G → Dn G β} {out : β → D G (Bool × Win)}
  {last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool} {pq : QParts B W}

theorem fits_iff {P : Program G} {hist : List Point} {w : World P X} {s : St G} {d : Hosts G} {ws : Wires G}
    (hR : CommitteesTied X hist w.committees s d) (hr : ws.committees = s.committees) (hpk : ws.pk = w.pk) (hbar : ws.barred = [])
    (ρ : ℕ) (data y : Bytes) : WireFits k ws ρ data y ↔ w.Fits k ρ data := by
  have e : (∀ x ∈ ws.committees, x.1 ≠ ρ ∧ x.2.1 ≠ data) ↔ ∀ x ∈ w.committees, x.1 ≠ ρ ∧ x.2 ≠ data := by
    rw [hr, ← hR.world]; simp only [List.forall_mem_map]
  simp only [WireFits, World.Fits, e, hpk, hbar, List.not_mem_nil, not_false_eq_true, true_and]

def Beside.registered (t : Beside k N fin out last) (ρ : ℕ) (data y : Bytes) : Beside k N fin out last :=
  (t.st.registered ρ data y, dutyCommittee t.held ρ data y,
    (({ t.2.2.1.1 with committees := (ρ, data, y) :: t.2.2.1.1.committees }, t.2.2.1.2), t.2.2.2))

theorem tied_registered (hk : k.Ok) {n : ℕ} {hist asked : List Point} {w : World (partyQ (G := G) pq) X}
    {t : Beside k N fin out last} (ht : Tied k N fin out last X pq n hist w t) {ρ : ℕ} {data : Bytes} (hfit : w.Fits k ρ data)
    (hc : ¬ Collides X hist asked) (hp : committeePt data ∈ asked) (hgood : ∀ z ∈ hist ++ asked, ¬ Bad X z) :
    Tied k N fin out last X pq (n + 1) (hist ++ asked) (w.registered ρ data) (t.registered ρ data (hashOf X data)) := by
  have hL : Laid G ρ data := ⟨hfit.1, hfit.2.1, hfit.2.2.1⟩
  have hnew : ∀ x ∈ w.committees, x.1 ≠ ρ ∧ x.2 ≠ data := hfit.2.2.2.1
  have hf := committee_fresh hk.1 hc ht.committees hL (fun x hx => (hnew x hx).2) hp
  have hh : ∀ z ∈ hist, z ∈ hist ++ asked := fun z hz => List.mem_append_left _ hz
  have hR := ht.committees.registered hk hL hf hh (List.mem_append_right _ hp)
  have same : ∀ b : Bytes, b.length < 2 ^ 100 → committeePt b ∈ hist → hashOf X data = hashOf X b → data = b :=
    fun b lb pb e => committee_apart hc (laid_bytes_lt hk.1 hL) lb hp pb e
  have hgb := ht.grantBytes.registered (ρ := ρ) hh same
  have hT := titles_of_bytes hgb
  have hs := ht.startsHeld
  have ht' := ht.succ hh hgood
  exact { ht' with
    committees := hR
    procs := fun h => ⟨(ht'.procs h).1, fun q p hq hp' => let x := (ht'.procs h).2 q p hq hp'
      ⟨x.1.registered (x.1.mem.registered hk hL hf (ht.approvalBytes h q hq) same), x.2⟩⟩
    ready := fun h q p hq hp' => readyTied_registered (ht'.ready h q p hq hp') ρ data _
    disks := fun h => (ht.disks h).registered hf
    ledger := ht.ledger.registered ht.committees ht.disks hf hnew
    stored := ⟨ht.stored.keys, ht.stored.once, ht.stored.honest⟩
    below := ⟨ht.below.runs, ht.below.leads, ht.below.recs, ht.below.ring, ht.below.pk⟩
    honestParties := fun h p hp => ht.honestParties h p hp
    wire := { ht.wire with
      committees := congrArg (List.cons (ρ, data, hashOf X data)) ht.wire.committees
      recs := fun e he => let ⟨y, hy, a1, a2, a3, a4, x, hx, a5⟩ := ht.wire.recs e he
        ⟨y, hy, a1, a2, a3, a4, x, List.mem_cons_of_mem _ hx, a5⟩
      recsOf := fun y hy => let ⟨e, he, a1, a2, a3, a4, x, hx, a5⟩ := ht.wire.recsOf y hy
        ⟨e, he, a1, a2, a3, a4, x, List.mem_cons_of_mem _ hx, a5⟩ }
    titles := fun g hg hn x hx y hy ex ey => (hT g hg hn x hx y hy ex ey).1
    grantFacts := { ht.grantFacts with apart := fun g hg hn x hx y hy ex ey => (hT g hg hn x hx y hy ex ey).2 }
    caps := ⟨ht.caps.1, ht.caps.2.1.trans (congrArg List.length (ledRun_registered ht.committees hf hs [1]).symm),
      ht.caps.2.2.trans (congrArg List.length (ledRun_registered ht.committees hf hs [3]).symm)⟩
    reports := ht.reports.mono (fun _ a => a) (fun _ a => a) (fun _ a => a) (fun e he => Or.inl he)
    readyPhases := fun h p b rd hp' hb l e₀ a pool h1 h2 h3 h4 => by
      obtain ⟨⟨d0, hr0, hs0, a', rec, hrec, e3, e5, z0, hz0, hk0⟩, hn, hl⟩ := ht.readyPhases h p b rd hp' hb l e₀ a pool h1 h2 h3 h4
      obtain ⟨d1, hr1, hdp, huniq, -, x, hx, -, hx3⟩ := ht.ledger.readyRuns h p hp' b rd hb
      obtain rfl : d0 = d1 := huniq d0 hr0
      have hq : ∀ q ∈ decodeParts d0, q.getD 3 [] ≠ hashOf X data := by
        intro q hq'
        rw [hdp] at hq'
        obtain rfl := Option.some_inj.mp hq'
        rw [← hx3]; exact hf x hx
      exact ⟨⟨d0, hr0, fun j => (partiesOf_registered w ρ data d0 hq j).trans (hs0 j), a', rec, hrec, e3, e5, z0, hz0, hk0⟩, hn,
        hl.mono fun y hy => List.mem_cons_of_mem _ hy⟩
    grantBytes := hgb
    committeeKeys := fun x hx j hj => by
      rcases List.mem_cons.1 hx with rfl | hx
      · have e := hfit.2.2.2.2 j hj
        show (j ∈ G.corrupt → ∀ i, hostAt data (G.point j - 1) ≠ t.st.pk (k.host i)) ∧
          (j ∉ G.corrupt → hostAt data (G.point j - 1) = t.st.pk (k.host j))
        rw [ht.pk.1]
        exact ⟨fun c => by rw [if_pos c] at e; exact e, fun c => by rw [if_neg c] at e; exact e⟩
      · exact ht.committeeKeys x hx j hj
    startsHeld := fun e he dd e1 => let ⟨p, hp', a⟩ := hs e he dd e1; ⟨p, hp', holds_registered a ρ data⟩
    approvals := fun h q p hq hp' => { ht'.approvals h q p hq hp' with } }
end Refine.MoulinMajorityFull
