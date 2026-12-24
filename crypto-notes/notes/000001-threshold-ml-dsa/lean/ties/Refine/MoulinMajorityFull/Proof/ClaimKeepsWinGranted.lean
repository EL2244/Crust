import Refine.MoulinMajorityFull.Proof.ClaimCombined
import Refine.MoulinMajorityFull.Proof.ClaimTie
import Refine.MoulinMajorityFull.Proof.CodeAs
import Refine.MoulinMajorityFull.Proof.StreamHash
open Moulin.Proof.Box MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {α β B W : Type}

theorem committee_hash {X : Tables} {hist : List Point} {P : Program G} {w : World P X} {s : St G} {d : Hosts G}
    {st : State G} {k : Kit G} (hr : CommitteesTied X hist w.committees s d) (hl : LedgerTied k X s d st w) {x : ℕ × Bytes}
    (hx : x ∈ w.committees) {y : Bytes} (hy : (x.1, y) ∈ d.committees) : y = hashOf X x.2 := by
  have h1 := hr.world; have h2 := hr.hashes; have h3 := hr.duty
  rw [h3, List.mem_map] at hy
  obtain ⟨z, hz, e⟩ := hy
  simp only [Prod.mk.injEq] at e
  have hzw : (z.1, z.2.1) ∈ w.committees := h1 ▸ List.mem_map_of_mem hz
  have := hl.committeesOnce _ hzw _ hx (.inl e.1)
  rw [← e.2, h2 z hz]
  exact congrArg (hashOf X) (congrArg Prod.snd this)

theorem win_granted (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → D G (Bool × Win))
    (last : LayerOutput G β → State G → Box.X Bool) (X : Tables) (pq : QParts B W) (n : ℕ) (hist : List Point)
    (w : World (partyQ (G := G) pq) X) (t : Beside k N fin out last) (ht : Tied k N fin out last X pq n hist w t)
    (hg : Granted k X () w) : OnBytes.RunUnapproved t.held t.state := by
  obtain ⟨h, a, r, x, hr, hx, hxr, hb⟩ := hg
  by_cases ho : r.origin = []
  · rw [if_pos ho] at hb
    obtain ⟨j, hj, hsp⟩ := hb
    obtain ⟨e, he, het⟩ := ht.ledger.made h a r hr ho x hx hxr
    refine ⟨e, he, ?_⟩
    rw [het]
    refine ⟨j, hj, fun gr hgr hc => ?_⟩
    obtain ⟨hj1, hname, hros⟩ := hc
    have hl := ht.ledger.spent gr.1 gr.2 hgr
    rw [hj1] at hl
    exact hsp _ hl ⟨ht.ledger.keyGrants _ _ hgr hname, hname, committee_hash ht.committees ht.ledger hx hros⟩
  · rw [if_neg ho] at hb
    obtain ⟨p, y, d, hwr, hrun, q, hq, hk3, hq5, hq6, hq7, hall⟩ := hb
    obtain ⟨e, he, S, key, ρ, het, hS, hrho, hT, ⟨x', hx', hx'1, q', hq', hq'3⟩, ⟨x'', hx'', hx''1, hx''2⟩⟩ :=
      ht.ledger.reshared h a r p y d hr ho hwr hrun
    have hqq : q' = q := Option.some.inj (hq'.symm.trans hq)
    subst hqq
    have hxx : x'' = x := ht.ledger.committeesOnce _ hx'' _ hx (.inr (hx''2.trans hxr.symm))
    subst hxx
    refine ⟨e, he, ?_⟩
    rw [het]
    intro nm
    obtain ⟨j, hjo, hjc, hsp⟩ := hall nm
    refine ⟨j, ?_, fun g hg hc => ?_⟩
    · refine Finset.mem_sdiff.2 ⟨?_, hjc⟩
      rcases hjo with hs | hon
      · exact Finset.mem_union_left _ ((hS j).2 hs)
      · exact Finset.mem_union_right _ (hx''1 ▸ hon)
    · obtain ⟨hj1, hname, hjoin, hnew, hold, hgr, hgT⟩ := hc
      have hl := ht.ledger.spent g.1 g.2 hg
      rw [hj1] at hl
      refine hsp _ hl ⟨hname, ?_, ?_, ?_, hgr.trans hrho, hgT.trans hT⟩
      · rw [hjoin]; exact not_congr (hS j)
      · rw [hq6, ← hx''2]; exact committee_hash ht.committees ht.ledger hx'' (hx''1 ▸ hnew)
      · rw [← hq'3, ← hx'1] at *; exact committee_hash ht.committees ht.ledger hx' (hx'1 ▸ hold)

theorem not_unfiled (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → D G (Bool × Win))
    (last : LayerOutput G β → State G → Box.X Bool) (X : Tables) (pq : QParts B W) (n : ℕ) (hist : List Point)
    (w : World (partyQ (G := G) pq) X) (t : Beside k N fin out last) (ht : Tied k N fin out last X pq n hist w t) :
    ¬ Unwritten k w := by
  rintro ⟨h, a, b, -, hb, hno⟩
  obtain ⟨p, y, e⟩ := ht.ledger.filed h a b hb
  exact hno p y e
end Refine.MoulinMajorityFull
