import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordR1Fresh
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Function Shared.Games Common
variable {G : Setup} {X : Tables} {P : Program G}

def World.registered (w : World P X) (ρ : ℕ) (data : Bytes) : World P X := { w with committees := (ρ, data) :: w.committees }

theorem partiesOf_registered (w : World P X) (ρ : ℕ) (data dd : Bytes)
    (hq : ∀ q ∈ decodeParts dd, q.getD 3 [] ≠ hashOf X data) (j : Party G) :
    (w.registered ρ data).SignsIn dd j ↔ w.SignsIn dd j := by
  constructor
  · rintro ⟨p, hp, x, hx, e1, e2⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact absurd e1.symm (hq p hp)
    · exact ⟨p, hp, x, hx, e1, e2⟩
  · rintro ⟨p, hp, x, hx, e⟩; exact ⟨p, hp, x, List.mem_cons_of_mem _ hx, e⟩
theorem lists_registered (w : World P X) (ρ : ℕ) (data dd : Bytes)
    (hq : ∀ q ∈ decodeParts dd, q.getD 3 [] ≠ hashOf X data) (j : Party G) :
    (w.registered ρ data).Lists dd j ↔ w.Lists dd j := by
  constructor
  · rintro ⟨p, hp, x, hx, e1, e2⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact absurd e1.symm (hq p hp)
    · exact ⟨p, hp, x, hx, e1, e2⟩
  · rintro ⟨p, hp, x, hx, e⟩; exact ⟨p, hp, x, List.mem_cons_of_mem _ hx, e⟩

theorem held_of_world {hist : List Point} {w : World P X} {s : St G} {d : Hosts G}
    (hR : CommitteesTied X hist w.committees s d) {x : ℕ × Bytes} (hx : x ∈ w.committees) : ∃ e ∈ s.committees, e.2.2 = hashOf X x.2 := by
  rw [← hR.world] at hx
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
  exact ⟨e, he, hR.hashes e he⟩
theorem held_of_disk {k : Kit G} {hist : List Point} {w : World P X} {s : St G} {d : Hosts G} {st : State G}
    (hL : LedgerTied k X s d st w) (hR : CommitteesTied X hist w.committees s d) {h : Party G} (hD : DiskTied k X s d h (w.disk h))
    {a : Dig} {b : Bytes} (hb : w.disk h a = some b) : ∃ e ∈ s.committees, e.2.2 = List.ofFn a := by
  obtain ⟨e, he, -, -, e1, -⟩ := hD.toStored a b hb
  obtain ⟨rep, -, -, -, -, -, hm⟩ := hL.storedRep e he
  rw [hR.duty] at hm
  obtain ⟨x, hx, e2⟩ := List.mem_map.1 hm
  exact ⟨x, hx, (congrArg Prod.snd e2).trans e1⟩

theorem LedgerTied.registered {k : Kit G} {hist : List Point} {w : World P X} {s : St G} {d : Hosts G} {st : State G}
    (hL : LedgerTied k X s d st w) (hR : CommitteesTied X hist w.committees s d) (hD : ∀ h, DiskTied k X s d h (w.disk h))
    {ρ : ℕ} {data : Bytes} (hf : ∀ x ∈ s.committees, x.2.2 ≠ hashOf X data) (hnew : ∀ x ∈ w.committees, x.1 ≠ ρ ∧ x.2 ≠ data) :
    LedgerTied k X (s.registered ρ data (hashOf X data)) (dutyCommittee d ρ data (hashOf X data)) st (w.registered ρ data) := by
  have up : ∀ x ∈ w.committees, x ∈ (w.registered ρ data).committees := fun x hx => List.mem_cons_of_mem _ hx
  refine { hL with
    opened := fun j m hm => ?_
    phases := fun y hy => ?_
    committeesOnce := fun x hx x' hx' e => ?_
    made := fun h a r hw ho x hx hxr => ?_
    reshared := fun h a r p y dd hw ho hwr hrn => ?_
    storedRep := fun e he => ?_
    readyRuns := fun h p hp b rd hb => by
      obtain ⟨d0, e1, e2, e3, e4, x, hx, e5, e6⟩ := hL.readyRuns h p hp b rd hb
      exact ⟨d0, e1, e2, e3, e4, x, List.mem_cons_of_mem _ hx, e5, e6⟩ }
  · obtain ⟨y, hy, e⟩ := hL.opened j m hm; exact ⟨y, up y hy, e⟩
  · obtain ⟨x, hx, dd, hdd, e1, e2, a', rec', hrec, ⟨q, hq, e3, e4⟩, e5⟩ := hL.phases y hy
    obtain ⟨b, hb, -⟩ := hrec.2.2
    obtain ⟨e, he, ea⟩ := held_of_disk hL hR (hD x.1) hb
    refine ⟨x, hx, dd, hdd, e1, fun j => (partiesOf_registered w ρ data dd (fun q' hq' => ?_) j).trans (e2 j), a', rec', hrec,
      ⟨q, hq, e3, e4⟩, e5⟩
    obtain rfl : q' = q := Option.some.inj ((Option.mem_def.1 hq').symm.trans (Option.mem_def.1 hq))
    rw [← e3, ← ea]; exact hf e he
  · rcases List.mem_cons.1 hx with rfl | hx <;> rcases List.mem_cons.1 hx' with rfl | hx'
    · rfl
    · exact e.elim (fun e => absurd e.symm (hnew x' hx').1) fun e => absurd e.symm (hnew x' hx').2
    · exact e.elim (fun e => absurd e (hnew x hx).1) fun e => absurd e (hnew x hx).2
    · exact hL.committeesOnce x hx x' hx' e
  · rcases List.mem_cons.1 hx with rfl | hx
    · obtain ⟨b, hb, -⟩ := hw.2.2
      obtain ⟨e, he, ea⟩ := held_of_disk hL hR (hD h) hb
      exact absurd (ea.trans (hw.2.1.trans (congrArg (hashOf X) hxr.symm))) (hf e he)
    · exact hL.made h a r hw ho x hx hxr
  · obtain ⟨e, he, S, key, ρ', e1, e2, e3, e4, ⟨x, hx, e5, q, hq, e6⟩, ⟨x', hx', e7⟩⟩ := hL.reshared h a r p y dd hw ho hwr hrn
    obtain ⟨z, hz, ez⟩ := held_of_world hR hx
    refine ⟨e, he, S, key, ρ', e1, fun j => (e2 j).trans (partiesOf_registered w ρ data dd (fun q' hq' => ?_) j).symm, e3, e4,
      ⟨x, up x hx, e5, q, hq, e6⟩, ⟨x', up x' hx', e7⟩⟩
    obtain rfl : q' = q := Option.some.inj ((Option.mem_def.1 hq').symm.trans (Option.mem_def.1 hq))
    rw [← e6, ← ez]; exact hf z hz
  · obtain ⟨rep, e1, e2, e3, e4, e5, e6⟩ := hL.storedRep e he
    exact ⟨rep, e1, e2, e3, e4, e5, List.mem_cons_of_mem _ e6⟩

theorem ledRun_registered {k : Kit G} {hist : List Point} {w : World P X} {s : St G} {d : Hosts G}
    (hR : CommitteesTied X hist w.committees s d) {ρ : ℕ} {data : Bytes} (hf : ∀ x ∈ s.committees, x.2.2 ≠ hashOf X data)
    (hs : ∀ e ∈ w.log, ∀ dd, e.call = .start dd → ∃ p ∈ decodeParts dd, w.Holds (p.getD 3 [])) (c : Bytes) :
    ((w.registered ρ data).log.filter fun e => decide ((w.registered ρ data).LedRun k c e)) =
      w.log.filter fun e => decide (w.LedRun k c e) := by
  refine List.filter_congr fun e he => decide_eq_decide.2 ?_
  have key : ∀ dd, e.call = .start dd → ∀ h, (w.registered ρ data).Leads k dd h ↔ w.Leads k dd h := by
    intro dd e1 h
    obtain ⟨p, hp, x, hx, ex⟩ := hs e he dd e1
    obtain ⟨v, hv, ev⟩ := held_of_world hR hx
    have hq : ∀ q ∈ decodeParts dd, q.getD 3 [] ≠ hashOf X data := fun q hq => by
      obtain rfl : q = p := Option.some.inj ((Option.mem_def.1 hq).symm.trans (Option.mem_def.1 hp))
      rw [← ex, ← ev]; exact hf v hv
    simp only [World.Leads, lists_registered w ρ data dd hq]
  constructor
  · rintro ⟨dd, e1, e2, e3⟩; exact ⟨dd, e1, e2, (key dd e1 _).1 e3⟩
  · rintro ⟨dd, e1, e2, e3⟩; exact ⟨dd, e1, e2, (key dd e1 _).2 e3⟩

theorem holds_registered {w : World P X} {y : Bytes} (h : w.Holds y) (ρ : ℕ) (data : Bytes) : (w.registered ρ data).Holds y :=
  let ⟨x, hx, e⟩ := h; ⟨x, List.mem_cons_of_mem _ hx, e⟩
end Refine.MoulinMajorityFull
