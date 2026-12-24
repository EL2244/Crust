import Refine.MoulinMajorityFull.Proof.ClaimKeepsOnlineQuiet
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {X : Tables}

theorem openingOf_of {o rid ts m : Bytes} (h : decodeParts o = some [rid, ts, m]) : openingOf o = m := by
  simp [openingOf, h]

theorem ledger_online_opened (L : Ledger G) (e : Logged G) (b : Handle) (o : Bytes) (he : e.call = .openSigning b o)
    (hd : L.disks e.host = e.disk) (d0 : Bytes) (hrun : (e.host, e.proc, b, d0) ∈ L.runs)
    (huniq : ∀ d', (e.host, e.proc, b, d') ∈ L.runs → d' = d0) (q : List Bytes) (hq : decodeParts d0 = some q)
    (hap : (e.host, e.proc, q.getD 5 [], openingOf o) ∈ L.approved) :
    (e.host, q.getD 3 [], openingOf o) ∈ (Ledger.step X L e).opened := by
  simp only [Ledger.step, he, files_keep L e hd]
  cases hf : L.runs.find? (fun x => x.1 = e.host ∧ x.2.1 = e.proc ∧ x.2.2.1 = b) with
  | none =>
    exfalso
    have := List.find?_eq_none.1 hf _ hrun
    simp at this
  | some x =>
    have hx := List.find?_some hf
    have hmem := List.mem_of_find?_eq_some hf
    simp only [decide_eq_true_eq] at hx
    obtain ⟨x1, x2, x3, x4⟩ := x
    obtain ⟨rfl, rfl, rfl⟩ := hx
    have e4 : x4 = d0 := huniq x4 hmem
    subst e4
    dsimp only
    rw [hq]
    simp only [Option.getD_some]
    rw [if_pos hap]
    cases e.shown with
    | started r y => cases r <;> simp
    | _ => simp

theorem LedgerTied.opening {k : Kit G} {P : Program G} {s : St G} {d : Approvals.Hosts G} {st : State G} {w : World P X}
    (hL : LedgerTied k X s d st w) (j : Party G) (m : Bytes)
    (hnew : ∃ y ∈ w.committees, y.1 = G.committee j ∧ (k.host j, hashOf X y.2, m) ∈ w.ledger.opened) :
    LedgerTied k X s { d with opened := (j, m) :: d.opened } st w :=
  { hL with
    opened := fun j' m' hm => by
      rcases List.mem_cons.1 hm with e | e
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e; exact hnew
      · exact hL.opened j' m' e }
end Refine.MoulinMajorityFull
