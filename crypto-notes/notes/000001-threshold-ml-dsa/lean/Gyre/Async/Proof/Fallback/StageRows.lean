import Gyre.Async.Proof.Signing.StageRows
set_option linter.unusedSectionVars false
namespace Gyre.Async.Rows
open Gyre.Async.Opening
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
variable {c : Ctx K A P} {σ : State P A}

theorem gate₂ (hG : c.Good) (hR : c.From Faults.none σ) (hN : c.NoLuck σ) {x : Proc P A} (hx : x ∈ σ.procs)
    {s j sh st run pub} (hl : c.live x s = some (j, sh))
    (hg : c.gate .none x s st run = some pub ∨ x.startedOn s st run = some pub) :
    (run = 1 ∧ c.Prescribed .none σ s st pub ∨ run = 2 ∧ c.PrescribedM .none σ s st pub) ∧
      x.heldDec s (.deal 1) = some (.deal s 1 pub.deal) ∧
      c.wires .none s pub (c.myPt x s) = c.wires .none s pub (c.truePt s j) := by
  have H := premises hG hR hN
  have hj := (Basic.live_some hl).2
  have key : Opening.FactOk c σ x (.used s st run pub) ∧
      ∀ (b : ℕ) D, pub.deals[b]? = some D → .held (.deal s (b + 1) D) ∈ x.mem := by
    rcases hg with hg | hg
    · exact ⟨Opening.gate_used H hx hg, (Opening.dealsFor_spec (Opening.pubFor_spec (Opening.gate_spec hg).1).1).1⟩
    · have hu := Opening.startedOn_mem hg
      exact ⟨H.inv.facts x hx _ hu, (c.always_afterHoldF hG σ hR x hx s _ _ pub hu).2.2.1⟩
  have hne : ∃ D rest, pub.deals = D :: rest := by
    rcases key.1.1 with ⟨-, hp⟩ | ⟨-, hp⟩
    · obtain ⟨D, e⟩ := List.length_eq_one_iff.1 hp.1
      exact ⟨D, [], e⟩
    · obtain ⟨D, e⟩ := List.length_eq_one_iff.1 hp.1.1.1
      cases hd : pub.deals with
      | nil => simp [Pub.first, hd] at e
      | cons D' rest => exact ⟨D', rest, rfl⟩
  obtain ⟨D, rest, e⟩ := hne
  refine ⟨key.1.1, heldDec_of_mem hG hR hx (key.2 0 _ (by simp [Pub.deal, e])) rfl, ?_⟩
  exact Values.wire_congr (Opening.used_agree H hx hj key.1)

end Gyre.Async.Rows
