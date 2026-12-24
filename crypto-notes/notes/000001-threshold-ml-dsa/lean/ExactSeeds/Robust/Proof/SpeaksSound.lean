import ExactSeeds.Robust.Proof.SpeaksSoundRecord
/-! The log finds the replies under a test true exactly if the tested wires are zero. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Setup
open Classical Finset Function Common Engine Relation
open Shares (Rg Seat Place Product Wire)
variable {X : Setup} {μ : X.G.Streams} {p : X.Pub} {pend : X.Pend} {st : X.St} {y : X.Party} {L : X.BoxLog} {x : X.G.Log} {W : VaultLog X.G}
  {i j : X.G.H} {n a a' : ℕ} {u u' u₀ v : X.G.Sight} {z : X.G.Spot} {k : Check} {c : Rg} {q : X.G.Test} {r : Request X.Γ}
  {tr : X.G.H → List X.G.Said} {s : X.G.tallies.State} {τ : X.G.Msg} {d : X.G.Packet}

section Record
variable (o : Order p pend) (w : p.Whole v) (h : v.check X.t = some q)
  (record : ∀ u a z, p.Done u a z → x.record (u.seen a).name z = (X.vals μ p.m p.st).truth u a z)
  (blank : ∀ name z, (∀ u a, p.Done u a z → (u.seen a).name ≠ name) → x.record name z = 0)
include o w h record blank
theorem sound_true : x.Sound q c ↔ (X.vals μ p.m p.st).True q c := by
  have g := Leads.grown w.1
  obtain ⟨-, k, a, l, rfl, au, -⟩ := g.check h
  have au' : v.au = true → a = 0 := fun e => (au e).1
  unfold Vals.True Log.Sound Vals.Kept
  rw [rows_iff g l, act_test_au, act_test_lead au']
  refine and_congr (forall₃_congr fun n b t => ?_) (forall_congr' fun f => and_congr ?_ (forall_congr' fun s => ?_))
  · rw [act_row_record o record blank w h l t]
  · have kept (n : Fin X.G.deep) (b : Fin 14) (h₁ : n.val < ((v.test k a).blocks c).length)
        (h₂ : b.val + 2 < 2 * ((v.test k a).blocks c).getD n 0) :
        x.record (v.seen a).name (.level v.au c n b) = (X.vals μ p.m p.st).level (v.test k a) c n b := by
      rw [(act_kept_record o record w h f au').1 n b h₁ h₂, act_test_first f]; rfl
    refine ⟨fun H n b h₁ h₂ => (H n b).symm.trans (kept n b h₁ h₂), fun H n b => ?_⟩
    by_cases t : n.val < ((v.test k a).blocks c).length ∧ b.val + 2 < 2 * ((v.test k a).blocks c).getD n 0
    · exact (kept n b t.1 t.2).trans (H n b t.1 t.2).symm
    · exact act_spare o blank w h l f au' n b t
  · rw [act_open_record o record blank w h l f au' s, eq_comm]
theorem sound_iff (safe : X.Safe p.m p.T (X.vals μ p.m p.st)) : x.Sound q c ↔ ∀ b, (X.vals μ p.m p.st).tested q v.last c b = 0 :=
  (sound_true o w h record blank).trans ⟨true_tested (Leads.grown w.1) h, fair_sound (Leads.fair w.1 safe) h⟩
end Record
end ExactSeeds.Robust.Proof.Setup
