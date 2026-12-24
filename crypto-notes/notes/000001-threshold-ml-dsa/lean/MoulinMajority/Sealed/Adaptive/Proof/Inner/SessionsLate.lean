import MoulinMajority.Sealed.Adaptive.Proof.Inner.SessionsRel
/-! # The tests on a reply -/
noncomputable section
namespace MoulinMajority.Adaptive.Sessions
open Classical Finset Function Moulin.Proof
open Shared.Games
variable {G : Setup} {V β O Q : Type} {R : Q → Type}
theorem took_cases {x : Run G O O Q R β} {k m b} (w : x.wait = some k) (hd : x.log.head? = some (m, b)) (r handed ok) :
    (∃ y, took x r handed ok = some (.inl y) ∧ sent (y, 0) = false) ∨
      took x r handed ok = some (.inr (k r (if m.spread then handed false else r.list))) := by
  simp only [took, w, hd]
  generalize (if m.spread then handed false else r.list) = l
  split_ifs
  · exact .inl ⟨_, rfl, rfl⟩
  cases ((m.echo.erase x.party).filter fun j => ok j (l j) = false).min
  exacts [.inr rfl, .inl ⟨_, rfl, rfl⟩]
end MoulinMajority.Adaptive.Sessions
