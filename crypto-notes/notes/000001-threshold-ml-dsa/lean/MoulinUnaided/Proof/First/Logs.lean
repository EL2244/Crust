import Common.Threshold
/-! # The goal reads a log through its starts, notes and corruptions alone -/
noncomputable section
namespace MoulinUnaided
open Common Common.Threshold Classical Finset
variable {τ : Types} {O O' : Type} {RO : O → Type} {RO' : O' → Type} {S : Scheme τ O RO} {S' : Scheme τ O' RO'}

/-- Two logs of two schemes tell the same story. -/
structure Agree (w : Log S) (w' : Log S') : Prop where
  card : S.card w.pub = S'.card w'.pub
  given : S.given w.pub = S'.given w'.pub
  corrupt : w.Corrupt = w'.Corrupt
  started : w.Started = w'.Started
  noted : w.Noted = w'.Noted
/-- Two models bear the same corrupt parties. -/
def Bear (M : Model S) (M' : Model S') : Prop := M.tolerates = M'.tolerates ∧ M.mobile = M'.mobile
namespace Agree
variable {w : Log S} {w' : Log S'} (e : Agree w w') {M : Model S} {M' : Model S'} (f : Bear M M')
include e
theorem symm : Agree w' w := ⟨e.card.symm, e.given.symm, e.corrupt.symm, e.started.symm, e.noted.symm⟩
theorem party : w.Party = w'.Party := by unfold Log.Party; rw [e.card]
theorem born : w.Born = w'.Born := by unfold Log.Born; rw [e.given, e.party, e.started, e.noted]
theorem answered : w.Answered = w'.Answered := by unfold Log.Answered Log.Released; rw [e.party, e.started, e.noted]
include f
theorem honest : M.Honest w = M'.Honest w' := by
  unfold Model.Honest; rw [e.party, e.corrupt, e.noted, f.2]
theorem enough : M.Enough w = M'.Enough w' := by
  unfold Model.Enough; rw [e.honest f]
theorem fit : M.Fit w = M'.Fit w' := by
  unfold Model.Fit; rw [e.honest f, f.1]
theorem agreed : M.Agreed w = M'.Agreed w' := by
  unfold Model.Agreed; rw [e.enough f, e.party, e.started]
theorem reach {s h₀ h} (r : M.Reach w s h₀ h) : M'.Reach w' s h₀ h := by
  induction r with
  | first => exact .first
  | next _ a ih => exact .next ih (e.agreed f ▸ a)
theorem line {s h₀ h} (r : M.Line w s h₀ h) : M'.Line w' s h₀ h := by
  induction r with
  | first => exact .first
  | next _ a c p ih => exact .next ih (e.agreed f ▸ a) c (by rwa [← e.party, ← e.started, ← e.noted])
theorem protects {s h} (p : M.Protects w s h) : M'.Protects w' s h :=
  ⟨e.born ▸ p.1, fun h' r => e.fit f ▸ p.2 h' (e.symm.reach ⟨f.1.symm, f.2.symm⟩ r)⟩
theorem new {x} (p : M.New w w.Answered true 4 x) : M'.New w' w'.Answered true 4 x :=
  fun h l ⟨r, a, b, c, d⟩ => p h (e.symm.line ⟨f.1.symm, f.2.symm⟩ l) ⟨r, a, by rwa [e.enough f, e.answered],
    by rwa [e.honest f, e.answered], fun x c h a => ⟨(d x c (e.honest f ▸ h) (e.answered ▸ a)).1, nofun⟩⟩
end Agree
end MoulinUnaided
