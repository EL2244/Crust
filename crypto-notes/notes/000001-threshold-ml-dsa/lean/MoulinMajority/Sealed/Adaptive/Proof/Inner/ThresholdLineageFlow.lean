import MoulinMajority.Sealed.Adaptive.Proof.Inner.SessionsNoDraws
/-! # Steps after the commit point that store under named keys alone -/
noncomputable section
namespace MoulinMajority.Adaptive.Lineage
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {β γ : Type} {P P' : KeyInfo → Prop} {t : Task G} {i : Party G}
def Names (P : KeyInfo → Prop) : PostCommit G β → Prop
  | .done _ | .fail => True
  | .send _ k => ∀ r l, Names P (k r l)
  | .ask x k => (∀ key sh, x = .store key sh → P key) ∧ ∀ y, Names P (k y)
theorem names_bind {p : PostCommit G γ} {f : γ → PostCommit G β} (h : Names P p) (h' : ∀ a, Names P (f a)) : Names P (p >>= f) := by
  induction p with
  | done a => exact h' a
  | fail => trivial
  | send m k ih => exact fun r l => ih r l (h r l)
  | ask x k ih => exact ⟨h.1, fun y => ih y (h.2 y)⟩
theorem names_map {p : PostCommit G γ} {f : γ → β} (h : Names P p) : Names P (f <$> p) := names_bind h fun _ => trivial
theorem names_flight (m : Outgoing G OutputShares) : Names P (exchange m : PostCommit G _) := fun _ _ => trivial
theorem names_require (p : Prop) : Names P (require p : PostCommit G _) := by unfold require; split_ifs <;> trivial
theorem names_fitted (s f l) : Names P (fitted s f l : PostCommit G _) := by unfold fitted; cases fit G.point s f l <;> trivial
theorem names_listing (s e x step) : Names P (listing i s e x step : PostCommit G _) := names_map (names_flight _)
theorem names_opened (x step) : Names P (openChecked t i x step) :=
  names_bind (names_listing _ _ _ _) fun _ => names_bind (names_fitted _ _ _) fun _ => trivial
theorem names_spread (n x more step) : Names P (openBatched t i n x more step) :=
  names_bind (names_flight _) fun _ => names_bind (names_fitted _ _ _) fun _ => names_bind (names_listing _ _ _ _) fun _ =>
    names_bind (names_fitted _ _ _) fun _ => trivial
theorem names_ask {x : Ask} (h : ∀ key sh, x ≠ .store key sh) : Names P (ask x : PostCommit G _) :=
  ⟨fun _ _ e => (h _ _ e).elim, fun _ => trivial⟩
theorem names_loading {key word told} : Names P (openMaskedKey t i key word told) :=
  names_bind (names_spread _ _ _ _) fun _ => names_bind (names_ask nofun) fun _ => trivial
theorem names_signing {pool ts m} : Names P (signing t i pool ts m) :=
  names_bind (names_ask nofun) fun _ => names_bind (names_flight _) fun _ => names_bind (names_spread _ _ _ _) fun _ =>
    names_bind (names_ask nofun) fun _ => names_bind (names_require _) fun _ => names_bind (names_opened _ _) fun _ =>
      names_bind (names_opened _ _) fun _ => names_bind (names_require _) fun _ _ _ => trivial
end MoulinMajority.Adaptive.Lineage
