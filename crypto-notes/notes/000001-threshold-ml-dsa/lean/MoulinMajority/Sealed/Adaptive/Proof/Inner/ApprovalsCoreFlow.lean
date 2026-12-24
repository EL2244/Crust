import MoulinMajority.Sealed.Adaptive.Proof.Inner.ApprovalsPlan
/-! # The steps after the commit point spend attempts at the start of a signing session alone -/
noncomputable section
namespace MoulinMajority.Adaptive.Approvals.Core
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {β γ : Type} {t : Task G} {i : Party G}
/-- The steps open no session, and their result meets fin. -/
def Calm (fin : β → Prop) : PostCommit G β → Prop
  | .done a => fin a
  | .fail => True
  | .send _ k => ∀ r l, Calm fin (k r l)
  | .ask x k => (∀ key A m, x ≠ .spend key A m) ∧ ∀ y, Calm fin (k y)
variable {fin : β → Prop}
theorem calm_bind {p : PostCommit G γ} {f : γ → PostCommit G β} (h : Calm (fun a => Calm fin (f a)) p) : Calm fin (p >>= f) := by
  induction p with
  | done a => exact h
  | fail => trivial
  | send m k ih => exact fun r l => ih r l (h r l)
  | ask x k ih => exact ⟨h.1, fun y => ih y (h.2 y)⟩
theorem Calm.mono {p : PostCommit G β} {fin' : β → Prop} (h : Calm fin p) (u : ∀ a, fin a → fin' a) : Calm fin' p := by
  induction p with
  | done a => exact u a h
  | fail => trivial
  | send m k ih => exact fun r l => ih r l (h r l)
  | ask x k ih => exact ⟨h.1, fun y => ih y (h.2 y)⟩
abbrev Free (p : PostCommit G β) : Prop := Calm (fun _ => True) p
theorem Free.then {p : PostCommit G γ} {f : γ → PostCommit G β} (h : Free p) (h' : ∀ a, Calm fin (f a)) : Calm fin (p >>= f) :=
  calm_bind (h.mono fun a _ => h' a)
theorem free_flight (m : Outgoing G OutputShares) : Free (exchange m : PostCommit G _) := fun _ _ => trivial
theorem free_require (p : Prop) : Free (require p : PostCommit G _) := by unfold require; split_ifs <;> trivial
theorem free_fitted (s f l) : Free (fitted s f l : PostCommit G _) := by unfold fitted; cases fit G.point s f l <;> trivial
theorem free_listing (s e x step) : Free (listing i s e x step : PostCommit G _) := (free_flight _).then fun _ => trivial
theorem free_opened (x step) : Free (openChecked t i x step) := (free_listing _ _ _ _).then fun _ => (free_fitted _ _ _).then fun _ => trivial
theorem free_spread (n x more step) : Free (openBatched t i n x more step) :=
  (free_flight _).then fun _ => (free_fitted _ _ _).then fun _ => (free_listing _ _ _ _).then fun _ => (free_fitted _ _ _).then fun _ => trivial
def spends : Ask → Bool | .spend .. => true | _ => false
theorem free_ask {x : Ask} (h : spends x = false) : Free (ask x : PostCommit G _) := ⟨fun _ _ _ e => (by rw [e] at h; cases h), fun _ => trivial⟩
theorem free_storing (s key share) : Free (storing s key share : PostCommit G _) :=
  (free_ask rfl).then fun _ => (free_flight _).then fun _ => free_ask rfl
/-- A ready batch carries the key of its task. -/
def Fin' (t : Task G) (a : Option ReadyBatch) : Prop := ∀ pool ∈ a, ∃ S K, t = .batch S pool.key K
theorem calm_keying {rid no of} : Calm (Fin' t) ((fun _ => none) <$> keygenFinish t i rid no of) :=
  Free.then ((free_flight _).then fun _ => (free_opened _ _).then fun _ => (free_ask rfl).then fun _ => (free_ask rfl).then fun _ =>
    (free_spread _ _ _ _).then fun _ => (free_require _).then fun _ => (free_require _).then fun _ => free_storing _ _ _) fun _ => nofun
theorem calm_handing {key ρ no} : Calm (Fin' t) ((fun _ => none) <$> resharing t i key ρ no) :=
  Free.then ((free_flight _).then fun _ => (free_listing _ _ _ _).then fun _ => (free_fitted _ _ _).then fun _ => (free_listing _ _ _ _).then fun _ =>
    (free_require _).then fun _ => (free_fitted _ _ _).then fun _ => (free_fitted _ _ _).then fun _ => (free_require _).then fun _ => free_storing _ _ _) fun _ => nofun
theorem calm_loading {S key K word told} : Calm (Fin' (.batch S key K)) (some <$> openMaskedKey (.batch S key K : Task G) i key word told) :=
  calm_bind ((free_spread _ _ _ _).then fun _ => (free_ask rfl).then fun _ _ u => by cases u; exact ⟨S, K, rfl⟩)
theorem calm_signing {pool ts m} : ∃ k, ((fun _ => none) <$> signing t i pool ts m : PostCommit G (Option ReadyBatch)) =
    .ask (.spend pool.key pool.A m) k ∧ ∀ mu, Calm (Fin' t) (k mu) :=
  ⟨_, rfl, fun _ => Free.then ((free_flight _).then fun _ => (free_spread _ _ _ _).then fun _ => (free_ask rfl).then fun _ =>
    (free_require _).then fun _ => (free_opened _ _).then fun _ => (free_opened _ _).then fun _ => (free_require _).then fun _ _ _ => trivial) fun _ => nofun⟩
end MoulinMajority.Adaptive.Approvals.Core
