import MoulinHelped.Proof.Simulation.Moves
open MoulinMajority
noncomputable section
namespace MoulinHelped
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α β : Type} {no : ℕ} {b : Bool}

def Ask.May (G : Setup) (no : ℕ) (b : Bool) : Ask → Prop
  | .store key _ => b = true ∧ key.runNo = no
  | .report key => (G.members key.committee).Nonempty
  | _ => True
def Ask.stores : Ask → Bool | .store .. => true | _ => false
def Owes (no : ℕ) : PostCommit G β → Bool → Prop
  | .send _ k, b => ∀ r l, Owes no (k r l) b
  | .ask x k, b => x.May G no b ∧ ∀ y, Owes no (k y) (b && !x.stores)
  | _, _ => True

theorem Ask.May.keeps {x : Ask} (h : x.May G no false) : x.stores = false ∧ x.May G no b := by
  cases x <;> simp_all [Ask.May, Ask.stores]
theorem Owes.first {p : PostCommit G α} {f : α → PostCommit G β} (h : Owes no p false) (h' : ∀ a, Owes no (f a) b) : Owes no (p >>= f) b := by
  induction p with
  | done a => exact h' a
  | fail => trivial
  | send s k ih => exact fun r l => ih r l (h r l)
  | ask x k ih =>
    obtain ⟨e, m⟩ := h.1.keeps (b := b)
    refine ⟨m, fun y => ?_⟩
    rw [e, Bool.not_false, Bool.and_true]
    exact ih y (h.2 y)
theorem Owes.mono {p : PostCommit G α} (h : Owes no p false) : Owes no p b := by
  induction p with
  | done a => trivial
  | fail => trivial
  | send s k ih => exact fun r l => ih r l (h r l)
  | ask x k ih =>
    obtain ⟨e, m⟩ := h.1.keeps (b := b)
    refine ⟨m, fun y => ?_⟩
    rw [e, Bool.not_false, Bool.and_true]
    exact ih y (h.2 y)
theorem Owes.map {p : PostCommit G α} (f : α → β) (h : Owes no p b) : Owes no (f <$> p) b := by
  induction p generalizing b with
  | done a => trivial
  | fail => trivial
  | send s k ih => exact fun r l => ih r l (h r l)
  | ask x k ih => exact ⟨h.1, fun y => ih y (h.2 y)⟩

theorem owes_pure (a : α) : Owes no (pure a : PostCommit G α) b := trivial
theorem owes_flight (s : Outgoing G OutputShares) : Owes no (exchange s : PostCommit G _) false := fun _ _ => trivial
theorem owes_require (p : Prop) : Owes no (require p : PostCommit G _) false := by unfold require; split_ifs <;> trivial
theorem owes_fitted (s f l) : Owes no (fitted s f l : PostCommit G _) false := by unfold fitted; cases fit G.point s f l <;> trivial
theorem owes_listing (i s e x st) : Owes no (listing i s e x st : PostCommit G _) false := (owes_flight _).map _
theorem owes_ask {x : Ask} (h : x.May G no false) : Owes no (ask x : PostCommit G _) false := ⟨h, fun _ => trivial⟩
variable (t : Task G) (i : Party G)
theorem owes_opened (x st) : Owes no (openChecked t i x st) false := by
  refine Owes.first (owes_listing _ _ _ _ _) fun _ => ?_
  refine Owes.first (owes_fitted _ _ _) fun _ => ?_
  exact owes_pure _
theorem owes_spread (n x more st) : Owes no (openBatched t i n x more st) false := by
  refine Owes.first (owes_flight _) fun _ => ?_
  refine Owes.first (owes_fitted _ _ _) fun _ => ?_
  refine Owes.first (owes_listing _ _ _ _ _) fun _ => ?_
  refine Owes.first (owes_fitted _ _ _) fun _ => ?_
  exact owes_pure _
theorem owes_storing (s : Finset (Party G)) {key : KeyInfo} (h : key.runNo = no) (h' : (G.members key.committee).Nonempty) (x) :
    Owes no (storing s key x) true := ⟨⟨rfl, h⟩, fun _ _ _ => ⟨h', fun _ => trivial⟩⟩
theorem owes_listed (s : Finset (Party G)) (f : ℕ) (y : OutputShares → Vals) (st) :
    Owes no (do pure ((← fitted s f (← listing i s s y st)) 0) : PostCommit G Vals) false := by
  refine Owes.first (owes_listing _ _ _ _ _) fun _ => ?_
  refine Owes.first (owes_fitted _ _ _) fun _ => ?_
  exact owes_pure _
theorem owes_tagTest (of n x s more) : Owes no (tagTest t i of n x s more) false := by
  unfold tagTest
  refine Owes.first (owes_listed i _ _ _ _) fun _ => ?_
  refine Owes.first (owes_listed i _ _ _ _) fun _ => ?_
  refine Owes.first (owes_listed i _ _ _ _) fun _ => ?_
  refine Owes.first (owes_listed i _ _ _ _) fun _ => ?_
  exact owes_require _
theorem owes_keying (h : (G.members t.committee).Nonempty) (rid of) : Owes no (keygenFinish t i rid no of) true := by
  refine Owes.first (owes_flight _) fun _ => ?_
  refine Owes.first (owes_opened _ _ _ _) fun _ => ?_
  refine Owes.first (owes_ask (by trivial)) fun _ => ?_
  refine Owes.first (owes_ask (by trivial)) fun _ => ?_
  refine Owes.first (owes_spread _ _ _ _ _ _) fun _ => ?_
  refine Owes.first (owes_require _) fun _ => ?_
  refine Owes.first (owes_require _) fun _ => ?_
  refine Owes.first (owes_tagTest _ _ _ _ _ _ _) fun _ => ?_
  exact owes_storing _ rfl h _
theorem owes_handing {ρ : ℕ} (h : (G.members ρ).Nonempty) (key) : Owes no (resharing t i key ρ no) true := by
  refine Owes.first (owes_flight _) fun _ => ?_
  refine Owes.first (owes_require _) fun _ => ?_
  refine Owes.first (owes_tagTest _ _ _ _ _ _ _) fun _ => ?_
  exact owes_storing _ rfl h _

theorem owes_loading (key word told) : Owes no (openMaskedKey t i key word told) false := by
  refine Owes.first (owes_spread _ _ _ _ _ _) fun _ => ?_
  refine Owes.first (owes_ask (by trivial)) fun _ => ?_
  exact owes_pure _
theorem owes_signing (p ts m) : Owes no (signing t i p ts m) false := by
  refine Owes.first (owes_ask (by trivial)) fun _ => ?_
  refine Owes.first (owes_flight _) fun _ => ?_
  refine Owes.first (owes_spread _ _ _ _ _ _) fun _ => ?_
  refine Owes.first (owes_ask (by trivial)) fun _ => ?_
  refine Owes.first (owes_require _) fun _ => ?_
  refine Owes.first (owes_opened _ _ _ _) fun _ => ?_
  refine Owes.first (owes_opened _ _ _ _) fun _ => ?_
  refine Owes.first (owes_require _) fun _ => ?_
  exact fun _ _ => trivial
theorem owes_summed (l n x step own holds) : Owes no (summed (G := G) l n x step own holds) false := by
  unfold summed; exact (owes_flight _).map _
theorem owes_short (p ts m) : Owes no (fastSigning t i p ts m) false := by
  refine Owes.first (owes_ask (by trivial)) fun _ => ?_
  refine Owes.first (owes_summed _ _ _ _ _ _) fun _ => ?_
  refine Owes.first (owes_ask (by trivial)) fun _ => ?_
  refine Owes.first (owes_require _) fun _ => ?_
  refine Owes.first (owes_summed _ _ _ _ _ _) fun _ => ?_
  refine Owes.first (owes_summed _ _ _ _ _ _) fun _ => ?_
  refine Owes.first (owes_summed _ _ _ _ _ _) fun _ => ?_
  trivial
theorem owes_head (g : Oracles) {p : PostCommit G β} (h : Owes no p false) {f k} (e : p.head g = .send f k) : ∀ r l, Owes no (k r l) false := by
  induction p with
  | ask x k' ih => exact ih _ (by simpa using h.2 (x.ans g)) e
  | send f' k' => cases e; exact h
  | _ => cases e
theorem owes_entry (e : Entry G) (ok : e.transcript.task.Ok) : Owes e.runNo e.flow true := by
  obtain ⟨j, ⟨t, past⟩, no, of, told, out⟩ := e
  cases t with
  | keygen ρ => exact (owes_keying (.keygen ρ) _ ok.2.1 _ _).map _
  | batch S key K => exact ((owes_loading _ _ _ _ _).map _).mono
  | reshare S key ρ => exact (owes_handing _ _ ok.2.2.2.2.2 _).map _
end MoulinHelped
