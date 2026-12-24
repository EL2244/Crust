import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreKeyRunA
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinHelped.Sealed.OnBytes.Core (answers Hist batchAt spend phaseAt commons Like Shade rooted sidOf Late lastOf)
variable {G : Setup} {α β : Type} {W : Wire G}
open MoulinHelped.Sealed.OnBytes.Core (Passes' echoIn madeBy scriptOf lockAt sendP eval_send eval_hear took_clear took_stop clears_late clears_early sent_tags next_party)

/-! ## Two parties follow the same steps after the commit point -/
variable {t : Task G} {i j : Party G}
/-- Two replies that list the same entries for honest parties, and pass, lead to the same steps. -/
def Fixed (t : Task G) (k : Broadcast G → (Party G → Vals) → PostCommit G α) : Prop :=
  ∀ r l r' l', (∀ j ∈ storers t \ G.corrupt, l j = l' j) → k r l = .fail ∨ k r' l' = .fail ∨ k r l = k r' l'
/-- On equal common parts the steps q go as the steps p, unless one fails, and after the last message before the write they are equal. -/
def Twin (t : Task G) (hG : Prop) : ℕ → PostCommit G α → PostCommit G α → Prop
  | _, .done _, _ => True
  | _, .fail, _ => True
  | n, .send m k, q => q = .fail ∨ ∃ m' k', q = .send m' k' ∧ m'.spread = m.spread ∧
      (n + 1 = writeK t → k' = k ∧ (hG → Fixed t k) ∧ ∀ o a b, (m.body o).entry a = (m.body o).entry b) ∧
      (n + 1 < writeK t → ∀ r l l', (m.spread = false → l = l') → Twin t hG (n + 1) (k r l) (k' r l'))
  | n, .ask x k, q => q = .fail ∨ (∀ key share, x ≠ .store key share) ∧ ∃ k', q = .ask x k' ∧ ∀ y, Twin t hG n (k y) (k' y)
theorem twin_fail {hG n} (p : PostCommit G α) : Twin t hG n p .fail := by cases p <;> first | trivial | exact .inl rfl
theorem Twin.stow {hG n} {p q : PostCommit G α} (h : Twin t hG n p q) (ω own own') : Twin t hG n (stow ω own p).1 (stow ω own' q).1 := by
  induction p generalizing q with
  | done => trivial
  | fail => trivial
  | send m k => rcases h with rfl | ⟨m', k', rfl, u⟩; exacts [.inl rfl, .inr ⟨m', k', rfl, u⟩]
  | ask x k ih =>
    rcases h with rfl | ⟨n, k', rfl, u⟩
    · exact twin_fail _
    · rw [stow_ask _ n, stow_ask _ n]; exact ih _ (u _)
theorem twin_fitted {hG n s f l} {k k' : (ℕ → Vals) → PostCommit G α} (h : ∀ c, Twin t hG n (k c) (k' c)) : Twin t hG n (fitted s f l >>= k) (fitted s f l >>= k') := by
  unfold fitted; cases fit G.point s f l
  exacts [trivial, h _]
theorem twin_fitted' {hG n s f l l'} {k k' : (ℕ → Vals) → PostCommit G α} (h : ∀ c c', Twin t hG n (k c) (k' c')) :
    Twin t hG n (fitted s f l >>= k) (fitted s f l' >>= k') := by
  unfold fitted; cases fit G.point s f l
  · trivial
  cases fit G.point s f l'
  exacts [twin_fail _, h _ _]
theorem fitted_cases (s : Finset (Party G)) (f l) : (fitted s f l : PostCommit G _) = .fail ∨ ∃ c, (fitted s f l : PostCommit G _) = .done c := by
  unfold fitted; cases fit G.point s f l
  exacts [.inl rfl, .inr ⟨_, rfl⟩]
theorem require_cases (p : Prop) : (require p : PostCommit G _) = .fail ∨ (require p : PostCommit G _) = .done () := by
  unfold require; split
  exacts [.inr rfl, .inl rfl]
theorem twin_tagTest {hG n} (hn : n + 4 = writeK t) (of c x s more) (z : PostCommit G Unit) (e : Unit → PostCommit G α) :
    Twin t hG n (((tagTest t i of c x s more).bind fun _ => z).bind e) (((tagTest t j of c x s more).bind fun _ => z).bind e) := by
  simp only [tagTest, MoulinHelped.listing, exchange, Functor.map, bind, pure, PartySteps.bind, comp]
  refine .inr ⟨_, _, rfl, rfl, fun u => by omega, fun _ r₁ l l' u => ?_⟩
  cases u rfl
  rcases fitted_cases t.testers (t.degree true) l with u | ⟨c₁, u⟩ <;> simp only [u, PartySteps.bind]
  · trivial
  refine .inr ⟨_, _, rfl, rfl, fun u => by omega, fun _ r₂ l l' u => ?_⟩
  cases u rfl
  rcases fitted_cases t.testers (t.degree true) l with u | ⟨c₂, u⟩ <;> simp only [u, PartySteps.bind]
  · trivial
  refine .inr ⟨_, _, rfl, rfl, fun u => by omega, fun _ r₃ l l' u => ?_⟩
  cases u rfl
  rcases fitted_cases t.testers (t.degree true) l with u | ⟨c₃, u⟩ <;> simp only [u, PartySteps.bind]
  · trivial
  refine .inr ⟨_, _, rfl, rfl, fun _ => ⟨rfl, fun _ r₄ l r₅ l' _ => ?_, fun _ _ _ => rfl⟩, fun u => by omega⟩
  have one (l : Party G → Vals) {Q : (ℕ → Vals) → Prop} {s f} :
      let p := ((((fitted s f l).bind fun x => PartySteps.done (x 0)).bind fun y => require (Q fun _ => y)).bind fun _ => z).bind e
      p = .fail ∨ p = z.bind e := by
    rcases fitted_cases s f l with u | ⟨x, u⟩ <;> simp only [u, PartySteps.bind, true_or]
    rcases require_cases (G := G) (Q fun _ => x 0) with u | u <;> simp only [u, PartySteps.bind, true_or, or_true]
  exact (one l (Q := fun y => wide (y 0) = 0)).elim .inl fun u => (one l' (Q := fun y => wide (y 0) = 0)).elim (fun u' => .inr (.inl u')) fun u' => .inr (.inr (u.trans u'.symm))
theorem twin_keygen {ρ} (rid) : Twin (.keygen ρ) G.Ok 23 (finish i (.keygen ρ) rid) (finish j (.keygen ρ) rid) := by
  simp only [finish, keygenFinish, openChecked, openBatched, MoulinHelped.listing, exchange, ask, Functor.map, bind, pure, PartySteps.bind, comp]
  refine .inr ⟨_, _, rfl, rfl, nofun, fun _ r l l' _ => ?_⟩
  refine .inr ⟨_, _, rfl, rfl, nofun, fun _ r₁ l l' e => ?_⟩
  cases e rfl
  rcases fitted_cases (Task.keygen ρ : Task G).parties (Task.keygen ρ : Task G).f l with e | ⟨c, e⟩ <;> simp only [e, PartySteps.bind]
  · trivial
  refine .inr ⟨nofun, _, rfl, fun A => .inr ⟨nofun, _, rfl, fun g => .inr ⟨_, _, rfl, rfl, nofun, fun _ r₂ l l' _ => ?_⟩⟩⟩
  rcases fitted_cases (Task.keygen ρ : Task G).parties (Task.keygen ρ : Task G).f l with e | ⟨c, e⟩ <;> simp only [e, PartySteps.bind]
  · trivial
  rcases fitted_cases (Task.keygen ρ : Task G).parties (Task.keygen ρ : Task G).f l' with e | ⟨c, e⟩ <;> simp only [e, PartySteps.bind]
  · exact .inl rfl
  refine .inr ⟨_, _, rfl, rfl, nofun, fun _ r₃ l l' e => ?_⟩
  cases e rfl
  rcases fitted_cases (Task.keygen ρ : Task G).parties (Task.keygen ρ : Task G).f l with e | ⟨c, e⟩ <;> simp only [e, PartySteps.bind]
  · trivial
  unfold require
  split <;> simp only [PartySteps.bind]
  swap; · trivial
  split <;> simp only [PartySteps.bind]
  swap; · trivial
  exact twin_tagTest rfl ..
theorem twin_reshare {S key ρ} (hi : i ∈ G.members ρ) (hj : j ∈ G.members ρ) (rid) :
    Twin (.reshare S key ρ) G.Ok 3 (finish i (.reshare S key ρ) rid) (finish j (.reshare S key ρ) rid) := by
  simp only [finish, resharing, exchange, Functor.map, bind, pure, PartySteps.bind, comp]
  refine .inr ⟨_, _, rfl, rfl, nofun, fun _ r l l' _ => ?_⟩
  have e (k) (h : k ∈ G.members ρ) : (require (k ∈ (Task.reshare S key ρ : Task G).receivers) : PostCommit G Unit) = .done () := if_pos h
  simp only [e i hi, e j hj, PartySteps.bind]
  exact twin_tagTest (t := .reshare S key ρ) (n := 4) rfl ..
theorem twin_finish (b : ¬ isBatch t) (hi : i ∈ storers t) (hj : j ∈ storers t) (rid) : Twin t G.Ok (lockK t + 1) (finish i t rid) (finish j t rid) := by
  cases t with
  | batch => exact (b rfl).elim
  | keygen => exact twin_keygen rid
  | reshare => exact twin_reshare hi hj rid
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
