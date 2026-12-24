import MoulinMajority.Witness.Runs.KeyValLate
noncomputable section
namespace MoulinMajority.Witness
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α β : Type}

def Reaches (P : Ask → Prop) : PostCommit G β → Prop
  | .done _ => False
  | .fail => True
  | .send _ _ => False
  | .ask x k => Served x ∧ (P x ∨ ∀ y, Reaches P (k y))

def ReachAt (P : Ask → Prop) : ℕ → PostCommit G β → Prop
  | 0, p => Reaches P p
  | _ + 1, .done _ => True
  | _ + 1, .fail => True
  | n + 1, .send _ k => ∀ r l, ReachAt P n (k r l)
  | n + 1, .ask x k => Served x ∧ ∀ y, ReachAt P (n + 1) (k y)

variable {P : Ask → Prop}

theorem reachAt_zero (p : PostCommit G β) : ReachAt P 0 p = Reaches P p := by cases p <;> rfl

theorem Reaches.silent {p : PostCommit G α} {f : α → PostCommit G β} (hp : p = .fail ∨ ∃ a, p = .done a)
    (hf : ∀ a, Reaches P (f a)) : Reaches P (p >>= f) := by
  rcases hp with rfl | ⟨a, rfl⟩
  · trivial
  · exact hf a

theorem ReachAt.silent {n : ℕ} {p : PostCommit G α} {f : α → PostCommit G β} (hp : p = .fail ∨ ∃ a, p = .done a)
    (hf : ∀ a, ReachAt P n (f a)) : ReachAt P n (p >>= f) := by
  rcases hp with rfl | ⟨a, rfl⟩
  · cases n <;> trivial
  · exact hf a

theorem ReachAt.flight {n : ℕ} {m : Outgoing G OutputShares} {f : Broadcast G × (Party G → Vals) → PostCommit G β}
    (hf : ∀ a, ReachAt P n (f a)) : ReachAt P (n + 1) (exchange m >>= f) := fun r l => hf (r, l)

theorem require_silent (p : Prop) : (require p : PostCommit G Unit) = .fail ∨ ∃ a, (require p : PostCommit G Unit) = .done a := by
  unfold require; split
  · exact .inr ⟨(), rfl⟩
  · exact .inl rfl

theorem fitted_silent (s : Finset (Party G)) (f : ℕ) (l : Party G → Vals) :
    (fitted s f l : PostCommit G _) = .fail ∨ ∃ a, (fitted s f l : PostCommit G _) = .done a := by
  unfold fitted; cases fit G.point s f l
  · exact .inl rfl
  · exact .inr ⟨_, rfl⟩

theorem ReachAt.map (g : α → β) : ∀ {n : ℕ} {p : PostCommit G α}, ReachAt P n p → ReachAt P n (g <$> p)
  | 0, .done _, h => h.elim
  | 0, .fail, _ => trivial
  | 0, .send _ _, h => h.elim
  | 0, .ask x k, h => by
    obtain ⟨hs, h | h⟩ := h
    · exact ⟨hs, .inl h⟩
    · exact ⟨hs, .inr fun y => by
        have := ReachAt.map g (n := 0) (p := k y) (by rw [reachAt_zero]; exact h y)
        rw [reachAt_zero] at this; exact this⟩
  | _ + 1, .done _, _ => trivial
  | _ + 1, .fail, _ => trivial
  | n + 1, .send _ k, h => fun r l => ReachAt.map g (h r l)
  | n + 1, .ask x k, h => ⟨h.1, fun y => ReachAt.map g (n := n + 1) (h.2 y)⟩

variable (g : Oracles)

theorem reachAt_served {n : ℕ} (p : PostCommit G β) (h : ReachAt P (n + 1) p) : ReachAt P (n + 1) (servedLog g p).2 := by
  induction p with
  | done _ => exact h
  | fail => exact h
  | send _ _ => exact h
  | ask x k ih =>
    cases x with
    | matrix rho => exact ih _ (h.2 _)
    | weights rid ω => exact ih _ (h.2 _)
    | store key sh => exact ih _ (h.2 _)
    | report key => exact ih _ (h.2 _)
    | spend key A m => exact absurd h.1 (by simp [Served])
    | offsets r A mu wt => exact absurd h.1 (by simp [Served])

theorem reaches_log (p : PostCommit G β) (h : Reaches P p) (hf : (servedLog g p).2 ≠ .fail) : ∃ x ∈ (servedLog g p).1, P x := by
  induction p with
  | done _ => exact h.elim
  | fail => exact absurd rfl hf
  | send _ _ => exact h.elim
  | ask x k ih =>
    obtain ⟨hs, h | h⟩ := h
    · cases x with
      | spend key A m => exact absurd hs (by simp [Served])
      | offsets r A mu wt => exact absurd hs (by simp [Served])
      | _ => exact ⟨_, List.mem_cons_self, h⟩
    · cases x with
      | spend key A m => exact absurd hs (by simp [Served])
      | offsets r A mu wt => exact absurd hs (by simp [Served])
      | _ => obtain ⟨y, hy, hp⟩ := ih _ (h _) hf; exact ⟨y, List.mem_cons_of_mem _ hy, hp⟩

def StoreOf (key : KeyInfo) (ρ : ℕ) (x : Ask) : Prop := ∃ no sh, x = .store { key with runNo := no, committee := ρ } sh

variable (t : Task G) (i : Party G)

theorem reachAt_listing {n : ℕ} (s e : Finset (Party G)) (x : OutputShares → Vals) (st : Step) {f : (Party G → Vals) → PostCommit G β}
    (hf : ∀ a, ReachAt P n (f a)) : ReachAt P (n + 1) (listing i s e x st >>= f) := fun _ l => hf l

theorem reachAt_handing (key : KeyInfo) (ρ no : ℕ) : ReachAt (StoreOf key ρ) 3 (resharing t i key ρ no) := by
  unfold resharing
  refine ReachAt.flight fun y => ?_
  obtain ⟨d, _⟩ := y
  refine reachAt_listing i _ _ _ _ fun l => ?_
  refine ReachAt.silent (fitted_silent _ _ _) fun c => ?_
  refine reachAt_listing i _ _ _ _ fun l' => ?_
  rw [reachAt_zero]
  refine Reaches.silent (require_silent _) fun _ => ?_
  refine Reaches.silent (fitted_silent _ _ _) fun x => ?_
  refine Reaches.silent (fitted_silent _ _ _) fun y => ?_
  refine Reaches.silent (require_silent _) fun _ => ?_
  unfold storing
  exact ⟨trivial, .inl ⟨no, _, rfl⟩⟩
end MoulinMajority.Witness
