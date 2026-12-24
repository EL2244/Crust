import Rime.Estimates.Proof.Costs.Tool
open Common.Hop
noncomputable section
namespace Rime.Estimates.Costs
open Classical Function Shared.Games Common
variable {Q β : Type} {R : Q → Type} {G : Setting} {c : Q → Bool} {room : Room} {b w k : ℕ} {p : Prog Q R β} {rank : β → ℕ}
  {notes : β → List (Note G)}
theorem settles_idle {y : β} (e : rank y = k) (n : notes y = []) : Settles c room b w k (pure y : Prog Q R β) rank notes :=
  fun m => by
    show _ ∧ _ ∧ _
    simp [n, e, offers, commits]
theorem settles_offer (r : room.offer) (h : Law.Calls c p b) (l : Leaves (fun y => notes y = [.offer] ∧ rank y = k) p) :
    Settles c room b w k p rank notes := fun m =>
  Pass.spends_up (spends_of h l) (by simp [r]; omega) fun y _ _ ⟨n, e⟩ t => by
    simp [n, e, r, offers, commits] at t ⊢; omega
def Paid (room : Room) (w u k j : ℕ) (n : List (Note G)) : Prop :=
  offers n ≤ room.offer.toNat ∧ commits n ≤ room.commit.toNat ∧ j + u ≤ k + commits n * w
theorem settles_busy {u : ℕ} (h : Law.Calls c p u) (l : Leaves (fun y => Paid room w u k (rank y) (notes y)) p)
    (z : u ≤ k ∨ room.commit ∧ u ≤ w) : Settles c room b w k p rank notes := fun m => by
  have v : u ≤ room.commit.toNat * w + k := by
    rcases z with z | z
    · omega
    · simp [z.1]; omega
  refine Pass.spends_up (spends_of h l) (by omega) fun y j j' ⟨a₁, a₂, a₃⟩ t => ⟨a₁, a₂, ?_⟩
  have b₁ := Nat.mul_le_mul_right b (Nat.sub_le room.offer.toNat (offers (notes y)))
  obtain ⟨d, e⟩ := Nat.exists_eq_add_of_le a₂
  rw [e, Nat.add_mul] at t v
  rw [e, Nat.add_sub_cancel_left]
  omega
theorem paid_drop {u j : ℕ} {n : List (Note G)} (o : offers n = 0) (t : commits n = 0) (l : j + u ≤ k) : Paid room w u k j n :=
  ⟨by omega, by omega, by omega⟩
theorem paid_token {u j : ℕ} (o : room.offer) (t : room.commit) (l : j + u ≤ k + w) :
    Paid (G := G) room w u k j [.offer, .commit] ∧ Paid (G := G) room w u k j [.commit] := by
  simp [Paid, offers, commits, o, t]; omega
theorem leaves_then {α : Type} {P : β → Prop} {q : Prog Q R α} {f : α → Prog Q R β} (h : ∀ a, Leaves P (f a)) : Leaves P (q >>= f) :=
  leaves_bind (leaves_true q) fun a _ => h a
variable {Q' : Type} {R' : Q' → Type}
theorem spends_via {c' : Q' → Bool} {r : (x : Q) → Prog Q' R' (R x)} (hr : ∀ x, Law.Calls c' (r x) (c x).toNat)
    {n n' : ℕ} {P : β → ℕ → Prop} (h : Law.Spends c p n P) (l : n ≤ n') :
    Law.Spends c' (p.via r) n' fun y m => ∃ j, P y j ∧ j ≤ m := by
  induction p generalizing n n' with
  | ret a => exact ⟨n, h, l⟩
  | draw q f ih => exact fun y hy => ih y (h y hy) l
  | ask x f ih =>
    exact Law.spends_bind.2 (Law.spends_of_calls (hr x) (h.1.trans l) fun y m e => ih y (h.2 y) (by omega))
theorem Settles.via {c' : Q' → Bool} {r : (x : Q) → Prog Q' R' (R x)} (hr : ∀ x, Law.Calls c' (r x) (c x).toNat)
    (h : Settles c room b w k p rank notes) :
    Settles c' room b w k (p.via r) rank notes :=
  fun m => (spends_via hr (h m) le_rfl).imp fun _ _ ⟨_, u, l⟩ => ⟨u.1, u.2.1, u.2.2.trans l⟩
end Rime.Estimates.Costs
