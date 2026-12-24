import Rime.Mldsa87.Proof.Costs.Tool
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Costs
open Classical Function Shared.Games Common
variable {Q β : Type} {R : Q → Type} {G : Setting} {c : Q → Bool} {room : Room} {b w k : ℕ} {p : Prog Q R β} {rank : β → ℕ}
  {notes : β → List (Note G)}
theorem calls_any {n : ℕ} (h : Law.Calls (fun _ => true) p n) (c : Q → Bool) : Law.Calls c p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q f ih => exact fun y hy => ih y (h y hy)
  | ask x f ih =>
    have h1 : 1 ≤ n := h.1
    exact ⟨(Bool.toNat_le _).trans h1, fun r => Law.calls_mono (ih r (h.2 r)) (by have := Bool.toNat_le (c x); simp; omega)⟩
theorem settles_idle {y : β} (e : rank y = k) (n : notes y = []) : Settles c room b w k (pure y : Prog Q R β) rank notes :=
  fun m => by
    show _ ∧ _ ∧ _
    simp [n, e, offers, commits]
theorem settles_offer (r : room.offer) (h : Law.Calls c p b) (l : Leaves (fun y => notes y = [.offer] ∧ rank y = k) p) :
    Settles c room b w k p rank notes := fun m =>
  Pass.spends_up (spends_of h l) (by simp [r]; omega) fun y _ _ ⟨n, e⟩ t => by
    simp [n, e, r, offers, commits] at t ⊢; omega
def Paid (room : Room) (k j : ℕ) (n : List (Note G)) : Prop :=
  offers n ≤ room.offer.toNat ∧ commits n ≤ room.commit.toNat ∧ j + 1 ≤ k + 3 * commits n
theorem settles_busy (h : Law.Calls c p w) (l : Leaves (fun y => Paid room k (rank y) (notes y)) p)
    (z : 1 ≤ k ∨ room.commit) : Settles c room b w k p rank notes := fun m => by
  have u : w ≤ room.commit.toNat * (3 * w) + k * w := by
    rcases z with z | z
    · exact (Nat.le_mul_of_pos_left w z).trans (Nat.le_add_left ..)
    · simp [z]; omega
  refine Pass.spends_up (spends_of h l) (by omega) fun y j j' ⟨a₁, a₂, a₃⟩ t => ⟨a₁, a₂, ?_⟩
  have b₁ := Nat.mul_le_mul_right b (Nat.sub_le room.offer.toNat (offers (notes y)))
  obtain ⟨d, e⟩ := Nat.exists_eq_add_of_le a₂
  have b₂ : rank y * w + w ≤ k * w + commits (notes y) * (3 * w) := by nlinarith [Nat.mul_le_mul_right w a₃]
  rw [e, Nat.add_mul] at t u
  rw [e, Nat.add_sub_cancel_left]
  omega
theorem paid_drop {j : ℕ} {n : List (Note G)} (o : offers n = 0) (t : commits n = 0) (l : j + 1 ≤ k) : Paid room k j n :=
  ⟨by omega, by omega, by omega⟩
theorem paid_token {j : ℕ} (o : room.offer) (t : room.commit) (l : j ≤ k + 2) :
    Paid (G := G) room k j [.offer, .commit] ∧ Paid (G := G) room k j [.commit] := by
  simp [Paid, offers, commits, o, t]; omega
theorem leaves_then {α : Type} {P : β → Prop} {q : Prog Q R α} {f : α → Prog Q R β} (h : ∀ a, Leaves P (f a)) : Leaves P (q >>= f) :=
  leaves_bind (leaves_true q) fun a _ => h a
end Rime.Mldsa87.Costs
