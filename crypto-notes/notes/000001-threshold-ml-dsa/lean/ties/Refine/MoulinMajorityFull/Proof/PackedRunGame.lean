import Refine.MoulinMajorityFull.Proof.Game.Field
import MoulinMajority.Proof.Packed.FlowSteps
import MoulinMajority.Proof.Packed.ShapeAll
/-! # The rounds of a packed batch in a row

This module speaks of the game's steps alone. piece is the part of a packed batch that packed/prepare.rs runs. For a
valid packed batch the game's engine is piece and then the commit point (engine_split), so each stage of the code
meets a stretch of staged. -/
noncomputable section
namespace Refine.MoulinMajorityFull.PackedRun
open Classical MoulinMajority MoulinMajority.Packed MoulinMajority.Packed.Frame Function
variable {G : Setup} (t : MoulinMajority.Task G) (i : Party G)

/-- Rounds m + 1 to m + j of party i, where γ holds the replies up to m. Each message is the game's on the replies so far,
and a reply that fails its test aborts the steps. It gives the replies. -/
def staged : (ℕ → Broadcast G) → ℕ → ℕ → PreCommit G (ℕ → Broadcast G)
  | γ, _, 0 => .done γ
  | γ, m, j + 1 => .send (sentAt t γ i (m + 1)) fun r _ =>
      if Test t (update γ (m + 1) r) (m + 1) then staged (update γ (m + 1) r) (m + 1) j else .fail
/-- Rounds 2 to 11 and then the check. It gives the replies to rounds 2 to 11. -/
def piece : PreCommit G (ℕ → Broadcast G) :=
  staged t i (fun _ => {}) 1 10 >>= fun γ => check t i (checked t γ) (spent t γ) >>= fun _ => .done γ

variable {t i}
theorem staged_add (γ : ℕ → Broadcast G) (m a b : ℕ) :
    staged t i γ m (a + b) = staged t i γ m a >>= fun γ' => staged t i γ' (m + a) b := by
  induction a generalizing γ m with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih =>
    rw [Nat.add_right_comm, staged, staged, fly_bind]
    congr 1; funext r _
    rw [ite_bind, ih, show m + 1 + a = m + (a + 1) by omega]

theorem tail_congr {γ γ' : ℕ → Broadcast G} {m : ℕ} (h1 : 1 ≤ m) (hm : m < 11) (h : ∀ e ≤ m, γ e = γ' e) :
    tail t i γ m = tail t i γ' m := by
  by_cases h3 : m < 3
  · obtain rfl | rfl : m = 1 ∨ m = 2 := by omega
    · exact (show tail t i γ 1 = engine t i from rfl).trans (show tail t i γ' 1 = engine t i from rfl).symm
    · exact (show tail t i γ 2 = from3 t i from rfl).trans (show tail t i γ' 2 = from3 t i from rfl).symm
  rw [tail_show t i γ (by omega) hm, tail_show t i γ' (by omega) hm, h 3 (by omega)]
  have e : (List.range' 3 (m - 2)).flatMap (checkedAt t γ) = (List.range' 3 (m - 2)).flatMap (checkedAt t γ') := by
    refine List.flatMap_congr fun n hn => ?_
    have := List.mem_range'_1.1 hn
    by_cases h3' : n = 3
    · simp only [checkedAt, if_pos h3']
    · simp only [checkedAt, if_neg h3', if_pos (show n < 11 by omega), h 3 (by omega)]
  rw [e]
  by_cases h7 : 7 ≤ m
  · rw [if_pos h7, if_pos h7, h 7 h7]
  · rw [if_neg h7, if_neg h7]

theorem tail_list {γ : ℕ → Broadcast G} {m : ℕ} (h1 : 1 ≤ m) (hm : m < 11) {s k} (e : tail t i γ m = .send s k) (r l l') :
    k r l = k r l' := by
  by_cases h3 : m < 3
  · obtain rfl | rfl : m = 1 ∨ m = 2 := by omega
    · cases e; rfl
    · cases e; rfl
  rw [tail_show t i γ (by omega) hm] at e
  cases hp : prog t (m - 3) with
  | step cl κ =>
    rw [hp, openings] at e
    split at e <;> cases e <;> rfl
  | done b => rw [hp] at e; cases e
  | fail => rw [hp] at e; cases e

theorem tail_staged (h : Ok t) : ∀ j m (γ : ℕ → Broadcast G), 1 ≤ m → m + j = 11 → Goes t γ m →
    tail t i γ m = staged t i γ m j >>= fun γ' => tail t i γ' 11
  | 0, m, γ, _, e, _ => by rw [show m = 11 by omega]; rfl
  | j + 1, m, γ, h1, e, go => by
    have hs (γ : ℕ → Broadcast G) (h3 : Test t γ 3) := (shaped h γ h3).steps
    obtain ⟨k, e1, -⟩ := steps_all (i := i) (hs γ) (by omega : m < 18) go
    rw [e1, staged, fly_bind]
    congr 1; funext r l
    have same : ∀ e ≤ m, γ e = update γ (m + 1) r e := fun e he => (update_of_ne (by omega) _ _).symm
    have go' : Goes t (update γ (m + 1) r) m := (goes_congr same).1 go
    obtain ⟨k', e1', e2⟩ := steps_all (i := i) (hs _) (by omega : m < 18) go'
    rw [← tail_congr h1 (by omega) same, e1] at e1'
    obtain rfl : k = k' := by injection e1'
    rw [update_self] at e2
    rw [tail_list h1 (by omega) e1 r l r.list, e2, ite_bind]
    split
    · next ht =>
      exact tail_staged h j (m + 1) _ (by omega) (by omega) fun e he =>
        (Nat.lt_or_eq_of_le he).elim (fun l => go' e (by omega)) fun l => l ▸ ht
    · rfl

theorem engine_split (h : Ok t) : engine t i = piece t i >>= fun γ => locking t i (ended t γ) := by
  have e := tail_staged (i := i) h 10 1 (fun _ => {}) le_rfl rfl fun e he => test_other (by omega)
  refine (show engine t i = tail t i (fun _ => {}) 1 from rfl).trans (e.trans ?_)
  rw [piece, PartySteps.st_bind_assoc]
  congr 1; funext γ
  rw [PartySteps.st_bind_assoc]
  exact (check_eq t i _ (course t γ)).symm
end Refine.MoulinMajorityFull.PackedRun
