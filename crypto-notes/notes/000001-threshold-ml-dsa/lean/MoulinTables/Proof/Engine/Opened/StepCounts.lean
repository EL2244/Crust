import MoulinTables.Proof.Engine.Opened.Counts
import MoulinCores.Proof.Counts

/-! # Counts: names from starts, and weights on the steps of the layer -/
noncomputable section
namespace MoulinTables.Opened.Step
open Finset Function Classical Common SeedEngine SeedEngine.Setting
open MoulinCores (Costs)
variable {Q α β : Type} {R : Q → Type}
theorem few_of_calls {t : (c : Q) → R c → Option β} {o : Q → Bool} (e : ∀ c a, o c = false → t c a = none) {x : Prog Q R α} {m : ℕ}
    (h : x.Calls o m) : Few t m x ∅ := by
  suffices ∀ n S, x.Calls o n → #S + n ≤ m → Few t m x S from this m ∅ h (by simp)
  clear h
  induction x with
  | ret a => exact fun n S _ h => (Nat.le_add_right ..).trans h
  | draw l k ih => exact fun n S h e b => ih b n S (h b) e
  | ask c k ih =>
    refine fun n S h l r => ih r _ _ (h.2 r) ?_
    have a := h.1
    have b : #(S ∪ (t c r).toFinset) ≤ #S + (o c).toNat := (card_union_le ..).trans (Nat.add_le_add_left (by
      cases d : o c
      · simp [e c r d]
      · cases t c r <;> simp) _)
    omega
theorem costs_of_spent {c : Q → ℕ} {x : Prog Q R α} {n : ℕ} (h : x.Spent c n) : Costs c x n := by
  induction x generalizing n with
  | ret a => trivial
  | draw l k ih => exact fun b _ => ih b (h b)
  | ask z k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
/-- The weight `w` on starts and looks. -/
def items {G : Setting} (w : ℕ) : Late G → ℕ | .inl (.inl (.start ..)) | .inr (some _) => w | _ => 0
/-- A step of the layer weighs `2 w` at a start and `w` at a call for time or of `F`. -/
theorem costs_host {G : Setting} [G.Chosen] (V : Build G) (X : G.Profile) (M f g) (w : ℕ) (c : V.Call) (s) :
    Costs (Sum.elim (items w) fun _ => 0) (host V.T X V.I M V.O.opens V.O.simulator f g c s)
      (match c with | .inl (.inr (.run (.start ..))) => 2 * w | .inl (.inr (.clock ..)) | .inr _ => w | _ => 0) := by
  refine (costs_of_spent (host_spent V.T X V.I M V.O.opens V.O.simulator f g (v := items w) (nm := 0) (lk := w) (ad := 0)
    ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ => le_rfl, fun _ => le_rfl, le_rfl⟩ c s)).le ?_
  rcases c with (_ | (c | _ | _ | _ | _ | _)) | _ <;> try exact le_rfl
  cases c <;> first | exact le_rfl | (simp only [cap, capRun, fromLate, items]; omega)

end MoulinTables.Opened.Step
