import Graupel.Keygen.Joins.Proof.Committees.Seated
import Graupel.Keygen.Joins.Proof.Committees.Caps
/-! # The claims for many committees, from those for one committee -/
noncomputable section
namespace Graupel.Keygen.Links.Joins.Committee
open Common

theorem seated_eq : Seated := fun _ c A l => letI := c.add; chance_committee l A
theorem caps : Caps := fun _ _ _ _ _ _ _ _ _ => bounded
theorem total_le {α : Type} {f : (c : Committee α) → c.system.Adversary → ℝ} {l : List (Committee α)} {A : (all l).Adversary}
    (h : Each (fun c B => c.system.chance B ≤ f c B) l A) : System.total _ A ≤ sum f l A := by
  induction l with
  | nil => exact le_rfl
  | cons c l ih => exact add_le_add h.1 (ih h.2)
theorem carries_of (h : Own.Carries) : Carries := fun _ _ b _ _ _ _ _ _ _ cap three ok under =>
  (System.all_le ..).trans <| total_le <| (bounded cap three ok).imp fun c m B u =>
    have ⟨sized, inj, _⟩ := ok c m
    (seated_eq _ c B sized.2.2.1).trans_le
      (@h _ _ _ _ _ _ _ _ (b c) (under c m) _ c.L c.n _ _ _ _ _ _ _ _ c.add c.fin c.ne _ c.G _ c.Φ sized inj u)
end Graupel.Keygen.Links.Joins.Committee
