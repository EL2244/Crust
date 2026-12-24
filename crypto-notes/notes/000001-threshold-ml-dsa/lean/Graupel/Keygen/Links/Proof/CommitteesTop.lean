import Graupel.Keygen.Links.Proof.CommitteesSeated
import Graupel.Keygen.Links.Proof.CommitteesCaps
import Graupel.Keygen.Links.Proof.Own.All
/-! # The claims for many committees, from those for one committee -/
noncomputable section
namespace Graupel.Keygen.Links.Committee
open Common

theorem all_le : All := fun _ => System.all_le
theorem seated_eq : Seated := fun c A l => letI := c.add; chance_committee l A
theorem caps : Caps := fun _ _ _ _ _ _ _ => bounded
theorem total_le {f : (c : Committee) → c.system.Adversary → ℝ} {l : List Committee} {A : (all l).Adversary}
    (h : Each (fun c B => c.system.chance B ≤ f c B) l A) : System.total _ A ≤ sum f l A := by
  induction l with
  | nil => exact le_rfl
  | cons c l ih => exact add_le_add h.1 (ih h.2)
theorem holds {b} (h : Own.Holds b) : Holds b := fun _ _ _ _ _ _ _ ε cap pos ok =>
  (all_le ..).trans <| total_le <| (bounded cap fun c m => (ok c m).2.2.2.2).imp fun c m B u =>
    have ⟨sized, inj, blind, correct, _⟩ := ok c m
    (seated_eq c B sized.2.2.1).trans_le
      (@h _ _ _ _ _ _ _ _ _ c.L c.n _ _ _ _ _ _ _ _ c.add c.fin c.ne _ c.G _ c.Φ sized inj u ε pos blind correct)
theorem secure : Secure := holds Own.All.secure
theorem fromStandard : FromStandard := fun x hx => have h := Own.All.fromStandard x hx
  ⟨fun y hy => holds (h.1 y hy), fun passes pre S l u => holds (h.2 passes pre S l u)⟩
end Graupel.Keygen.Links.Committee
