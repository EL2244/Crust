import Ogive.Proof.Shared.Approvals
import Ogive.Statement.OneList
/-! # Approvals on one list -/
noncomputable section
namespace Ogive.OnOne
open Classical Finset Function Common Common.Hop
variable {f : Form} {Γ : Setting}
theorem unopened {log : List (Entry f Γ)} (h : ∀ e ∈ log, e.r.Counted) {msg} (u : Scattered log msg) : Unopened log msg := by
  rintro ⟨e, he, m, all⟩
  refine u ⟨e.d₁, e.r, m, (h e he).2, fun i hi ne => ?_⟩
  obtain ⟨l, -, rfl⟩ := mem_image.1 ((h e he).1 hi)
  exact all l ne
theorem wins_le' {log : List (Entry f Γ)} (h : ∀ e ∈ log, e.r.Counted) (g : (z : Ora f Γ) → z.Ans) (pk : PK) (o : Forgery) :
    fixed g (wins Scattered pk log o) true ≤ fixed g (wins Unopened pk log o) true := by
  simp only [wins, fixed_map, map_true]
  refine avg_le_avg fun ok _ => ?_
  by_cases c : ok ∧ Scattered log o.1
  · simp [indB, c.1, c.2, unopened h c.2]
  · simp only [indB, decide_eq_true_eq, if_neg c]; exact zero_le
theorem three (𝒜 : Three.Adversary Γ) : (Three.game Scattered).chance 𝒜 ≤ (Three.game Unopened).chance 𝒜 := by
  refine on_le_of_inv Ora.law (fun st : (Rho × Mat) × Option Pair × Three.State Γ => ∀ e ∈ st.2.2.log, e.r.Counted)
    (fun _ _ _ he => nomatch he) ?_ ?_ 𝒜
  · rintro (z | m) ⟨a, x, σ⟩ h
    · exact leaves_map _ fun _ => h
    · exact leaves_bind (Three.counted_answer a x m σ h) fun _ k => k
  · rintro g o ⟨a, x, σ⟩ h
    dsimp only
    cases σ.key
    · exact le_rfl
    · exact wins_le' h g _ o
theorem pairs {slots} (𝒜 : Pairs.Adversary slots Γ) : (Pairs.game Scattered).chance 𝒜 ≤ (Pairs.game Unopened).chance 𝒜 := by
  refine on_le_of_inv Ora.law (fun st : (Rho × Mat) × Option Pair × Pairs.State slots Γ => ∀ e ∈ st.2.2.log, e.r.Counted)
    (fun _ _ _ he => nomatch he) ?_ ?_ 𝒜
  · rintro (z | m) ⟨a, x, σ⟩ h
    · exact leaves_map _ fun _ => h
    · exact leaves_bind (Pairs.counted_answer a x m σ h) fun _ k => k
  · rintro g o ⟨a, x, σ⟩ h
    dsimp only
    cases σ.key
    · exact le_rfl
    · exact wins_le' h g _ o
theorem _root_.Ogive.oneList : OneList := fun _ => ⟨three, fun _ => pairs⟩
end Ogive.OnOne
