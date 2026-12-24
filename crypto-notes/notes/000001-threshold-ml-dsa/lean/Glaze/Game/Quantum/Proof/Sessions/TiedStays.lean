import Glaze.Game.Quantum.Proof.Sessions.TiedDefs
import Glaze.Game.Proof.Sessions.Basics
/-! # The flag of the desk and the stop of the watch stay -/
noncomputable section
namespace Glaze.Game.Quantum.Sessions.Pairing
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open Sess (ruling tabled watched Runs)
variable {Γ : Setting}
variable (F : Ctx Γ)

/-- What a host keeps, a layer over it keeps. -/
theorem stays_under {Q Q' σ τ : Type} {R : Q → Type} {R' : Q' → Type} {g : (y : Q') → τ → PMF (R' y × τ)} {P : τ → Prop}
    (h : ∀ y t, P t → ∀ r ∈ (g y t).support, P r.2) (k : (x : Q) → σ → Prog Q' R' (R x × σ)) :
    ∀ x (u : σ × τ), P u.2 → ∀ r ∈ (under g k x u).support, P r.2.2 := by
  intro x u hu r hr
  obtain ⟨y, hy, rfl⟩ := Sess.mem_under.1 hr
  exact lawWith_inv h _ hu y hy
theorem bad_looked (D : Late Γ) (z : Ora Γ) (v : z.Ans) (h : D.bad) : (D.looked z v).bad := by
  cases z <;> simp only [Late.looked]
  · split_ifs; exacts [h, .inl h]
  all_goals first | exact h | exact .inl h
theorem bad_desk : ∀ x (D : Late Γ), D.bad → ∀ r ∈ (deskLaw F x D).support, r.2.bad := by
  intro x D h r hr
  rcases x with (z | z | a | a | ⟨i, l, ct, n⟩ | ⟨a, cm⟩) | x <;> simp only [deskLaw] at hr
  · rw [(PMF.mem_support_pure_iff ..).1 hr]; exact h
  · rw [(PMF.mem_support_pure_iff ..).1 hr]; exact bad_looked D z _ h
  · obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact .inl h
  · rw [(PMF.mem_support_pure_iff ..).1 hr]; exact .inl h
  · split_ifs at hr
    · rcases e : D.masks (min i l, max i l, ct, n) with _ | v <;> rw [e] at hr
      · obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact h
      · rw [(PMF.mem_support_pure_iff ..).1 hr]; exact h
    · rw [(PMF.mem_support_pure_iff ..).1 hr]; exact h
  · rw [(PMF.mem_support_pure_iff ..).1 hr, listAt]; split_ifs <;> exact h
  · rw [(PMF.mem_support_pure_iff ..).1 hr]; exact h
theorem bad_leftIn : ∀ y (u : LSt Γ), u.2.bad → ∀ r ∈ (leftIn F y u).support, r.2.2.bad := stays_under (bad_desk F) _
theorem bad_leftMove : ∀ x (s : Sess.Top Γ × LSt Γ), s.2.2.bad → ∀ r ∈ (leftMove F x s).support, r.2.2.2.bad :=
  stays_under (P := fun u : LSt Γ => u.2.bad) (bad_leftIn F) _
theorem stop_rightIn : ∀ y (v : RSt Γ), v.1.2.stop ≠ none → ∀ r ∈ (rightIn F y v).support, r.2.1.2.stop ≠ none := by
  intro y v h r hr
  obtain ⟨c, e⟩ := Option.ne_none_iff_exists'.1 h
  obtain ⟨x, hx, rfl⟩ := Sess.mem_under.1 hr
  obtain ⟨w, -, rfl⟩ := mem_lawWith_map.1 hx
  exact (Sess.note_stop F.U v.1.2 v.1.1 w.1.2 y w.1.1 e).trans_ne (Option.some_ne_none _)
theorem stop_side : ∀ x (v : RSt Γ), v.1.2.stop ≠ none → ∀ r ∈ (side F x v).support, r.2.1.2.stop ≠ none := by
  intro x v h r hr
  rcases x with ((x | z) | _ | _ | ⟨c, x⟩) | z <;> simp only [side] at hr
  · rw [(PMF.mem_support_pure_iff ..).1 hr]; exact h
  · exact stop_rightIn F (.ora z) v h r hr
  · rw [(PMF.mem_support_pure_iff ..).1 hr]; exact h
  · rw [(PMF.mem_support_pure_iff ..).1 hr]; exact h
  · split_ifs at hr
    · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact stop_rightIn F _ v h y hy
    · rw [(PMF.mem_support_pure_iff ..).1 hr]; exact h
  · rw [(PMF.mem_support_pure_iff ..).1 hr]; exact h
theorem stop_below : ∀ x (u : Sess.Top Γ × RSt Γ), u.2.1.2.stop ≠ none → ∀ r ∈ (below F x u).support, r.2.2.1.2.stop ≠ none := by
  intro x u h r hr
  rcases x with x | z
  · exact stays_under (P := fun v : RSt Γ => v.1.2.stop ≠ none) (stop_rightIn F) (ruling F.U F.Qa F.Qs F.k) x u h r hr
  · rw [(PMF.mem_support_pure_iff ..).1 hr]; exact h
theorem stop_rightMove : ∀ x (s : Notes Γ × Sess.Top Γ × RSt Γ), s.2.2.1.2.stop ≠ none →
    ∀ r ∈ (rightMove F x s).support, r.2.2.2.1.2.stop ≠ none :=
  stays_under (P := fun u : Sess.Top Γ × RSt Γ => u.2.1.2.stop ≠ none) (stop_below F) _

end Glaze.Game.Quantum.Sessions.Pairing
