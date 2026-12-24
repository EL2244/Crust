import Graupel.Keygen.Joins.Proof.Many.Names
/-! # The game with one session, under the reduction's own streams -/
noncomputable section
namespace Graupel.Keygen.Links.Joins.Many
open Classical Finset Function Common Whole _root_.Graupel.Keygen.Joins _root_.Graupel.Keygen.Links.Many
variable {Λ : Tools} {T N : ℕ} {C : Finset Party} {loads : Table → Prop} {α : Type} {F : After Λ.Hist α}
variable {o : Option Λ.Name} {D : List Λ.Name} {t t' : Whole Λ} {s : Own Λ} {n : Λ.Name}

variable (Λ T N C loads F) in
abbrev St := (wire Λ T N C loads F).S
variable (T N C loads F) in
def single : (x : (Call Λ F ⊕ Names) ⊕ Λ.Secret Λ.Name Λ.Hist) → Own Λ × (Bool × St Λ T N C loads F) × Whole Λ →
    PMF (Two (Tamper.Named (Call.Ans Λ F) Names) (Tools.Secret.Ans Λ) x × Own Λ × (Bool × St Λ T N C loads F) × Whole Λ) :=
  under (under (ro laws) ((wire Λ T N C loads F).ideal N C)) (keeps (Tools.Secret.dist Λ))
variable (b : Bool) (y : St Λ T N C loads F)
theorem single_pass (x : Call Λ F) : single T N C loads F (.inl (.inl x)) (s, (b, y), t) =
    (lawWith (ro laws) ((wire Λ T N C loads F).answer x y) t).map fun r => (r.1.1, s, (b, r.1.2), r.2) := by
  refine (keeps_left ..).trans ((PMF.map_comp ..).trans ((congrArg _ (lawWith_map ..)).trans (PMF.map_comp ..)))
theorem single_left (z) : lawWith (single T N C loads F) (outside Λ F (.inl z)) (s, (b, y), t) =
    (ro laws (.inl z) t).map fun r => (r.1, s, (b, y), r.2) := by
  have one (x : Call Λ F) (f : Public.Ans z → x.Ans) (e : (wire Λ T N C loads F).answer x y = .ask (.inl z) fun r => .ret (f r, y)) :
      single T N C loads F (.inl (.inl x)) (s, (b, y), t) = (ro laws (.inl z) t).map fun r => (f r.1, s, (b, y), r.2) := by
    rw [single_pass, e]; exact (PMF.map_bind ..).trans (congrArg _ (funext fun _ => PMF.pure_map ..))
  obtain ⟨⟨a, g, l⟩, w⟩ := y
  rcases z with z | z <;> refine (lawWith_call ..).trans ?_
  · exact one (.inr (.inl z)) id rfl
  · exact one (.inr (.inr (.inl z))) id rfl
theorem single_right (z u) : lawWith (single T N C loads F) (outside Λ F (.inr z)) (s, u) =
    (ro (Tools.Secret.dist Λ) z s).map fun r => (r.1, r.2, u) := (lawWith_call ..).trans (keeps_right ..)
theorem tabs_apart (e : o ≠ some n) (m : n ∈ D) (a : Bool × St Λ T N C loads F) (z t u) (l : Under n z)
    (h : u.2.1 = a ∧ Tabs o D t u.1 u.2.2) : Match (fun _ => True) (fun t u => u.2.1 = a ∧ Tabs o D t u.1 u.2.2)
      (ro laws z t) (lawWith (single T N C loads F) (outside Λ F z) u) := by
  obtain ⟨s, ⟨b, y⟩, t'⟩ := u; obtain ⟨rfl, h⟩ := h
  rw [← PMF.map_id (ro laws z t)]
  rcases z with z | z
  · rw [single_left]; exact coupled_map (h.left z) fun _ _ r => ⟨r.1, trivial, rfl, r.2.2⟩
  · obtain rfl : nameOf z = n := l
    rw [single_right]; exact coupled_map (h.right z e m) fun _ _ r => ⟨r.1, trivial, rfl, r.2.2⟩
end Graupel.Keygen.Links.Joins.Many
