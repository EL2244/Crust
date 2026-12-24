import Block.Engine.Proof.Party
import Moulin.Proof.Engine.FactsMapsQuad
noncomputable section
namespace MoulinBlock.Engine
export Moulin.Engine (Cong Cong.refl)
open Classical Finset
variable {G : Setup} {ι : Type} {u : O} (D : Scene G)

theorem quad_add (p : Fin 728) (w w' : Fin 1 → O) : D.quad p (w + w') = D.quad p w + D.quad p w' := by
  simp only [Scene.quad, Pi.add_apply, mul_add]
theorem quad_neg (p : Fin 728) (w : Fin 1 → O) : D.quad p (-w) = -D.quad p w := by
  simp only [Scene.quad, Pi.neg_apply, mul_neg]
theorem quad_mul (_ : In 1 u) (p : Fin 728) (w : Fin 1 → O) : D.quad p (u • w) = u * D.quad p w := by
  simp only [Scene.quad, Pi.smul_apply, smul_eq_mul]; ring
theorem quad_congr {N : ℕ} (p : Fin 728) {w w' : Fin 1 → O} (h : ∀ r, Cong N (w r) (w' r)) :
    Cong N (D.quad p w) (D.quad p w') := (Cong.refl _ _).mul (h 0)
theorem quad_sq (p : Fin 728) (sk : O) :
    Cong Q (D.quad p fun _ => sk * sk) (D.dot p (D.s.a · * sk) (D.s.a · * sk)) := by
  rw [show D.quad p (fun _ => sk * sk) = D.dot p (D.s.a · * sk) (D.s.a · * sk) by simp only [Scene.quad, Scene.dot]; ring]
  exact .refl _ _
theorem J_add (p : Fin 728) (sk sk' : O) (lk lk' : Fin 1 → O) :
    D.J (sk + sk') (lk + lk') p = D.J sk lk p + D.J sk' lk' p := by
  simp only [Scene.J, Scene.dot, quad_add]; ring
theorem J_mul (hu : In 1 u) (p : Fin 728) (sk : O) (lk : Fin 1 → O) : D.J (u * sk) (u • lk) p = u * D.J sk lk p := by
  simp only [Scene.J, Scene.dot, quad_mul D hu]; ring
theorem J_ph (p : Fin 728) (sk : O) {ph : Fin 656 → O}
    (h : ∀ k, k = (D.pair p).1 ∨ k = (D.pair p).2 → Cong Q (ph k) (D.ct k - D.s.a k * sk)) :
    Cong Q (D.dot p ph ph) (D.dot p D.ct D.ct + D.J sk (fun _ => -(sk * sk)) p) := by
  refine ((h _ (.inl rfl)).dot (h _ (.inr rfl))).trans ?_
  have e := ((Cong.refl Q (D.dot p D.ct D.ct - D.dot p D.ct (D.s.a · * sk) - D.dot p (D.s.a · * sk) D.ct)).add
    (quad_sq D p sk)).symm
  rw [Scene.J, show (fun _ : Fin 1 => -(sk * sk)) = -fun _ : Fin 1 => sk * sk from rfl, quad_neg]
  convert e using 1
  · simp only [Scene.dot]; ring
  · ring
theorem J0_add_J (p : Fin 728) (sk : O) {ph : Fin 656 → O}
    (h : ∀ k, k = (D.pair p).1 ∨ k = (D.pair p).2 → Cong Q (ph k) (D.ct k - D.s.a k * sk)) :
    Cong Q (D.J0 p + D.J sk (fun r => D.Ω r - sk * sk) p) (D.dot p ph ph) := by
  convert (J_ph D p sk h).symm using 1
  rw [show (fun r : Fin 1 => D.Ω r - sk * sk) = D.Ω + fun r : Fin 1 => -(sk * sk) from
    funext fun _ => sub_eq_add_neg _ _, Scene.J0, Scene.J, Scene.J, quad_add]
  ring
end MoulinBlock.Engine
