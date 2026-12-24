import Refine.Nunatak.Statement.JoinedLate
import Refine.Nunatak.Proof.JoinedBound.All
import Nunatak.Whole.Late.Main
/-! # The bounds by instances -/
noncomputable section
namespace Refine.Nunatak.Joined.Bound
open Common _root_.Nunatak _root_.Nunatak.Protocol
open _root_.Nunatak.Engine.Labels (kmac)
open _root_.Nunatak.Engine.Keygen.Bind (byFunction)
open Refine.Nunatak.Keygen (kem field expandA)
open Refine.Nunatak.Keygen.Game (padLength padName linkMac)
open Refine.Nunatak.Engine.Exchange (padLen crateCode)

theorem secureLate : SecureLate := by
  intro W h g B C D e e' c keys J A n₀ n d r m b o P ⟨a₁, a₂, a₃, a₄, a₅⟩ ks short makes hP
  letI := EarlyRule.specified
  obtain ⟨n₁, n₂, n₃, n₄, n₅⟩ := counted B c D.O.mac A n₀ n d r m b o makes
  have f : etaMac.forgery = 1 / q ^ 9 + 24 / 2 ^ 256 := by
    show _ + ((24 : ℕ) : ℝ) / (Fintype.card GF : ℝ) = _
    rw [card_GF]; norm_num
  have u := Nunatak.Whole.Late.atKmac' H expandA field (kem B) gfField etaMac e e' padLen padLength (crateCode h)
    (Keygen.Game.code g) (padName B) (linkMac B) coefficients c (byFunction (Keygen.Bound.digest B keys)) (toBound c D.O.mac A)
    J n₀ n d r (2 * b) o (64 * m) P (Whole.budget m b o) (fun _ _ => .pure _ 1) n₁ n₂ n₃ n₄ n₅ hP
  have x (strong) := carried W h g B C D e e' kmac _ c keys J strong A
    ⟨a₃, expands_design a₁ a₄ coefficients fun _ => rfl, a₂, a₅⟩ ks short
  have y (strong) : model c keys (kmacJoint B) g (fun _ => Nunatak.Engine.Keygen.Bind.Unbound c) (forging D c e e' h strong A) ≤
      model c keys (kmacJoint B) g (fun _ => Nunatak.Engine.Keygen.Bind.Collides) (forging D c e e' h strong A) + n ^ 2 / 2 ^ 255 :=
    Nunatak.Engine.Keygen.bindBinds field (kem B) _ padLength _ _ _ _ expandA c _ _ _ n
      ((Nunatak.Whole.Bound.outside_calls c expandA e e' D.Fw H (crateCode h) strong _ (fun _ _ => rfl) (fun _ _ _ _ => rfl)
        (fun _ _ => rfl) n₁.2).of_le (by rintro (_ | _ | _ | _ | _ | _ | _) h <;> exact h))
  have z (strong) : model c keys (kmacJoint B) g (fun _ => Nunatak.Engine.Keygen.Bind.Collides) (forging D c e e' h strong A) +
      n ^ 2 / 2 ^ 255 ≤ binding c keys (kmacJoint B) g n (forging D c e e' h strong A) := add_le_add_left (collides_le c _ g ks _) _
  have fixed : byFunction (Keygen.Bound.digest B keys) ≠ Nunatak.Engine.Keygen.Bind.byOracle (G := field) :=
    fun x => nomatch congrFun (congrFun x (.refl _)) default
  simp only [Nunatak.Whole.Bound.binding, if_neg fixed] at u
  rw [f, ← a₂] at u
  have two (s k t : ℝ) : s + (k + t) + t = s + (k + 2 * t) := by ring
  exact ⟨(x false).trans (add_le_add_left ((add_le_add (u.1.trans (add_le_add le_rfl (add_le_add le_rfl (z false))))
      ((y false).trans (z false))).trans_eq (two _ _ _)) _),
    (x true).trans (add_le_add_left ((add_le_add (u.2.trans (add_le_add le_rfl (add_le_add le_rfl (z true))))
      ((y true).trans (z true))).trans_eq (two _ _ _)) _)⟩

end Refine.Nunatak.Joined.Bound
