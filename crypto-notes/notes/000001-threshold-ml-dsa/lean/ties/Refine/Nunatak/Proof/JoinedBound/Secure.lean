import Refine.Nunatak.Proof.JoinedBound.Count
import Refine.Nunatak.Proof.JoinedBound.Clash
import Refine.Nunatak.Proof.JoinedKmac.Top
import Nunatak.Whole.Bound.Main
/-! # The bounds from key generation on, over the design's links -/
noncomputable section
namespace Refine.Nunatak.Joined.Bound
open Common _root_.Nunatak _root_.Nunatak.Protocol
open _root_.Nunatak.Engine.Labels (kmac)
open _root_.Nunatak.Engine.Keygen.Bind (byFunction)
open Refine.Nunatak.Keygen (kem field expandA)
open Refine.Nunatak.Keygen.Game (padLength padName linkMac)
open Refine.Nunatak.Engine.Exchange (padLen crateCode)

theorem secure_of (a : Carried) : Secure := by
  intro W h g B C D e e' c keys J A n₀ n d r m b o P ⟨a₁, a₂, a₃, a₄, a₅⟩ ks short makes hP
  letI := EarlyRule.specified
  obtain ⟨n₁, n₂, n₃, n₄, n₅⟩ := counted B c D.O.mac A n₀ n d r m b o makes
  have f : etaMac.forgery = 1 / q ^ 9 + 24 / 2 ^ 256 := by
    show _ + ((24 : ℕ) : ℝ) / (Fintype.card GF : ℝ) = _
    rw [card_GF]; norm_num
  have u := Nunatak.Whole.Bound.atKmac' H expandA field (kem B) gfField etaMac e e' padLen padLength (crateCode h)
    (Keygen.Game.code g) (padName B) (linkMac B) coefficients c (byFunction (Keygen.Bound.digest B keys)) (toBound c D.O.mac A)
    J n₀ n d r (2 * b) o (64 * m) P (Whole.budget m b o) (fun _ _ => .pure _ 1) n₁ n₂ n₃ n₄ n₅ hP
  have x (strong) := a W h g B C D e e' kmac _ c keys J strong A ⟨a₃, expands_design a₁ a₄ coefficients fun _ => rfl, a₂, a₅⟩ ks short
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
  have two (s t : ℝ) : s + t + t = s + 2 * t := by ring
  exact ⟨(x false).trans (add_le_add_left ((add_le_add (u.1.trans (add_le_add le_rfl (z false))) ((y false).trans (z false))).trans_eq (two _ _)) _),
    (x true).trans (add_le_add_left ((add_le_add (u.2.trans (add_le_add le_rfl (z true))) ((y true).trans (z true))).trans_eq (two _ _)) _)⟩
theorem securePrf_of (s : Secure) (l : Linked) : SecurePrf := by
  intro W h g B C D e e' c keys J A n₀ n d r m b o P T K ks short makes t hP
  letI := EarlyRule.specified
  have x := s W h g B C D e e' c keys J A n₀ n d r m b o P K ks short makes hP
  have y := ((l h g B D (kmacJoint B) e e' c keys J A n₀ n d r m b o ks makes).2 T t).1
  have one (k) : terms (kmacJoint B) c g (d + 2) (r + 301 * d) (forgedPair D c keys (kmacJoint B) e e' h g k A) ≤
      oneKey c g d r (forgedPair D c keys (kmacJoint B) e e' h g k A) :=
    Nunatak.Whole.Bytes.Kmac.loss_le coefficients (Keygen.Game.code g) (padName B) (linkMac B) c expandA kmac _ _
      (Prog.Calls.of_le (by rintro (_ | _ | _ | _ | _ | _) h <;> exact h)
        ((Nunatak.Whole.Bytes.others_starts c (Keygen.Game.code g) (padName B) (linkMac B) (kmacJoint B) expandA 0 _ []).mono
          (by simp)).map)
  replace y := y.trans (add_le_add (Finset.sum_le_sum fun k _ => add_le_add (add_le_add (add_le_add (one k) le_rfl) le_rfl) le_rfl) le_rfl)
  exact ⟨x.1.trans (add_le_add le_rfl y), x.2.trans (add_le_add le_rfl y)⟩

end Refine.Nunatak.Joined.Bound
