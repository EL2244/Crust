import Moulin.Proof.Engine.FactsCong
import MoulinUnaided.Carries.Statement.Party
noncomputable section
namespace Moulin.Engine
open Classical Finset
open MirroredPick (rep digit)
variable {G : Setup} (D : Scene G) (j : Party G)

theorem products_congrC {X X' : Fin 192 → O} {ps ps' : Fin 192 → Cell → Fp} (h : ∀ p ∈ D.pairs, X p = X' p)
    (h' : ∀ p c, D.L.Shown D.t p c → ps p c = ps' p c) (pr : Fin 3 → Fin 256 → ℤ) :
    D.productsC j (X, ps) pr = D.productsC j (X', ps') pr := by
  have e : D.digits j X = D.digits j X' := funext fun p => ite_congr rfl (fun hp => by rw [h p hp]) fun _ => rfl
  have e' : (fun p c => if D.L.Shown D.t p c then ps p c else 0) = fun p c => if D.L.Shown D.t p c then ps' p c else 0 :=
    funext₂ fun p c => ite_congr rfl (h' p c) fun _ => rfl
  unfold Scene.productsC
  dsimp only
  rw [e, e']
theorem term_congr {y y' : Fin 192 → O} {p : Fin 192} (h : Cong Q (y p) (y' p)) : D.term j y p = D.term j y' p :=
  ext_co fun i hi => by
    rw [Scene.term, Scene.term, co_onCo, co_onCo, if_pos hi, if_pos hi, rep, rep]
    exact congrArg (· - D.offset j) (((cong_iff _ _ _).1 (h.add (Cong.refl Q _)) i).add_right _)
end Moulin.Engine
