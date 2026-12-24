import Quantum.Proof.BaseServe
import Rime.Estimates.Proof.ExpandA.Game
noncomputable section
namespace Rime.Estimates.Wide
open Classical Function Common
variable {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type}
def going (L : Layer I R α I' R' α') (p : Prog Q R α) (s : L.σ) (t : (z : L.Z) → Option (L.V z)) : Prog Q' R' α' :=
  Prod.fst <$> (p.serve L.host s >>= fun r => L.last r.1 r.2).serve (keeps L.ν) t
theorem keeps_bind {Z β γ : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (z : Z) (T) (K : V z × _ → Prog Q R β) (f : β → γ) :
    f <$> (keeps ν (.inr z) T).bind K = (T z).elim (.draw (ν z) fun v => f <$> K (v, update T z (some v))) fun v => f <$> K (v, T) := by
  cases h : T z <;> simp only [keeps, h] <;> rfl
theorem going_x {ok : Q → Prop} {ask read} (p : Spot) (k) (u : Spot → Option Full) :
    going (narrow I R α ok ask read) (.ask (.x p) k) () u = .ask (ask p.1) fun A =>
      (u p).elim (.draw ((narrow I R α ok ask read).ν p) fun s : Full => going (narrow I R α ok ask read) (k (fill (ntt (read p.1 A p.2.1 p.2.2)) s.1)) ()
        (@update Spot (fun _ => Option Full) (fun a b => propDecidable (a = b)) u p (some s)))
        fun s => going (narrow I R α ok ask read) (k (fill (ntt (read p.1 A p.2.1 p.2.2)) s.1)) () u := by
  exact congrArg (Prog.ask _) (funext fun A => keeps_bind (V := fun _ : Spot => Full) _ p u _ Prod.fst)
end Rime.Estimates.Wide
