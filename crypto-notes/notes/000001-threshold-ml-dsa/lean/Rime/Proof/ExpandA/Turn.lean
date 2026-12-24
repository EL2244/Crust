import Rime.Proof.ExpandA.Plan
noncomputable section
namespace Rime.Wide
open Classical Function Shared.Games Common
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
theorem commutes : Commutes := by
  intro G T C A
  funext i
  suffices h : ∀ (p : Prog (Ask (Bare C)) (Ask.Reply Whole.Ask.Reply) (Forgery G)) t (u : Spot → Option Full) e, going (Whole.toTyped C false)
      (going (narrow (Party G → Option G.W.identity.VK) Whole.Ask.Reply _ (Bare C) (.hash <| .a ·) fun _ A => A) p () u) () t =
      going (toMat T) (going (toWide C) p () e) () u from h (A i) _ _ _
  intro p t u e
  induction p generalizing u with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b u)
  | ask x k ih =>
    rcases x with p | ⟨(y | rho) | ⟨x, h⟩, ok⟩
    · refine (congrArg (going (Whole.toTyped C false) · () t) (going_x p k u)).trans
        (Eq.trans ?_ (going_x p (fun a => going (toWide C) (k a) () e) u).symm)
      refine congrArg (Prog.ask _) (funext fun a => ?_)
      cases u p with
      | some s => exact ih _ u
      | none => exact congrArg (Prog.draw _) (funext fun s => ih _ _)
    · exact congrArg (Prog.ask _) (funext fun a => ih _ u)
    · exact (ok rho rfl).elim
    · exact congrArg (Prog.ask _) (funext fun a => ih _ u)
end Rime.Wide
