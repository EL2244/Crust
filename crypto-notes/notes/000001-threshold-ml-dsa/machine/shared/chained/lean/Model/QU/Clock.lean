import Model.QT.Sim
import Model.QT.One
import Model.SC.Final
namespace E2E.QT
open MM Fields Classical Skel Skel.Q Skel.Prog E2E.RO E2E.RO.Open E2E.QM E2E.SK E2E.SC
variable {K : Kem1} {R : HReg}

def liftT {α : Type} : Prog Bytes Y α → Prog (CCmd K) (RAns K) α
  | .ret x => .ret x
  | .ask x k => .ask (.base (.hash x)) fun a => match a with | .y y => liftT (k y) | _ => Prog.fail
  | .coin d k => .coin d fun b => liftT (k b)
abbrev QCAdv (R : HReg) (K : Kem1) (α : Type) := Env → QP R (CCmd K) (RAns K) α
noncomputable def QCAdv.den {α : Type} (A : QCAdv R K α) : CAdv K α := fun E => (A E).den liftT
noncomputable def timedQ (C : Clock) {α : Type} (A : QCAdv R K α) : QRAdv R K (α × CSt) := fun E => (A E).via (clk C) (fun _ => []) {}
def drop2Q {α β : Type} (B : QRAdv R K (α × β)) : QRAdv R K α := fun E => (B E).map (·.1)

theorem isLift_T {α : Type} : IsLift (α := α) (fun x => (CCmd.base (.hash x) : CCmd K)) prjR liftT :=
  ⟨fun _ => rfl, fun x k => by rw [liftT]; exact congrArg (Prog.ask _) (funext fun a => by cases a <;> rfl), fun _ _ _ => rfl⟩
theorem timed_den (C : Clock) {α : Type} (A : QCAdv R K α) : timed C A.den = (timedQ C A).den := funext fun E =>
  den_via isLift_T isLift_R ⟨some, fun _ => rfl, fun _ => rfl⟩ (A E)
theorem drop2_den {α β : Type} (B : QRAdv R K (α × β)) : drop2 B.den = (drop2Q B).den := funext fun E => (den_map _ _ _).symm
theorem clk_bud (C : Clock) (f : RCmd K → Nat) (ht : ∀ p hd nm a b sd, f (.task p hd nm a sd) = f (.task p hd nm b sd))
    (hd : ∀ (q : RCmd K) h, q.target = some h → f (.drop h) ≤ f q) (c : CSt) (q : CCmd K) : Budget f (clk C c q) (CCmd.cost f q) := by
  have b := budget_timed C f ht hd (.ask q .ret) _ c ⟨Nat.le_refl _, fun _ => trivial⟩
  have e : ∀ {T : Prog (RCmd K) (RAns K) (RAns K × CSt)} {g : RAns K × CSt → Prog (RCmd K) (RAns K) (RAns K × CSt)} {n},
      Budget f (T.bind g) n → Budget f T n := fun {T g n} h => by
    induction T generalizing n with
    | ret x => trivial
    | ask q k ih => exact ⟨h.1, fun a => ih a (h.2 a)⟩
    | coin d k ih => exact fun b hb => ih b (h b hb)
  exact e b
end E2E.QT
