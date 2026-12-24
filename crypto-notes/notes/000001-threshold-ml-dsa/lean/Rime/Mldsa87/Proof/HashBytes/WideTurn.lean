import Rime.Mldsa87.Proof.HashBytes.WidePlan
noncomputable section
namespace Rime.Mldsa87.Wide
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
section
variable {G : Setting} {T : Signer G} (C : Whole.Coding T) (y : Bytes) (t : Bytes → Option (B C.L))
theorem going_typed (k : B C.L → Prog (Whole.Ask C) Whole.Ask.Reply (Forgery G)) :
    going (Whole.toTyped C true) (.ask (.hash (.o y)) k) () t = .ask (.ora (C.sort y)) fun a =>
      (t y).elim (.draw (unif (B C.L)) fun r => going (Whole.toTyped C true) (k (C.fill _ a r)) ()
        (@update Bytes (fun _ => Option (B C.L)) (fun a b => propDecidable (a = b)) t y (some r)))
        fun r => going (Whole.toTyped C true) (k (C.fill _ a r)) () t :=
  congrArg (Prog.ask _) (funext fun _ => keeps_bind (V := fun _ : Bytes => B C.L) _ y t _ Prod.fst)
theorem going_wide (ok) (h : Plain (T := T) (.ora (C.sort y)))
    (k : B C.L → Prog (Ask (Bare C)) (Ask.Reply Whole.Ask.Reply) (Forgery G)) :
    going (toWide C true) (.ask (.send (.hash (.o y)) ok) k) () t = .ask (.send (.ora (C.sort y)) h) fun a =>
      (t y).elim (.draw (unif (B C.L)) fun r => going (toWide C true) (k (C.fill _ a r)) ()
        (@update Bytes (fun _ => Option (B C.L)) (fun a b => propDecidable (a = b)) t y (some r)))
        fun r => going (toWide C true) (k (C.fill _ a r)) () t :=
  congrArg (Prog.ask _) (funext fun _ => keeps_bind (V := fun _ : Bytes => B C.L) _ y t _ Prod.fst)
theorem plain_sort : Plain (T := T) (.ora (C.sort y)) := fun _ e => by
  unfold Whole.Coding.sort at e; split_ifs at e with h _
  · have := h.choose_spec.1; injection e with e; rw [e] at this; exact this
  all_goals cases e
end
theorem commutes : Commutes := by
  intro G T C whole A
  funext i
  suffices h : ∀ (p : Prog (Ask (Bare C)) (Ask.Reply Whole.Ask.Reply) (Forgery G)) t (u : Spot → Option Full), going (Whole.toTyped C whole)
      (going (narrow (Party G → Option G.W.identity.VK) Whole.Ask.Reply _ (Bare C) (.hash <| .a ·) fun _ A => A) p () u) () t =
      going (toMat T) (going (toWide C whole) p () t) () u from h (A i) _ _
  intro p t u
  induction p generalizing u t with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b t u)
  | ask x k ih =>
    rcases x with p | ⟨(y | rho) | ⟨x, h⟩, ok⟩
    · refine (congrArg (going (Whole.toTyped C whole) · () t) (going_x p k u)).trans
        (Eq.trans ?_ (going_x p (fun a => going (toWide C whole) (k a) () t) u).symm)
      refine congrArg (Prog.ask _) (funext fun a => ?_)
      cases u p with
      | some s => exact ih _ t u
      | none => exact congrArg (Prog.draw _) (funext fun s => ih _ t _)
    · cases whole with
      | false => exact congrArg (Prog.ask _) (funext fun a => ih _ t u)
      | true =>
        refine (going_typed C y t fun r => going (narrow (Party G → Option G.W.identity.VK) Whole.Ask.Reply _ (Bare C) (.hash <| .a ·)
          fun _ A => A) (k r) () u).trans (Eq.trans ?_ (congrArg (going (toMat T) · () u) (going_wide C y t ok (plain_sort C y) k)).symm)
        refine congrArg (Prog.ask _) (funext fun a => ?_)
        cases t y with
        | some r => exact ih _ t u
        | none => exact congrArg (Prog.draw _) (funext fun r => ih _ _ u)
    · exact (ok rho rfl).elim
    · exact congrArg (Prog.ask _) (funext fun a => ih _ t u)
end Rime.Mldsa87.Wide
