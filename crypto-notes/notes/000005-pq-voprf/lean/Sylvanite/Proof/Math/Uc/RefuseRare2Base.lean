import Sylvanite.Proof.Math.Uc.RefuseBase
import Sylvanite.Proof.Math.Uc.RareBase
/-! The ghost with its table inside, one operation at a time. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite
open Sylvanite.Comp hiding pure

theorem Comp.Cost.bind_leaves {Q : Type} {R : Q → Type} {α β : Type} {w : Q → ℕ} {p : α → Prop}
    {c : Comp Q R α} {k : α → Comp Q R β} {n m : ℕ} (hc : c.Cost w n) (hp : Leaves p c)
    (hk : ∀ a, p a → (k a).Cost w m) : (c >>= k).Cost w (n + m) := by
  induction hc with
  | pure a n => cases hp with | pure h => exact (hk a h).mono (Nat.le_add_left ..)
  | query q f n _ ih => cases hp with
    | query h => rw [add_assoc]; exact .query _ _ _ fun r => ih r (h r)
  | sample μ f n _ ih => cases hp with | sample h => exact .sample _ _ _ fun r => ih r (h r)

theorem Comp.Cost.mapM {Q : Type} {R : Q → Type} {α β : Type} {w : Q → ℕ} {f : α → Comp Q R β} {m : ℕ}
    (hf : ∀ a, (f a).Cost w m) (l : List α) : (l.mapM f).Cost w (l.length * m) := by
  induction l with
  | nil => exact .pure ..
  | cons a l ih =>
    rw [List.mapM_cons]
    exact ((hf a).bind fun _ => ih.bind fun _ => .pure _ 0).mono (by simp [add_mul, add_comm])

namespace Final.Uc
open Model
variable {Q A O F Leak β γ : Type} [DecidableEq Q] [Field F] [DecidableEq F]
  [Fintype A] [Nonempty A] [Fintype O] [Nonempty O]
  {S : Scheme Q (fun _ => A) Leak} {C : S.ClientSim} {P : Shape S C O F} (U : Aux P) (bytes : O → Bytes)

abbrev Tab (Q O F : Type) := Log (Name Q F) fun _ => O

variable (P) in
/-- Named outputs come from the table. -/
noncomputable def inn (c : RProg Q (Name Q F) A β) (t : Tab Q O F) : Comp Q (fun _ => A) (β × Tab Q O F) :=
  (c.subst (RQ.semB P.split)).sim (keepL (ro (unif fun _ => O))) t

@[simp] theorem inn_pure (a : β) (t) : inn P (.pure a) t = .pure (a, t) := rfl
@[simp] theorem inn_bind (c : RProg Q (Name Q F) A β) (f : β → RProg Q (Name Q F) A γ) (t) :
    inn P (c >>= f) t = inn P c t >>= fun o => inn P (f o.1) o.2 := by simp [inn]
@[simp] theorem inn_map (c : RProg Q (Name Q F) A β) (f : β → γ) (t) :
    inn P (f <$> c) t = (fun o => (f o.1, o.2)) <$> inn P c t := by simp [inn]
@[simp] theorem inn_coin (p : PMF β) (t) : inn P (coin p) t = (·, t) <$> coin p := rfl
@[simp] theorem inn_gplain (c : Comp Q (fun _ => A) β) (t) : inn P (gplain c) t = (·, t) <$> c := by
  induction c with
  | pure a => rfl
  | query q k ih => exact congrArg (Comp.query q) (funext ih)
  | sample p k ih => exact congrArg (Comp.sample p) (funext ih)
@[simp] theorem inn_plain (q : Q) (t) : inn P (ask (RQ.plain q)) t = (·, t) <$> ask q := rfl
theorem cost_inn_named (w : Q → ℕ) (q : Q) (n t) : (inn P (ask (RQ.named q n)) t).Cost w (w q) :=
  (Cost.ask q).bind (m := 0) fun _ => (Cost.coin ..).map _

/-- One query of the bookkeeper. -/
noncomputable def gi (q : ((Rom Q A).E ⊕ Q) ⊕ Op Q F) (s : Ghost C F × Tab Q O F) : Comp Q (fun _ => A)
    (SumR (SumR (Rom Q A).RE fun _ => A) (Op.Ans A O Leak) q × Ghost C F × Tab Q O F) :=
  (fun o => (o.1.1, o.1.2, o.2)) <$> inn P (ghostStep U bytes q s.1) s.2

theorem inn_sim (c : BProg Q A O F Leak β) (g t) : inn P (c.sim (ghostStep U bytes) g) t =
    (fun o => ((o.1, o.2.1), o.2.2)) <$> c.sim (gi U bytes) (g, t) := by
  induction c generalizing g t with
  | pure a => rfl
  | query q k ih => simp [gi, ih, map_def]
  | sample p k ih => exact congrArg (Comp.sample p) (funext fun b => ih b g t)

variable {free : Q → Prop} (lim : ℕ∞) (n m : ℕ) {α : Type} (Z : Env (Rom Q A) free Leak α)

theorem inside_eq : inside U bytes lim n m Z =
    (fun o => (o.1, o.2.1)) <$> (books P bytes lim n m Z).sim (gi U bytes) ({}, []) := by
  rw [inside, g2, ← inn, inn_sim, Functor.map_map]

end Final.Uc
end Sylvanite
