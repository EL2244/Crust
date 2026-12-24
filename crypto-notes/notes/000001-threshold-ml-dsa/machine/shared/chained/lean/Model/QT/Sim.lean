import Model.QT.Defs
import Model.QM.Five
namespace E2E.QT
open MM Fields Classical Skel Skel.Q Skel.Dist Skel.Prog E2E.RO E2E.RO.Open E2E.QM
variable {K : Kem1} {R : HReg}

section laws
variable {Q A Q' A' α β τ : Type}
theorem fail_eq (f g : Empty → Prog Q A α) : Prog.coin Dist.zero f = Prog.coin Dist.zero g :=
  congrArg _ (funext fun b => b.elim)
def PEq (T T' : Prog Q A α) : Prop := ∀ (σ : Type) (st : Step σ Q A) (s : σ) (g : α × σ → Rat), (T.run st s).E g = (T'.run st s).E g
theorem PEq.bind {T T' : Prog Q A α} (h : PEq T T') (f : α → Prog Q A β) : PEq (T.bind f) (T'.bind f) := fun σ st s g => by
  rw [E_run_bind, E_run_bind]; exact h σ st s _
theorem PEq.via {T T' : Prog Q A α} (h : PEq T T') (i : τ → Q → Prog Q' A' (A × τ)) (t : τ) : PEq (T.via i t) (T'.via i t) :=
  fun σ st s g =>
  (E_run_via i st T t s fun r => g ((r.1, r.2.1), r.2.2)).trans
    ((h _ _ _ _).trans (E_run_via i st T' t s fun r => g ((r.1, r.2.1), r.2.2)).symm)
theorem PEq.out {T T' : Prog Q A α} (h : PEq T T') (S : Sys Q A) (g : α → Rat) : (T.out S).E g = (T'.out S).E g := by
  simp only [Prog.out, E_map, E_bind]
  exact E_congr _ fun s => h _ _ s _
theorem den_map (lift : Prog Bytes Y (Bytes → Y) → Prog Q A (Bytes → Y)) (T : QP R Q A α) (f : α → β) :
    (T.map f).den lift = (T.den lift).map f := QP.den_bind_ofProg lift T fun x => .ret (f x)
def liftG (inj : Bytes → Q) (prj : A → Option Y) : Prog Bytes Y α → Prog Q A α
  | .ret x => .ret x
  | .ask x k => .ask (inj x) fun a => (prj a).elim Prog.fail fun y => liftG inj prj (k y)
  | .coin d k => .coin d fun b => liftG inj prj (k b)
theorem isLift_G (inj : Bytes → Q) (prj : A → Option Y) : IsLift (α := α) inj prj (liftG inj prj) :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
end laws

theorem play_congr (U : Setup) (cap : Caps) (named : Bool) {α : Type} {A A' : Adv α} (h : ∀ E, PEq (A E) (A' E))
    (fin : Env → α → World → Prog VQ VA Bool) (S : Sys EngQ RunOut) : play U cap named A fin S = play U cap named A' fin S :=
  E_congr _ fun E => (((h E).via _ _).bind _).out _ _

def prjR : RAns K → Option Y | .y y => some y | _ => none
def prjB : BA K → Option Y | .y y => some y | _ => none
theorem isLift_R {α : Type} : IsLift (α := α) (RCmd.hash : Bytes → RCmd K) prjR liftR :=
  ⟨fun _ => rfl, fun x k => by rw [liftR]; exact congrArg (Prog.ask _) (funext fun a => by cases a <;> rfl), fun _ _ _ => rfl⟩
section
variable (U : Setup) (cap : Caps) (c : Caps2) (named : Bool)
theorem rctrl_passes (E : Env) (s : RWorld K) : Passes RCmd.hash prjR BQ.hash prjB (rctrl U cap E c.np named) s :=
  ⟨fun a => (prjB a).map .y, fun a => by cases a <;> rfl, fun x =>
    congrArg (Prog.ask (BQ.hash x)) (funext fun a => by cases a <;> first | rfl | exact fail_eq _ _)⟩
end

section
variable {α β : Type}
theorem once_born (g : Bytes → Y) {T : QP R (RCmd K) (RAns K) α} {l : List Drawn} (h : OnceQ l T) (v : R.V) : Once l (T.born g v) := by
  induction T generalizing l v with
  | ret x => trivial
  | ask q k ih => exact ⟨h.1, h.2.1, fun a => ih a (h.2.2 a) v⟩
  | coin d k ih => exact fun b => ih b (h b) v
  | meas I k ih => exact fun o => ih o (h o) _
  | qry u k ih => exact ih h _
theorem once_lift (P : Prog Bytes Y β) {f : β → Prog (RCmd K) (RAns K) α} {l : List Drawn} (h : ∀ x, Once l (f x)) :
    Once l ((liftR P).bind f) := by
  induction P with
  | ret x => exact h x
  | ask x k ih =>
    rw [liftR]
    refine ⟨fun _ => nofun, fun _ => nofun, fun a => ?_⟩
    cases a with
    | y y => exact ih y
    | _ => exact fun b => b.elim
  | coin d k ih => exact fun b => ih b
theorem nohit_den {A : QRAdv R K α} (h : NoHitQ A) : NoHit A.den := fun E => once_lift _ fun g => once_born g (h E) _
end

end E2E.QT
