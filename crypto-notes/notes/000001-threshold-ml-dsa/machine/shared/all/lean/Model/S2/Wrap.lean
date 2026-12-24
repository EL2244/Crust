import Model.S2.Stmt
import Model.QT.Sim
namespace Skel.Q.QP2
open Skel Skel.Prog
variable {X Y X' Y' : Type} {R : Reg2 X Y X' Y'} {Q A Q' A' α β τ : Type}

def after : Prog Q A β → (β → QP2 R Q A α) → QP2 R Q A α
  | .ret x, k => k x
  | .ask q f, k => .ask q fun a => after (f a) k
  | .coin d f, k => .coin d fun b => after (f b) k
def via (impl : τ → Q → Prog Q' A' (A × τ)) : QP2 R Q A α → τ → QP2 R Q' A' (α × τ)
  | ret x, t => ret (x, t)
  | ask q k, t => after (impl t q) fun r => via impl (k r.1) r.2
  | coin d k, t => coin d fun b => via impl (k b) t
  | meas I k, t => meas I fun o => via impl (k o) t
  | qry u k, t => qry u (via impl k t)
  | qry' u k, t => qry' u (via impl k t)
def map (f : α → β) : QP2 R Q A α → QP2 R Q A β
  | ret x => ret (f x)
  | ask q k => ask q fun a => map f (k a)
  | coin d k => coin d fun b => map f (k b)
  | meas I k => meas I fun o => map f (k o)
  | qry u k => qry u (map f k)
  | qry' u k => qry' u (map f k)

theorem Budget.mono' {c : Q → Nat} {a b n m : Nat} {T : QP2 R Q A α} (h : T.Budget c a b n) (e : n ≤ m) : T.Budget c a b m := by
  induction T generalizing n m with
  | ret x => trivial
  | ask q k ih => exact ⟨Nat.le_trans h.1 e, fun x => ih x (h.2 x) (by omega)⟩
  | coin d k ih => exact fun x hx => ih x (h x hx) e
  | meas I k ih => exact fun o => ih o (h o) e
  | qry u k ih => exact ⟨Nat.le_trans h.1 e, ih h.2 (by omega)⟩
  | qry' u k ih => exact ⟨Nat.le_trans h.1 e, ih h.2 (by omega)⟩
theorem Budget.map {c : Q → Nat} {a b n : Nat} {T : QP2 R Q A α} (h : T.Budget c a b n) (f : α → β) : (T.map f).Budget c a b n := by
  induction T generalizing n with
  | ret x => trivial
  | ask q k ih => exact ⟨h.1, fun x => ih x (h.2 x)⟩
  | coin d k ih => exact fun x hx => ih x (h x hx)
  | meas I k ih => exact fun o => ih o (h o)
  | qry u k ih => exact ⟨h.1, ih h.2⟩
  | qry' u k ih => exact ⟨h.1, ih h.2⟩
theorem after_bud {c : Q → Nat} {a b : Nat} {p : β → Prop} {P : Prog Q A β} {k : β → QP2 R Q A α} {n m : Nat} (h : E2E.PG.BI c p P n)
    (hk : ∀ x, p x → (k x).Budget c a b m) : (after P k).Budget c a b (n + m) := by
  induction P generalizing n with
  | ret x => exact (hk x h).mono' (Nat.le_add_left _ _)
  | ask q f ih => have := h.1; exact ⟨by omega, fun x => (ih x (h.2 x)).mono' (by omega)⟩
  | coin d f ih => exact fun x hx => ih x (h x hx)
theorem Budget.viaI {I : τ → Prop} {c : Q → Nat} {c' : Q' → Nat} {a b : Nat} (impl : τ → Q → Prog Q' A' (A × τ))
    (hi : ∀ t q, I t → E2E.PG.BI c' (fun r => I r.2) (impl t q) (c q)) {T : QP2 R Q A α} {n : Nat} (h : T.Budget c a b n) (t : τ) (ht : I t) :
    (T.via impl t).Budget c' a b n := by
  induction T generalizing n t with
  | ret x => trivial
  | ask q k ih => have := h.1; exact (after_bud (hi t q ht) fun r hr => ih r.1 (h.2 r.1) r.2 hr).mono' (by omega)
  | coin d k ih => exact fun x hx => ih x (h x hx) t ht
  | meas J k ih => exact fun o => ih o (h o) t ht
  | qry u k ih => exact ⟨h.1, ih h.2 t ht⟩
  | qry' u k ih => exact ⟨h.1, ih h.2 t ht⟩
theorem bi_true {c : Q → Nat} {P : Prog Q A β} {n : Nat} (h : Prog.Budget c P n) : E2E.PG.BI c (fun _ => True) P n := by
  induction P generalizing n with
  | ret x => trivial
  | ask q f ih => exact ⟨h.1, fun x => ih x (h.2 x)⟩
  | coin d f ih => exact fun x hx => ih x (h x hx)
theorem bi_zero {p : β → Prop} {c : Q → Nat} {P : Prog Q A β} {n : Nat} (h : E2E.PG.BI c p P n) : E2E.PG.BI (fun _ => 0) p P 0 := by
  induction P generalizing n with
  | ret x => exact h
  | ask q f ih => exact ⟨Nat.le_refl _, fun x => ih x (h.2 x)⟩
  | coin d f ih => exact fun x hx => ih x (h x hx)

variable [DecidableEq X] [DecidableEq X']
theorem born_after (h : X → Y) (g : X' → Y') (P : Prog Q A β) (k : β → QP2 R Q A α) (v : R.snd.V) :
    ((after P k).fixFst h).born g v = P.bind fun x => ((k x).fixFst h).born g v := by
  induction P with
  | ret x => rfl
  | ask q f ih => simp only [after, fixFst, QP.born, Prog.bind, ih]
  | coin d f ih => simp only [after, fixFst, QP.born, Prog.bind, ih]
theorem born_via (h : X → Y) (g : X' → Y') (impl : τ → Q → Prog Q' A' (A × τ)) (T : QP2 R Q A α) (t : τ) (v : R.snd.V) :
    ((T.via impl t).fixFst h).born g v = ((T.fixFst h).born g v).via impl t := by
  induction T generalizing t v with
  | ret x => rfl
  | ask q k ih => simp only [via, born_after, fixFst, QP.born, Prog.via, ih]
  | coin d k ih => simp only [via, fixFst, QP.born, Prog.via, ih]
  | meas I k ih => simp only [via, fixFst, QP.born, Prog.via, ih]
  | qry u k ih => simp only [via, fixFst, QP.born, Prog.via, ih]
  | qry' u k ih => simp only [via, fixFst, QP.born, ih]
theorem born_map (h : X → Y) (g : X' → Y') (f : α → β) (T : QP2 R Q A α) (v : R.snd.V) :
    ((T.map f).fixFst h).born g v = ((T.fixFst h).born g v).map f := by
  induction T generalizing v with
  | ret x => rfl
  | ask q k ih => simp only [map, fixFst, QP.born, Prog.map, Prog.bind] ; exact congrArg _ (funext fun a => ih a v)
  | coin d k ih => simp only [map, fixFst, QP.born, Prog.map, Prog.bind]; exact congrArg _ (funext fun a => ih a v)
  | meas I k ih => simp only [map, fixFst, QP.born, Prog.map, Prog.bind]; exact congrArg _ (funext fun a => ih a _)
  | qry u k ih => simp only [map, fixFst, QP.born, Prog.map, Prog.bind]; exact congrArg _ (funext fun a => ih _)
  | qry' u k ih => simp only [map, fixFst, QP.born]; exact ih _

end Skel.Q.QP2
