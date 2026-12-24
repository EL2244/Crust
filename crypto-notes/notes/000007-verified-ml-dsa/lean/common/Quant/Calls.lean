import Quant.CallsDef
import Quant.Count.Laws
/-! Laws for families that use a table. -/
namespace MlDsa.Quant
open Skel Skel.Q Skel.Dist
open Cover (Rets)
variable {X Y Q A Q' A' α β τ J V : Type} [DecidableEq J] {R : Reg X Y} {k m n : Nat}

theorem Calls.set {F : (J → V) → QP R Q A α} (h : Calls k F) (c : J) (s : V) : Calls k fun T => F (setAt T c s) := by
  induction h with
  | ret x => exact .ret x
  | ask q _ ih => exact .ask q ih
  | coin d _ ih => exact .coin d ih
  | meas I _ ih => exact .meas I ih
  | qry u _ ih => exact .qry u ih
  | more _ h ih => exact .more ih h
  | read c' h ih =>
    by_cases e : c' = c
    · subst e; exact .more (h s) (Nat.le_succ _)
    · exact .read c' fun s' => by simpa only [setAt_comm _ e] using ih s'
  | call a σ h _ ih =>
    exact .call a (fun s' b => σ (if a b = c then s else s') b)
      (fun s' b => ⟨(h _ b).1, by rw [(h _ b).1]; exact (h _ b).2⟩) ih
theorem Calls.const (P : QP R Q A α) : Calls k fun _ : J → V => P := by
  induction P with
  | ret x => exact .ret x
  | ask q f ih => exact .ask q ih
  | coin d f ih => exact .coin d fun b _ => ih b
  | meas I f ih => exact .meas I ih
  | qry u f ih => exact .qry u ih
/-- Results meet p. -/
def RetsQ (p : α → Prop) : QP R Q A α → Prop
  | .ret x => p x
  | .ask _ k => ∀ a, RetsQ p (k a)
  | .coin d k => ∀ b, d.Supp b → RetsQ p (k b)
  | .meas _ k => ∀ o, RetsQ p (k o)
  | .qry _ k => RetsQ p k
theorem retsQ_of {p : α → Prop} {P : Prog Q A α} (h : Rets p P) : RetsQ p (QP.ofProg P : QP R Q A α) := by
  induction P with
  | ret x => exact h
  | ask q f ih => exact fun a => ih a (h a)
  | coin d f ih => exact fun b hb => ih b (h b hb)
theorem retsQ_true (P : QP R Q A α) : RetsQ (fun _ => True) P := by
  induction P with
  | ret x => trivial
  | ask q f ih => exact ih
  | coin d f ih => exact fun b _ => ih b
  | meas I f ih => exact ih
  | qry u f ih => exact ih
variable [Inhabited V]
theorem Calls.bindK {p : α → Prop} {P : (J → V) → QP R Q A α} {K : (J → V) → α → QP R Q A β} (h : Calls m P) (hp : ∀ T, RetsQ p (P T))
    (hK : ∀ a, p a → Calls n (K · a)) : Calls (m + n) fun T => (P T).bind (K T) := by
  induction h generalizing K with
  | ret x => exact .more (hK x (hp default)) (by omega)
  | ask q _ ih => exact .ask q fun a => ih a (fun T => hp T a) hK
  | coin d _ ih => exact .coin d fun b hb => ih b hb (fun T => hp T b hb) hK
  | meas I _ ih => exact .meas I fun o => ih o (fun T => hp T o) hK
  | qry u _ ih => exact .qry u (ih hp hK)
  | more _ h ih => exact .more (ih hp hK) (by omega)
  | read c _ ih => exact .more (.read c fun s => ih s (fun _ => hp _) fun a ha => (hK a ha).set c s) (by omega)
  | call a σ h _ ih => exact .more (.call a σ h (ih (fun T => hp T ()) hK)) (by omega)
theorem Calls.bind {P : (J → V) → QP R Q A α} {K : (J → V) → α → QP R Q A β} (h : Calls m P) (hK : ∀ a, Calls n (K · a)) :
    Calls (m + n) fun T => (P T).bind (K T) := h.bindK (fun _ => retsQ_true _) fun a _ => hK a
theorem Calls.via {P : (J → V) → QP R Q A α} (h : Calls n P) {c : Q → Nat} (hb : ∀ T, (P T).Budget c 0 m)
    {f : (J → V) → τ → Q → Prog Q' A' (A × τ)} (u : τ → Table X Y) (hf : ∀ t q, Calls (c q) fun T => (QP.ofProg (f T t q) : QP R ..)) (t : τ) :
    Calls (n + m) fun T => (P T).via (f T) u t := by
  induction h generalizing m t f with
  | ret x => exact .ret (x, t)
  | @ask n q g _ ih =>
    have cq : c q ≤ m := (hb default).1
    exact .more ((hf t q).bind fun r => ih r.1 (fun T => (hb T).2 r.1) hf r.2) (by omega)
  | coin d _ ih => exact .coin d fun b x => ih b x (fun T => hb T b x) hf t
  | meas I _ ih => exact .meas I fun o => ih o (fun T => hb T o) hf t
  | qry v _ ih => exact .qry (v ++ u t) (ih (fun T => (hb T).2) hf t)
  | more _ h ih => exact .more (ih hb hf t) (by omega)
  | read c' _ ih =>
    exact .more (.read c' fun s => ih s (fun _ => hb _) (f := fun T => f (setAt T c' s)) (fun t q => (hf t q).set c' s) t) (by omega)
  | call a σ h _ ih => exact .more (.call a σ h (ih (fun T => hb T ()) hf t)) (by omega)

end MlDsa.Quant
