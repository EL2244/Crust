import OneOracle.CreditA
/-! Laws for algorithms that read on credit. -/
namespace Threshold.Moulin.OneOracle
open Skel Skel.Q Skel.Dist Classical Quant Quant.Cnt
open E2E (Sb)
variable {X Y Q A Q' A' α β γ τ : Type} {R : Reg X Y}

variable {g : Q → Nat} {g' : Q' → Nat} {m m₁ : α → Nat} {m' : β → Nat} {k n j : Nat}
theorem RW.set {F : Sb → QP R Q A α} (h : RW g m k F) (c : Key) (s : Str) : RW g m k fun sb => F (setAt sb c s) := by
  induction h with
  | ret x l => exact .ret x l
  | ask q _ ih => exact .ask q ih
  | coin d _ ih => exact .coin d ih
  | meas I _ ih => exact .meas I ih
  | qry u _ ih => exact .qry u ih
  | more _ l ih => exact .more ih l
  | read c' h ih =>
    by_cases e : c' = c
    · subst e; exact .more (h s) (Nat.le_succ _)
    · exact .read c' fun s' => by simpa only [set_set _ c c' s s' e] using ih s'
  | call a σ h _ ih =>
    exact .call a (fun s' b => σ (if a b = c then s else s') b)
      (fun s' b => ⟨(h _ b).1, by rw [(h _ b).1]; exact (h _ b).2⟩) ih
theorem RW.frame {F : Sb → QP R Q A α} (h : RW g m k F) (j : Nat) : RW g (fun a => m a + j) (k + j) F := by
  induction h with
  | ret x a => exact .ret x (Nat.add_le_add_right a j)
  | ask q _ ih => exact .ask q fun a => .more (ih a) (by omega)
  | coin d _ ih => exact .coin d ih
  | meas I _ ih => exact .meas I ih
  | qry u _ ih => exact .qry u ih
  | more _ l ih => exact .more ih (by omega)
  | read c _ ih => exact .more (.read c ih) (by omega)
  | call a σ h _ ih => exact .more (.call a σ h ih) (by omega)
theorem RW.bindP {P : Sb → Prog Q A α} {K : Sb → α → QP R Q A β} (h : RP g False m k P) (hK : ∀ a, RW g m' (m a) (K · a)) :
    RW g m' k fun sb => (QP.ofProg (P sb)).bind (K sb) := by
  induction h generalizing K with
  | ret x a => exact .more (hK x) a
  | ask q _ ih => exact .ask q fun a => ih a hK
  | coin d _ ih => exact .coin d fun b hb => ih b hb hK
  | more _ l ih => exact .more (ih hK) l
  | read c _ ih => exact .read c fun s => ih s fun a => (hK a).set c s
  | same a => exact a.elim
theorem RW.ofProg {P : Sb → Prog Q A α} (h : RP g False m k P) : RW g m k fun sb => (QP.ofProg (P sb) : QP R Q A α) := by
  induction h with
  | ret x a => exact .ret x a
  | ask q _ ih => exact .ask q ih
  | coin d _ ih => exact .coin d ih
  | more _ l ih => exact .more ih l
  | read c _ ih => exact .read c ih
  | same a => exact a.elim
theorem RW.bind {T : Sb → QP R Q A α} {K : Sb → α → QP R Q A β} (h : RW g m k T) (hK : ∀ a, RW g m' (m a) (K · a)) :
    RW g m' k fun sb => (T sb).bind (K sb) := by
  induction h generalizing K with
  | ret x a => exact .more (hK x) a
  | ask q _ ih => exact .ask q fun a => ih a hK
  | coin d _ ih => exact .coin d fun b hb => ih b hb hK
  | meas I _ ih => exact .meas I fun o => ih o hK
  | qry u _ ih => exact .qry u (ih hK)
  | more _ l ih => exact .more (ih hK) l
  | read c _ ih => exact .read c fun s => ih s fun a => (hK a).set c s
  | call a σ h _ ih => exact .call a σ h (ih hK)
theorem RW.via {T : Sb → QP R Q A α} (h : RW g m k T) {f : Sb → τ → Q → Prog Q' A' (A × τ)} (u : τ → Table X Y)
    (hf : ∀ t q, RP g' False (fun _ => g q) 0 (f · t q)) (t : τ) : RW g' (fun r => m r.1) k fun sb => (T sb).via (f sb) u t := by
  induction h generalizing t f with
  | ret x a => exact .ret (x, t) a
  | @ask k q _ _ ih => exact .more (RW.bindP ((hf t q).frame k) fun r => .more (ih r.1 hf r.2) (by omega)) (by omega)
  | coin d _ ih => exact .coin d fun b hb => ih b hb hf t
  | meas I _ ih => exact .meas I fun o => ih o hf t
  | qry v _ ih => exact .qry (v ++ u t) (ih hf t)
  | more _ l ih => exact .more (ih hf t) l
  | read c _ ih => exact .read c fun s => ih s (f := fun sb => f (setAt sb c s)) (fun t q => (hf t q).set c s) t
  | call a σ h _ ih => exact .call a σ h (ih hf t)
/-- A budget pays for the credit. -/
theorem RW.toW {T : Sb → QP R Q A α} (h : RW g m k T) {cq : Nat} (hb : ∀ sb, (T sb).Budget g cq n) : W any False (k + n) T := by
  induction h generalizing n with
  | ret x => exact .ret x
  | ask q _ ih =>
    have := (hb sb0).1
    exact .ask q fun a _ => .more (ih a fun sb => (hb sb).2 a) (by omega)
  | coin d _ ih => exact .coin d fun b x => ih b x fun sb => hb sb b x
  | meas I _ ih => exact .meas I fun o => ih o fun sb => hb sb o
  | qry u _ ih => exact .qry u (.more (ih fun sb => (hb sb).2) (by omega))
  | more _ l ih => exact .more (ih hb) (by omega)
  | read c _ ih => exact .more (.read c fun s => ih s fun _ => hb _) (by omega)
  | call a σ h _ ih => exact .more (.call a σ h (ih fun sb => hb sb ())) (by omega)
theorem ofProg_then (P : Prog Q A α) (k : α → Prog Q A β) (K : β → QP R Q A γ) :
    (QP.ofProg (P.bind k)).bind K = (QP.ofProg P).bind fun x => (QP.ofProg (k x)).bind K := by
  induction P with
  | ret x => rfl
  | ask q k ih => exact congrArg (QP.ask q) (funext ih)
  | coin d k ih => exact congrArg (QP.coin d) (funext ih)
theorem RP.toW {P : Sb → Prog Q A α} {K : Sb → α → QP R Q A β} (h : RP none' True m k P) (hK : ∀ a, W any True (m a + j) (K · a)) :
    W any True (k + j) fun sb => (QP.ofProg (P sb)).bind (K sb) := by
  induction h generalizing K with
  | ret x a => exact .more (hK x) (by omega)
  | ask q _ ih => exact .ask q fun a _ => ih a hK
  | coin d _ ih => exact .coin d fun b hb => ih b hb hK
  | more _ l ih => exact .more (ih hK) (by omega)
  | read c _ ih => exact .more (.read c fun s => ih s fun a => (hK a).set c s) (by omega)
  | same a e _ ih =>
    have := ih hK
    simp only [ofProg_then] at this ⊢
    exact .same trivial this fun sb => same_step (e sb) _
end Threshold.Moulin.OneOracle
