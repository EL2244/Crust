import Quantum.Count.Laws
/-! Families that read the table with credit: a query q gives g q further reads, and m a reads are left at the result a. -/
namespace Threshold.Moulin.OneOracle
open Skel Skel.Q Skel.Dist Classical Quant Quant.Cnt
open E2E (Sb)
variable {X Y Q A Q' A' α β γ τ : Type} {R : Reg X Y}

inductive RP (g : Q → Nat) (sm : Prop) (m : α → Nat) : Nat → (Sb → Prog Q A α) → Prop
  | ret {k} (x : α) : m x ≤ k → RP g sm m k fun _ => .ret x
  | ask {k} (q : Q) {f : Sb → A → Prog Q A α} : (∀ a, RP g sm m (k + g q) (f · a)) → RP g sm m k fun sb => .ask q (f sb)
  | coin {k} {β : Type} (d : Dist β) {f : Sb → β → Prog Q A α} : (∀ b, d.Supp b → RP g sm m k (f · b)) →
      RP g sm m k fun sb => .coin d (f sb)
  | read {k} (c : Key) {F : Sb → Prog Q A α} : (∀ s, RP g sm m k fun sb => F (setAt sb c s)) → RP g sm m (k + 1) F
  | more {k k'} {F : Sb → Prog Q A α} : RP g sm m k' F → k' ≤ k → RP g sm m k F
  | same {k} {β : Type} {D D' : Sb → Prog Q A β} {K : Sb → β → Prog Q A α} : sm → (∀ sb, PE (D sb) (D' sb)) →
      RP g sm m k (fun sb => (D' sb).bind (K sb)) → RP g sm m k fun sb => (D sb).bind (K sb)
/-- The same for laws. -/
inductive DP (m : α → Nat) : Nat → (Sb → Dist α) → Prop
  | pure {k} (x : α) : m x ≤ k → DP m k fun _ => .pure x
  | bind {k} {β : Type} (d : Dist β) {f : Sb → β → Dist α} : (∀ b, d.Supp b → DP m k (f · b)) → DP m k fun sb => d.bind (f sb)
  | read {k} (c : Key) {F : Sb → Dist α} : (∀ s, DP m k fun sb => F (setAt sb c s)) → DP m (k + 1) F
  | more {k k'} {F : Sb → Dist α} : DP m k' F → k' ≤ k → DP m k F
  | eqv {k} {F F' : Sb → Dist α} : DP m k F' → (∀ sb, Eqv (F sb) (F' sb)) → DP m k F
/-- The same for algorithms. -/
inductive RW (g : Q → Nat) (m : α → Nat) : Nat → (Sb → QP R Q A α) → Prop
  | ret {k} (x : α) : m x ≤ k → RW g m k fun _ => .ret x
  | ask {k} (q : Q) {f : Sb → A → QP R Q A α} : (∀ a, RW g m (k + g q) (f · a)) → RW g m k fun sb => .ask q (f sb)
  | coin {k} {β : Type} (d : Dist β) {f : Sb → β → QP R Q A α} : (∀ b, d.Supp b → RW g m k (f · b)) → RW g m k fun sb => .coin d (f sb)
  | meas {k} {β : Type} (I : Ins R β) {f : Sb → β → QP R Q A α} : (∀ o, RW g m k (f · o)) → RW g m k fun sb => .meas I (f sb)
  | qry {k} (u : Table X Y) {f : Sb → QP R Q A α} : RW g m k f → RW g m k fun sb => .qry u (f sb)
  | read {k} (c : Key) {F : Sb → QP R Q A α} : (∀ s, RW g m k fun sb => F (setAt sb c s)) → RW g m (k + 1) F
  | call {k} (at' : R.B → Key) (σ : Str → R.B → R.B) {f : Sb → QP R Q A α} : (∀ s b, at' (σ s b) = at' b ∧ σ s (σ s b) = b) →
      RW g m k f → RW g m (k + 1) fun sb => .meas (perm fun b => σ (sb (at' b)) b) fun _ => f sb
  | more {k k'} {F : Sb → QP R Q A α} : RW g m k' F → k' ≤ k → RW g m k F
abbrev none' : α → Nat := fun _ => 0

variable {g : Q → Nat} {g' : Q' → Nat} {sm : Prop} {m m₁ : α → Nat} {m' : β → Nat} {k n j : Nat}
theorem passoc (T : Prog Q A α) (f : α → Prog Q A β) (h : β → Prog Q A γ) : (T.bind f).bind h = T.bind fun x => (f x).bind h := by
  induction T with
  | ret x => rfl
  | ask q k ih => exact congrArg (Prog.ask q) (funext ih)
  | coin d k ih => exact congrArg (Prog.coin d) (funext ih)
theorem RP.set {F : Sb → Prog Q A α} (h : RP g sm m k F) (c : Key) (s : Str) : RP g sm m k fun sb => F (setAt sb c s) := by
  induction h with
  | ret x l => exact .ret x l
  | ask q _ ih => exact .ask q ih
  | coin d _ ih => exact .coin d ih
  | more _ l ih => exact .more ih l
  | same a e _ ih => exact .same a (fun _ => e _) ih
  | read c' h ih =>
    by_cases e : c' = c
    · subst e; exact .more (h s) (Nat.le_succ _)
    · exact .read c' fun s' => by simpa only [set_set _ c c' s s' e] using ih s'
theorem RP.frame {F : Sb → Prog Q A α} (h : RP g sm m k F) (j : Nat) : RP g sm (fun a => m a + j) (k + j) F := by
  induction h with
  | ret x a => exact .ret x (Nat.add_le_add_right a j)
  | ask q _ ih => exact .ask q fun a => .more (ih a) (by omega)
  | coin d _ ih => exact .coin d ih
  | more _ l ih => exact .more ih (by omega)
  | same a e _ ih => exact .same a e ih
  | read c _ ih => exact .more (.read c ih) (by omega)
theorem RP.const (P : Prog Q A α) : RP g sm (fun _ => k) k fun _ => P := by
  induction P with
  | ret x => exact .ret x (Nat.le_refl _)
  | ask q f ih => exact .ask q fun a => .more (ih a) (Nat.le_add_right ..)
  | coin d f ih => exact .coin d fun b _ => ih b
theorem RP.of_eq {F : Sb → Prog Q A α} (h : ∀ sb, F sb = F sb0) : RP g sm (fun _ => k) k F := by
  rw [show F = fun _ => F sb0 from funext h]; exact .const _
theorem RP.fail : RP g sm m k fun _ => (Prog.fail : Prog Q A α) := .coin Dist.zero fun b _ => b.elim
theorem RP.of_vp {F : Sb → Prog Q A α} (h : VP any k F) : RP g sm none' k F := by
  induction h with
  | ret x => exact .ret x (Nat.zero_le _)
  | ask q _ ih => exact .ask q fun a => .more (ih a trivial) (Nat.le_add_right ..)
  | coin d _ ih => exact .coin d ih
  | more _ l ih => exact .more ih l
  | read c _ ih => exact .read c ih
theorem RP.bind {P : Sb → Prog Q A α} {K : Sb → α → Prog Q A β} (h : RP g sm m k P) (hK : ∀ a, RP g sm m' (m a) (K · a)) :
    RP g sm m' k fun sb => (P sb).bind (K sb) := by
  induction h generalizing K with
  | ret x a => exact .more (hK x) a
  | ask q _ ih => exact .ask q fun a => ih a hK
  | coin d _ ih => exact .coin d fun b hb => ih b hb hK
  | more _ l ih => exact .more (ih hK) l
  | read c _ ih => exact .read c fun s => ih s fun a => (hK a).set c s
  | same a e _ ih =>
    have := ih hK
    simp only [passoc] at this ⊢
    exact .same a e this
theorem RP.map {P : Sb → Prog Q A α} (h : RP g sm m k P) (f : α → β) (l : ∀ a, m' (f a) ≤ m a) :
    RP g sm m' k fun sb => (P sb).map f := h.bind fun a => .ret (f a) (l a)
/-- A value that depends on the entry at c alone, and then the rest. -/
theorem RP.peek (c : Key) (v : Str → γ) {K : Sb → γ → Prog Q A α} (h : ∀ x, RP g sm m k (K · x)) :
    RP g sm m (k + 1) fun sb => K sb (v (sb c)) := .read c fun s => by
  simpa only [setAt_self] using (h (v s)).set c s
theorem RP.via {T : Sb → Prog Q A α} (h : RP g False m k T) {f : Sb → τ → Q → Prog Q' A' (A × τ)}
    (hf : ∀ t q, RP g' False (fun _ => g q) 0 (f · t q)) (t : τ) : RP g' False (fun r => m r.1) k fun sb => (T sb).via (f sb) t := by
  induction h generalizing t f with
  | ret x a => exact .ret (x, t) a
  | @ask k q _ _ ih => exact .more (((hf t q).frame k).bind fun r => .more (ih r.1 hf r.2) (by omega)) (by omega)
  | coin d _ ih => exact .coin d fun b hb => ih b hb hf t
  | more _ l ih => exact .more (ih hf t) l
  | same a => exact a.elim
  | read c _ ih => exact .read c fun s => ih s (f := fun sb => f (setAt sb c s)) (fun t q => (hf t q).set c s) t

theorem DP.set {F : Sb → Dist α} (h : DP m k F) (c : Key) (s : Str) : DP m k fun sb => F (setAt sb c s) := by
  induction h with
  | pure x l => exact .pure x l
  | bind d _ ih => exact .bind d ih
  | more _ l ih => exact .more ih l
  | eqv _ e ih => exact .eqv ih fun _ => e _
  | read c' h ih =>
    by_cases e : c' = c
    · subst e; exact .more (h s) (Nat.le_succ _)
    · exact .read c' fun s' => by simpa only [set_set _ c c' s s' e] using ih s'
theorem DP.frame {F : Sb → Dist α} (h : DP m k F) (j : Nat) : DP (fun a => m a + j) (k + j) F := by
  induction h with
  | pure x a => exact .pure x (Nat.add_le_add_right a j)
  | bind d _ ih => exact .bind d ih
  | more _ l ih => exact .more ih (by omega)
  | eqv _ e ih => exact .eqv ih e
  | read c _ ih => exact .more (.read c ih) (by omega)
theorem DP.const (d : Dist α) (h : ∀ a, d.Supp a → m a ≤ k) : DP m k fun _ => d :=
  .eqv (.bind d (f := fun _ a => .pure a) fun a ha => .pure a (h a ha)) fun _ G => by simp only [E_bind, E_pure]
theorem DP.then {D : Sb → Dist α} {K : Sb → α → Dist β} (h : DP m k D) (hK : ∀ a, DP m' (m a) (K · a)) :
    DP m' k fun sb => (D sb).bind (K sb) := by
  induction h generalizing K with
  | pure x a => exact .eqv (.more (hK x) a) fun _ G => by simp only [E_bind, E_pure]
  | bind d _ ih => exact .eqv (.bind d fun b hb => ih b hb hK) fun _ G => by simp only [E_bind]
  | more _ l ih => exact .more (ih hK) l
  | eqv _ e ih => exact .eqv (ih hK) fun sb G => by rw [E_bind, E_bind]; exact e sb _
  | read c _ ih => exact .read c fun s => ih s fun a => (hK a).set c s
theorem DP.loc (l : List Key) {F : Sb → Dist α} (h : ∀ sb sb' : Sb, (∀ c ∈ l, sb c = sb' c) → F sb = F sb')
    (hm : ∀ sb a, (F sb).Supp a → m a ≤ k) : DP m (k + l.length) F := by
  induction l generalizing F with
  | nil =>
    rw [show F = fun _ => F sb0 from funext fun sb => h _ _ fun _ m => nomatch m]
    exact .const _ (hm _)
  | cons c l ih =>
    refine .read c fun s => ih (fun sb sb' e => h _ _ fun z hz => ?_) fun _ => hm _
    unfold setAt
    split
    · rfl
    · next a => exact e z ((List.mem_cons.1 hz).resolve_left a)
theorem DP.coin {D : Sb → Dist α} {K : Sb → α → Prog Q A β} (h : DP m k D) (hK : ∀ a, RP g True m' (m a) (K · a)) :
    RP g True m' k fun sb => .coin (D sb) (K sb) := by
  induction h generalizing K with
  | pure x a =>
    exact RP.same (D := fun _ => .coin (.pure x) .ret) (D' := fun _ => .ret x) trivial
      (fun _ => ⟨fun _ _ _ _ => by simp only [Prog.run, E_bind, E_pure], trivial⟩) (.more (hK x) a)
  | @bind k β d f _ ih =>
    exact RP.same (D := fun sb => .coin (d.bind (f sb)) .ret) (D' := fun sb => .coin d fun b => .coin (f sb b) .ret) trivial
      (fun _ => ⟨fun _ _ _ _ => by simp only [Prog.run, E_bind], fun _ _ => trivial⟩) (.coin d fun b hb => ih b hb hK)
  | more _ l ih => exact .more (ih hK) l
  | @eqv k F F' _ e ih =>
    exact RP.same (D := fun sb => .coin (F sb) .ret) (D' := fun sb => .coin (F' sb) .ret) trivial
      (fun sb => ⟨fun _ _ _ _ => by simp only [Prog.run, E_bind]; exact e sb _, fun _ => trivial⟩) (ih hK)
  | read c _ ih => exact .read c fun s => ih s fun a => (hK a).set c s

end Threshold.Moulin.OneOracle
