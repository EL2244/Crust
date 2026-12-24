import SpongeEnd.Reads
import SpongeKem.ReadsSim
import Moulin.JPtDef
import Lang.Eval
/-! Families of programs that read the table: a read costs 1, a query q costs c q, and m a is left at the result a. -/
namespace Threshold.Moulin.Ora
open Skel Skel.Dist Skel.Prog Classical
open E2E (Y)
open Lang (Oracle)
variable {Q A Q' A' α β γ τ : Type}

inductive Rd (c : Q → Nat) (m : α → Nat) : Nat → (Oracle → Prog Q A α) → Prop
  | ret {k} (x : α) : m x ≤ k → Rd c m k fun _ => .ret x
  | ask {k} (q : Q) {f : Oracle → A → Prog Q A α} : (∀ a, Rd c m k (f · a)) → Rd c m (k + c q) fun O => .ask q (f O)
  | coin {k} {β : Type} (d : Dist β) {f : Oracle → β → Prog Q A α} : (∀ b, d.Supp b → Rd c m k (f · b)) → Rd c m k fun O => .coin d (f O)
  | read {k} (p : XQ) {F : Oracle → Prog Q A α} : (∀ y, Rd c m k fun O => F (setAt O p y)) → Rd c m (k + 1) F
  | more {k k'} {F : Oracle → Prog Q A α} : Rd c m k' F → k' ≤ k → Rd c m k F
abbrev nil : α → Nat := fun _ => 0
variable {c c₁ : Q → Nat} {c' : Q' → Nat} {m m₁ : α → Nat} {m' : β → Nat} {k n : Nat} {F G : Oracle → Prog Q A α}
theorem Rd.set (h : Rd c m k F) (p : XQ) (y : Y) : Rd c m k fun O => F (setAt O p y) := by
  induction h with
  | ret x l => exact .ret x l
  | ask q _ ih => exact .ask q ih
  | coin d _ ih => exact .coin d ih
  | more _ l ih => exact .more ih l
  | read p' h ih =>
    by_cases e : p' = p
    · subst e; exact .more (h y) (Nat.le_succ _)
    · exact .read p' fun y' => by simpa only [setAt_comm _ e y' y] using ih y'
theorem Rd.frame (h : Rd c m k F) (j : Nat) : Rd c (fun a => m a + j) (k + j) F := by
  induction h with
  | ret x a => exact .ret x (Nat.add_le_add_right a j)
  | ask q _ ih => exact .more (.ask q ih) (by omega)
  | coin d _ ih => exact .coin d ih
  | more _ l ih => exact .more ih (by omega)
  | read p _ ih => exact .more (.read p ih) (by omega)
theorem Rd.const {P : Prog Q A α} (h : P.Budget c n) : Rd c (fun _ => k) (k + n) fun _ => P := by
  induction P generalizing n with
  | ret x => exact .ret x (Nat.le_add_right ..)
  | ask q f ih => exact .more (.ask q fun a => ih a (h.2 a)) (by have := h.1; omega)
  | coin d f ih => exact .coin d fun b hb => ih b (h b hb)
theorem Rd.free (P : Prog Q A α) : Rd nil (fun _ => k) k fun _ => P := by
  induction P with
  | ret x => exact .ret x (Nat.le_refl _)
  | ask q f ih => exact .ask q ih
  | coin d f ih => exact .coin d fun b _ => ih b
theorem Rd.fail : Rd c m k fun _ => (Prog.fail : Prog Q A α) := .coin Dist.zero fun b _ => b.elim
theorem Rd.bind {K : Oracle → α → Prog Q A β} (h : Rd c m k F) (hK : ∀ a, Rd c m' (m a) (K · a)) : Rd c m' k fun O => (F O).bind (K O) := by
  induction h generalizing K with
  | ret x a => exact .more (hK x) a
  | ask q _ ih => exact .ask q fun a => ih a hK
  | coin d _ ih => exact .coin d fun b hb => ih b hb hK
  | more _ l ih => exact .more (ih hK) l
  | read p _ ih => exact .read p fun y => ih y fun a => (hK a).set p y
theorem Rd.map (h : Rd c m k F) (f : α → β) (l : ∀ a, m' (f a) ≤ m a) : Rd c m' k fun O => (F O).map f := h.bind fun a => .ret (f a) (l a)
theorem Rd.zero (P : Prog Q A α) : Rd nil nil k fun _ => P := .more (.free P) (Nat.zero_le _)
/-- A first part that is free. -/
theorem Rd.after (P : Prog Q A α) {K : Oracle → α → Prog Q A β} (h : ∀ a, Rd nil m' k (K · a)) : Rd nil m' k fun O => P.bind (K O) := (Rd.free P).bind h
theorem Rd.ite {p : Prop} {i : Decidable p} (h : Rd c m k F) (h' : Rd c m k G) : Rd c m k fun O => @ite _ p i (F O) (G O) := by
  cases i
  · exact h'
  · exact h
/-- A value that a program of n queries gives, and then the rest. -/
theorem Rd.peek {P : Orc γ} (hP : P.Budget (fun _ => 1) n) {v : Oracle → γ} (hv : ∀ O, Gives O P (v O)) {K : Oracle → γ → Prog Q A α}
    (h : ∀ x, Rd c m k (K · x)) : Rd c m (k + n) fun O => K O (v O) := by
  suffices s : ∀ (f : Oracle → Oracle) (K : Oracle → γ → Prog Q A α) (v : Oracle → γ), (∀ p, (∀ O, f O p = O p) ∨ ∃ y, ∀ O, f O p = y) →
    (∀ O, Gives (f O) P (v O)) → (∀ x, Rd c m k (K · x)) → Rd c m (k + n) fun O => K O (v O) from s id K v (fun _ => .inl fun _ => rfl) hv h
  clear hv h
  induction P generalizing n with
  | ret x => intro f K v _ a h; rw [show v = fun _ => x from funext a]; exact .more (h x) (Nat.le_add_right ..)
  | coin d g => exact fun f K v _ a _ => (a fun _ _ => 0).elim
  | ask p g ih =>
    intro f K v o a h
    have l : 1 ≤ n := hP.1
    rcases o p with e | ⟨y, e⟩
    · refine .more (.read p fun y => ih y (hP.2 y) (fun O => f (setAt O p y)) _ _ (fun p' => ?_) (fun O => ?_) fun x => (h x).set p y) (by dsimp only; omega)
      · by_cases b : p' = p
        · exact .inr ⟨y, fun O => by rw [b, e, setAt_self]⟩
        · exact (o p').imp (fun z O => by rw [z, setAt_ne _ _ b]) fun ⟨w, z⟩ => ⟨w, fun O => z _⟩
      · have := a (setAt O p y)
        rwa [Gives, e, setAt_self] at this
    · exact .more (ih y (hP.2 y) f K v o (fun O => by have := a O; rwa [Gives, e] at this) h) (by dsimp only; omega)
theorem Rd.via (h : Rd c m k F) {f : Oracle → τ → Q → Prog Q' A' (A × τ)} (hf : ∀ t q, Rd c' nil (c q) (f · t q)) (t : τ) :
    Rd c' (fun r => m r.1) k fun O => (F O).via (f O) t := by
  induction h generalizing t f with
  | ret x a => exact .ret (x, t) a
  | @ask k q _ _ ih => exact .more (((hf t q).frame k).bind fun r => .more (ih r.1 hf r.2) (Nat.le_add_left ..)) (by omega)
  | coin d _ ih => exact .coin d fun b hb => ih b hb hf t
  | more _ l ih => exact .more (ih hf t) l
  | read p _ ih => exact .read p fun y => ih y (fun t q => (hf t q).set p y) t
/-- The state holds ψ in store. -/
theorem Rd.pot {f : Oracle → τ → Q → Prog Q' A' (A × τ)} {ψ : τ → Nat} (hf : ∀ t q, Rd c' (fun r => ψ r.2) (c q + ψ t) (f · t q)) {B : Prog Q A α}
    (hB : B.Budget c k) (t : τ) : Rd c' nil (k + ψ t) fun O => B.via (f O) t := by
  induction B generalizing k t with
  | ret x => exact .ret (x, t) (Nat.zero_le _)
  | ask q g ih =>
    exact .more (((hf t q).frame (k - c q)).bind fun r => .more (ih r.1 (hB.2 r.1) r.2) (Nat.le_of_eq (Nat.add_comm ..))) (by have := hB.1; omega)
  | coin e g ih => exact .coin e fun b hb => ih b (hB b hb) t
theorem Rd.onto {f : Oracle → Q → Prog Q' A' A} (hf : ∀ q, Rd c' nil 1 (f · q)) {T : Prog Q A α} (h : T.Budget (fun _ => 1) n) :
    Rd c' nil n fun O => onto (f O) T := by
  induction T generalizing n with
  | ret x => exact .ret x (Nat.zero_le _)
  | ask q g ih => exact .more (((hf q).frame (n - 1)).bind fun a => .more (ih a (h.2 a)) (by dsimp only; omega)) (by have : 1 ≤ n := h.1; omega)
  | coin d g ih => exact .coin d fun b hb => ih b (h b hb)
/-- A second cost, with a budget for each table. -/
theorem Rd.add (h : Rd c m k F) {c₂ : Q → Nat} (w : Nat) (l : ∀ q, c₁ q ≤ c q + w * c₂ q) (b : ∀ O, (F O).Budget c₂ n) : Rd c₁ m (k + w * n) F := by
  induction h generalizing n with
  | ret x a => exact .ret x (Nat.le_trans a (Nat.le_add_right ..))
  | ask q _ ih =>
    refine .more (.ask q fun a => ih a fun O => (b O).2 a) ?_
    have := l q; have := Nat.mul_le_mul_left w (b fun _ _ => 0).1
    rw [Nat.mul_sub]; omega
  | coin d _ ih => exact .coin d fun x hx => ih x hx fun O => b O x hx
  | more _ e ih => exact .more (ih b) (by omega)
  | read p _ ih => exact .more (.read p fun y => ih y fun O => b _) (by omega)

open Perm (feed worth Reads)
open E2E.AO (Sim)
theorem Rd.some (h : Rd c m k F) : ∃ P : Prog (Q ⊕ XQ) (A ⊕ Y) α, P.Budget (Sum.elim (fun _ => 0) fun _ => 1) k ∧
    ∀ O (Q' A' σ : Type) (f : Q → Q') (g : A' → A) r a, worth (σ := σ) r a (feed O f g P) = worth r (fun q v => a (f q) fun y => v (g y)) (F O) := by
  induction h with
  | ret x => exact ⟨.ret x, trivial, fun _ _ _ _ _ _ _ _ => rfl⟩
  | more _ l ih => exact ih.imp fun _ a => ⟨a.1.mono l, a.2⟩
  | ask q _ ih =>
    refine ⟨.ask (.inl q) (Sum.elim (fun a => choose (ih a)) fun _ => Prog.fail), ⟨Nat.zero_le _, fun a => ?_⟩, fun O _ _ _ f g r a => ?_⟩
    · cases a
      · exact (choose_spec (ih _)).1.mono (Nat.le_add_right ..)
      · exact fun b => b.elim
    · exact congrArg (a (f q)) (funext fun y => (choose_spec (ih (g y))).2 ..)
  | coin d _ ih =>
    refine ⟨.coin d fun b => if e : d.Supp b then choose (ih b e) else Prog.fail, fun b e => ?_, fun O _ _ _ f g r a => funext fun s => ?_⟩
    · dsimp only; rw [dif_pos e]; exact (choose_spec (ih b e)).1
    · simp only [feed, worth]
      exact E_congr_supp fun b e => by rw [dif_pos e, (choose_spec (ih b e)).2]
  | read p _ ih =>
    refine ⟨.ask (.inr p) (Sum.elim (fun _ => Prog.fail) fun y => choose (ih y)), ⟨Nat.le_add_left .., fun a => ?_⟩, fun O _ _ _ f g r a => ?_⟩
    · cases a
      · exact fun b => b.elim
      · exact (choose_spec (ih _)).1
    · refine ((choose_spec (ih (O p))).2 O _ _ _ f g r a).trans ?_
      dsimp only; rw [show setAt O p (O p) = O from funext fun x => by unfold setAt; split <;> simp [*]]
theorem worth_sim {f : Q → Q'} {g : A' → A} {T : Prog Q A α} {T'} (h : Sim (fun q q' => q' = f q) g Eq T T') (r : α → τ → Rat) (a) :
    worth r (fun q v => a (f q) fun y => v (g y)) T = worth r a T' := by
  induction h with
  | ret e => exact congrArg r e
  | ask e _ ih => subst e; exact congrArg (a _) (funext ih)
  | coin φ e _ ih => funext s; simp only [worth]; rw [e]; exact E_congr _ fun b => congrFun (ih b) s
theorem Rd.reads (h : Rd c m k F) {Q' A' : Oracle → Type} {f : ∀ O, Q → Q' O} {g : ∀ O, A' O → A} {D : ∀ O, Prog (Q' O) (A' O) α}
    (e : ∀ O, Sim (fun q q' => q' = f O q) (g O) Eq (F O) (D O)) : Reads f g k D :=
  h.some.imp fun _ x => ⟨x.1, fun O _ r a => (x.2 O _ _ _ _ _ r a).trans (worth_sim (e O) r a)⟩
end Threshold.Moulin.Ora
