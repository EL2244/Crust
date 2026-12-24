import Aggregate.Statement.ThresholdQuantum
import Aggregate.Proof.Threshold
import Aggregate.Proof.Quantum
/-! The threshold reduction around a quantum program. -/
noncomputable section
namespace Aggregate.Silent.Proof
open Classical Common Common.Threshold Function Form _root_.Quantum Aggregate.Quantum
set_option linter.unusedSectionVars false

section General
variable {S : Regs} {Q α β : Type} {R : Q → Type} {o : Q → Bool} {ok : Prog Q R S.V → Prop}
theorem caps_mono {t : Tree S Q R α} {q d a b : ℕ} (h : t.Caps o ok q d a) (hab : a ≤ b) : t.Caps o ok q d b := by
  induction t generalizing q d a b with
  | ret a => trivial
  | draw p k ih => exact fun x hx => ih x (h x hx) hab
  | ask x k ih => exact ⟨h.1.trans hab, fun r => ih r (h.2 r) (by omega)⟩
  | act m op k ih => exact ⟨h.1, fun i => ih i (h.2 i) hab⟩
  | layer l f k ih => exact ⟨h.1, h.2.1, h.2.2.1, ih h.2.2.2 hab⟩
theorem caps_after {p : Prog Q R β} {k : β → Tree S Q R α} {q d a b : ℕ} (hp : p.Calls o a)
    (hk : ∀ x, (k x).Caps o ok q d b) : (after p k).Caps o ok q d (a + b) := by
  induction p generalizing a with
  | ret x => exact caps_mono (hk x) (by omega)
  | draw μ f ih => exact fun x _ => ih x (hp x)
  | ask x f ih => exact ⟨hp.1.trans (by omega), fun r => caps_mono (ih r (hp.2 r)) (by have := hp.1; omega)⟩
theorem serve_each {Q' σ : Type} {R' : Q' → Type} (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) {n : ℕ}
    (f : Fin n → Prog Q R β) (g : Fin n → Prog Q' R' β) (hf : ∀ i, (f i).serve h s = (g i).bind fun y => .ret (y, s)) :
    (each n f).serve h s = (each n g).bind fun v => .ret (v, s) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [each, bind_eq, pure_eq, serve_bind, hf, bind_assoc', ret_bind, serve_ret,
      ih (fun i => f i.succ) (fun i => g i.succ) fun i => hf _]
end General

variable {Γ : Scheme} {Place : Type} [Fintype Place] {D : DigestScheme Place} {F : Form Γ D} {U : ℕ}
  [Fintype F.proof.In] [AddCommGroup F.proof.Out] {W : Type} [Fintype W] {K : ℕ} {encode whole}
  (M : Model (scheme F U encode whole))

theorem plain_after {Q α β : Type} {A : Q → Type} (p : Prog (Q ⊕ F.proof.In) (Two A fun _ => F.proof.Out) β)
    {k : β → Program F.proof.In F.proof.Out W K Q A α} (hk : ∀ b, Plain (k b)) : Plain (after p k) := by
  induction p with
  | ret b => exact hk b
  | draw μ f ih => exact ih
  | ask x f ih => exact ih

theorem relay_calls (pk) (x : Move (scheme F U encode whole)) (w) :
    (relay M pk x w).Calls (·.isRight) x.isOracle.toNat := by
  cases x with
  | oracle x => exact ⟨le_rfl, fun _ => trivial⟩
  | step i run x =>
    simp only [relay]
    split_ifs
    · refine calls_bind (a := 0) (b := 0) (respond_calls (fun _ => ?_) x) fun _ => trivial
      exact ⟨le_rfl, fun _ => trivial⟩
    · trivial
  | corrupt i =>
    simp only [relay]
    split_ifs
    · exact ⟨le_rfl, fun _ => trivial⟩
    · trivial
  | ideal c x => exact x.elim

theorem served_plain (pk) (t : Mover (scheme F U encode whole) W K) (ht : t.Plain) (w) :
    Plain (t.serve (relay M pk) (fun a _ => .ret a.sig) w) := by
  induction t generalizing w with
  | ret a => trivial
  | draw p k ih => exact fun b => ih b (ht b) w
  | ask x k ih => exact plain_after _ fun r => ih r.1 (ht r.1) r.2
  | act m op k ih => exact fun o => ih o (ht o) w
  | layer l f k ih => exact ⟨fun c => by simp only [ht.1 c]; rfl, ih ht.2 w⟩
theorem served_caps (pk) (t : Mover (scheme F U encode whole) W K) {q d n} (hc : t.Caps Move.isOracle ⊤ q d n) (w) :
    (t.serve (relay M pk) (fun a _ => .ret a.sig) w).Caps (·.isRight) ⊤ q d n := by
  induction t generalizing w q d n with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (hc b hb) w
  | ask x k ih =>
    exact caps_mono (caps_after (relay_calls M pk x w) fun r => ih r.1 (hc.2 r.1) r.2) (by have := hc.1; omega)
  | act m op k ih => exact ⟨hc.1, fun o => ih o (hc.2 o) w⟩
  | layer l f k ih => exact ⟨fun _ => trivial, hc.2.1, hc.2.2.1, ih hc.2.2.2 w⟩
theorem served_shadow (pk) (t : Mover (scheme F U encode whole) W K) (ht : t.Plain) (w ψ) :
    (t.serve (relay M pk) (fun a _ => .ret a.sig) w).shadow ψ =
      ((t.shadow ψ).serve (relay M pk) w).bind fun r => .ret r.1.sig := by
  induction t generalizing w ψ with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext fun b => ih b (ht b) w ψ)
  | ask x k ih =>
    simp only [Tree.serve, Tree.shadow, Quantum.shadow_after, serve_ask, bind_assoc', ih _ (ht _)]
  | act m op k ih => exact congrArg (Prog.draw _) (funext fun o => ih o (ht o) w _)
  | layer l f k ih =>
    obtain rfl : f = fun c => call (Move.oracle c) := funext ht.1
    simp only [Tree.serve, Tree.shadow, every, bind_eq, map_eq, bind_assoc', ret_bind, serve_bind, ih ht.2]
    rw [serve_each (relay M pk) w _ (fun n => query ((Fintype.equivFin F.proof.In).symm n)) fun _ => rfl]
    simp only [bind_assoc', ret_bind]
    rfl

theorem unforgeableQuantum (C ψ t) : UnforgeableQuantum (W := W) (K := K) M C ψ t := by
  intro q d n he hψ ht
  refine ⟨⟨hψ, fun pk T s => ⟨plain_after _ fun st => served_plain M pk _ (ht _).1 _,
    caps_mono (caps_after (b := n) (seize_calls pk _) fun st => served_caps M pk _ (ht _).2 _) (by omega)⟩⟩, ?_⟩
  refine (unforgeable encode whole M C _ he).1.trans (le_of_eq (congrArg (fun A => advantage (Adversary.machine A)) ?_))
  funext pk T s
  simp only [reduce, Quantum.Adversary.shadow, reduceQuantum, Quantum.shadow_after, bind_eq, pure_eq,
    served_shadow M pk _ (ht _).1]
end Aggregate.Silent.Proof
