import Quantum.Proof.BaseServe
import Rime.Proof.HashBytes.Spec
open Quantum
noncomputable section
namespace Rime.Whole
open Classical Function Shared.Games Common Quantum
section
variable {Q Q' α β : Type} {R : Q → Type} {R' : Q' → Type} (pt : Q → Q') (m : (x : Q) → R' (pt x) → R x) {S : Regs}
theorem moved_bind (p : Prog Q R α) (f : α → Prog Q R β) :
    moved pt m (p >>= f) = moved pt m p >>= fun a => moved pt m (f a) := by
  show moved pt m (p.bind f) = (moved pt m p).bind _
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext fun r => ih _)
theorem moved_each (n : ℕ) (f : Fin n → Prog Q R α) : moved pt m (each n f) = each n fun i => moved pt m (f i) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [each, moved_bind, ih]; rfl
theorem moved_shadow (t : _root_.Quantum.Tree S Q R α) (ψ) : (movedTree pt m t).shadow ψ = moved pt m (t.shadow ψ) := by
  induction t generalizing ψ with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext fun b => ih b ψ)
  | ask x k ih => exact congrArg _ (funext fun b => ih _ ψ)
  | act n op k ih => exact congrArg _ (funext fun b => ih _ _)
  | layer l f k ih =>
    simp only [movedTree, Tree.shadow, moved_bind, ih, every, map_eq_pure_bind, moved_each]; rfl
theorem moved_caps {o o' ok ok'} (e : ∀ x, o' (pt x) = o x) (h : ∀ f, ok f → ok' (moved pt m f)) (t : _root_.Quantum.Tree S Q R α) {q d n}
    (c : t.Caps o ok q d n) : (movedTree pt m t).Caps o' ok' q d n := by
  induction t generalizing q d n with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (c b hb)
  | ask x k ih => exact ⟨e x ▸ c.1, fun r => e x ▸ ih _ (c.2 _)⟩
  | act n op k ih => exact ⟨c.1, fun i => ih i (c.2 i)⟩
  | layer l f k ih => exact ⟨fun x => h _ (c.1 x), c.2.1, c.2.2.1, ih c.2.2.2⟩
theorem moved_plain {o o'} (e : ∀ x, o' (pt x) = o x) (f : Prog Q R α) {j} (h : Law.Plain o f j) : Law.Plain o' (moved pt m f) j := by
  induction f generalizing j with
  | ret a => trivial
  | draw p k ih => exact h.elim
  | ask x k ih => exact ⟨(e x).trans h.1, h.2.1, fun r => ih _ (h.2.2 _)⟩
end
variable {G : Setting} {T : Signer G} (C : Coding T)
def point : Ask C → Call T | .hash (.o y) => .ora (C.sort y) | .hash (.a rho) => .ora (.a rho) | .send x _ => x
def backTo : (x : Ask C) → (point C x).Reply → x.Reply
  | .hash (.o _), a => C.fill _ a 0 | .hash (.a _), a => a | .send .., a => a
theorem point_ora (x : Ask C) : (point C x).isOra = x.isOra := by
  rcases x with (_ | _) | ⟨x, ok⟩ <;> try rfl
  cases x <;> first | rfl | exact ok.elim
theorem run_cut (A : Attacker C) (i) : (toTyped C false).run A i = moved (point C) (backTo C) (A i) := by
  have (p : Prog (Ask C) Ask.Reply (Forgery G)) (U) : Prod.fst <$> (p.serve (toTyped C false).host () >>= fun r =>
      (toTyped C false).last r.1 r.2).serve (keeps (toTyped C false).ν) U = moved (point C) (backTo C) p := by
    induction p with
    | ret a => rfl
    | draw p k ih => exact congrArg _ (funext ih)
    | ask x k ih => rcases x with (_ | _) | _ <;> exact congrArg _ (funext fun r => ih _)
  exact this _ _
theorem lifts : Lifts := fun G T C => ⟨point C, backTo C, run_cut C, fun A =>
  ⟨funext fun i => (moved_shadow ..).trans (run_cut C A.shadow i).symm, fun q d h => ⟨fun c => ⟨c.1, fun i =>
    moved_caps _ _ (point_ora C) (fun f => moved_plain _ _ (point_ora C) f) _ (c.2 i)⟩, fun enc code e e' c => ⟨c.1, fun i =>
    moved_caps _ _ (point_ora C) (fun f ⟨x, o, hf⟩ => ⟨point C x, (point_ora C x).trans o, by
      subst hf
      rcases x with (y | rho) | _
      · exact congrArg _ (funext fun a => congrArg _ (e y a))
      · exact congrArg _ (funext fun a => congrArg _ (e' rho a))
      · cases o⟩) _ (c.2 i)⟩⟩⟩⟩
def typedAns (whole : Bool) (_ : Unit) : (x : Ask C) → Prog (Call T ⊕ Bytes) (Two Call.Reply fun _ => B C.L) x.Reply
  | .hash (.o y) => .ask (.inl (.ora (C.sort y))) fun a => if whole then .ask (.inr y) fun r => .ret (C.fill _ a r) else .ret (C.fill _ a 0)
  | x => .ask (.inl (point C x)) fun a => .ret (backTo C x a)
theorem typed_reads (whole) : (toTyped C whole).Reads Ask.isOra Call.isOra (fun _ => ()) (typedAns C whole) (weight whole) where
  host s x o := by
    rcases x with (_ | _) | _
    · cases whole <;> rfl
    · rfl
    · cases o
  weigh t x k o := by
    rcases x with (_ | _) | _
    · cases whole
      · exact ⟨rfl, le_rfl, fun _ => trivial⟩
      · exact ⟨rfl, Nat.le_succ k, fun _ => ⟨by simp [weight], fun _ => trivial⟩⟩
    · exact ⟨rfl, by cases whole <;> simp [weight], fun _ => trivial⟩
    · cases o
theorem shape : Shape := fun G T => ⟨fun C whole => ⟨_, typed_reads C whole⟩, fun _ x => .ask (.inl x) .ret,
  ⟨fun s x o => (by cases x <;> first | rfl | cases o), fun _ x k o => ⟨o, le_rfl, fun _ => trivial⟩⟩⟩
theorem typed_own (whole) (x : Ask C) (c : Call T → Bool) (n) (P : x.Reply × Unit → ℕ → Prop) (o : ¬ x.isOra)
    (h : (c (point C x)).toNat ≤ n) (h' : ∀ r, P r (n - (c (point C x)).toNat)) :
    Law.Spends (onBelow c) ((toTyped C whole).host x ()) n P := by
  rcases x with _ | _
  · exact (o rfl).elim
  · exact ⟨h, fun _ => h' _⟩
theorem typed_pass (tl : Tools) (whole) {A : Attacker C} {v : Gains} {N} (b : v.Bounds Ask.isOra A) (n : Sends Ask.isOra A N) :
    (v.under (weight whole) 0).Bounds Call.isOra ((toTyped C whole).run A) ∧ Sends Call.isOra ((toTyped C whole).run A) N := by
  have P := tl.passes _ _ _ _ _ _ _ _ (toTyped C whole) Ask.isOra Call.isOra _
    (tl.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (typed_reads C whole)).1
  refine ⟨P.1 ⟨()⟩ A v 0 ((tl.owns _ _ _ _ _ _ _ _ _ _ _ A N n).2.1 (fun _ _ => 0) 0 ⟨fun _ => le_rfl, fun x s m o => ?_, fun _ _ _ => trivial⟩) b,
    P.2.1 A N ((tl.owns _ _ _ _ _ _ _ _ _ _ _ A N n).2.1 (fun _ m => m) N ⟨fun _ => le_rfl, fun x s m o => ?_, fun _ _ _ => trivial⟩)⟩
  · have e : (point C x).isOra = false := by rw [point_ora]; simpa using o
    exact typed_own C whole x _ _ _ o (by simp [e]) fun _ => Nat.zero_le _
  · have e : (point C x).isOra = false := by rw [point_ora]; simpa using o
    exact typed_own C whole x _ _ _ o (by simp [e]) fun _ => by simp [e]
theorem host : Host := fun _ _ C whole _ z _ => by
  cases z with
  | o y => exact ⟨shown C whole y, rfl, fun h => funext fun o => by simp [shown, h]⟩
  | a rho => exact ⟨id, rfl, fun _ => rfl⟩
theorem shared : Shared := fun _ _ _ _ => ⟨_, _, rfl, rfl⟩
end Rime.Whole
