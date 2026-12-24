import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Circuit.Base1
import MoulinUnaided.Whole.Coins.Source
noncomputable section
namespace MoulinUnaided.Whole.Draws
open Classical Common
open scoped ENNReal
variable {ι L I Q α β γ σ Z Q' : Type} {R : Q → Type} {V : Z → Type} {R' : Q' → Type}

theorem marks_keyBy (name : ℕ → Option ι) (j : ℕ) (p : Prog (Empty ⊕ Z) (Two Nothing V) β) :
    Marks p (keyBy name j p : Keyed ι Unit V β) := by
  induction p generalizing j with
  | ret b => exact .ret b
  | draw p k ih =>
    unfold keyBy
    cases name j with
    | none => exact .fresh p fun b => ih b _
    | some c => exact .keyed p c () fun b => ih b _
  | ask x k ih => cases x with
    | inl e => exact e.elim
    | inr z => exact .ask z fun v => ih v _
theorem serve_counted (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (next : Q → ℕ → ℕ) (f : α → σ → Prog Q' R' β) (p : Prog Q R α)
    (s : σ) (n : ℕ) :
    (p.serve (fun x (t : σ × ℕ) => (fun r => (r.1, r.2, next x t.2)) <$> h x t.1) (s, n) >>= fun r => f r.1 r.2.1) =
      p.serve h s >>= fun r => f r.1 r.2 := by
  induction p generalizing s n with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b s n)
  | ask x k ih =>
    refine ((LawfulMonad.bind_assoc _ _ _).trans ((bind_map_left _ (h x s) _).trans ?_)).trans (LawfulMonad.bind_assoc (h x s) _ _).symm
    exact bind_congr fun r : R x × σ => ih r.1 r.2 _
theorem counts : Counts := fun I Q α R Γ o => ⟨fun _ name => ⟨⟨_, _, _, marks_keyBy (fun _ => none) 0 _,
    fun x s => marks_keyBy (name s x) 0 _, fun _ _ => marks_keyBy (fun _ => none) 0 _⟩, rfl, fun _ _ => rfl, fun _ _ => rfl⟩, fun A => by
  unfold Game.chance Layer.run
  refine congrArg (fun p => odds (aside Γ.ν p)) ?_
  refine (bind_map_left _ (Γ.first ()) _).trans ?_
  exact bind_congr fun y => serve_counted Γ.host (fun x n => if o x then n else n + 1) Γ.last (A y.1) y.2 0⟩
theorem counted_profile {Γ : Game I R α} {o : Q → Bool} {c} (h : Γ.Profile o (fun _ => false) c) :
    (counted Γ o).Profile o (fun _ => false) c := fun x s hx => by
  obtain ⟨f, e, w⟩ := h x s.1 hx
  refine ⟨f, ?_, w⟩
  show (_ <$> Γ.host x s.1) = _
  rw [e, Functor.map_map, if_pos hx]
  rfl
theorem steps_zero {I' α' : Type} {S : Layer I R α I' R' α'} {o : Q → Bool} {c c' : Q' ⊕ S.Z → Bool} (hc : ∀ y, c' y → c y) (A)
    (h : S.Steps o c (fun _ => True) 0) : S.Own o c' A 0 := by
  have spends {β : Type} {p : Prog (Q' ⊕ S.Z) (Two R' S.V) β} {P P' : β → ℕ → Prop} (hp : Law.Spends c p 0 P)
      (hP : ∀ b, P b 0 → P' b 0) : Law.Spends c' p 0 P' := by
    induction p with
    | ret b => exact hP b hp
    | draw q k ih => exact fun b hb => ih b (hp b hb)
    | ask y k ih =>
      have n : c' y = false := Bool.eq_false_iff.2 fun e => by have := hp.1; simp [hc y e] at this
      exact ⟨by simp [n], fun r => by simpa using ih r (by simpa using hp.2 r)⟩
  have calls {β : Type} {p : Prog (Q' ⊕ S.Z) (Two R' S.V) β} (hp : Law.Calls c p 0) : Law.Calls c' p 0 := by
    induction p with
    | ret b => trivial
    | draw q k ih => exact fun b hb => ih b (hp b hb)
    | ask y k ih =>
      have n : c' y = false := Bool.eq_false_iff.2 fun e => by have := hp.1; simp [hc y e] at this
      exact ⟨by simp [n], fun r => by simpa using ih r (by simpa using hp.2 r)⟩
  refine fun i => spends (h.first i) fun y _ => ?_
  generalize A y.1 = p; generalize y.2 = s
  induction p generalizing s with
  | ret a => exact calls (h.last a s trivial)
  | draw q k ih => exact fun b _ => ih b s
  | ask x k ih =>
    unfold Layer.Mine
    split_ifs with hx
    exacts [fun r => ih r s, spends (h.host x s hx trivial) fun r _ => ih r.1 r.2]
end MoulinUnaided.Whole.Draws
