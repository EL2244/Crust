import MoulinUnaided.Proof.Whole.Channels.DrawTop
open Common.Hop
noncomputable section
namespace MoulinUnaided.Whole.Draws
open Classical Common Shared.Gauss
open scoped ENNReal
open Shared.Gauss.Tool.Hyb (both tab nil avg_map avg_bind' val_ret val_draw val_ask val_bind val_map val_aside val_project val_pure)
variable {Z β I Q α : Type} {V : Z → Type} {R : Q → Type}

def unkeyed {ι L : Type} : Prog (Empty ⊕ Z) (Two Nothing V) β → Keyed ι L V β
  | .ret b => .ret b
  | .draw p k => .draw p fun c => unkeyed (k c)
  | .ask (.inl e) _ => e.elim
  | .ask (.inr z) k => .ask (.inr z) fun v => unkeyed (k v)
theorem marks_unkeyed {ι L : Type} : ∀ p : Prog (Empty ⊕ Z) (Two Nothing V) β, Marks p (unkeyed (ι := ι) (L := L) p)
  | .ret b => .ret b
  | .draw p k => .fresh p fun c => marks_unkeyed (k c)
  | .ask (.inl e) _ => e.elim
  | .ask (.inr z) k => .ask z fun v => marks_unkeyed (k v)
def Marking.none (Γ : Game I R α) : Marking Empty Unit Γ :=
  ⟨unkeyed (Γ.first ()), fun x s => unkeyed (Γ.host x s), fun a s => unkeyed (Γ.last a s),
    marks_unkeyed _, fun _ _ => marks_unkeyed _, fun _ _ => marks_unkeyed _⟩

theorem val_empty {Q σ τ : Type} {R : Q → Type} [IsEmpty Q] (h : (x : Q) → σ → PMF (R x × σ))
    (h' : (x : Q) → τ → PMF (R x × τ)) (fin : β → σ → ℝ≥0∞) (fin' : β → τ → ℝ≥0∞) (p : Prog Q R β) (s : σ) (t : τ)
    (e : ∀ b, fin b s = fin' b t) : val h fin p s = val h' fin' p t := by
  induction p with
  | ret b => rw [Tool.Hyb.val_ret, Tool.Hyb.val_ret]; exact e b
  | draw q k ih => rw [Tool.Hyb.val_draw, Tool.Hyb.val_draw]; exact congrArg _ (funext ih)
  | ask x _ _ => exact (IsEmpty.false x).elim
theorem lazy_play {σ Q : Type} {R : Q → Type} (ν : (z : Z) → PMF (V z)) (s : σ) (h : (x : Q) → σ → Prog Z V (R x × σ))
    (l : Bool → σ → Prog Z V Bool) (A : Unit → Prog Q R Bool) :
    lazy ν (play (pure ((), s)) h l A) (fun _ => none) true =
      val (fun x (s : σ × Tab V) => (lazyT ν (h x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2))
        (fun a s => lazy ν (l a s.1) s.2 true) (A ()) (s, fun _ => none) :=
  lazy_run ν h l (A ()) s _
theorem keying_same {L : Type} (g : (Fin 512 → ZMod 2) → ℕ × L × PMF ℕ → ℕ) (D : Caller fun _ : Empty × ℕ × L × PMF ℕ => ℕ) :
    (keying g Empty true).chance D = (keying g Empty false).chance D := by
  rw [keying, keying, Hop.box, Hop.box, chance_on, chance_on]
  rw [lazy_play, lazy_play]
  exact congrArg ENNReal.toReal (val_empty _ _ _ _ (D ()) _ _ fun _ => rfl)
theorem keying_false {ι L : Type} {Γ : Game I R α} (m : Marking ι L Γ) (g : (Fin 512 → ZMod 2) → ℕ × L × PMF ℕ → ℕ) (A : I → Prog Q R α) :
    (keying g ι false).chance (m.solver.run A) = Γ.chance A := by
  rw [Marking.solver, tools.composes, keying, Hop.box, chance_on, Game.chance, Tool.Hyb.odds_val]
  refine congrArg ENNReal.toReal ((lazy_run _ _ (fun b _ => pure (b && @decide True (propDecidable _))) _ () _).trans ?_)
  refine (val_aside ..).trans ((val_bind _ _ ((m.layer.run A ()).serve (number ι L).host (0 : ι → ℕ)) _ _).trans ?_)
  refine (congrArg (val _ · _ _) (funext fun r => funext fun t => ?_)).trans ((val_project (h' := next)
    (fun n t => (n, t.1.2)) (fun y n t φ => ?_) (fun b _ => indB b) _ _ _).trans ?_)
  · refine (val_pure ..).trans ?_
    cases r.1 <;> simp [lazy_pure, indB]
  · refine (val_map ..).trans ((Tool.Hyb.val_ask ..).trans ?_)
    simp only [both, next, Tool.Hyb.avg_map, lazyT_map]
    refine congrArg₂ avg ?_ (funext fun b => Tool.Hyb.val_ret ..)
    unfold tab
    cases h : t.1.2 (y.1, n y.1, y.2)
    exacts [lazyT_ask_none _ h, lazyT_ask_some _ h]
  · refine (val_aside ..).trans (Eq.trans ?_ (val_aside ..).symm)
    exact (m.marks.1.bind fun y => (Marks.serve m.marks.2.1 _ _).bind fun r => m.marks.2.2 _ _).val _ _ _ _ (fun _ _ _ _ => rfl) _
theorem chance_le_of {Γ : Game I R α} {A : I → Prog Q R α} {X : ℝ}
    (h : ∀ (ι L : Type) (m : Marking ι L Γ) g, (m.seeded g).chance A ≤ seeds g (m.solver.run A) + X) : Γ.chance A ≤ X := by
  let g : (Fin 512 → ZMod 2) → ℕ × Unit × PMF ℕ → ℕ := fun _ _ => 0
  have a := h Empty Unit (Marking.none Γ) g
  have e : ((Marking.none Γ).seeded g).chance A = (keying g Empty true).chance ((Marking.none Γ).solver.run A) := by
    rw [Marking.seeded, Game.chance, tools.composes]; rfl
  have s := keying_same g ((Marking.none Γ).solver.run A)
  have f := keying_false (Marking.none Γ) g A
  rw [e, seeds, s, sub_self, abs_zero, zero_add, f] at a
  exact a
end MoulinUnaided.Whole.Draws
