import Sponge.SpendStatic
import Lang.WfSound
/-! Programs under an oracle function, with the points that they ask. -/
namespace Threshold.Sponge
open Skel Lang

theorem xof_lift (d : Dom) (x : Bytes) (n : Nat) (tr : Events) : (xof askP d x n : StateT Events Orc Bytes).run tr = (hash d x n).map (·, tr) := by
  let M : MRel (StateT Events Orc) Orc :=
    { R := fun x y => ∀ tr, x.run tr = y.map (·, tr)
      pure := fun _ _ => rfl
      bind := fun {_ _ x y f g} hx hf tr => by
        show (x.run tr).bind _ = (y.bind g).map _
        rw [hx, Orc.map_bind', Orc.bind_map']
        exact congrArg _ (funext fun a => hf a tr) }
  exact M.xof (ask' := fun p => Prog.ask p .ret) (fun _ _ => rfl) d x n tr
/-- Under O the program draws no coin, and K holds of its value and of the points asked, after those of l. -/
def Yields {α : Type} (O : Oracle) (K : α → List XQ → Prop) : Orc α → List XQ → Prop
  | .ret a, l => K a l
  | .ask p k, l => Yields O K (k (O p)) (p :: l)
  | .coin .., _ => False
section
variable {α β : Type} {O : Oracle} {K K' : α → List XQ → Prop} {T : Orc α} {l : List XQ}
theorem Yields.mono (h : Yields O K T l) (e : ∀ a u, K a u → K' a u) : Yields O K' T l := by
  induction T generalizing l with
  | ret a => exact e _ _ h
  | ask p k ih => exact ih _ h
  | coin => exact h
theorem Yields.bind {f : α → Orc β} {Q : β → List XQ → Prop} (h : Yields O K T l) (hf : ∀ a u, K a u → Yields O Q (f a) u) :
    Yields O Q (T.bind f) l := by
  induction T generalizing l with
  | ret a => exact hf _ _ h
  | ask p k ih => exact ih _ h
  | coin => exact h
theorem Yields.gives {a : α} (h : Yields O K T l) (g : Gives O T a) : Yields O (fun b u => K b u ∧ b = a) T l := by
  induction T generalizing l with
  | ret b => exact ⟨h, g.symm⟩
  | ask p k ih => exact ih _ h g
  | coin => exact h
theorem Yields.value {a : α} (h : Yields O K T l) (g : Gives O T a) : ∃ u, K a u := by
  induction T generalizing l with
  | ret b => exact ⟨l, g ▸ h⟩
  | ask p k ih => exact ih _ h g
  | coin => exact h.elim
theorem yields_askAll (u : List XQ) : Yields O (fun _ v => v = u.reverse ++ l) (Vecs.askAll u) l := by
  induction u generalizing l with
  | nil => exact rfl
  | cons p u ih => exact Yields.bind (ih (l := p :: l)) fun _ _ e => e.trans (by simp)
end

end Threshold.Sponge
