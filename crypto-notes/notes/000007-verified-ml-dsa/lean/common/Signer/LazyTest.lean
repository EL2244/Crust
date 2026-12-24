import Signer.Lazy
/-! Reads and calls are counted, an entry is drawn once, and programs with other results are not alike. -/
namespace MlDsa.Signer.Lazy
open Skel Skel.Dist Classical Reads
open Problems (Y)

theorem counts (j : Point) (p : XQ) (c : Nat) :
    (Few c (read j) ↔ 1 ≤ c) ∧ (Few c (up (.ask p .ret)) ↔ 1 ≤ c) :=
  ⟨⟨fun h => h.1.1, fun h => ⟨read_budget j h, fun _ => drawn_budget (fun _ => blank) fun _ => trivial⟩⟩,
    fun h => by have := h.2 fun _ => .zero; unfold up at this; exact this.1, fun h => ⟨(up_free _ fun _ => rfl).mono (Nat.zero_le _),
      fun _ => drawn_budget (fun _ => blank) fun _ => by rw [fix_up]; exact ⟨h, fun _ => trivial⟩⟩⟩
theorem once {Q A J C : Type} [DecidableEq J] (law : J → Skel.Dist C) (j : J) :
    drawn law ((read j : Reads J C Q A C).bind fun x => (read j).map (x, ·)) = .coin (law j) fun x => .ret (x, x) := by
  simp [drawn, Reads.read, Prog.bind, Prog.via, draw, look, Prog.map]
theorem alike {Q A α : Type} (a b : α) : (Prog.ret a : Prog Q A α).Alike (.ret b) ↔ a = b :=
  ⟨fun h => by
    have := h Unit (fun _ _ => .zero) () fun r => if r.1 = a then 1 else 0
    simp only [Prog.run, E_pure, if_true] at this
    exact byContradiction fun n => by rw [if_neg (Ne.symm n)] at this; exact absurd this (by decide +kernel),
  fun h => h ▸ fun _ _ _ => Eqv.refl _⟩
end MlDsa.Signer.Lazy
