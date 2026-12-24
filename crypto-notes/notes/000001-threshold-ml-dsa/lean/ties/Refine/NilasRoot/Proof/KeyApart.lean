import Refine.NilasRoot.Statement.KeyApart
import Refine.Nilas.Proof.Apart
/-! # The moves of the root leave the runs of Nilas as they are -/
noncomputable section
namespace Refine.NilasRoot.Code
open Aeneas Aeneas.Std Result Common Rust nilas nilas_root Classical
open Refine.Nilas Refine.Nilas.Code Refine.Nilas.Apart

theorem every_leaf {Q α : Type} {R : Q → Type} {P : α → Prop} (h : ∀ a, P a) (p : Prog Q R α) : Leaves P p := by
  induction p with
  | ret a => exact h a
  | draw l c ih => exact ih
  | ask x c ih => exact ih
theorem leaves_under {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop} {p : Prog Q R α} (h : Leaves P p)
    (f : (x : Q) → Prog Q' R' (R x)) : Leaves P (p.via f) := by
  induction p with
  | ret a => exact h
  | draw l c ih => exact fun b => ih b (h b)
  | ask x c ih => exact leaves_bind _ _ fun b => ih b (h b)

theorem keyApart : KeyApart := by
  intro Y Z₀ root F C g a i ps held α A
  obtain ⟨hX, hD⟩ := C.runs g a
  refine serve_same (fun s : State root => All (C.O g a) s.leaf) ?_ ?_ A _ nofun
  · rintro (_ | x | _ | _) s h <;> try rfl
    simp only [hostApart, host, host_eq hX x _ h]
  · rintro (z | x | ⟨x, ctx, M⟩ | ⟨x, list, p, cert, now, anchor⟩) s h
    · exact leaves_map (every_leaf (fun _ => h) _)
    · exact leaves_map (leaves_under (host_all hX hD x _ h) _)
    · simp only [host]
      split
      · exact h
      · split
        · exact leaves_map (every_leaf (fun _ => h) _)
        · exact h
    · simp only [host]
      split
      · split
        · exact h
        · split
          · exact leaves_map (every_leaf (fun _ => h) _)
          · exact h
      · exact h
end Refine.NilasRoot.Code
