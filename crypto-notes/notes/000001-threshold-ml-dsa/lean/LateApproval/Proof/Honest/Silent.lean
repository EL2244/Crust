import LateApproval.Proof.Gate
import MoulinTables.Proof.Honest.Guided

/-! # Runs in which nobody approves, behind any door -/
noncomputable section
namespace LateApproval
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (Profile)
variable {p : Profile} {Q α σ : Type} {R : Q → Type}

namespace Door
variable (d : Door p R)
/-- The gate, where no approval comes. -/
def muted : (x : Bytes ⊕ Q) → Gate p → Mover R (Two (fun _ => Out) R x × Gate p)
  | .inl z, G => d.step (.inl z) G
  | .inr x, G => d.step (.inr (.inl x)) G
theorem serve_silent (A : Mover R α) (G : Gate p) : (silent A).serve d.step G = A.serve d.muted G := by
  unfold silent
  rw [serve_via]
  congr 1
  funext x G
  rcases x with z | x <;> exact serve_call ..
theorem gated_silent (A : Mover R α) : d.gated (silent A) = A.serve d.muted {} := d.serve_silent A {}
/-- No approval is added. -/
theorem muted_given (A : Mover R α) (G : Gate p) : Leaves (fun r => r.2.given = G.given) (A.serve d.muted G) := by
  refine Ends.serve (I := fun G' : Gate p => G'.given = G.given) (fun x G' e => ?_) A rfl
  rcases x with z | x
  · exact fun _ => e
  · rcases d.step_cases x G' with ⟨-, s⟩ | ⟨y, -, -, s⟩ <;> rw [muted, s]
    · exact fun _ => (Gate.join_given ..).trans e
    · exact e
/-- The gate makes no call of a new kind. -/
theorem only_muted {T : Bytes ⊕ Q → Prop} {A : Mover R α} (h : Only T A) (G : Gate p) : Only T (A.serve d.muted G) := by
  induction A generalizing G with
  | ret a => trivial
  | draw l k ih => exact fun b e => ih b (h b e) G
  | ask x k ih =>
    refine MoulinTables.Honest.only_bind (c := d.muted x G) ?_ fun r => ih r.1 (h.2 _) r.2
    rcases x with z | x
    · exact ⟨h.1, fun _ => trivial⟩
    · rcases d.step_cases x G with ⟨-, s⟩ | ⟨y, -, -, s⟩ <;> rw [muted, s]
      · exact ⟨h.1, fun _ => trivial⟩
      · trivial
/-- The call asks for no body and no term for a key. -/
def Passes (x : Bytes ⊕ Q) : Prop := ∀ y, x = .inr y → d.opens y = none
/-- A part whose calls all pass runs as with no gate. -/
theorem law_passes {A : Mover R α} (h : Only d.Passes A) (g : (x : Bytes ⊕ Q) → σ → PMF (Two (fun _ => Out) R x × σ)) (G : Gate p) (s : σ) :
    lawWith g (Prod.fst <$> A.serve d.muted G) s = lawWith g A s := by
  induction A generalizing G s with
  | ret a => rfl
  | draw l k ih => exact bind_congr_support l fun b e => ih b (h b e) G s
  | ask x k ih =>
    rw [Prog.ask_eq, serve_seq, serve_call, map_bind]
    rcases x with z | x
    · exact congrArg (g _ s).bind (funext fun r => ih r.1 (h.2 _) G r.2)
    · rw [muted, d.step_open (by simp [h.1 x rfl])]
      exact congrArg (g _ s).bind (funext fun r => ih r.1 (h.2 _) _ r.2)
theorem mem_passes {A : Mover R α} (h : Only d.Passes A) {g : (x : Bytes ⊕ Q) → σ → PMF (Two (fun _ => Out) R x × σ)} {G : Gate p} {s : σ} {r}
    (hr : r ∈ (lawWith g (A.serve d.muted G) s).support) : (r.1.1, r.2) ∈ (lawWith g A s).support :=
  d.law_passes h g G s ▸ mem_lawWith_map.2 ⟨r, hr, rfl⟩
end Door

end LateApproval
