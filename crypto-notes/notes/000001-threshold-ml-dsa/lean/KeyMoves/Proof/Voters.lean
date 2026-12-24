import KeyMoves.Proof.Base

/-! # Voters of a chain, and induction on a course -/
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} {D : Design T} {C : Picks T} {k : ℕ → T.V} {st s s' : State T} {tr : List (State T)} {p q n m : ℕ} {r r' : Run T}

theorem voters_prefix (K : Com T) {l l' : List (Block T)} (h : l <+: l') : voters K l <+: voters K l' := by
  obtain ⟨t, rfl⟩ := h
  induction l generalizing K with
  | nil => exact List.nil_prefix
  | cons b l ih => exact (List.prefix_cons_inj _).2 (ih _)
theorem After.mono {v v' : List (Com T)} {K K' : Com T} (h : v <+: v') (a : After v K K') : After v' K K' := by
  obtain ⟨t, rfl⟩ := h
  have hK : K ∈ v := List.idxOf_lt_length_iff.1 (a.2.trans (List.idxOf_lt_length_iff.2 a.1))
  exact ⟨List.mem_append_left _ a.1, by rw [List.idxOf_append_of_mem hK, List.idxOf_append_of_mem a.1]; exact a.2⟩

/-- Induction on the newest state with all older ones. -/
@[elab_as_elim] theorem Trace.onHead {P : State T → List (State T) → Prop} (h0 : P {} []) (stay : ∀ s tr, P s tr → P s (s :: tr))
    (hs : ∀ s tr x o s', Trace D C k (s :: tr) → P s tr → Can (KeyMoves.step D C k x s) (o, s') → P s' (s :: tr))
    (h : Trace D C k (st :: tr)) : P st tr := by
  generalize e : st :: tr = l at h
  induction h generalizing st tr with
  | start => cases e; exact h0
  | step h c ih => cases e; exact hs _ _ _ _ _ h (ih rfl) c
  | stay h ih => cases e; exact stay _ _ (ih rfl)
/-- Induction for a property of one state. -/
@[elab_as_elim] theorem Trace.onState {P : State T → Prop} (h0 : P {})
    (hs : ∀ s tr x o s', Trace D C k (s :: tr) → P s → Can (KeyMoves.step D C k x s) (o, s') → P s') (h : Trace D C k tr) (e : s ∈ tr) : P s := by
  induction h with
  | start => cases List.mem_singleton.1 e; exact h0
  | step h c ih =>
    rcases List.mem_cons.1 e with rfl | e
    · exact hs _ _ _ _ _ h (Trace.onHead (P := fun s _ => P s) h0 (fun _ _ h => h) hs h) c
    · exact ih e
  | stay h ih => exact ih (by simpa using e)

end KeyMoves
