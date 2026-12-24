import OutsideTables.Proof.Wire.Ends.Real.Ahead

/-! # The game is the caller beside the real board, once MACs hold -/
noncomputable section
namespace OutsideTables.Wire.Ends
open Common Common.KeyOnly Finset Function Classical Real
open MoulinCores (Sim)
open MoulinTables.Wire.Ends.Real (ahead)
open scoped ENNReal
variable {p : Profile} {R : Rings p} (g : (z : U R) → UV R z) {σ τ : Type}

namespace Real
/-- A host for moves, beside the hash. -/
def up (k : (x : Move R) → σ → PMF (x.Reply × σ)) : (x : Bytes ⊕ Move R) → σ → PMF (Two (fun _ => Out) Move.Reply x × σ)
  | .inl z, s => .pure (hashOf g z, s)
  | .inr x, s => k x s
theorem host_up (k : (x : Move R) → σ → Low R (x.Reply × σ)) : (fun x s => fixed g (hostOf k x s)) = up g fun x s => fixed g (k x s) := by
  funext x s; cases x <;> rfl
theorem sim_up {k : (x : Move R) → σ → PMF (x.Reply × σ)} {k' : (x : Move R) → τ → PMF (x.Reply × τ)} {Rel : σ → τ → Prop}
    (h : ∀ x s t, Rel s t → Coupled (fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2) 1 0 (k x s) (k' x t)) : Sim Rel (up g k) (up g k') := fun x s t r => by
  cases x with
  | inl z => exact .pure ⟨rfl, r⟩
  | inr x => exact h x s t r
end Real

theorem stepReal (keeps : PartKeeps) : StepReal := fun p R C C' Cs cap ε ε' α E P' g fine => by
  rw [strictGame, boardGame, fixed_whole, fixed_whole]
  refine mean_mono _ fun key _ => ?_
  have K := keeps p R C C' Cs cap ε ε' key (hashOf g) fine
  let φ (a : α) (s : State R) : ℝ≥0∞ := fixed g (ending E key a (s.desk.book, s.vault)) True
  have one (a s) : φ a s ≤ 1 := PMF.coe_le_one _ _
  have c₁ := (sim_up g (k := strict g C C' Cs cap key) (k' := late g C C' Cs cap key) (Rel := fun s u => u.1 = State.noised s u.1.noise)
    fun x s ⟨t, L⟩ h => by dsimp only at h; rw [h]; exact strict_late x _ L).run P' (s := {}) (t := ({}, [])) rfl
    (fun r => φ r.1 r.2) (fun r => φ r.1 r.2.1) (fun _ => one ..) fun r r' ⟨e, h⟩ => by rw [e, h]; rfl
  have c₂ := ahead (G := up g (late g C C' Cs cap key)) (H := up g (soon g C C' Cs cap key)) (κ := complete C C') (I := Listed C Cs cap key)
    (fun x u h r hr => by
      cases x with
      | inl z => rwa [(PMF.mem_support_pure_iff ..).1 hr]
      | inr x => exact late_keeps K x u h r hr)
    (fun x u h F => by
      cases x with
      | inl z => simp only [Real.up, mean_pure]
      | inr x => exact late_step K x u h F)
    (fun r => φ r.1 r.2) P' ({}, []) ⟨⟨0, {}, K.first, rfl⟩, List.nodup_nil, by simp⟩
  have c₃ := (sim_up g (k := soon g C C' Cs cap key) (k' := fun x u => fixed g (boardMove C C' Cs cap key (real C C' Cs cap) x u))
    (Rel := Rel C Cs cap key) fun x s ⟨_, B⟩ ⟨e, i, z⟩ => by dsimp only at e; subst e; exact soon_board K i z x).run P' (s := {}) (t := ({}, {}))
    ⟨rfl, K.first, rfl⟩ (fun r => φ r.1 r.2) (fun r => φ r.1 r.2.1) (fun _ => one ..) fun r r' ⟨e, h⟩ => by rw [e, h.1]
  simp only [complete, mean_map, MoulinTables.Wire.Ends.Real.fill, mean_pure, show ∀ a s y, φ a (State.noised s y) = φ a s from fun _ _ _ => rfl,
    mean_const] at c₂
  rw [one_mul, add_zero] at c₁ c₃
  rw [host_up, host_up]
  exact c₁.trans (c₂.trans_le c₃)

end OutsideTables.Wire.Ends
