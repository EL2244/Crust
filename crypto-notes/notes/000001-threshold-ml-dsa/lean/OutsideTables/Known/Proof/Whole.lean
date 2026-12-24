import OutsideTables.Known.Proof.Moves
import MoulinCores.Proof.Counts

/-! # Both games agree -/
noncomputable section
namespace OutsideTables.Wire.Known
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinCores (Costs costs_iff)
variable {p : Profile} {R : Rings p} {C C' : Finset p.Helper} {Cs : Finset p.Holder} {cap : ℕ} {κ : (z : Table R) → z.Val} {α : Type}

theorem same_run (key : Key) (P' : Player R α) : (fun r => (r.1, r.2.1.book, r.2.2)) <$> run C C' Cs cap κ key P' =
    (fun r => (r.1, r.2.1.book, r.2.2)) <$> Wire.run C C' Cs cap key (shifted C Cs κ P') := by
  have e := serve_abs_on Filing (abs Cs κ) (h' := fun x u => (fun r => (r.1.1, r.1.2, r.2)) <$> (shift C Cs κ x u.1).serve (bare C C' Cs cap key) u.2)
    (step (C := C) (C' := C') (cap := cap) (key := key)) P' ({}, {}) fun _ n => (n rfl).elim
  have t : (fun r => (r.1, r.2.1.book, r.2.2)) <$> P'.serve (full C C' Cs cap key κ) ({}, {}) =
      (fun r => (r.1, r.2.1.book, r.2.2)) <$> (shifted C Cs κ P').serve (bare C C' Cs cap key) ({}, {}) := by
    rw [shifted, serve_map, serve_serve_pair]
    refine Eq.trans ?_ (congrArg (_ <$> _ <$> _ <$> ·) e)
    simp only [Functor.map_map]; rfl
  have a (c : With R Bytes (fun _ => Out) (α × Desk R × Vault p)) : (fun r => (r.1, r.2.1.book, r.2.2)) <$> aside Table.law c =
      aside Table.law ((fun r => (r.1, r.2.1.book, r.2.2)) <$> c) := by
    simp only [aside, serve_map, Functor.map_map]
  exact (a _).trans ((congrArg (aside Table.law) t).trans (a _).symm)
theorem costs_shift {c : Bytes ⊕ Move R → ℕ} (h : ∀ a b ν ν', c (.inr (.hand a b ν)) = c (.inr (.hand a b ν')))
    (h' : ∀ j b w s m m', c (.inr (.take j b w s m)) = c (.inr (.take j b w s m'))) (x t) : Costs c (shift C Cs κ x t) (c x) := by
  rcases x with z | x
  · exact (Costs.call le_rfl).map
  cases x with
  | hand a b ν => simp only [shift]; cases t b; exacts [trivial, (Costs.call (h ..).le).map]
  | take => exact Costs.ite trivial (Costs.call (h' ..).le).map
  | answer => exact Costs.ite trivial (Costs.call le_rfl).map
  | call x => cases x <;> first | exact Costs.ite (Costs.call le_rfl).map trivial | exact (Costs.call le_rfl).map
  | _ => exact (Costs.call le_rfl).map
theorem shifts : Shifts := fun _ _ C C' Cs cap κ _ P' => ⟨fun key => same_run key P', fun _ _ _ _ h => by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact costs_iff.1 (Costs.map (Costs.serve (costs_shift (fun _ _ _ _ => rfl) fun _ _ _ _ _ _ => rfl) (costs_iff.2 h.1) _))
  · exact costs_iff.1 (Costs.map (Costs.serve (costs_shift (fun _ _ _ _ => rfl) fun _ _ _ _ _ _ => rfl) (costs_iff.2 h.2.1) _))
  · exact costs_iff.1 (Costs.map (Costs.serve (costs_shift (fun _ _ _ _ => rfl) fun _ _ _ _ _ _ => rfl) (costs_iff.2 h.2.2.1) _))
  · exact costs_iff.1 (Costs.map (Costs.serve (costs_shift (fun _ _ _ _ => rfl) fun _ _ _ _ _ _ => rfl) (costs_iff.2 h.2.2.2) _))⟩
theorem same_game (P' : Player R (Bytes × Sig)) : game C C' Cs cap κ P' = Wire.game C C' Cs cap (shifted C Cs κ P') := by
  refine congrArg (sample _ >>= ·) (funext fun key => ?_)
  have := congrArg (· >>= fun r : (Bytes × Sig) × Book p × Vault p =>
    (do pure ((← accepts call 55 key.pub.pk r.1.1 r.1.2) ∧ r.2.1.key ≠ none ∧ r.1.1 ∉ r.2.1.signed) : P Prop)) (same_run (C := C) (C' := C') (Cs := Cs) (cap := cap) (κ := κ) key P')
  simpa only [bind_map_left] using this
theorem unforgeable (h : UnforgeableOnMessages) : Unforgeable := fun p R C C' Cs cap κ P' _ _ _ _ ε ε' a f c n => by
  rw [same_game]; exact h p R C C' Cs cap _ _ _ _ _ ε ε' a f c ((shifts p R C C' Cs cap κ _ P').2 _ _ _ _ n)

end OutsideTables.Wire.Known
