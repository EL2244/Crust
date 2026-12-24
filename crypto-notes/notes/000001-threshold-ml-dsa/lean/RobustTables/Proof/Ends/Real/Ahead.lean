import RobustTables.Proof.Ends.Real.Ahead.Late

/-! # The low game with late draws is the one with early draws -/
noncomputable section
namespace RobustTables.Ends.Real
open Common Common.KeyOnly MoulinTables MoulinTables.Wire Finset Function Classical
open MoulinTables.Wire.Ends (Keeps)
open MoulinTables.Wire.Ends.Real (low Both Noises hostBy commitBy plain wireHost splitOf Listed law_booked ahead)
open Firm
open scoped ENNReal
namespace Early
variable {p : Profile} {X : Firm p} {g : Bytes → Out} (N : Drawing X.R) {C C' : Finset p.Party} {Q : ℕ} {key : Key}

theorem late_abs (x : Wire.Move X.R) (u : (Both X.R × Cells X) × Noises p × List Name) :
    (hostBy g C C' Q key (late N) (.inr x) u).map (fun r => ((r.1, r.2.1.1), r.2.1.2)) = lawWith (low g) (moveBy N C C' Q key x u.1.1) u.1.2 := by
  obtain ⟨⟨⟨W, V⟩, t⟩, z⟩ := u
  cases x with
  | commit j a =>
    simp only [hostBy, moveBy, commitBy]
    split
    · rw [lawWith_seq, law_booked, PMF.bind_map, PMF.map_bind]
      refine congrArg _ (funext fun o => ?_)
      simp only [comp_apply]
      split
      · rw [lawWith_sample_seq, late, PMF.bind_map, PMF.map_bind]
        refine congrArg _ (funext fun y => ?_)
        simp only [comp_apply, bind_pure_comp, lawWith_map, PMF.map_comp]
        rfl
      · simp only [lawWith_pure, PMF.pure_map]
    · simp only [lawWith_pure, PMF.pure_map]
  | _ =>
    simp only [hostBy, plain, under, wireHost, moveBy, PMF.map_comp]
    exact PMF.map_id _
/-- The state of the low game. -/
def shown {σ : Type} (u : (Spare × Seen p) × (Both X.R × Cells X) × σ) : (Spare × X.Core × Vault p) × Cells X :=
  ((u.1.1, ⟨u.2.1.1.1, u.1.2⟩, u.2.1.1.2), u.2.1.2)
theorem dress_abs (x : Bytes ⊕ X.Low) (u : (Spare × Seen p) × (Both X.R × Cells X) × Noises p × List Name) :
    (dress g C' key (hostBy g C C' Q key (late N)) x u).map (fun r => (r.1, shown r.2)) = lowBy g C' key (moveBy N C C' Q key) x (shown u) := by
  obtain ⟨⟨U, S⟩, ⟨⟨W, V⟩, t⟩, z⟩ := u
  rcases x with x | x | _ | _ | _ | _
  · simp only [dress, hostBy, plain, wireHost, lowBy, under, lowHost, lawWith_map, PMF.map_comp, shown]
    rfl
  · simp only [dress, lowBy, under, lowHost, shown, lowMove_wire]
    split
    · rw [lawWith_map, ← late_abs N x (((W, V), t), z)]
      simp only [PMF.map_comp]
      rfl
    · simp only [lawWith_pure, PMF.pure_map]
  all_goals simp only [dress, lowBy, under, lowHost, shown, lowMove, lawWith_map, lawWith_pure, PMF.pure_map, PMF.map_comp]
  all_goals rfl

variable (K : Keeps (R := X.R) C C' Q g key)
include K
theorem dress_keeps (x : Bytes ⊕ X.Low) (u : (Spare × Seen p) × (Both X.R × Cells X) × Noises p × List Name) (h : Listed g C key u.2) :
    ∀ r ∈ (dress g C' key (hostBy g C C' Q key (late N)) x u).support, Listed g C key r.2.2 := by
  intro r hr
  rcases x with x | x | _ | _ | _ | _
  · obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact late_keeps K _ _ h w hw
  · simp only [dress] at hr
    split at hr
    · obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact late_keeps K _ _ h w hw
    · rw [(PMF.mem_support_pure_iff ..).1 hr]; exact h
  all_goals
    obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact h
theorem dress_step (x : Bytes ⊕ X.Low) (u : (Spare × Seen p) × (Both X.R × Cells X) × Noises p × List Name) (h : Listed g C key u.2) (F : _ → ℝ≥0∞) :
    mean (dress g C' key (hostBy g C C' Q key (late N)) x u) (fun r => mean ((complete N C r.2.2).map (r.2.1, ·)) fun t => F (r.1, t)) =
      mean ((complete N C u.2).map (u.1, ·)) fun t => mean (dress g C' key (hostBy g C C' Q key (soonBy N C)) x t) F := by
  rcases x with x | x | _ | _ | _ | _
  · simp only [dress, mean_map]
    exact (late_step K (.inl x) u.2 h fun r => F (r.1, u.1, r.2))
  · have := late_step (N := N) K (.inr x) u.2 h fun r => F (r.1, (past u.1.1 x, noted u.1.2 r.2.1.1.1 x r.1), r.2)
    simp only [complete, mean_map, dress] at this ⊢
    split
    · simp only [mean_map]; exact this
    · simp only [mean_pure]
  all_goals
    simp only [complete, mean_map, dress]
    exact mean_comm ..
end Early

theorem partAhead : PartAhead := fun p X g N C C' Q key α A t φ => by
  have K : Keeps (R := X.R) C C' Q g key := Wire.Ends.partKeeps p X.R C C' Q g key
  have l : Listed (R := X.R) g C key ((({}, {}), t), 0, []) := ⟨⟨0, _, _, K.first⟩, List.nodup_nil, by simp⟩
  have a := ahead (κ := fun u => (Early.complete N C u.2).map (u.1, ·)) (I := fun u => Listed g C key u.2) (Early.dress_keeps N K) (Early.dress_step N K)
    (fun r => φ r.1 ⟨r.2.2.1.1.1, r.2.1.2⟩ r.2.2.1.1.2) A (({}, fun _ _ => none), (({}, {}), t), 0, []) l
  simp only [Early.complete, mean_map, mean_const, Wire.Ends.Real.fill, mean_pure] at a
  have b := lawWith_abs Early.shown (Early.dress_abs (g := g) (C := C) (C' := C') (Q := Q) (key := key) N) A (({}, fun _ _ => none), (({}, {}), t), 0, [])
  rw [show Early.shown (X := X) (({}, fun _ _ => none), (({}, {}), t), (0 : Noises p), ([] : List Name)) = (({}, {}, {}), t) from rfl] at b
  rw [← a, ← b, mean_map]
  rfl

end RobustTables.Ends.Real
