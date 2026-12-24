import RobustTables.Proof.Ends.Real.Wire

/-! # The low game is the caller beside the real board -/
noncomputable section
namespace RobustTables.Ends
open Common Common.KeyOnly MoulinTables MoulinTables.Wire Finset Function Classical
namespace Real
open MoulinTables.Wire.Ends (State Inv)
open MoulinTables.Wire.Ends.Real (low Both Noises hostBy below Rel both_bind both_map low_hash)
open Firm Boards
variable {p : Profile} {X : Firm p} (g : Bytes → Out) (N : Drawing X.R) (C C' : Finset p.Party) (Q : ℕ) (key : Key)

/-- The two sides hold one desk, one vault, one table and the same records. -/
def Tied (u : (Spare × Seen p) × (Both X.R × Cells X) × Noises p) (t : (Spare × Seen p × State X.R) × Board X.R × Cells X) : Prop :=
  u.1 = (t.1.1, t.1.2.1) ∧ Rel g C key u.2 (t.1.2.2, t.2) ∧ Side key g t.1.1 t.1.2.1 t.1.2.2
theorem step (side : PartSide) (peek : PartPeek) (x : Bytes ⊕ X.Low) (u t) (h : Tied g C key u t) :
    Coupled (fun a b => a.1 = b.1 ∧ Tied g C key a.2 b.2) 1 0 (dress g C' key (hostBy g C C' Q key (soonBy N C)) x u)
      (aboveOf g N C C' Q key (truthful C' (realBoard C C')) x t) := by
  obtain ⟨⟨U, S, s⟩, B, T⟩ := t
  obtain ⟨a, u⟩ := u
  obtain ⟨rfl, r, sd⟩ : a = (U, S) ∧ Rel g C key u (s, B, T) ∧ Side key g U S s := h
  have r' := r
  obtain ⟨rfl, i, z⟩ := r'
  dsimp only at i z
  have same (T : Cells X) : Tied g C key ((U, S), ((s.desk, s.vault), T), s.noise) ((U, S, s), B, T) := ⟨rfl, ⟨rfl, i, z⟩, sd⟩
  rcases x with y | x
  · simp only [dress, hostBy, Wire.Ends.Real.plain, aboveOf, under, Wire.Ends.Real.wireHost, outerHost, lawWith_map, lawWith_call, low_hash, PMF.pure_map]
    erw [below_hash]
    simp only [PMF.pure_map]
    exact .pure ⟨rfl, same T⟩
  cases x with
  | wire x =>
    simp only [dress, aboveOf, under, outerHost, outerLow]
    split
    swap
    · simp only [lawWith_pure, PMF.pure_map]; exact .pure ⟨rfl, same T⟩
    rename_i l
    rw [lawWith_map, truthful, below_raise, PMF.map_comp]
    have c := wire_step N (C' := C') (Q := Q) x _ s B T r
    have k := partKeeps p X g N C C' Q key x s B T i z
    refine Coupled.map ((and_right c fun o ho => side p X N C C' Q key g _ _ (Wire.Ends.Real.below_hash g C C') x U S s _ i.1 sd l o ho (k o ho).1.1).mono
      ?_ le_rfl le_rfl)
    rintro ⟨m, w⟩ ⟨⟨m', s'⟩, t'⟩ ⟨⟨rfl, e⟩, f⟩
    refine ⟨rfl, ?_, e, f⟩
    rw [show w = _ from e.1]; rfl
  | probe v k j c =>
    simp only [dress, aboveOf, under, outerHost, outerLow, lowMove, lawWith_map, probed_eq, truthful]
    erw [below_probe]
    simp only [PMF.map_comp]
    exact both_map _ fun w => ⟨propext (iff_of_eq (and_true _).symm), same _⟩
  | core =>
    simp only [dress, aboveOf, under, outerHost, outerLow, lowMove, lawWith_pure, PMF.pure_map]
    exact .pure ⟨rfl, same T⟩
  | peek j n k c =>
    simp only [dress, aboveOf, under, outerHost, outerLow, lowMove, peeked, lawWith_map, PMF.map_comp]
    cases e : S j n with
    | none => simp only [Option.elim, lawWith_pure, PMF.pure_map]; exact .pure ⟨rfl, same T⟩
    | some o =>
      simp only [Option.elim]
      split
      swap
      · simp only [lawWith_pure, PMF.pure_map]; exact .pure ⟨rfl, same T⟩
      rename_i w
      obtain ⟨v, hv, vl, -, al, J, hJ, kit⟩ := peek p X C key g U S s B j n o k i sd e w.2
      have sh : lawWith (belowOf g (truthful C' (realBoard C C'))) (post' (.inr (.inl (.show j v k c)))) (B, T) =
          (lawWith (low g) (look (.kitKeys (position o.view k).kit)) T).map
            fun r => (c = (s.desk.at' (some (.kit (position o.view k).kit))).accept C' r.1 j, B, r.2) := by
        rw [← Wire.Ends.position_list vl] at kit ⊢
        rw [truthful, below_post]
        simp only [realBoard, board, if_pos (al c), lawWith_map, PMF.map_comp, hJ, Option.elim, kit, and_true]
        rfl
      rw [hv, lawWith_map]
      erw [sh]
      rw [lawWith_seq, PMF.map_bind, PMF.map_comp, PMF.map_comp, ← PMF.bind_pure_comp]
      refine both_bind _ fun w _ => ?_
      simp only [comp_apply]
      split <;> simp only [lawWith_pure, PMF.pure_map] <;> exact .pure ⟨rfl, same _⟩
  | reveal y =>
    simp only [dress, aboveOf, under, outerHost, outerLow, lowMove, lawWith_pure, PMF.pure_map]
    exact .pure ⟨rfl, rfl, ⟨rfl, i, z⟩, sd.reveal ..⟩
end Real

theorem partReal (ahead : Real.PartAhead) (side : PartSide) (peek : PartPeek) : PartReal := fun p X N C C' Q key g α A test => by
  rw [low_game, run_outer, ahead p X g N C C' Q key α A _ fun a W V => under' g (test a W V)]
  have c := Coupled.run (Inv := fun _ => Real.Tied g C key) (c := fun _ => 0) (κ := 1) (δ := 0) le_rfl
    (fun x s t n _ r => (Real.step g N C C' Q key side peek x s t r).mono (fun _ _ e => e) (by simp) (by simp)) (p := A) (n := 0)
    (MoulinCores.Wire.Relay.spent_zero A) (s := (({}, fun _ _ => none), (({}, {}), fun _ => none, ()), 0))
    (t := (({}, fun _ _ => none, {}), {}, fun _ => none, ())) ⟨rfl, ⟨rfl, (Wire.Ends.partKeeps p X.R C C' Q g key).first, rfl⟩, Side.first ..⟩
  have := c (fun r => under' g (test r.1 ⟨r.2.2.1.1.1, r.2.1.2⟩ r.2.2.1.1.2)) (fun r => under' g (test r.1 ⟨r.2.1.2.2.desk, r.2.1.2.1⟩ r.2.1.2.2.vault))
    (fun _ => PMF.coe_le_one _ _) fun r r' ⟨e, _, i⟩ => by simp only [e, i.1, i.2.1.1, le_refl]
  rwa [pow_zero, one_mul, mul_zero, add_zero] at this

end RobustTables.Ends
