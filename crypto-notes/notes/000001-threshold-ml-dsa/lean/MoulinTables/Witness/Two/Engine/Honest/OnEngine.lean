import MoulinTables.Witness.Two.Engine.Honest.Batch
import SeedEngine.Statement.Honest

/-! # A batch passes on the real engine

The batch is the first one of the engine's game, with the honest environment of `SeedEngine/Statement/Honest`. Corrupt parties run honest code on any
known streams. -/
noncomputable section
namespace MoulinTables.Two.Run.Honest
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting _root_.MoulinTables.Two.Run.Frame Over
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f}

variable {X : F.Rules C C'} {o : F.Order} {s ring gram known write lead back}
theorem plan_fits (fits : o.Fits) (lay : ∀ ν, X.layout { o with salt := ν } = X.layout o) (nl : ¬ (o.program (X.layout o)).Linked)
    (rd : ∀ P r y, (∀ b, y (.coin b) = 0) → X.read P r (write r y) = some y) (bk : let P := o.program (X.layout o)
      ∀ x b, P.bundle x = some b → ∀ τ : F.Values, back x b (P.joined b (fun x' => (F.kind _).up (τ x')) (P.maskSlot x)) = τ x) :
    (plan X o s ring gram known write lead back).Fits X.profile := by
  refine ⟨fun ν _ => (if_pos fits).trans (by rw [lay]; rfl), fun _ c => c.elim, fun _ _ => trivial, fun k' l h => ?_, fun k' l v y h => ?_,
    fun r y _ _ w => rd _ _ _ fun b => by rw [← w.1]; exact if_neg fun z => z.2.1 (z.1.symm.trans (if_neg nl)), bk⟩
  · cases k' with
    | ring n => exact (congrArg Option.isSome (if_pos h.2)).trans rfl
    | wide => rfl
    | _ => exact l.elim
  · cases k' with
    | ring n =>
      simp only [plan, storeOf] at h
      split_ifs at h
      cases h
      have := (Proof.fills _ _ F.words.pts _ (F.words.isSlot l.1) C'.1 (Sum.elim s.1 s.2 l.2 : ℤ) (ring l)).1
      rw [C'.2] at this
      exact ⟨intCast_mem _ _, this⟩
    | wide =>
      cases h
      have := (Proof.fills _ _ F.ptsL _ F.zeroL C'.1 (F.up (gainOf p s l)) (gram l)).1
      rw [C'.2] at this
      exact ⟨⟨_, rfl⟩, this⟩
    | _ => exact l.elim
theorem plan_tight {L : F.Layout C C'} (x) : (o.program L).target x = none := by
  by_cases z : o.Has x.index
  · cases x <;> simp only [Program.target, Order.program, Order.role, if_pos z]
  · simp only [Program.target, Order.program, Order.role, if_neg z]
theorem plan_accepts (good : ProgramGood) {k ε} (J : Joined X k ε) (t a) : ¬ (plan X o s ring gram known write lead back).Refused t a := by
  rintro (⟨r, -, -, ⟨d, -, h⟩, bad⟩ | ⟨-, l, -⟩)
  · refine bad fun e x => ?_
    by_cases z : o.Has (Spot.square (F := F) x).index
    · have role : (plan X o s ring gram known write lead back).prog.role (.square x) = .opened _ (MoulinCores.Run.squared (rootWire x)) .fixed := if_pos z
      simp only [Program.pub, role, Program.before]
      split_ifs with c
      · have := h (.square x) (Nat.le_of_lt_succ c)
        rw [role] at this
        rw [this]
        simp only [Program.truth, Program.masked, role]
        exact square_even ..
      · simp [parity]
    · have role : (plan X o s ring gram known write lead back).prog.role (.square x) = .idle := if_neg z
      simp [Program.pub, role, parity]
  · exact ((good p F C C' X J.frame J.rules).2 o).2 l
theorem passesOnEngine (good : ProgramGood) (sets : ∀ (p : Profile) (F : Frame p) C C', 1 ≤ p.f → C ⊆ C'.1 → (F.setting C C').Ok)
    (engine : PassesAlways) : PassesOnEngine := fun p F C C' X _ _ o _ _ _ _ _ _ _ J fits lay rd bk =>
  engine _ (sets p F C C' J.sets.1 J.sets.2) X.profile _ _ ((good p F C C' X J.frame J.rules).1.good (.inl o) _ (if_pos fits)).1
    (plan_fits fits lay ((good p F C C' X J.frame J.rules).2 o).2 rd bk) (plan_accepts good J)

end MoulinTables.Two.Run.Honest
