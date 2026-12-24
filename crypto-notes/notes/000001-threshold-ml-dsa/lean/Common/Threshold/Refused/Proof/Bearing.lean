import Common.Threshold.Refused.Statement.Bearing
import Common.Threshold.Refused.Proof.Logs
/-! # The model that bears all corrupt parties -/
noncomputable section
namespace Common.Threshold.Refused.Proof
open Classical Finset Function Common Common.Threshold
variable {τ : Types} {O α : Type} {RO : O → Type} {S : Scheme τ O RO} {M : Model S} {w : Log S}

theorem answer_bearing : M.bearing.answer = M.answer := by funext x g; cases x <;> rfl
theorem adv_bearing (E C) (win : Goal S α) (A) : M.bearing.adv E C win A = M.adv E C win A := by
  simp only [Model.adv, Model.game, Model.play, answer_bearing]
theorem protects_bearing {strict h} : M.bearing.Protects w strict h ↔ w.Born h := and_iff_left fun _ _ => trivial
theorem line_bearing {strict h h'} : M.bearing.Line w strict h h' ↔ M.Line w strict h h' := by
  constructor <;> intro l <;> induction l with
  | first => exact .first
  | next _ a m p ih => exact .next ih a m p
theorem new_bearing {did exact level f} : M.bearing.New w did exact level f ↔ M.New w did exact level f :=
  forall_congr' fun _ => imp_congr line_bearing Iff.rfl
theorem forged_le_bearing (level) {P P' : Log S → Forgery τ → Prop} (h : ∀ w f, P w f → P' w f) (E C A) :
    M.adv E C (M.forged level P) A ≤ M.adv E C (M.bearing.forged level P') A := by
  refine adv_le (fun f g => ?_) E C A
  simp only [Model.forged, Model.valid, LawfulMonad.bind_assoc, pure_bind]
  exact Prog.Le.bind fun v => Prog.Le.ret fun ⟨⟨a, b⟩, c⟩ => ⟨⟨a, protects_bearing.2 b.1⟩, h _ _ c⟩
/-- If the corrupt parties stay below the threshold on the key's line, a message that is new at any level is new at level 4. -/
theorem new_four {did level f} (few : ∀ h, M.Line w true f.origin h → #{c ∈ h.com.parties | ¬ M.Honest w h c} < h.com.T)
    (n : M.New w did false level f) : M.New w did false 4 f := by
  have one {h P} (l : M.Line w true f.origin h) (e : M.Enough w h P) : ∃ c ∈ h.com.parties, P c := by
    obtain ⟨c, m, v⟩ := exists_mem_notMem_of_card_lt_card ((few h l).trans_le e)
    exact ⟨c, (mem_filter.1 m).1, (mem_filter.1 m).2.resolve_right fun a => v (mem_filter.2 ⟨(mem_filter.1 m).1, a⟩)⟩
  have line {h} (s) (l : M.Line w true f.origin h) : M.Line w s f.origin h := by
    cases s
    swap; · exact l
    induction l with
    | first => exact .first
    | next l a m p ih => exact .next ih ⟨a.choose, one l a.choose_spec⟩ m p
  rintro h l ⟨r, x, e, y, -⟩
  refine n h (line _ l) ?_
  fin_cases level
  · exact ⟨r, x, one l e⟩
  · exact e.trans (card_le_card fun c hc => mem_filter.2 ⟨(mem_filter.1 hc).1, (mem_filter.1 hc).2.imp_left fun d => ⟨r, x, d⟩⟩)
  · exact ⟨r, x, e⟩
  · exact ⟨r, x, e, fun c m u _ => y c m u, nofun⟩
  · exact ⟨r, x, e, y, nofun⟩
theorem bearingPlain : BearingPlain := fun τ O RO S M => by
  refine ⟨fun α C A => by simp only [Model.play, answer_bearing], fun w strict h => ⟨protects_bearing, fun _ => line_bearing⟩,
    fun _ _ _ _ _ => new_bearing, fun E C level => ⟨fun A => ⟨forged_le_bearing level (fun _ _ => new_bearing.2) E C A,
      forged_le_bearing level (fun _ _ => new_bearing.2) E C A,
      forged_le_bearing level (fun _ _ n y => new_bearing.2 (n y)) E C A⟩, fun K A => ?_⟩⟩
  refine adv_le (fun ⟨f, s⟩ g => ?_) E C A
  simp only [Model.strong, Model.valid, LawfulMonad.bind_assoc, pure_bind]
  exact Prog.Le.bind fun _ => Prog.Le.bind fun _ => Prog.Le.bind fun _ => Prog.Le.bind fun _ => Prog.Le.ret
    fun ⟨⟨a, b⟩, c⟩ => ⟨⟨a, protects_bearing.2 b.1⟩, c.imp_left new_bearing.2⟩
end Common.Threshold.Refused.Proof
