import Common.Channels.Statement.Goals
import Common.Channels.Proof.GlueReal
/-! # The notions of unforgeability on the plain log -/
noncomputable section
namespace Common.Channels
open Classical Common.Threshold Prog
variable {τ : Types} [LinearOrder τ.Id] {O : Type} {RO : O → Type} {ρ : Rounds τ.Id} {P : Protocol τ O RO ρ} {Γ : Suite ρ}
  (M : Model P.onBoard) (w : Log (Real P Γ))
theorem started_eq : w.Started = (plain w).Started := by funext i n t; exact propext (started_plain w i n t).symm
theorem corrupt_eq : w.Corrupt = (plain w).Corrupt := by
  funext i
  simp only [Log.Corrupt, plain, List.mem_map, eq_iff_iff]
  exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨e, h, c⟩ => by cases e <;> cases c; exact h⟩
theorem noted_eq : w.Noted = (plain w).Noted := by
  funext i n y
  simp only [Log.Noted, plain, List.mem_map, eq_iff_iff]
  refine ⟨fun ⟨x, o, m, h, k⟩ => ⟨_, _, m, ⟨_, h, rfl⟩, k⟩, fun ⟨x, o, m, ⟨e, h, c⟩, k⟩ => ?_⟩
  cases e <;> cases c
  exact ⟨_, _, _, h, k⟩
theorem party_eq : w.Party = (plain w).Party := rfl
theorem honest_eq : (wired M).Honest w = M.Honest (plain w) := by
  funext h c; simp only [Model.Honest, party_eq, corrupt_eq, noted_eq, wired]
theorem enough_eq : (wired M).Enough w = M.Enough (plain w) := by funext h p; simp only [Model.Enough, honest_eq]
theorem agreed_eq : (wired M).Agreed w = M.Agreed (plain w) := by
  funext s h n; simp only [Model.Agreed, enough_eq, party_eq, started_eq]
theorem reach_eq : (wired M).Reach w = M.Reach (plain w) := by
  funext s h₀ h
  refine propext ⟨fun l => ?_, fun l => ?_⟩
  · induction l with
    | first => exact .first
    | next _ a ih => exact .next ih (agreed_eq M w ▸ a)
  · induction l with
    | first => exact .first
    | next _ a ih => exact .next ih ((agreed_eq M w).symm ▸ a)
theorem line_eq : (wired M).Line w = M.Line (plain w) := by
  funext s h₀ h
  refine propext ⟨fun l => ?_, fun l => ?_⟩
  · induction l with
    | first => exact .first
    | next _ a c b ih => exact .next ih (agreed_eq M w ▸ a) c (started_eq w ▸ noted_eq w ▸ b)
  · induction l with
    | first => exact .first
    | next _ a c b ih => exact .next ih ((agreed_eq M w).symm ▸ a) c ((started_eq w).symm ▸ (noted_eq w).symm ▸ b)
theorem protects_eq : (wired M).Protects w = M.Protects (plain w) := by
  funext s h; simp only [Model.Protects, Model.Fit, Log.Born, honest_eq, reach_eq, party_eq, started_eq, noted_eq]; rfl
theorem approved_eq : w.Approved = (plain w).Approved := by funext c r; simp only [Log.Approved, party_eq, started_eq]
theorem released_eq : w.Released = (plain w).Released := by
  funext y c r; simp only [Log.Released, party_eq, started_eq, noted_eq]
theorem answered_eq : w.Answered = (plain w).Answered := by funext c r; simp only [Log.Answered, released_eq]
theorem echoed_eq : w.Echoed = (plain w).Echoed := by funext c r; simp only [Log.Echoed, party_eq, noted_eq]
theorem trivial_eq : (wired M).Trivial w = M.Trivial (plain w) := by
  funext did x h m; simp only [Model.Trivial, enough_eq, honest_eq, echoed_eq, answered_eq]
theorem new_eq : (wired M).New w = M.New (plain w) := by
  funext did x level f; simp only [Model.New, trivial_eq, line_eq]
theorem valid_eq (l f) : (wired M).valid w l f = M.valid (plain w) l f := by
  simp only [Model.valid, protects_eq, via_self]; rfl
theorem forgeries_of (h : Realizes) : Forgeries := by
  intro τ _ O RO ρ P Γ M E C level n q b v₀ z
  have step {α : Type} (win : Goal P.onBoard α) (win' : Goal (Real P Γ) α) (A) (B : Budget P Γ A n q b)
      (e : (onLog win z).onBoard = win) (e' : ∀ a g, win' a g = onLog win z a (plain g.log)) :
      (wired M).adv E C win' A ≤ M.adv E C win (simulator b A) + price M E C (onLog win z) A n q b v₀ := by
    have := h τ O α RO ρ P Γ M E C (onLog win z) A n q b v₀ B
    rw [e, show (onLog win z).onWire = win' from funext fun a => funext fun g => (via_self _).trans (e' a g).symm] at this
    simpa only [price, add_assoc] using this
  refine ⟨fun A B => ⟨step _ _ A B rfl fun a g => ?_, step _ _ A B rfl fun a g => ?_, step _ _ A B rfl fun a g => ?_⟩,
    fun K A B => step _ _ A B rfl fun a g => ?_⟩
  · simp only [Model.unapproved, Model.forged, onLog, valid_eq, new_eq, approved_eq]
  · simp only [Model.unanswered, Model.forged, onLog, valid_eq, new_eq, answered_eq]
  · simp only [Model.unreleased, Model.forged, onLog, valid_eq, new_eq, released_eq]
  · simp only [Model.strong, onLog, valid_eq, new_eq, released_eq, realMarks, via_self]; rfl
end Common.Channels
