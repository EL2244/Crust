import Pingo.Witness.Programs
import Pingo.Witness.Contents
import Pingo.Ramp.Witness.Passes

/-! # Pingo under the integer programs: the premises on a covering can be met, and the game can be won -/
noncomputable section
namespace Pingo.Witness.Programs
open Classical Finset Real Common Common.Threshold Pingo.Coin Pingo.Looped JointTest

/-- The premises of `Programs.OnCover` hold together. -/
theorem cover_met {ρ : Row} (row : ρ ∈ rows) (cover : ρ.key = .covering) (turn) {C : Finset (Fin ρ.N)} (few : #C ≤ ρ.f) (h p : ℕ) :
    ∃ _ : Nonempty Scores.KeptWords, let K := Ramp.listedCover ρ turn (Ramp.program ρ (Ramp.scale ρ)); let D : ℤ := Ramp.scale ρ
    let Γ := coded ρ (Witness.few_signers row) D Unit ((given K.deal (Ramp.Spreads ρ)).map Prod.swap)
    ∃ (x : _ → K.ι) (R : ℝ) (κ : Arith Γ) (A : Adversary (whole κ) (Forgery (types Γ))), 0 < ρ.active ∧
      Ample ρ 14 1048640 ∧ (∀ c, C ⊆ K.lack (x c) c) ∧ (∀ d ∈ K.deal.support, Ramp.Spreads ρ d → AllPass ρ d) ∧
      (K.deal.toOuterMeasure {d | Ramp.Spreads ρ d}).toReal * R = 1 ∧ κ.Fit ∧
      (Witness.full h p).Covers A ∧ (Witness.full h p).relayed.Capped h p := by
  have := Scores.printedHolds.1
  refine ⟨this, ?_⟩
  intro K D Γ
  obtain ⟨x, R, hx, rate⟩ := Ramp.Witness.cover_checked row cover turn few
  obtain ⟨κ, fit⟩ := Witness.arith_met (Γ := Γ) row
  have size := (Coin.Proof.rowSizes.2 ρ row).active.1
  exact ⟨x, R, κ, Witness.idle κ, by omega, (Witness.ample_met.1 ρ row).1, hx, (Ramp.listed ρ row cover turn).2.2.2, rate, fit,
    Witness.idle_covers κ _, Witness.full_capped h p⟩

variable {Γ : Family}
def hashW (κ : Arith Γ) (y : Bytes) : Prog (Move (whole κ)) Move.Reply Out :=
  call (Q := Move (whole κ)) (R := Move.Reply) (.oracle (.inl (Folding.Call.other (.fips y))))
def keyW (κ : Arith Γ) (m : Bytes) : Adversary (whole κ) (Forgery (types Γ)) := fun v => do
  let mu ← digest (hashW κ) v.1.key.pk (format ([], m)); let o ← hashW κ (mu ++ w1Encode 0)
  pure ⟨holding v.1, ([], m), take 48 o, 0, fun _ => false⟩
abbrev modelW (κ : Arith Γ) : Model (whole κ) := .static fun _ => Γ.row.f
theorem protectsW (κ : Arith Γ) {C : Finset (Party Γ)} (p : Public Γ.X) (few : #C ≤ Γ.row.f) (lt : Γ.row.f < Γ.row.T) :
    (modelW κ).Protects (⟨p, C.toList.map .corrupt⟩ : Log (whole κ)) (strictAt 4) (holding p) := by
  have hon (h c) : (modelW κ).Honest (⟨p, C.toList.map .corrupt⟩ : Log (whole κ)) h c ↔ c ∉ C := by
    simp [Model.Honest, Log.Party, Model.static, Log.Corrupt]
  refine ⟨.inl rfl, fun k hk => ?_⟩
  obtain rfl : k = holding p := by
    induction hk with
    | first => rfl
    | next _ a ih =>
      subst ih
      obtain ⟨aux, e⟩ := a
      have e' : (modelW κ).Enough _ (holding p) _ := e
      rw [Model.Enough] at e'
      refine absurd (e'.trans (card_le_card (t := C) fun i hi => ?_)) (few.trans_lt lt).not_ge
      simpa [hon, Log.Party, Log.Started] using (mem_filter.1 hi).2
  have : #{c ∈ (holding p : Holding (types Γ)).com.parties | ¬ (modelW κ).Honest (⟨p, C.toList.map .corrupt⟩ : Log (whole κ)) (holding p) c} ≤ Γ.row.f :=
    (card_le_card fun i hi => by simpa [hon] using (mem_filter.1 hi).2).trans few
  exact ⟨this.trans_lt lt, this⟩
theorem winsW (κ : Arith Γ) {C : Finset (Party Γ)} (m : Bytes) (zero : ∀ d ∈ Γ.deal.support, d.1 = 0) (few : #C ≤ Γ.row.f)
    (lt : Γ.row.f < Γ.row.T) : Contents.wholeForgery Γ κ C (keyW κ m) = 1 := by
  refine Witness.pr_one _ fun g a _ ⟨s, x, parts⟩ hd tapes _ fair _ pages _ => ?_
  obtain rfl : s = 0 := zero _ hd
  show ((_ ∧ (_ ∧ _) ∧ _) ∧ _) ∧ _
  refine ⟨⟨⟨by simp, ⟨?_, ?_⟩, ?_⟩, protectsW κ _ few lt⟩, fun ⟨x, _, all⟩ => ?_⟩
  · simp [size, centred]
  · refine congrArg (take 48) (congrArg (fun y => (g (.inl (.other (.fips y))) : Out)) (congrArg₂ (· ++ ·) rfl (congrArg w1Encode ?_)))
    exact (Witness.high_zero a.2 _).symm
  · simp [Common.weight]
  · obtain ⟨j, hj⟩ := Witness.Contents.some_honest (few.trans_lt lt) x.L
    simpa [Contents.bindings] using all j hj
theorem keyW_covers (κ : Arith Γ) (m : Bytes) : (⟨3, 0, 0, 0, 0, 0, 0⟩ : Budget).Covers (keyW κ m) := fun v => by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact ⟨by simp [Move.isOracle, plainStep], fun _ =>
      ⟨by simp [Move.isOracle, plainStep], fun _ => ⟨by simp [Move.isOracle, plainStep], fun _ => trivial⟩⟩⟩

/-- Control: under the programs, the engine and a dealer of the zero key, the premises of `Programs.Whole` hold and its game is won with
chance one. -/
theorem whole_won {ρ : Row} (row : ρ ∈ rows) {C : Finset (Fin ρ.N)} (few : #C ≤ ρ.f) (m : Bytes) :
    ∃ _ : Nonempty Scores.KeptWords,
    let Γ := coded ρ (Witness.few_signers row) 1 Unit (pure (0, (), fun _ _ => Witness.empty))
    let deal : PMF (Dealt Γ × Pair) := pure (((), fun _ _ => Witness.empty), 0)
    ∃ κ : Arith Γ, κ.Fit ∧ Γ.Programmed 1 (fun w => Scores.vectors w.2) C (ownParts Γ C ()) (given deal fun _ => True) ∧
    Scores.Rotations Γ.tw (1 + 2 ^ (-21.5 : ℝ)) (2 ^ (-169.9 : ℝ)) ∧ Ample ρ 14 1048640 ∧
    (⟨3, 0, 0, 0, 0, 0, 0⟩ : Budget).Covers (keyW κ m) ∧ Contents.wholeForgery Γ κ C (keyW κ m) = 1 := by
  have := Scores.printedHolds.1
  refine ⟨this, ?_⟩
  intro Γ deal
  obtain ⟨p, -⟩ := Witness.goal_met row few m
  have size := (Coin.Proof.rowSizes.2 ρ row).corrupt
  obtain ⟨κ, fit⟩ := Witness.arith_met (Γ := Γ) row
  refine ⟨κ, fit, ⟨⟨row, few, rfl, Scores.printedHolds.2.1, p.deal, fun d hd => ?_⟩, rfl, ⟨one_pos, fun d hd B i hi j t => ?_⟩,
    Scores.printedTurns, fun _ => id⟩, Scores.printedHolds.2.2, (Witness.ample_met.1 ρ row).1, keyW_covers κ m,
    winsW κ m (fun d hd => ?_) few (show ρ.f < ρ.T by omega)⟩
  · have f := p.fits d hd
    exact ⟨f.more, f.part, f.rests, f.shares, f.passes⟩
  · obtain rfl := (PMF.mem_support_pure_iff _ _).1 (Game.mem_given hd)
    simp [Witness.empty, Scores.scaledRest]
  · rw [(PMF.mem_support_pure_iff _ _).1 hd]
end Pingo.Witness.Programs
