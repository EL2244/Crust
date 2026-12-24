import MoulinMajority.Witness.PackedControls.GameCoverReal
noncomputable section
namespace MoulinMajority.Packed.Ablation.Game.Cover
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinMajority.Packed.Ablation.Walk (hon num runC γC pC ridC afterW LW histK hubAt WorldAt)
open MoulinMajority.Ablation.Game (stepC)

theorem s0_three : s0 ∈ three := by decide
theorem s1_three : s1 ∈ three := by decide
theorem s2_three : s2 ∈ three := by decide

variable {T : Table Gc} {δ : Party Gc → ℕ → Pair}
variable (T δ) in
abbrev histT : ℕ → Party Gc → Message Gc := histK bareCopy tc rc T Kc (dRound δ) 0 (bareGives tc)

theorem bad_round (δ : Party Gc → ℕ → Pair) : ∀ j ∈ Gc.corrupt, (0 : Party Gc → ℕ → Pair) j = dRound δ j := fun j hj => by
  have e := Finset.mem_singleton.1 hj
  have hb : j ∉ tc.rounders := by rw [e]; exact bad_not_round
  simp [dRound, hb]

theorem hubAt18 (hgo : Goes tc (γT T δ) 17) :
    hubAt bareCopy tc rc Kc 0 0 (bareGives tc) (histT T δ) 18 = (γT T δ 18, fun j => pT T δ 18 j) :=
  Walk.hubAt_true (C := bareCopy) tcPack hgo (gvAlike_bare tc) (bad_round δ) (by omega) le_rfl
    fun e h1 he j hj => by simp [histK, hj, h1, he]

theorem three_hon {j : Party Gc} (hj : j ∈ three) : j ∈ hon tc := by
  have hj3 : j.val < 3 := (mem_filter.1 hj).2
  have hjC : j ∉ Gc.corrupt := fun h => by have e := Finset.mem_singleton.1 h; rw [e] at hj3; exact absurd hj3 (by decide)
  exact (Walk.mem_hon tc).2 (mem_sdiff.2 ⟨hu_tc j, hjC⟩)
theorem num_ne {i j : Party Gc} (hi : i ∈ three) (hj : j ∈ three) (h : i ≠ j) : num tc i ≠ num tc j := fun e =>
  h (Walk.num_inj (three_hon hi) (three_hon hj) e)

def stAt (f : Party Gc → Option OutputShares) : Uc.σ := (f, false)

def sEnd (w : World Gc) (κ : PrepResult Gc) : Uc.σ :=
  stAt (Function.update (Function.update (Function.update (fun _ => none) s0 (some (outOf w (keptT T δ s0) κ 0))) s1
    (some (outOf w (keptT T δ s1) κ 0))) s2 (some (outOf w (keptT T δ s2) κ 0)))

theorem law_real (hgo : Goes tc (γT T δ) 17) {w₀ : World Gc}
    (hw : WorldAt bareCopy Task.plan tc T (γT T δ) (pT T δ) (dRound δ) 17 w₀) :
    ∃ w₃, lawWith (stepC bareCopy.mem true Task.plan (μR T δ)) (finC bareCopy (histT T δ)) (w₀, sc) =
      PMF.pure (guessC bareCopy (histT T δ), (w₃, sEnd (T := T) (δ := δ) w₀ (ended tc (γT T δ)))) := by
  have hk := hubAt18 hgo
  have hl := hw.tables (by omega)
  have ht := hw.tags17
  have hr (j : Party Gc) (hj : j ∈ three) := hw.run_at (three_hon hj)
  set κ := ended tc (γT T δ)
  set w₁ := { w₀ with runs := w₀.runs.set (num tc s0) (keptT T δ s0), committed := [(ridC tc (γT T δ), 0)] } with hw₁
  set w₂ := { w₁ with runs := w₁.runs.set (num tc s1) (keptT T δ s1), committed := [(ridC tc (γT T δ), 0)] } with hw₂
  set w₃ := { w₂ with runs := w₂.runs.set (num tc s2) (keptT T δ s2), committed := [(ridC tc (γT T δ), 0)] } with hw₃
  set o₀ := outOf w₀ (keptT T δ s0) κ 0
  set o₁ := outOf w₀ (keptT T δ s1) κ 0
  set o₂ := outOf w₀ (keptT T δ s2) κ 0
  have ha1 : (w₀.runs.set (num tc s0) (keptT T δ s0))[num tc s1]? = some (runT T δ 17 s1) := by
    rw [List.getElem?_set_ne (num_ne s0_three s1_three (by decide))]; exact hr s1 s1_three
  have ha2 : ((w₀.runs.set (num tc s0) (keptT T δ s0)).set (num tc s1) (keptT T δ s1))[num tc s2]? =
      some (runT T δ 17 s2) := by
    rw [List.getElem?_set_ne (num_ne s1_three s2_three (by decide)),
      List.getElem?_set_ne (num_ne s0_three s2_three (by decide))]; exact hr s2 s2_three
  have e1 : stepC bareCopy.mem true Task.plan (μR T δ) (.reply (num tc s0) (γT T δ 18) (pT T δ 18 s0)) (w₀, sc) =
      PMF.pure (.quiet, w₁, stAt (Function.update (fun _ => none) s0 (some o₀))) := by
    rw [reply_real hgo s0_three w₀ sc (hr s0 s0_three) ht hl (.inl hw.passed)]; rfl
  have e2 : stepC bareCopy.mem true Task.plan (μR T δ) (.reply (num tc s1) (γT T δ 18) (pT T δ 18 s1))
      (w₁, stAt (Function.update (fun _ => none) s0 (some o₀))) =
      PMF.pure (.quiet, w₂, stAt (Function.update (Function.update (fun _ => none) s0 (some o₀)) s1 (some o₁))) := by
    rw [reply_real hgo s1_three w₁ _ ha1 ht hl (.inr rfl)]
    have n1 : Function.update (fun _ => (none : Option OutputShares)) s0 (some o₀) s1 = none := by
      rw [Function.update_of_ne (by decide)]
    simp only [stAt, n1, if_true]
    rfl
  have e3 : stepC bareCopy.mem true Task.plan (μR T δ) (.reply (num tc s2) (γT T δ 18) (pT T δ 18 s2))
      (w₂, stAt (Function.update (Function.update (fun _ => none) s0 (some o₀)) s1 (some o₁))) =
      PMF.pure (.quiet, w₃, sEnd (T := T) (δ := δ) w₀ κ) := by
    rw [reply_real hgo s2_three w₂ _ ha2 ht hl (.inr rfl)]
    have n2 : Function.update (Function.update (fun _ => (none : Option OutputShares)) s0 (some o₀)) s1 (some o₁) s2 = none := by
      rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
    simp only [stAt, n2, if_true]
    rfl
  refine ⟨w₃, ?_⟩
  unfold finC
  rw [hk]
  unfold finR
  dsimp only
  rw [Walk.lawWith_ask_pure _ e1, Walk.lawWith_ask_pure _ e2,
    Walk.lawWith_ask_pure _ e3]
  rfl
end MoulinMajority.Packed.Ablation.Game.Cover
