import MoulinUnaided.Carries.Witness.EngineRun
import MoulinUnaided.Proof.EngineWitness.SmallIdle
open _root_.Common Common.Coin Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness.Small
open Classical Finset
variable {G : Setup} {F : Face G} {α β : Type} {H : Bytes → Out} {ρ : Rules G}

theorem answer_emptyC (s : Crs G) (μ : Mode F) (x : Move F) (hx : (x matches .start ..) = false) :
    answerC ρ s μ x ⟨[], [], [], []⟩ = (·, ⟨[], [], [], []⟩) <$> unrun x := by
  cases x with
  | start j t => exact absurd hx (by simp)
  | base x => simp only [answerC, answer, unrun]; split_ifs <;> rfl
  | coin e d =>
    refine if_neg fun h => ?_
    obtain ⟨j, hj⟩ := h.1
    simpa [World.tag] using h.2.1 j hj
  | _ => rfl
theorem serve_idleC (s : Crs G) (μ : Mode F) : ∀ p : Coin.Prog (Move F) Move.Reply α, p.Calls (· matches .start ..) 0 →
    p.serve (answerC ρ s μ) ⟨[], [], [], []⟩ = (·, ⟨[], [], [], []⟩) <$> idling p
  | .ret _, _ => rfl
  | .coin n k, h => congrArg (Prog.coin n) (funext fun i => serve_idleC s μ (k i) (h i))
  | .ask x k, h => by
    change answerC ρ s μ x _ >>= _ = _
    rw [answer_emptyC s μ x (by simpa using h.1), bind_map_left, idling, map_bind]
    exact congrArg _ (funext fun r => serve_idleC s μ (k r) (by simpa using h.2 r))
variable {𝒜 : Adv F α} (h𝒜 : ∀ i s, (𝒜 i s).Calls (· matches .start ..) 0) (U : Upper F) (event : α → U.σ → Prop)
include h𝒜
theorem runs_idleC (s : Crs G) (μ : Mode F) (i : F.I) : runsC ρ s μ 𝒜 i = (·, ⟨[], [], [], []⟩) <$> idling (𝒜 i s) :=
  serve_idleC s μ _ (h𝒜 i s)
theorem solve_idleC (i : ℕ) (back : Bool) (s : Crs G) (own) : distM H (solveC ρ 𝒜 U event i back s own) = .pure false := by
  simp only [solveC, runs_idleC h𝒜, ← map_bind, play_map, bind_map_left, List.not_mem_nil, and_false, decide_false]
  rw [lawM_drop, lawM_pure]
theorem hide_idleC : hideC ρ 𝒜 U event H = ρ.nb * 2 ^ (-135 : ℝ) := by
  have h1 (i back) : lwe H 1 Q 1 3 (toCkC ρ 𝒜 U event i back) = 0 := lwe_const (μ := .pure false) fun A b => by
    simp only [toCkC, lawM_bind, solve_idleC h𝒜, PMF.bind_const]
  have h2 (i back j) : lwe H 16 Q0 6 38 (toRkC ρ 𝒜 U event i back j) = 0 := lwe_const (μ := .pure false) fun A b => by
    simp only [toRkC, lawM_bind, solve_idleC h𝒜, PMF.bind_const]
  have h3 (i back) : lwe H 1 Q 1 1 (toUkC ρ 𝒜 U event i back) = 0 := lwe_const (μ := .pure false) fun A b => by
    simp only [toUkC, lawM_bind, solve_idleC h𝒜, PMF.bind_const]
  have h4 (i back) : lwe H 1 Q 1 177 (toSkC ρ 𝒜 U event i back) = 0 := lwe_const (μ := .pure false) fun A b => by
    simp only [toSkC, lawM_bind, solve_idleC h𝒜, PMF.bind_const]
  simp only [hideC, h1, h2, h3, h4, sum_const_zero, add_zero, zero_add]
theorem plant_idleC (hs : ∀ i s s', 𝒜 i s = 𝒜 i s') : plantTermC ρ 𝒜 U event H = G.n / 2 ^ 294 := by
  have h (n) : lwe H 16 Q0 6 6 (toPlantC ρ 𝒜 U event n) = 0 :=
    lwe_const (μ := distM H (toPlantC ρ 𝒜 U event n 0 0)) fun A b => by
      simp only [toPlantC, runs_idleC h𝒜, hs _ _ ⟨0, 0, 0, 0, 0, 0, 0⟩]
  simp only [plantTermC, h, sum_const_zero, zero_add]
omit h𝒜
theorem _root_.MoulinUnaided.Engine.Witness.idleC : IdleC := fun G F α H ρ 𝒜 U event h =>
  ⟨hide_idleC h U event, fun hs => ⟨plant_idleC h U event hs, fun hb hn x hx => by
    rw [boundC, hide_idleC h, plant_idleC h U event hs]; exact small_sum hb hn hx⟩⟩
end MoulinUnaided.Engine.Witness.Small
