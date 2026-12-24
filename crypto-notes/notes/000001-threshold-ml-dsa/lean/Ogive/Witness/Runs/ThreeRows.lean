import Ogive.Witness.Runs.ThreeRun
/-! # The runs of three signers on the rows 7 and 2 -/
noncomputable section
namespace Ogive.Witness.Runs
open Classical Common Function Three
open Finset hiding image
variable {π : Plan} {f : Form}

theorem image_second (A : Mat) (y : Vec 6 ℤ) : image A (0, y) = modq y := by funext n; simp [Common.image, Mat.app, ringMul, modq]
theorem opened_const {ρ : Row} (c : ZMod ρ.m) :
    ρ.opened (fun _ => c, fun _ => c) = fun _ => ((if ρ.L = 0 then (2 * c.val + 2) * q / 2 ^ 11 else c.val * ρ.step : ℕ) : Fq) := by
  funext p
  have z : join ((fun _ => c, fun _ => c) : ρ.Wrap) (m := 6 * 256) (by decide) p = c := by unfold join; split <;> rfl
  simp only [Row.opened, z]
theorem passes_zero {ρ : Row} (h : 1183 ^ 2 ≤ ρ.V) : ρ.Passes 0 := by
  have t (d) : Rime.times (fun _ => 0) (Rime.conj fun _ => 0) d = 0 := by simp [Rime.times]
  have p {n : ℕ} (l : Fin n) : Common.part (0 : Vec n ℤ) l = fun _ => 0 := rfl
  have v : (0 : ℤ) ≤ ρ.V - 1183 ^ 2 := sub_nonneg.2 (by exact_mod_cast h)
  simp only [Row.Passes, Prod.fst_zero, Prod.snd_zero, p, t, mul_zero, sub_zero, sum_const_zero, add_zero]
  exact ⟨by positivity, by simp; positivity⟩
theorem parts_three (v : ZMod π.ρ.span) (e : π.ρ.value (image 0 (0, π.y)) = fun _ => v) : let br (v : ZMod π.ρ.span) := π.ρ.bracket (fun _ => v) 0
    Form.three.add (π.part .three) = (fun _ => br (v + v) - br v + (br v + br v), fun _ => br (v + v) - br v + (br v + br v)) := by
  have h (u) : half 768 u (fun _ => v : π.ρ.Value) = fun _ => v := rfl
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp [Form.add, Plan.part, Row.part, Form.part, Form.Holds, e, h] <;> rfl
variable {S : Three.Seats π.Γ} {ap : Finset π.Γ.Party}
theorem signed_log (p : Fin 3) (h : S p ≠ π.u) : Signed ((logOf (r' S ap) (logOf (r S ap) [] 3) 3).filter (·.i ≠ π.u)) [] := by
  have m (l : Fin 3) (h : S l ≠ π.u) : (⟨S l, 0, r S ap⟩ : Entry .three π.Γ) ∈ (logOf (r' S ap) (logOf (r S ap) [] 3) 3).filter (·.i ≠ π.u) :=
    List.mem_filter.2 ⟨List.mem_append_right _ (List.mem_append_left _ (List.mem_reverse.2 (List.mem_map.2 ⟨l, by fin_cases l <;> decide, rfl⟩))), decide_eq_true h⟩
  exact fun u => u ⟨_, m p h, rfl, m⟩
theorem game_start : (start : View π).game S = (0, some 0, .start) := by
  simp only [View.game, start, State.start, Bool.false_eq_true, if_false, List.filter_nil]
  rw [show seats S (fun _ => .empty) = fun _ => .empty from funext fun i => by unfold seats extend; split_ifs <;> rfl]
theorem played_out (ok : Ready π S ap) (out : ∀ p, S p ≠ π.u) : 0 < (game Signed).chance (helped ap S 3 2 1) := by
  obtain ⟨mk, n, w⟩ := run_all ok
  exact chance_of rfl (game_start (S := S) ▸ w.onto (View.game S) (direct ok.seated ok.key out)) (signed_log 0 (out 0))
theorem played_for {G : Goal .three π.Γ} (ok : Ready π S ap) {p : Fin 3} (e : S p = π.u)
    (win : G ((logOf (r' S ap) (logOf (r S ap) [] 3) 3).filter (·.i ≠ π.u)) []) : 0 < (game G).chance (beside (helped ap S 3 2 1)) := by
  obtain ⟨mk, n, w⟩ := run_all ok
  have := (w.onto (fun v => (v.held p, v.game S)) (acted ok.seated ok.key e)).within
  rw [game_start (S := S)] at this
  exact chance_of rfl (Gets.done this) win
theorem signed_in (hS : Seated .three S) {p : Fin 3} (e : S p = π.u) : Signed ((logOf (r' S ap) (logOf (r S ap) [] 3) 3).filter (·.i ≠ π.u)) [] :=
  signed_log (p + 1) fun c => absurd (hS.injective (c.trans e.symm)) (by fin_cases p <;> decide)
theorem played_in (ok : Ready π S ap) {p : Fin 3} (e : S p = π.u) : 0 < (game Signed).chance (beside (helped ap S 3 2 1)) :=
  played_for ok e (signed_in ok.seated e)

def row7 : Row := ⟨.uniform, 133300000, 20000, 32, 10431884462742158593, 3, 6, 2, 769, 1284, 0, 0, 0, 0, 0⟩
def row2 : Row := ⟨.uniform, 129600000, 20000, 0, 0, 3, 6, 2, 832, 1381, 0, 0, 0, 0, 0⟩
abbrev plan7 (u : Fin 3) : Plan := ⟨row7, fun _ => -16369, 3, 3, ∅, u, toyAt _, 32⟩
abbrev plan2 : Plan := ⟨row2, 0, 4, 3, ∅, 3, toyAt _, 32⟩
theorem value7 (A : Mat) : row7.value (image A (0, fun _ => -16369)) = fun _ => -1 := by
  rw [image_second]; funext p; simp only [Row.value, modq]; decide +kernel
theorem corrupt : Corrupt := fun u => by
  refine ⟨(plan7 u).Γ, id, rfl, rfl, rfl, fun A _ => ⟨_, rfl, .inr fun p => ?_, value7 A⟩, rfl,
    played_in ⟨strictMono_id, ⟨Subset.rfl, rfl⟩, le_rfl, passes_zero (ρ := row7) (by decide), fine_of 8331312 1664 ?_ (by decide +revert) (by decide +kernel) (by decide),
      by decide +kernel +revert, by decide +kernel +revert⟩ rfl⟩
  · rw [image_second]; simp only [RimeCapped.OnGrid, modq]; decide +kernel
  · rw [Plan.w, parts_three _ (value7 0), opened_const]; funext _; decide +kernel +revert
open Shared.Games.Roster.Core.Wit Shared.Games.Lifted.OneH.Live in
theorem refused : Refused := fun Γ i pid b K new 𝒜 h => chance_zero fun g => by
  rintro ⟨_, r, ⟨a, -, x, -, rfl⟩, run, fin⟩
  obtain ⟨_, h₁, h₂⟩ := path_bind_iff.1 (show Path g (_ >>= _) r from run)
  cases h₁
  obtain ⟨_, h₁, h₂⟩ := path_bind_iff.1 (show Path g (_ >>= _) r from h₂)
  replace h₁ : Path g ((·, a, x, State.start) <$> Ora.answer (f := .three) (.inr (.inr (.tag i _)))) _ := h₁
  rw [Ora.answer, if_neg (show ¬ Keyed.Known (.tag i _) from h)] at h₁
  cases h₁; cases h₂; cases fin
theorem later : Later := by
  refine ⟨plan2.Γ, Fin.castSucc, rfl, rfl, by decide, played_out ⟨Fin.strictMono_castSucc, ⟨Subset.rfl, by decide⟩, le_rfl, passes_zero (by decide),
    fine_of 8184 2112 ?_ (by decide) (by decide +kernel) (by decide), by decide +kernel, by decide +kernel⟩ (by decide)⟩
  rw [Plan.w, parts_three 0 (by rw [image_second]; funext p; simp [Row.value, modq]), opened_const]; funext _; decide +kernel
end Ogive.Witness.Runs
