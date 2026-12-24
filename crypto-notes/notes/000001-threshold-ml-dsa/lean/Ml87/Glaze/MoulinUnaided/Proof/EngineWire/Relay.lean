import Ml87.Glaze.MoulinUnaided.Proof.EngineWire.RelayLoop
import Ml87.Glaze.MoulinUnaided.Proof.Joined.Ruled
-- A copy of `MoulinUnaided.Proof.EngineWire.Relay`, cut to what is used here, with no constant changed.
/-! # Zero escrow matrices at the start of a relayed key generation -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.Engine.Witness.Small
open _root_.Common Common.Coin Moulin.Engine Classical Finset
/-- The path of `Reaches` starts from a string whose escrow matrices are 0. -/
theorem reaches_flat (G : Setup) (t : Moulin.Engine.Task G) (L n g) (fresh : Spot → Moulin.Engine.Fq) (hG : G.Ok) (ht : t.Ok) (hL : L.Fits t)
    (hP : Plain t L n) : ∃ s ∈ (Shared.Circuit.Stock.lawH 0 (crs (G := G))).support, s.W = 0 ∧ ∃ τ c,
    let D : Scene G := ⟨s, t, L, 0, 0, 0, 0⟩; let X : Crew G := ⟨τ, c, g⟩
    Start D ∧ (∀ j, τ j ∈ (lawD false (taped j)).support) ∧ X.fresh D = fresh ∧
      ∀ j ∈ t.old, (τ j).Goes (X.late D) j (challenge (X.coins D).2.2) := by
  obtain ⟨i, hi⟩ := old_nonempty hG ht
  let y (k : Fin 176) : O := uncell fun c => fresh (k, c)
  have mem (j : Moulin.Engine.Party G) : (if j = i then 1 else 0 : ℤ) ∈ ({0, 1} : Set ℤ) := by split_ifs <;> simp
  refine ⟨lone y, lone_mem y, rfl, fun j => plainTape (if j = i then 1 else 0) 0, fun _ _ => (0, 0, 1, 0),
    ⟨hG, ht, ⟨hL, n, hP⟩, rfl, fun _ _ => In_zero (by norm_num), fun _ _ _ => In_zero (by norm_num)⟩,
    fun j => (nulls G j 0 rfl _ (mem j)).1, funext fun x => ?_, fun j _ => ?_⟩
  · refine (sum_congr rfl (g := fun j => if j = i then fresh x else 0) fun j _ => ?_).trans (by rw [sum_ite_eq', if_pos hi])
    refine (congrArg (cell · x.2) (phase_plain ⟨lone y, t, L, 0, 0, 0, 0⟩ (y := y) rfl
      (fun k => (size_uncell _).trans (by norm_num [Moulin.Engine.q])) (j = i) 0 x.1)).trans ?_
    split_ifs
    · exact cell_uncell _ _
    · exact cell_zero _
  · exact goes_plain _ j (by rw [late_c1, coins_plain _ _ rfl]) (late_lane _ _ (coins_plain _ _ rfl)) (mem j) _ _
theorem matrix_zero : (0 : EngineWire.Matrix) ∈ EngineWire.matrix.support := by
  rw [EngineWire.matrix, lawM_eq]
  exact Can.family fun _ => Can.family fun _ => Can.elt_zero (by norm_num) (Can.below ⟨le_rfl, by norm_num⟩)
end MoulinUnaided.Engine.Witness.Small

namespace MoulinUnaided.EngineWire.Witness
open Common Common.Channels Moulin.Engine Classical Finset Function
open MoulinUnaided.Engine.Witness
open MoulinUnaided.Engine.Witness.Enter (Hops Stop landed sentOf crew echoAt Ahead together_round obeys_crew)
variable {G : Setup} {Γ : Suite G} {ρ : Rules G} {s : Crs G} {L : Limits} {β : Type}
attribute [local irreducible] ZMod

theorem path_draws {Q : Type} {R : Q → Type} {g : (x : Q) → R x} (p : M β) : ∀ a ∈ (distM 0 p).support, Path g (draws p) a := by
  induction p with
  | ret b => intro a h; cases (PMF.mem_support_pure_iff ..).1 h; exact .ret _
  | coin n k ih => intro a h; obtain ⟨i, hi, h⟩ := (PMF.mem_support_bind_iff ..).1 h; exact .draw i hi (ih i a h)
  | ask x k ih =>
    intro a h
    cases x with
    | hash x => exact ih _ a h
    | gauss s c => obtain ⟨i, hi, h⟩ := (PMF.mem_support_bind_iff ..).1 h; exact .draw i hi (ih i a h)
    | pick μ => obtain ⟨i, hi, h⟩ := (PMF.mem_support_bind_iff ..).1 h; exact .draw i hi (ih i a h)
theorem mem_each' {α : Type} {n : ℕ} {P : Fin n → PMF α} {v : Fin n → α} (h : ∀ i, v i ∈ (P i).support) : v ∈ (each n P).support := by
  rw [PMF.mem_support_iff, each_apply]; exact prod_ne_zero_iff.2 fun i _ => h i
attribute [local irreducible] matrix in
theorem matrices_zero : (0 : Matrices) ∈ (each 128 fun _ => matrix).support := mem_each' fun _ => Small.matrix_zero
end MoulinUnaided.EngineWire.Witness
