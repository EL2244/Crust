import MoulinHelped.Proof.Packed.Plan
import MoulinHelped.Witness.PackedControls.GamePlan
open Moulin MoulinMajority
noncomputable section
namespace MoulinHelped.Packed.Ablation.Game.Cover
open Classical Finset Function Polynomial Shared.Games Moulin.Proof Common
open MoulinHelped.Ablation.Game (Member OpensC AlwaysC worthC Beats)
open Moulin.Proof.Box (Ora)
open scoped ENNReal

def Gc : Setup := ⟨5, 4, 1, 1, 1, 32, {4}, fun _ => 0, fun j => j.val + 1, fun _ => 3, fun _ => .c32, fun _ => 1⟩
def tc : Task Gc := .batch univ ⟨0, 0, 0, default, 0⟩ ⟨4, 2, 3, {1, 2, 3}⟩

def Roots : Prop := ∀ (d : ℕ) (a a' : Fp[X]) (S : Finset Fp) (c : Fp), a.natDegree ≤ d → a'.natDegree ≤ d → 2 * d < #S →
  (∀ x ∈ S, (a ^ 2).eval x = (a' ^ 2).eval x) → a.eval c = a'.eval c → a.eval c ≠ 0 → a = a'

def Uc : Above Gc where
  σ := (Party Gc → Option OutputShares) × Bool
  takes _ _ _ := true
  enter e s := PMF.pure (.quiet, ((if s.1 e.party = none ∧ e.transcript.task.receivers = ∅ then Function.update s.1 e.party (some e.out) else s.1), s.2))
  after x s := match x with
    | .ora z => (Ora.law z).map (·, s)
    | .look => PMF.pure (([], [], []), s)
    | .next .. => PMF.pure (.quiet, s)
    | .sign .. => PMF.pure (.quiet, s)
    | .fastSign .. => PMF.pure (.quiet, s)
    | .fastNext .. => PMF.pure (.quiet, s)
    | .peek .. => PMF.pure (.other, s)
  lose s := (s.1, true)
  Lost s := s.2 = true
def three : Finset (Party Gc) := univ.filter fun j => j.val < 3
def through3 (e : Party Gc → Option OutputShares) (x : Output) : Fp :=
  (through Gc.point three (fun j => (e j).elim (0 : Twin) fun o => o x 0) 0).1
def payc : Pay Uc (ℕ × Fp) := fun a s =>
  if s.2 = false ∧ (∀ j ∈ three, (s.1 j).isSome) ∧ through3 s.1 (.noise a.1) = a.2 then 1 else 0
def sc : Uc.σ := (fun _ => none, false)
def AboveOk : Prop := Uc.Ok payc

def CoverHub : Prop := ∃ (ρ : Task Gc → Plan) (A : Prog (Move Gc) Move.Reply (ℕ × Fp)), Fitting ρ ∧
  worthC (memberG true false) true ρ (mode' ρ Uc true (·.redraw ρ) Gc.maxRuns) payc A sc ≤ (Fintype.card Fp : ℝ≥0∞)⁻¹ + 4⁻¹ ∧
  1 - 4⁻¹ ≤ worthC (memberG true false) true ρ (mode' ρ Uc false (·.redraw ρ) 0) payc A sc

def SetupOk : Prop := Gc.Ok ∧ tc.Ok ∧ Ok tc
def Small : Prop := (Fintype.card Fp : ℝ≥0∞)⁻¹ + 4⁻¹ + (Gc.maxRuns : ℝ≥0∞) * ENNReal.ofReal (2 ^ (-329.2 : ℝ)) < 1 - 4⁻¹

theorem beats_of (hs : SetupOk) (hu : AboveOk) (hn : Small) (h : CoverHub) : SquareBeats := by
  obtain ⟨ρ, A, hρ, hw, hr⟩ := h
  refine ⟨Gc, ℕ × Fp, ρ, Uc, payc, A, sc, hs.1, hρ, hu, ?_⟩
  calc _ ≤ (Fintype.card Fp : ℝ≥0∞)⁻¹ + 4⁻¹ + (Gc.maxRuns : ℝ≥0∞) * ENNReal.ofReal (2 ^ (-329.2 : ℝ)) := add_le_add hw le_rfl
    _ < 1 - 4⁻¹ := hn
    _ ≤ _ := hr
end MoulinHelped.Packed.Ablation.Game.Cover
