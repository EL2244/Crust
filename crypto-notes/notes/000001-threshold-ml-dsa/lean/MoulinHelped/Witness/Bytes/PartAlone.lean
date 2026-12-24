import MoulinHelped.Witness.Bytes.PartBase
import MoulinHelped.Witness.Bytes.PartSplit
open MoulinHelped.ByteBlame
noncomputable section
namespace MoulinHelped.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped MoulinHelped.Approvals
open Moulin.Proof.Box (Ora X)
open MoulinHelped.Witness (small small_ok mem_small_C)
open Common.Hop (fixed_bind fixed_pure fixed_map)

theorem parts_eq {G : Setup} (g : Oracles) (level : ℕ) (o : LayerOutput G (End G)) (s : State G) {n w b : Bool}
    (hn : fixed g (o.1.2.1.elim (pure false) fun y => ends (BlameFails level) y s) = PMF.pure n)
    (hw : fixed g (outputWins o.2.1 o.2.2 s o.1.1) = PMF.pure w) (hb : fixed g (inconsistent () s) = PMF.pure b) {u r : Bool}
    (hu : decide (SharesMisfiled o.2.2 s) = u) (hr : decide (RunUnapproved o.2.2 s) = r) :
    fixed g (parts level o s) = PMF.pure [w, b, u, r, n] := by
  simp only [parts]
  rw [fixed_bind, hn, PMF.pure_bind, fixed_bind, hw, PMF.pure_bind, fixed_bind, hb, PMF.pure_bind, fixed_pure, hu, hr]
theorem alone_of {G : Setup} (g : Oracles) (level : ℕ) (o : LayerOutput G (End G)) (s : State G) (i : ℕ) (hi : i < 5)
    (h : fixed g (parts level o s) = PMF.pure (only i)) : AloneAt level g o s i := by
  refine ⟨h, ?_⟩
  rw [split, fixed_map, h, PMF.pure_map]
  congr 1
  interval_cases i <;> decide

def tab₀ : Oracles := fun z => (Ora.law z).support_nonempty.some
def x₀ : Both Moulin.Fp := both fun k => ((0 : MoulinMajority.Vals) k).1
theorem none_elim {G : Setup} (g : Oracles) (level : ℕ) (o : LayerOutput G (End G)) (s : State G) (h : o.1.2.1 = none) :
    fixed g (o.1.2.1.elim (pure false) fun y => ends (BlameFails level) y s) = PMF.pure false := by
  rw [h]; rfl
def far : Aim := .inl (.shareModP 5 x₀)
theorem far_wins {G : Setup} (g : Oracles) (u : Bool × Win) (d : Hosts G) (s : State G) (h : s.stored.length ≤ 5) :
    fixed g (outputWins u d s far) = PMF.pure false := by
  simp only [far, outputWins, adversaryWins]
  rw [fixed_pure]
  simp [List.getElem?_eq_none h]

theorem alone_wins : ∃ (g : Oracles) (o : LayerOutput G₁ (End G₁)), AloneAt 1 g o st₁ 0 := by
  refine ⟨tab₀, out (.inl (.shareModP 0 x₀)) none (false, .shareModQ 0 0) held₁, alone_of tab₀ 1 _ _ 0 (by norm_num) ?_⟩
  rw [parts_eq tab₀ 1 _ _ (none_elim tab₀ 1 _ _ rfl) (w := true) ?_ (broken_nil tab₀ _ rfl)
    (decide_eq_false (filed₁ st₁ rfl)) (decide_eq_false (ungranted_nil held₁ st₁ rfl))]
  · rfl
  · simp only [out, outputWins, adversaryWins]; rw [fixed_pure]; simp [st₁, rec₁, x₀]

def held₀ : Hosts G₁ := { pk := fun _ => [] }
def st₂ : State G₁ := ⟨[], [], [], [(j₁, key₁)], [], 0, {}⟩
def run₁ : OnlineRun G₁ := ⟨j₁, ⟨.keygen 0, []⟩, (0, 0), [], none, none⟩
def st₃ : State G₁ := ⟨[run₁], [], [], [], [], 0, {}⟩
def st₀ : State G₁ := ⟨[], [], [], [], [], 0, {}⟩

theorem j₁_home : j₁ ∈ G₁.members 0 \ G₁.corrupt := mem_sdiff.2 ⟨by rw [Witness.small_on_zero]; exact mem_univ _, j₁_honest⟩
theorem broken₂ (g : Oracles) : fixed g (inconsistent () st₂) = PMF.pure true := by
  have e : fixed g (inconsistent () st₂) = PMF.pure (decide (∃ of, ¬ ∃ k, ∀ x ∈ [(key₁, g (.a key₁.rho))], x.1.keyNo = of →
      st₂.Consistent x.2 x.1 k)) := rfl
  rw [e, decide_eq_true]
  refine ⟨0, fun ⟨k, hk⟩ => ?_⟩
  obtain ⟨-, -, -, c, -, hc⟩ := hk _ List.mem_cons_self rfl
  have := hc.2 j₁ j₁_home
  simp [st₂] at this
theorem tale_elim {G : Setup} (g : Oracles) (level : ℕ) (o : LayerOutput G (End G)) (s : State G) {y : Account G}
    (h : o.1.2.1 = some y) (hr : s.runs = []) :
    fixed g (o.1.2.1.elim (pure false) fun y => ends (BlameFails level) y s) = PMF.pure (decide (BlameFails level y.1)) := by
  rw [h]
  show fixed g (ends (BlameFails level) y s) = _
  simp only [ends, hr]
  rw [fixed_pure]
  simp
def tale₁ : RunSummary G₁ := (key₁, { blamed := [j₁] }, [], ∅)

theorem alone : Alone := by
  intro i hi
  interval_cases i
  · exact ⟨G₁, _, _, _, ok₁, alone_wins.choose_spec.choose_spec⟩
  · refine ⟨G₁, tab₀, out far none (false, .shareModQ 0 0) held₀, st₂, ok₁, alone_of tab₀ 1 _ _ 1 (by norm_num) ?_⟩
    rw [parts_eq tab₀ 1 _ _ (none_elim tab₀ 1 _ _ rfl) (far_wins tab₀ _ _ _ (by simp [st₂])) (broken₂ tab₀)
      (decide_eq_false (by simp [SharesMisfiled, st₂, held₀, out])) (decide_eq_false (ungranted_nil held₀ st₂ rfl))]
    rfl
  · refine ⟨G₁, tab₀, out far none (false, .shareModQ 0 0) held₀, st₁, ok₁, alone_of tab₀ 1 _ _ 2 (by norm_num) ?_⟩
    rw [parts_eq tab₀ 1 _ _ (none_elim tab₀ 1 _ _ rfl) (far_wins tab₀ _ _ _ (by simp [st₁])) (broken_nil tab₀ _ rfl)
      (decide_eq_true (by simp [SharesMisfiled, st₁, held₀, rec₁, out])) (decide_eq_false (ungranted_nil held₀ st₁ rfl))]
    rfl
  · refine ⟨G₁, tab₀, out far none (false, .shareModQ 0 0) held₀, st₃, ok₁, alone_of tab₀ 1 _ _ 3 (by norm_num) ?_⟩
    rw [parts_eq tab₀ 1 _ _ (none_elim tab₀ 1 _ _ rfl) (far_wins tab₀ _ _ _ (by simp [st₃])) (broken_nil tab₀ _ rfl)
      (decide_eq_false (by simp [SharesMisfiled, st₃, held₀, out])) (decide_eq_true ⟨run₁, by simp [st₃], j₁, j₁_home, by simp [held₀, out]⟩)]
    rfl
  · refine ⟨G₁, tab₀, out far (some (tale₁, [])) (false, .shareModQ 0 0) held₀, st₀, ok₁, alone_of tab₀ 1 _ _ 4 (by norm_num) ?_⟩
    rw [parts_eq tab₀ 1 _ _ (tale_elim tab₀ 1 _ _ rfl rfl) (far_wins tab₀ _ _ _ (by simp [st₀])) (broken_nil tab₀ _ rfl)
      (decide_eq_false (by simp [SharesMisfiled, st₀, held₀, out])) (decide_eq_false (ungranted_nil held₀ st₀ rfl))]
    rw [decide_eq_true (show BlameFails 1 tale₁ from Or.inl ⟨le_rfl, Or.inl ⟨j₁, by simp, j₁_honest⟩⟩)]
    rfl
end MoulinHelped.OnBytes.Witness
