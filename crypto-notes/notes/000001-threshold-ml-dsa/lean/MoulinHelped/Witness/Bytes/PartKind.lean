import MoulinHelped.Witness.Bytes.PartAlone
import MoulinHelped.Witness.Bytes.PartWins
open Common MoulinMajority
noncomputable section
namespace MoulinHelped.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped MoulinHelped.Approvals
open Moulin.Proof.Box (Ora X)
open MoulinHelped.Witness (small small_ok mem_small_C)
open Common.Hop (fixed_bind fixed_pure fixed_map)

def pwOut (aim : Aim) (key : KeyInfo) (op : List (Party G₁ × Bytes)) : LayerOutput G₁ (End G₁) :=
  ((aim, none, false), (true, .shareModQ 0 0), heldOf key op)
def pwKeyF : KeyInfo := ⟨0, 0, 0, 0, Common.image (tab₀ (.a 0)) 0⟩

theorem pw_alone (g : Oracles) (aim : Aim) (key : KeyInfo) (op : List (Party G₁ × Bytes)) tags waves
    (hw : fixed g (outputWins (true, .shareModQ 0 0) (heldOf key op) (stOf key tags waves) aim) = PMF.pure true) :
    AloneAt 0 g (pwOut aim key op) (stOf key tags waves) 0 := by
  refine alone_of g 0 _ _ 0 (by norm_num) ?_
  rw [parts_eq g 0 _ _ (none_elim g 0 _ _ rfl) hw (broken_nil g _ rfl) (decide_eq_false (filedOf key tags waves op))
    (decide_eq_false (ungranted_nil _ _ rfl))]
  rfl

theorem pw_forged_verdict (g : Oracles) (m : Bytes) :
    fixed (flat₀ g) (adversaryWins false (.forged 0 m σ₀) (stOf key₁ [] [])) = PMF.pure true := by
  rw [verdict_eq (flat₀ g) _ 0 m σ₀ (j₁, key₁, 0) rfl]
  simp [verifies₀, stOf]

theorem pw_found_verdict : fixed tab₀ (adversaryWins false (.key 0 0) (stOf pwKeyF [] [])) = PMF.pure true := by
  simp only [adversaryWins, stOf, List.getElem?_cons_zero, Option.elim]
  rw [fixed_map, show fixed tab₀ (call (Ora.a pwKeyF.rho)) = PMF.pure (tab₀ (.a pwKeyF.rho)) from rfl, PMF.pure_map]
  simp [Box.Finds, pwKeyF, InRange, size]

theorem pw_modP_verdict : fixed tab₀ (adversaryWins false (.shareModP 0 x₀) (stOf key₁ [] [])) = PMF.pure true := by
  simp only [adversaryWins]; rw [fixed_pure]; simp [stOf, x₀]

theorem pw_modQ_verdict : fixed tab₀ (adversaryWins false (.shareModQ 0 fun k => ((0 : Vals) k).2) (stOf key₁ [] [])) = PMF.pure true := by
  simp only [adversaryWins]; rw [fixed_pure]; simp [stOf]

theorem kinds : Kinds := by
  intro w hw
  interval_cases w
  · refine ⟨G₁, flat₀ tab₀, pwOut (.inl (.forged 0 [] σ₀)) key₁ [], stOf key₁ [] [], .forged 0 [] σ₀, ok₁, rfl, rfl,
      pw_forged_verdict tab₀ [], pw_alone _ _ _ _ _ _ ?_⟩
    simp only [outputWins]
    rw [fixed_or _ _ _ (pw_forged_verdict tab₀ []) (b := true)]
    · rfl
    · rw [unapproved_eq (flat₀ tab₀) _ _ (j₁, key₁, 0) rfl]; simp [verifies₀, stOf]
  · exact ⟨G₁, tab₀, pwOut (.inl (.key 0 0)) pwKeyF [], stOf pwKeyF [] [], .key 0 0, ok₁, rfl, rfl,
      pw_found_verdict, pw_alone _ _ _ _ _ _ (by simp only [outputWins]; exact pw_found_verdict)⟩
  · exact ⟨G₁, tab₀, pwOut (.inl (.shareModP 0 x₀)) key₁ [], stOf key₁ [] [], .shareModP 0 x₀, ok₁, rfl, rfl,
      pw_modP_verdict, pw_alone _ _ _ _ _ _ (by simp only [outputWins]; exact pw_modP_verdict)⟩
  · exact ⟨G₁, tab₀, pwOut (.inl (.shareModQ 0 fun k => ((0 : Vals) k).2)) key₁ [], stOf key₁ [] [], _, ok₁, rfl, rfl,
      pw_modQ_verdict, pw_alone _ _ _ _ _ _ (by simp only [outputWins]; exact pw_modQ_verdict)⟩

def pwOther : Report := ⟨[], [], key₁.rho, key₁.t, [0]⟩

theorem files : Files := by
  intro b
  cases b
  · refine ⟨G₁, tab₀, pwOut (.inr (.inr (0, repOf key₁, pwOther, σ₀))) key₁ [], stOf key₁ [] [], ok₁, ⟨_, rfl⟩,
      pw_alone _ _ _ _ _ _ ?_⟩
    simp only [outputWins]; rw [fixed_pure]
    refine congrArg PMF.pure (decide_eq_true ⟨trivial, (j₁, key₁, 0), by simp [stOf], ⟨by simp [heldOf], by simp [heldOf, repOf]; rfl,
      (j₁, key₁, 0), by simp [stOf], rfl, rfl, rfl, rfl⟩, fun j hj => ?_⟩)
    have := hj.1
    simp [heldOf, repOf, pwOther] at this
  · refine ⟨G₁, tab₀, pwOut (.inr (.inl (0, repOf key₁, σ₀))) key₁ [], stOf key₁ [] [], ok₁, ⟨_, rfl⟩,
      pw_alone _ _ _ _ _ _ ?_⟩
    simp only [outputWins]; rw [fixed_pure]
    exact congrArg PMF.pure (decide_eq_true ⟨trivial, (j₁, key₁, 0), by simp [stOf], rfl, rfl, by simp [heldOf]⟩)
end MoulinHelped.OnBytes.Witness
