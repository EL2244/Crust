import Common.OracleGames.Proof.Chains
import Rime.Estimates.Repair.Proof.KeyGeneration.CountBox
import Rime.Estimates.Repair.Proof.KeyGeneration.DrawClose
import Rime.Estimates.Repair.Proof.KeyGeneration.DrawHop
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen
open Classical Function
open scoped ENNReal
open Rime.Estimates.Repair.Still.Keygen.Couple Shared.Games Shared.GamesRime Common in
theorem draws (tl : Tools) : Draws := fun G T c C' ld w B v M fit hv hs => by
  have one (lv) : worth₂ C' ld c lv (tab T) (tab T) (fun _ => none) B ≤ 1 := worth_eq C' ld c lv _ _ B ▸ worth_le_one ..
  have top (lv) := ne_top_of_le_ne_top ENNReal.one_ne_top (one lv)
  simp only [boxed_worth, worth_eq]
  refine ⟨?_, ?_⟩
  · have f : ((G.W.qRun ^ 2 : ℕ) : ENNReal) / 2 ^ 257 ≠ ⊤ := ENNReal.div_ne_top (by simp) (by simp)
    refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨top 1, f⟩) (Keygen.Couple.zero_le_one' c B)).trans (le_of_eq ?_)
    rw [ENNReal.toReal_add (top 1) f, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_natCast, Nat.cast_pow]; rfl
  · have : ∀ x, Countable (DrawY G x) := fun x => by rcases x with ⟨_, x⟩; cases x <;> infer_instance
    have k := keyed_hop (drawLaw G) tl (answer_calls fit) c (lv := 2) (by omega) (fun _ => drawRoute) (fun z k => ?_) (fun _ z => ?_) B v M hv hs
    · have l := late_le (C' := C') (ld := ld) c B
      have e := early_le (C' := C') (ld := ld) c B
      have e' : worth₂ C' ld c 2 (earlyBox T) (earlyBox T) (fun _ => none, (), fun _ => none) B ≤ 1 := worth_eq C' ld c 2 _ _ B ▸ worth_le_one ..
      exact (Real.sqrt_le_sqrt (real_le e e')).trans (chains.2.2.1 _ _ _ _ _ _ _ (add_le_add (real_le l (one 2)) le_rfl) le_rfl k)
    · rcases z with x | _ | _ | _
      · cases x <;> first | exact weigh_side _ (le_max_right ..) | exact weigh_map _ (weigh_below rfl (le_max_left ..))
      all_goals exact weigh_side _ (le_max_right ..)
    · unfold drawRoute; split
      · exact calls_add (m := 0) (calls_one _) fun _ => trivial
      · split
        · exact calls_add (m := 0) (calls_one _) fun _ => trivial
        · exact calls_one _
      · exact calls_one _
end Rime.Estimates.Repair.Still.Keygen
