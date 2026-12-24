import Common.Hops.Proof.LawVal
import Moulin.Proof.Gauss.Core.SisKeep
import MoulinMajority.Proof.AllKeys.Plan
import MoulinMajority.Proof.AllKeys.PoolBox
import MoulinMajority.Proof.Simulation.LinkTop
open Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
namespace MoulinMajority.AllKeys.Totals
open Classical Function Shared.Games Common Moulin.Proof
open Moulin.Proof.Box (Caps Ora Output)
open Common.Hop (chance_on fixed_run lazy_le)
open Shared.Gauss.Core (support_fixed)
open scoped ENNReal
variable (C : Caps) (g : Oracles)

abbrev Within (l : List KeyState) : Prop :=
  (l.map (·.tries.blocks.length)).sum ≤ C.blocks ∧ (l.map (·.tries.mus.length)).sum ≤ C.opens
def cappedLast (o : Box.Output) (l : List KeyState) : X Bool := (· && decide (Within C l)) <$> verdict o l
theorem capped_eq : capped C = .on Ora.law (pure ((), [])) (IdealSigner.answer C (IdealSigner.step C)) (cappedLast C) := rfl
theorem last_within {l} (h : Within C l) (o) : cappedLast C o l = verdict o l := by
  simp only [cappedLast, decide_eq_true h, Bool.and_true, id_map']
theorem last_past {l} (h : ¬ Within C l) (o) : fixed g (cappedLast C o l) true = 0 := by
  simp [cappedLast, h, Up.fixed_map, PMF.map_apply]
variable {C} in
theorem Within.of_grows {l l' new n} (h : Grows new n l l') (w : Within C l') :
    (numbers l).length + new.length ≤ C.blocks ∧ firsts l + n ≤ C.opens := by
  rw [← List.length_append, ← h.1.length_eq, ← h.2, numbers_length]; exact w
theorem past_stays (x l) (d : ¬ Within C l) : ∀ r ∈ (fixed g (IdealSigner.answer C (IdealSigner.step C) x l)).support, ¬ Within C r.2 :=
  fun r hr w => d <| (support_fixed g (answer_adds C x l) r hr).elim
    (fun h => let ⟨a, b⟩ := w.of_grows h; ⟨numbers_length l ▸ le_of_add_le_left a, le_of_add_le_left b⟩)
    fun h => let ⟨a, b⟩ := w.of_grows h; ⟨numbers_length l ▸ le_of_add_le_left a, le_of_add_le_left b⟩
theorem no_room {κ u l} (h : ¬ Room C (l.map KeyState.tries) u) :
    ∀ r ∈ (fixed g (IdealSigner.answer C (IdealSigner.step C) (.under κ (.use u)) l)).support, r = (none, l) ∨ ¬ Within C r.2 := fun r hr =>
  (support_fixed g (under_adds C κ _ l) r hr).imp_right fun e w => h <| by
    obtain ⟨a, b⟩ := w.of_grows e
    rw [numbers_length] at a
    cases u with
    | block => simp only [Room, List.map_map]; exact a
    | commit => simp only [Room, List.map_map]; exact b
    | _ => trivial

theorem lazy_mono {p p' : X Bool} (h : ∀ g, fixed g p true ≤ fixed g p' true) :
    lazy Ora.law p (fun _ => none) true ≤ lazy Ora.law p' (fun _ => none) true := by
  have : ∀ z : Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
  have := lazy_le Ora.law p p' (.ret false) 1 0 fun g => by rw [one_mul, add_zero]; exact (h g).trans le_self_add
  rwa [one_mul, add_zero, lazy, PMF.pure_apply, if_neg (by decide), add_zero] at this
theorem pools_holds : Pools := by
  intro C B
  rw [capped_eq, pooled, chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_mono fun g => ?_)
  refine (fixed_run g _ _ (B ()) []).trans_le (le_of_le_of_eq ?_ (fixed_run g _ _ (B ()) []).symm)
  refine val_le_live Eq (¬ Within C ·) (fun o l d => last_past C g d o) (past_stays C g) ?_ ?_ _ _ _ rfl
  · rintro o l _ rfl
    by_cases w : Within C l
    · rw [last_within C w]
    · rw [last_past C g w]; exact zero_le
  · rintro x l _ F F' rfl - dead rel
    have same {p : PMF _} : avg p F ≤ avg p F' := Up.mean_mono _ fun r _ => rel _ _ _ rfl
    rcases x with z | cls | ⟨κ, _ | _ | _ | _ | u⟩
    iterate 6 exact same
    dsimp only
    split_ifs with room
    · exact same
    · refine le_of_le_of_eq (Up.mean_le _ fun r hr => ?_) (Up.mean_pure ..).symm
      rcases no_room C g room r hr with rfl | d
      exacts [rel _ _ _ rfl, (dead _ _ d).trans_le zero_le]
end MoulinMajority.AllKeys.Totals
