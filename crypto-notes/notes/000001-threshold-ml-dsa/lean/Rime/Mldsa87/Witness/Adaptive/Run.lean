import Rime.Mldsa87.Witness.Adaptive.Late
import Rime.Mldsa87.Witness.Adaptive.Lost
import Rime.Mldsa87.Witness.Adaptive.RunStatement
import Rime.Mldsa87.Witness.GameControls.Run
open Common.Hop Rime.Mldsa87.MaskedForm.Model Rime.Mldsa87.MaskedForm.Model.Adaptive Rime.Mldsa87.MaskedForm.Witness.Controls
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Witness.Adaptive
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.Recorded
open Rime.Recorded (noted path_noted path_agree win_or)
open Shared.Games.Lifted.OneH.Live (Path)
open Shared.Games.Roster.Core.Wit (path_iff path_bind_iff path_map_iff path_each_iff)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {g : (z : Ora (signer ρ W)) → z.Ans}

theorem lostInRun : LostInRun := by
  intro ρ hρ n W w last hC D hD d k least weak e hN hR hq
  have card : #W.C < ρ.n := by rw [hC, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; omega
  exact (forges ρ hρ n W w last hC D hD d k least weak e hN hR hq).trans ((printed_le _ _ k least weak d _).trans
    (stronger ρ W _ _ _ k least weak _ (steadies ρ W).1 card))
theorem image_ends (w : WorksIn g) (t : 2 ≤ ρ.t) (n : ρ.n = ρ.t + 1) (last : ∀ j, j ≤ W.h) (hC : W.C = univ.erase W.h)
    {D : PieceSet (setting ρ W)} (hD : W.h ∈ D.1) {d} {k : Counts} {least weak e} (hN : 1 ≤ k.qRun) (hR : 1 ≤ k.qG) {o}
    (c : Path g (image ⟨false, e⟩ D d k least weak) o) :
    (o.2 = false ∧ o.1 = true) ∨ o.2 = true ∧ ¬ Controls.Passes W ∧ ∃ sid, Live.val g (pieces sid) = none := by
  rw [image, host_plain] at c
  obtain ⟨seed, -, c₀⟩ := path_bind_iff.1 c
  obtain ⟨xi, a, c₁⟩ := path_bind_iff.1 c₀
  obtain ⟨y, b, c₂⟩ := path_bind_iff.1 c₁
  obtain ⟨⟨v, s⟩, c₃, c₄⟩ := path_bind_iff.1 c₂
  replace c₄ := path_map_iff.1 c₄
  clear c c₀ c₁ c₂
  obtain ⟨z, c₅, rfl⟩ := c₄
  have a (j) : g (.h (.identity (seed j))) = xi j := path_each_iff.1 a j
  have b (j) : g (.h (.identity (if j ∈ W.C then seed j else 0))) = y j := path_each_iff.1 b j
  have := walk_rest w t n last D hD hC hN hR least weak e seed _ ⟨[], fun j => (W.identity.gen (xi j)).1⟩ y
    (congrArg (fun s : Key => (W.identity.gen s).1) (a _).symm) (fun j hj => by
      have m : j ∈ W.C := hC ▸ mem_erase.2 ⟨hj, mem_univ _⟩
      exact congrArg (fun s : Key => (W.identity.gen s).1) ((a j).symm.trans ((by rw [if_pos m]) : _ = _) |>.trans (b j))) v s c₃
  cases v with
  | ok f => exact .inl ⟨decide_eq_false (p := Except.ok f = .error true) (fun h => nomatch h), this 0 (Nat.zero_le _) _ c₅⟩
  | error b => exact .inr ⟨decide_eq_true (congrArg _ this.1), this.2⟩
theorem fixed_image (x D d k least weak) : fixed g (Prod.fst <$> image (W := W) x D d k least weak) true = avg (unif (Fin ρ.n → Key)) fun seed =>
    fixed g ((after D d ⟨[], fun j => (W.identity.gen (g (.h (.identity (seed j))))).1⟩
      fun j => g (.h (.identity (if j ∈ W.C.toList then seed j else 0)))).serve (Model.host x (typed (signer ρ W)))
        (st seed (fun j => some (W.identity.gen (g (.h (.identity (seed j))))).1)
          (some ⟨[], fun j => (W.identity.gen (g (.h (.identity (seed j))))).1⟩) []) >>=
      fun r => (Model.final k least weak (r.1, 0) r.2).via (typed (signer ρ W)).text) true := by
  have e (seed : Fin ρ.n → Key) : (fun j => g (.h (.identity (if j ∈ W.C.toList then seed j else 0))) : Fin ρ.n → Key) =
    fun j => g (.h (.identity (if j ∈ W.C then seed j else 0))) := funext fun j =>
      congrArg (fun s : Key => (g (.h (.identity s)) : Key)) (if_congr mem_toList rfl rfl)
  rw [image, _root_.map_bind, fixed_sample, bind_true]
  refine congrArg (avg _) (funext fun seed => congrArg (fun q : PMF Bool => q true) ?_)
  rw [_root_.map_bind, fixed_bind, fixed_each g _ (fun j => g (.h (.identity (seed j)))) fun _ => rfl, PMF.pure_bind, _root_.map_bind, fixed_bind,
    fixed_each g _ (fun j => g (.h (.identity (if j ∈ W.C then seed j else 0)))) fun _ => rfl, PMF.pure_bind]
  refine congrArg (fixed g) ?_
  rw [e seed]
  unfold after
  erw [Common.serve_map, bind_map_left, _root_.map_bind]
  exact congrArg _ (funext fun r => (Functor.map_map ..).trans ((id_map _).trans (Controls.via_self _).symm))
theorem image_le (n : ρ.n = ρ.t + 1) (hC : W.C = univ.erase W.h) (D : PieceSet (setting ρ W)) (d) (k : Counts) (least weak e) :
    (lazy Ora.law (Prod.fst <$> image ⟨false, e⟩ D d k least weak) (fun _ => none) true).toReal ≤
      Adaptive.chance (typed (signer ρ W)) ⟨false, e⟩ (ρ.t + 1) k least weak (late D d) + clash W := by
  have := Small.ora_countable (ρ := ρ) (W := W)
  unfold Adaptive.chance Adaptive.game clash
  rw [chance_on, play, show opening.via (typed (signer ρ W)).text = opening from Controls.via_self _]
  have one := lazy_le Ora.law (Prod.fst <$> image ⟨false, e⟩ D d k least weak)
    (opening (W := W) >>= fun y => (late D d y.1).serve (Adaptive.host (typed (signer ρ W)) ⟨false, e⟩) y.2 >>=
      fun r => (Adaptive.final (ρ.t + 1) k least weak r.1 r.2).via (typed (signer ρ W)).text)
    ((fun y => decide (¬ Injective y.1)) <$> opening (W := W)) 1 0 fun g => by
      rw [one_mul, add_zero, fixed_image, fixed_bind g opening, bind_true, fixed_map, map_true, ← avg_plus, fixed_opening, avg_map]
      refine avg_le_avg fun seed _ => ?_
      by_cases i : Injective fun j => (some (W.identity.gen (g (.h (.identity (seed j))))).1 : Option W.identity.VK)
      · exact (late_le g n hC D d least weak e seed i).trans le_self_add
      · exact le_add_left ((PMF.coe_le_one _ _).trans_eq (if_pos (decide_eq_true i)).symm)
  rw [one_mul, add_zero] at one
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) one
  rwa [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)] at h
theorem lateInRun : LateInRun := by
  intro ρ hρ n W w last hC D hD d k least weak e hN hR
  obtain ⟨-, t⟩ := (by decide +kernel : ∀ ρ ∈ allowed, ρ.n ≤ 8 ∧ 2 ≤ ρ.t) ρ hρ
  refine ⟨?_, fun ⟨z, key, lab, E, h₁, h₂⟩ => lt_one (chosen_mem key lab) fun b c => ?_, fun w' ps => eq_zero fun g b c => ?_⟩
  · have a := win_or Ora.law (image ⟨false, e⟩ D d k least weak) Prod.fst (fun o => o.1.2 = true ∨ ¬ WorksAt o.2) fun g o c => by
      by_cases a : WorksAt o.2
      · exact (image_ends ⟨w, works_filled a⟩ t n last hC hD hN hR (path_filled c)).imp (·.2) fun h => .inl h.1
      · exact .inr (.inr a)
    have b := image_le n hC D d k least weak e
    replace a : 1 - stalls ⟨false, e⟩ D d k least weak ≤ _ := a
    linarith
  · replace c := path_map_iff.1 c
    obtain ⟨o, c, rfl⟩ := c
    have f := chosen_fits w z key lab
    refine decide_eq_false fun h => h.elim (fun h => ?_) (· (works_noted f c))
    rcases image_ends f t n last hC hD hN hR (path_agree c (path_noted c)) with a | ⟨-, -, sid, a⟩
    · cases a.1.symm.trans h
    · exact chosen_pieces (by omega) h₁ h₂ sid a
  · replace c := path_map_iff.1 c
    obtain ⟨o, c, rfl⟩ := c
    refine decide_eq_false fun h => h.elim (fun h => ?_) (· (works_noted (w'.fits g) c))
    rcases image_ends (w'.fits g) t n last hC hD hN hR (path_agree c (path_noted c)) with a | a
    · cases a.1.symm.trans h
    · exact a.2.1 ps
/-- The two controls for primitives that may fail. -/
theorem inRun : LostInRun ∧ LateInRun ∧ Controls.Possible := ⟨lostInRun, lateInRun, Controls.possible⟩
end Rime.Mldsa87.MaskedForm.Witness.Adaptive
