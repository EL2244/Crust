import Rime.Mldsa87.Witness.Honest.KeyAll
import Rime.Mldsa87.Witness.Record
open Rime.Mldsa87.MaskedForm.Model Shared.Games.Lifted.OneH.Live
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Witness.Honest
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.MaskedForm.Witness.Controls Rime.Mldsa87.Live.Control
open Rime.Live hiding Fair Flat Keyed Sound Sure Toy Width accept_zero bit_ofBits check_zero cross_zero energy_zero fine fineBall fine_admissible fine_ball fine_energy fine_small fine_weight hide_ones hide_zero hide_zeros image_zero lead_some length_others mem_above mem_below mem_led mem_others mem_parts ofBits recovered samp_of samp_when samp_zero samp_zeroStr scale_zero scaled_zero secret_le secret_pos sent_le shareOf_zero started toyF toyH toyTable toyTable_support toyWorld use_id use_piece val val_H val_all val_bind val_discard val_expand val_failure val_ite val_keyId val_map val_mapM val_mapM' val_mapM_none val_need val_piece val_pure val_test val_test_some value_zero vec_zero wide_of_zero wide_one wide_read_zero wide_xor_self wide_xor_zero widths zeroAns zeroBits zeroStr zero_wide_xor zero₁ zero₂ zero₃ zero₄ zero₅ zero₆ zero₇
open Rime.Mldsa87.Live hiding Claims Fair Keyed Sound Wins recovered started
open Rime.Mldsa87.MaskedForm.Live
open Shared.Games.Lifted.OneH.Live (Path)
open Shared.Games.Roster.Core.Wit (path_iff path_bind_iff path_map_iff)
attribute [local irreducible] keyCheck gaussianSample
open Rime.Mldsa87.Recorded
open Rime.Recorded (noted path_noted path_agree)
variable {ρ : Row} {W : World ρ.n} {g : (z : Ora (signer ρ W)) → z.Ans}
theorem ceremony_in_run : CeremonyInRun := by
  intro ρ hρ W w g e p seed l o ho a
  refine (ceremony_at (g := filled g o.2) hρ ⟨w, works_filled a⟩ e p seed (fun i => by rw [filled_identity]; exact l i) o.1
    (path_iff.1 (path_filled (path_iff.2 ho)))).imp (·.1) fun ⟨m, k, h₁, h₂, h₃, h₄⟩ => ⟨m, k, h₁, h₂, ?_, h₄⟩
  rw [h₃, filled_matrix]
theorem works_at {α : Type} {p : X (signer ρ W) α} {o} (w : Serves g) (c : Lifted.OneH.Live.Path g (noted p) o) : WorksAt o.2 := by
  have e := path_noted c
  exact ⟨fun y x m r hx hm hr => w.signs y x m r hx
      (hm.imp id (.imp (fun ⟨_, _, _, _, h⟩ => ⟨_, _, _, _, e _ h⟩) fun ⟨_, _, _, h⟩ => ⟨_, _, _, e _ h⟩))
      (hr.imp id (.imp (fun ⟨_, _, h⟩ => ⟨_, _, e _ h⟩) fun ⟨_, _, _, _, h⟩ => ⟨_, _, _, _, e _ h⟩)),
    fun x r hx hr => w.opens x r (hx.imp id fun ⟨_, _, h⟩ => ⟨_, _, e _ h⟩)
      (hr.imp id (.imp (fun ⟨_, _, h⟩ => ⟨_, _, e _ h⟩) fun ⟨_, _, _, _, h⟩ => ⟨_, _, _, _, e _ h⟩))⟩
/-- A table that gives each piece its key and label, each seed as its identity value, and 0 as each digest to sign, coins
and seed of the KEM. -/
def picked (key : PieceSet (setting ρ W) → Key) (lab : PieceSet (setting ρ W) → Dig) : (z : Ora (signer ρ W)) → z.Ans :=
  blank fun
    | .h (.pieceKey _ _ C) => key C
    | .h (.piece _ C _) => lab C
    | .h (.identity s) => s
    | z => z.law.support_nonempty.some
theorem picked_mem (key lab) (z : Ora (signer ρ W)) : picked key lab z ∈ z.law.support := by
  rcases z with x | _ | _ | _
  · cases x with
    | draw _ _ x => cases x <;> first | exact Set.Nonempty.some_mem _ | exact PMF.mem_support_uniformOfFintype _
    | _ => first | exact Set.Nonempty.some_mem _ | exact PMF.mem_support_uniformOfFintype _
  all_goals exact Set.Nonempty.some_mem _
theorem picked_serves (w : Correct W) (o : WorksAt (T := signer ρ W) []) (key lab) : Serves (picked (W := W) key lab) :=
  ⟨w, fun y x m r hx hm hr => o.signs y x m r hx
      (.inl (hm.elim id fun h => h.elim (fun ⟨_, _, _, _, h⟩ => h.symm) fun ⟨_, _, _, h⟩ => h.symm))
      (.inl (hr.elim id fun h => h.elim (fun ⟨_, _, h⟩ => h.symm) fun ⟨_, _, _, _, h⟩ => h.symm)),
    fun x r hx hr => o.opens x r (.inl (hx.elim id fun ⟨_, _, h⟩ => h.symm))
      (.inl (hr.elim id fun h => h.elim (fun ⟨_, _, h⟩ => h.symm) fun ⟨_, _, _, _, h⟩ => h.symm))⟩
theorem picked_drawn (t : 1 ≤ ρ.t ∧ ρ.t ≤ ρ.n) {key lab} {E : PieceSet (setting ρ W) → Pair}
    (h₁ : ∀ C, ρ.dist.draw (W.prf.use (key C) (.piece (lab C))) = some (E C) ∧ (ρ.t < ρ.n ∨ (setting ρ W).redraw (scaled (E C))))
    (h₂ : ∀ i (S : SignerSet (setting ρ W)), i ∈ S.1 → (setting ρ W).check i S.1 (shareOf E i S)) (rs sid) :
    Live.val (picked key lab) (drawn rs sid) ≠ none := by
  have one (C) : Live.val (picked key lab) (do piece (← H (.dealDraw (rs (← need (dealer C))) (.seed C))) sid C) = some (0, E C) := by
    obtain ⟨j, hj⟩ := lead_some (G := setting ρ W) t.1 t.2 C
    simp only [val_bind, val_need, hj, Option.bind_some, val_H]
    rw [piece, List.finRange_succ]
    simp only [pieceTries, val_bind, val_H, Option.bind_some, val_need]
    refine (congrArg (Option.bind · _) (h₁ C).1).trans ?_
    rw [Option.bind_some, if_pos (h₁ C).2]; rfl
  have e : (fun C => (((pieceSets (setting ρ W)).map fun C => ((0 : Fin 64), E C))[(pieceSets _).idxOf C]?.map (·.2)).getD 0) = E :=
    funext fun C => by rw [map_idx (mem_parts C)]; rfl
  rw [drawn, val_bind, val_mapM _ _ _ (fun C => (0, E C)) fun C _ => one C, Option.bind_some]
  simp only [e, val_bind, val_test, val_pure, if_pos h₂]
  nofun
theorem completes : Completes := by
  intro ρ hρ W w ⟨z, key, lab, E, h₁, h₂⟩
  have t := (by decide +kernel : ∀ ρ ∈ allowed, 1 ≤ ρ.t ∧ ρ.t ≤ ρ.n) ρ hρ
  have s := picked_serves w z key lab
  refine ⟨picked key lab, picked_mem key lab, fun _ => rfl, fun e p seed l o ho => ⟨works_at s (path_iff.2 ho), ?_⟩⟩
  have c := path_iff.2 ho
  rcases ceremony_at hρ s e p seed l o.1 (path_iff.1 (path_agree c (path_noted c))) with ⟨-, -, rs, sid, a⟩ | ⟨m, -, a, -⟩
  exacts [(picked_drawn t h₁ h₂ rs sid a).elim, ⟨m, a⟩]
theorem apart_in_run : ApartInRun := by
  intro ρ W τ r p seed i run rs e j k l s len d
  refine ⟨?_, fun o ho a => ?_⟩
  · rw [Live.fixed_of_noDraw τ (Key.sure_round p seed i _ _ _)]
    refine congrArg _ ?_
    show Live.val τ _ = none
    simp only [Model.round, val_bind, val_H, Option.bind_some, val_test, if_true, val_all]
    rw [if_pos ⟨trivial, len⟩, Option.bind_some, if_neg]; · rfl
    intro a
    have := a j (Live.mem_parties j)
    rw [ite_eq_left_iff, imp_iff_not (by simp), not_not] at this
    have := this k (List.mem_filter.2 ⟨mem_above.2 l, by simpa using s⟩)
    rw [if_neg d] at this; cases this
  · rw [path_sure (Key.sure_round p seed i _ _ _) (path_filled (path_iff.2 ho))]
    show (Live.val (filled τ o.2) _).isSome
    simp only [Model.round, Model.identitySign, val_bind, val_H, Option.bind_some, val_test, val_viewAt, val_pure, val_need,
      Bool.false_eq_true, if_false]
    rw [if_pos ⟨trivial, len⟩, Option.bind_some, (Option.eq_some_of_isSome ((works_filled a).signs _ "round" _ _ (.inl rfl)
      (.inr (.inl ⟨_, _, _, _, rfl⟩)) (.inr (.inl ⟨_, _, rfl⟩))) :)]
    rfl
/-- Honest key generation for primitives that may fail. -/
theorem inRun : InRun := ⟨ceremony_in_run, completes, apart_in_run⟩
end Rime.Mldsa87.MaskedForm.Witness.Honest
