import Graupel.Proof.OffsetsTop
import Graupel.Proof.TwoUpHeldCount
import Graupel.Proof.TwoUpHeldJoin
import Graupel.Proof.TwoUpHeldMoreFive
import Graupel.Proof.TwoUpHeldMoreKnown
import Graupel.Proof.UpHeldTop
open Common.Hop Common.PadGame
namespace Graupel.Proof.Two.Up.Held
export Graupel.Proof.Up.Held (Ends added fixed_first lazy_first)
end Graupel.Proof.Two.Up.Held
namespace Graupel.Proof.Two.Up
export Graupel.Proof.Up (Keys Part Table compare_two first_on first_under fix_comp fixed_still reads_still val_ora val_yields)
end Graupel.Proof.Two.Up
noncomputable section
namespace Graupel.Proof.Two.Up.Held
open Classical Function Common
open Graupel.Proof.Games
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Sign (Top Caps Yields)
open Graupel.Proof.Two.Sign (Engine)
open Graupel.Proof.Offsets (Cell)
variable {α β : Type} {E : Engine} {S : Setup E} (R : Rosters S) (C : Caps) (H : ℕ) (g : (z : Sign.Top) → z.Ans E)
  (h : Cell 128 → S.Share × Values) (look : Look S α β) (v : Ends E β)

theorem masked_le (B) : (avg (fixed g (start E)) fun κ => (masked R C H g κ h look v).worth B) ≤ (relayedAt R C H g h look v).worth B := by
  refine le_of_le_of_eq ?_ ((first_under ..).trans ((congrArg (avg · _) ((first_on ..).trans (fixed_map ..))).trans (Hyb.avg_map ..))).symm
  refine avg_le_avg fun κ m => ?_
  have read (z fin) := (val_held R C H g κ h v (.sum (.ora z) 0 0) fin .start).trans ((fixed_still ..).trans
    ((val_map ..).trans (val_ora reads_still ..)))
  refine le_of_le_of_eq ?_ ((val_bind ..).trans ((read ..).trans ((val_bind ..).trans ((read ..).trans ((val_bind ..).trans
    ((read ..).trans ((val_bind ..).trans (val_sample ..)))))))).symm
  refine ((first_under ..).trans ((first_under ..).trans ((congrArg (avg · _) ((first_on ..).trans ((fixed_map ..).trans
    (congrArg _ (fix_sample' ..))))).trans (Hyb.avg_map ..)))).trans_le (avg_le_avg fun a _ => ?_)
  refine (val_pure ..).trans_le ((val_yields ((Yields.each fun k => yields_shifted R h _ 0 0 k _ _ _).map _)).trans_le
    (le_of_le_of_eq ?_ (val_pure ..).symm))
  have e : (⟨κ.table.toPublic, g (.inr (.a κ.table.rho)), g (.inr (.main κ.table.seed)), g (.inr (.sub κ.table.seed))⟩ : Table E) =
      added κ.table 0 := (Sums.start_keys g m).1.trans (by simp [added])
  refine le_of_le_of_eq (mask_le R C H g κ h look v _ ⟨.start, _, _, _⟩ _ _ .start ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => trivial⟩,
    fun _ => rfl, fun _ => rfl, nofun, funext fun r => funext fun n => funext fun k => ?_⟩) (by rw [e]; rfl)
  simp only [Offsets.Setting.shared]
  by_cases t : r = 0 ∧ n = 0
  · simp [t]
  · rw [if_neg t, if_neg fun u => t ⟨u.1, u.2.1⟩]; rfl
def relayPart : Part ((Reductions.toHeldWith R look).comp (held R C H v)) (laws (Top.dist E) fun _ : Cell 128 => unif (S.Share × Values)) :=
  ⟨Sum.swap, fun | .inl _ => id | .inr _ => id, Sum.swap_leftInverse.injective, fun | .inl _ => PMF.map_id _ | .inr _ => PMF.map_id _⟩
abbrev cells (S : Setup E) : (c : Cell 128) → PMF ((fun _ => S.Share × Values) c) := fun _ => unif _
def handPart : Part (handedWith R C H look v) (laws (Top.dist E) (cells S)) := .self _
def realPart (κ : Keys E) : Part ((copied R C H g κ look v).comp (R.targets.real .nothing (S.whole κ))) (cells S) :=
  have : IsEmpty (copied R C H g κ look v).Z := inferInstanceAs (IsEmpty Empty)
  (Up.Part.self _).bare _
def barePart (κ : Keys E) : Part ((copied R C H g κ look v).comp ((R.targets.outer (S.whole κ) (covered (S.whole κ))).comp
    (R.targets.bare .nothing))) (cells S) :=
  have : IsEmpty (copied R C H g κ look v).Z := inferInstanceAs (IsEmpty Empty)
  have : IsEmpty (R.targets.outer (S.whole κ) (covered (S.whole κ))).Z := inferInstanceAs (IsEmpty Empty)
  ((Up.Part.self _).bare _).bare _
theorem watched_eq (κ) : Game.fix _ ((realPart R C H g look v κ).pull h) = watched R C H g κ h look v :=
  (fix_comp ..).trans (congrArg _ (funext fun e => e.elim))
theorem masked_eq (κ) : Game.fix _ ((barePart R C H g look v κ).pull h) = masked R C H g κ h look v :=
  (fix_comp ..).trans (congrArg₂ (Up.Fix.under · _ ·) ((fix_comp ..).trans (congrArg _ (funext fun e => e.elim))) (funext fun e => e.elim))
theorem relayed_eq : Game.fix _ ((relayPart R C H look v).pull (both' g h)) = relayedAt R C H g h look v := fix_comp ..
theorem relayed : Relayed := fun C H E S R α β look v fits B => by
  have := @Up.Sums.top_countable E
  have targets : R.targets.Fits := ⟨(fits.each 0).roster.unit, (fits.each 0).roster.apart, fun r => (fits.each r).room.1,
    fun r => (fits.each r).few⟩
  rw [← chance_comp]
  refine compare_two (handPart R C H look v) (relayPart R C H look v) B B
    (fun g => sample (fixed g (start E)) >>= fun κ => (realPart R C H g look v κ).flat B)
    (fun g => sample (fixed g (start E)) >>= fun κ => (barePart R C H g look v κ).flat B) (fun g h => ?_) (fun g => ?_) fun g h => ?_
  · rw [fixed_first, show (handPart R C H look v).pull (both' g h) = both' g h from rfl]
    refine (handed_le R C H g h look v B).trans_eq (congrArg (avg _) (funext fun κ => ?_))
    exact ((Up.Part.fixed_flat ..).trans (congrArg (Up.Fix.worth · B) (watched_eq R C H g h look v κ))).symm
  · rw [lazy_first, lazy_first]
    refine (congrArg (avg _) (funext fun κ => ?_)).le
    rw [Up.Part.lazy_flat, Up.Part.lazy_flat, chance_comp, chance_comp, chance_comp]
    exact congrArg _ (Offsets.sameChance _ _ _ _ _ targets ..)
  · rw [fixed_first]
    refine le_of_eq_of_le (congrArg (avg _) (funext fun κ => ?_))
      ((masked_le R C H g h look v B).trans_eq (congrArg (Up.Fix.worth · B) (relayed_eq R C H g h look v).symm))
    exact (Up.Part.fixed_flat ..).trans (congrArg (Up.Fix.worth · B) (masked_eq R C H g h look v κ))
theorem simulated : Simulated := chain fitted listed hop5 hop6 known_held
end Graupel.Proof.Two.Up.Held
