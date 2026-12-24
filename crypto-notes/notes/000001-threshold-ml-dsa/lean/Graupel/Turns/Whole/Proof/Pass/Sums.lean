import Graupel.Proof.Release.Show
import Graupel.Turns.Whole.Proof.HeldRelayed
import Graupel.Turns.Whole.Proof.Pass.Plan
import Graupel.Turns.Whole.Proof.SmudgeFive
open Common.Hop Common.PadGame Graupel.Proof Graupel.Proof.Up
/-! # Graupel with tokens: the hops on sums hold for a caller that is shown the keys -/
noncomputable section
namespace Graupel.Turns.Whole.Pass
open Classical Function Common
open Graupel.Proof.Games
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open scoped ENNReal
open Graupel.Proof.Two Graupel.Proof.Two.Whole.Wide
open Graupel.Proof.Two.Up.Tokens.Held (Rosters Values Both handing cells copy_le mask_le yields_peek yields_shifted handed_first
  val_held realPart barePart watched_eq masked_eq masked toHeld floods flooded held_first flooded_first held_le)
open Graupel.Proof.Up.Held (fixed_first lazy_first added)
open Graupel.Proof.Sign (Yields)
open Graupel.Release (showing_on shown fix_showing under_showing worth_shown worth_passing sidePart side_eq)

theorem fresh_holds : Fresh := fun C H E S R α v B => by
  refine (once_le Up.Tokens.Draws.dist (holders R C H v) B).trans (le_of_eq ?_)
  have first : ((holders R C H v).first ()).via (drawing Up.Tokens.Draws.dist) = (fun y => ((y.2.1, y.1), y.2)) <$> (do
      let κ ← (Two.Up.start E).via fun z => call (Sum.inl z); let a ← sample (unif _); let y := R.targets.shared (S.whole κ) a
      pure ((κ.table.toPublic, y.1), κ, Two.Up.Tokens.Held.State.start, y.2)) := by
    refine (Hop.via_map ..).trans (congrArg _ ?_)
    simp only [Tokens.holders]; rfl
  have host (x s) : ((holders R C H v).host x s).via (drawing Up.Tokens.Draws.dist) = (fun r => (r.1, s.1, r.2)) <$>
      handing R C (modq s.1.k.s.1) s.1.table (fun z => call (Sum.inl z)) (fun c => call (Sum.inr c)) (fun c => sample c.dist) x s.2 := by
    simp only [holders, Release.showing, Tokens.holders, Hop.via_map, Tokens.via_handing, Sign.Table.via_call]; rfl
  have last (a s) : ((holders R C H v).last a s).via (drawing Up.Tokens.Draws.dist) =
      (· && decide (R.Short s.1 (added s.1.table s.2.1.e) ∧ s.2.1.lists ≤ H)) <$>
      (v a s.1.table.pk s.2.1.t.mus).via fun z => call (Sum.inl z) := by
    simp only [holders, Release.showing, Tokens.holders, Hop.via_map, Sign.Table.via_via, Sign.Table.via_call]; rfl
  simp only [first, host, last]
  exact congrArg (Game.chance · B) (showing_on ..).symm

section
variable {α : Type} {E : Two.Sign.Engine} {S : Two.Up.Setup E} (R : Rosters S) (C : Sign.Caps) (H : ℕ) (g : (z : Sign.Top) → z.Ans E)
  (h : Offsets.Cell 128 → S.Share × Values) (v : Up.Held.Ends E α)
theorem handed_worth (B) : ((handed R C H v).fix (both' g h : (z : _) → Both S z)).worth B ≤
    avg (fixed g (Two.Up.start E)) fun κ => (Two.Up.Tokens.Held.watched R C H g κ h (fun a _ _ => a) v).worth fun i => B (κ, i) := by
  refine (congrArg (Up.Fix.worth · B) (fix_showing (Two.Up.Tokens.Held.handed R C H v) (·.1) _)).trans_le ((worth_shown ..).trans_le ?_)
  refine ((handed_first R C H g h _ v _).trans_le (avg_le_avg fun κ _ => le_of_le_of_eq ?_
    ((first_under ..).trans ((congrArg (avg · _) ((first_on ..).trans
    ((fixed_map ..).trans (congrArg _ (fix_sample' ..))))).trans (Hyb.avg_map ..))).symm))
  refine avg_le_avg fun a _ => le_of_le_of_eq ?_ (val_yields ((Yields.each fun k => yields_peek R h _ 0 0 k _ _).map _)).symm
  refine copy_le R C H g κ h _ v _ _ ⟨.start, _, _, _⟩ (funext fun r => funext fun n => funext fun k => ?_) (by
    simp [Offsets.Setting.shared]) nofun
  simp only [Offsets.Setting.shared]
  by_cases t : r = 0 ∧ n = 0
  · simp [t]
  · rw [if_neg t, if_neg fun u => t ⟨u.1, u.2.1⟩]
theorem masked_worth (B) : (avg (fixed g (Two.Up.start E)) fun κ => (masked R C H g κ h (fun a _ _ => a) v).worth fun i => B (κ, i)) ≤
    ((shown ((Two.Up.Tokens.Held.held R C H v).fix g) (·.1)).under (Release.passing (toHeld R α) _) h).worth B := by
  refine le_of_le_of_eq ?_ ((worth_passing ..).trans (held_first C R H g v _)).symm
  refine avg_le_avg fun κ m => ?_
  have read (z fin) := (val_held R C H g κ h v (.sum (.ora z) 0 0) fin .start).trans ((fixed_still ..).trans
    ((val_map ..).trans (Up.Tokens.val_ora reads_still ..)))
  refine le_of_le_of_eq ?_ ((val_bind ..).trans ((read ..).trans ((val_bind ..).trans ((read ..).trans ((val_bind ..).trans
    ((read ..).trans ((val_bind ..).trans (val_sample ..)))))))).symm
  refine ((first_under ..).trans ((first_under ..).trans ((congrArg (avg · _) ((first_on ..).trans ((fixed_map ..).trans
    (congrArg _ (fix_sample' ..))))).trans (Hyb.avg_map ..)))).trans_le (avg_le_avg fun a _ => ?_)
  refine (val_pure ..).trans_le ((val_yields ((Yields.each fun k => yields_shifted R h _ 0 0 k _ _ _).map _)).trans_le
    (le_of_le_of_eq ?_ (val_pure ..).symm))
  have e : (⟨κ.table.toPublic, g (.inr (.a κ.table.rho)), g (.inr (.main κ.table.seed)), g (.inr (.sub κ.table.seed))⟩ : Up.Table E) =
      added κ.table 0 := (Two.Up.Sums.start_keys g m).1.trans (by simp [added])
  refine le_of_le_of_eq (mask_le R C H g κ h _ v _ ⟨.start, _, _, _⟩ _ _ .start
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => trivial, rfl, rfl, rfl⟩,
    fun _ => rfl, fun _ => rfl, nofun, funext fun r => funext fun n => funext fun k => ?_⟩) (by rw [e]; rfl)
  simp only [Offsets.Setting.shared]
  by_cases t : r = 0 ∧ n = 0
  · simp [t]
  · rw [if_neg t, if_neg fun u => t ⟨u.1, u.2.1⟩]; rfl
def relayPart : Up.Part ((Release.passing (toHeld R α) (Proof.Up.Keys E)).comp (held R C H v)) (laws (Sign.Top.dist E) (cells S)) :=
  sidePart (.self (held R C H v)) _
theorem relay_eq : Game.fix _ ((relayPart R C H v).pull (both' g h)) =
    (shown ((Two.Up.Tokens.Held.held R C H v).fix g) (·.1)).under (Release.passing (toHeld R α) _) h :=
  (side_eq ..).trans (congrArg (Up.Fix.under · (Release.passing (toHeld R α) _) h)
    (fix_showing (Two.Up.Tokens.Held.held R C H v) (·.1) g))
end
theorem relayed_holds : Relayed := fun C H E S R α v fits B => by
  have := @Up.Sums.top_countable E
  have targets : R.targets.Fits := ⟨(fits.base.each 0).roster.unit, (fits.base.each 0).roster.apart,
    fun r => (fits.base.each r).room.1, fun r => (fits.base.each r).few⟩
  rw [← chance_comp]
  refine compare_two (ν := Sign.Top.dist E) (ν' := cells S) (.self (handed R C H v)) (relayPart R C H v) B B
    (fun g => sample (fixed g (Two.Up.start E)) >>= fun κ => (realPart R C H g (fun a _ _ => a) v κ).flat fun i => B (κ, i))
    (fun g => sample (fixed g (Two.Up.start E)) >>= fun κ => (barePart R C H g (fun a _ _ => a) v κ).flat fun i => B (κ, i))
    (fun g h => ?_) (fun g => ?_) fun g h => ?_
  · rw [fixed_first]
    refine (handed_worth R C H g h v B).trans_eq (congrArg (avg _) (funext fun κ => ?_))
    exact ((Up.Part.fixed_flat ..).trans (congrArg (Up.Fix.worth · _) (watched_eq R C H g h _ v κ))).symm
  · rw [lazy_first, lazy_first]
    refine (congrArg (avg _) (funext fun κ => ?_)).le
    rw [Up.Part.lazy_flat, Up.Part.lazy_flat, chance_comp, chance_comp, chance_comp]
    exact congrArg _ (Offsets.sameChance _ _ _ _ _ targets ..)
  · rw [fixed_first]
    refine le_of_eq_of_le (congrArg (avg _) (funext fun κ => ?_))
      ((masked_worth R C H g h v B).trans_eq (congrArg (Up.Fix.worth · B) (relay_eq R C H g h v).symm))
    exact (Up.Part.fixed_flat ..).trans (congrArg (Up.Fix.worth · _) (masked_eq R C H g h _ v κ))

/-- The game on smudged sums under the layer that shows the keys. -/
def asksPart {α : Type} {E : Two.Sign.Engine} {S : Two.Up.Setup E} (R : Rosters S) (C : Sign.Caps) (H : ℕ) (law) (v : Up.Held.Ends E α) :
    Up.Part ((asks R C H v).comp (floods (Sign.Top.dist E) R.most H law)) (Sign.Top.dist E) :=
  have : IsEmpty (asks R C H v).Z := inferInstanceAs (IsEmpty Empty)
  (Up.Part.self (floods (Sign.Top.dist E) R.most H law)).bare (asks R C H v)
theorem asks_eq {α : Type} {E : Two.Sign.Engine} {S : Two.Up.Setup E} (R : Rosters S) (C : Sign.Caps) (H : ℕ) (law)
    (v : Up.Held.Ends E α) (g) : Game.fix _ ((asksPart R C H law v).pull g) = shown (flooded C R H law g v) (·.1.1) :=
  (fix_comp ..).trans ((congrArg _ (funext fun e => e.elim)).trans (under_showing ..))
theorem hop5_holds : Hop5 := fun C H E S R eK a r α v B => by
  have := @Up.Sums.top_countable E
  refine (compare (ν := Sign.Top.dist E) (.self (held R C H v)) (asksPart R C H SumRequest.real v) B B
    ((fun κ => decide (¬ R.Exact κ)) <$> Two.Up.start E) fun g => ?_).trans (add_le_add (chance_comp ..).le ?_)
  · rw [asks_eq, fixed_map, map_true]
    refine ((congrArg (Up.Fix.worth · B) (fix_showing ..)).trans ((worth_shown ..).trans (held_first C R H g v _))).trans_le
      (le_of_le_of_eq ?_ (congrArg (· + _) ((worth_shown ..).trans (flooded_first C R H SumRequest.real g v _)).symm))
    rw [← Hyb.avg_add]
    refine Hyb.avg_mono _ fun κ => ?_
    by_cases ex : R.Exact κ
    · exact (held_le H g v r.fits r.base.tries ex _).trans le_self_add
    · refine (Hyb.val_le_one _ _ (fun _ _ => PMF.coe_le_one _ _) _ _).trans ?_
      simp [ex, indB]
  · refine ENNReal.toReal_le_of_le_ofReal r.base.pos (le_of_eq_of_le ?_ r.base.rare)
    rw [lazy_map, Graupel.chance, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    congr 1; ext κ; simp
end Graupel.Turns.Whole.Pass
