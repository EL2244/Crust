import Graupel.Proof.IdealKeygen.Mirrors
import Graupel.Turns.Keys.Proof.Tokens.MirrorRun
import Graupel.Turns.Whole.Proof.Pass.Upward
import Graupel.Turns.Whole.Proof.Through
open Common.Hop Graupel.Proof
/-! # After key generation, Graupel with tokens: all layers over the store, as one game -/
noncomputable section
namespace Graupel.Turns.Whole.Mirror.Picked
open Classical Finset Function Common Common.Threshold
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Two.Whole
open Graupel.Proof.Up (fix_comp first_under)
open Graupel.Proof.Two.Up (start)
open Graupel.Tamper (Change any late mm mb bm)
open Graupel.IdealKeygen (blank bare halves)
open Graupel.Turns.Keys (Origin Halves Reply)
open Graupel.Turns.Keys.WithTokens (Shift Forger silent low)
variable {E : Evaluator} (F : Primitives E) (Z : Sizes) (o : Origin) (C : Finset Party)
attribute [local irreducible] Tamper.Short

/-! ## The store keeps the draws -/
theorem served {D D₀ ρ : Type} {E : Two.Sign.Engine} {S : Two.Up.Setup E} (R : Two.Up.Held.Rosters S) (N : Wide.Tokens.Links S)
    {C : Sign.Caps} {H : ℕ} (pass : D → Up.Keys E → Bool) (low : D → Up.Keys E → Up.Keys E)
    (store : D → Up.Keys E → Wide.Tokens.Store S → Wide.Tokens.Store S) (μ : D₀ → Up.Keys E → PMF (Up.Keys E)) (cut : Up.Keys E → ρ) (B) :
    let K := Pass.store R N C H; let L := Pass.shares R N C H
    let M := IdealKeygen.keyed pass low μ (ν := L.ν) (f := L.first) (h := L.host) (l := L.last) Wide.Tokens.Op.isOra (Prod.map blank id) cut
      fun d κ s => (store d κ s.1, s.2)
    let M' := IdealKeygen.twice K Wide.Tokens.Op.isOra any false (fun d s => (pass d s.1.1, (low d s.1.1, store d s.1.1 s.1.2.1, s.1.2.2), s.2))
      (fun i => (fun y => (Prod.map blank id y.1, (), y.2)) <$> K.first i) (fun c _ s => μ c s.1.1) fun κ s => (cut κ, (κ, s.1.2), s.2)
    play (M'.first ()) M'.host M'.last B = (play (M.first ()) M.host M.last B).serve serving' (fun _ => .new, fun _ => none) >>= fun r => pure r.1 :=
  IdealKeygen.play_served (no := any) (Pass.shares R N C H) serving' (fun _ => .new, fun _ => none)
    (fun d s => (pass d s.1, low d s.1, store d s.1 s.2.1, s.2.2)) (Prod.map blank id) (fun c _ s => μ c s.1) (fun κ s => (cut κ, κ, s.2)) B
abbrev kept := Pass.store (rosters E Z C) (links F Z C) caps 0
def storing := IdealKeygen.twice (kept F Z C) Wide.Tokens.Op.isOra any false
  (fun (d : Change) s => (d.passes s.1.1, (d.low s.1.1, Keys.WithTokens.store E Z C d s.1.1 s.1.2.1, s.1.2.2), s.2))
  (fun i => (fun y => (Prod.map blank id y.1, (), y.2)) <$> (kept F Z C).first i) (fun (c : o.Choice) _ s => low o c s.1.1)
  fun κ s => (halves κ, (κ, s.1.2), s.2)
open Graupel.Proof.Two.Whole.Wide.Tokens.Routed Graupel.Proof.Games in
theorem streamed (B) : (streams' (setup E Z C) false).chance ((storing F Z o C).run B) ≤
    (Commit.real (Up.seals caps engine.toEngine)).chance ((Keys.WithTokens.shares F Z o C).run B) := by
  have := left_countable (C := caps) (S := setup E Z C)
  refine (chance_flat ..).trans_le (le_trans (ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_) (chance_flat ..).ge)
  refine kept_le (V := Left.Ans (setup E Z C)) _ Up.Tokens.Draws.dist Wide.Tokens.Routed.place same
    (by rintro ((_ | _ | _) | _) ((_ | _ | _) | _) e <;> cases e <;> rfl)
    (by rintro ((_ | _ | _) | _) <;> exact PMF.map_id _) _ _ fun g => ?_
  let L := Keys.WithTokens.shares F Z o C
  have e : play ((storing F Z o C).first ()) (storing F Z o C).host (storing F Z o C).last B =
      (play (L.first ()) L.host L.last B).serve serving' (fun _ => .new, fun _ => none) >>= fun r => pure r.1 :=
    served (rosters E Z C) (links F Z C) Change.passes Change.low (Keys.WithTokens.store E Z C) (low o) halves B
  rw [e]
  generalize play (L.first ()) L.host L.last B = P
  have k := served_le g P indB (fun _ => .new) (fun _ => none) []
  refine (fixed_run g _ (fun b m => second (pure (b && decide (Rename.Matched m)))) ..).trans_le
    (le_trans ?_ (k.trans (Eq.ge ((congrArg (Hop.val _ _ · _) (Hop.via_bind ..)).trans ((val_bind ..).trans ?_)))))
  · refine (val_bind ..).trans_le (avg_le_avg fun r _ => (val_pure ..).trans_le ?_)
    show PMF.pure (r.1.1 && _) true ≤ indB r.1.1
    cases r.1.1
    exacts [by simp, PMF.coe_le_one ..]
  · exact congrArg (Hop.val _ · _ _) (funext fun r => funext fun _ => Hop.val_ret ..)

/-! ## One game -/
abbrev dealer := Keys.WithTokens.dealt F Z C
abbrev under := (Pass.control (rosters E Z C) (links F Z C) caps).comp ((kept F Z C).comp (streams' (setup E Z C) true))
/-- The state of the layer toWide after the change. -/
def shifted (d : Shift) (g : Holding F Z) : Holding F Z :=
  ⟨{ g.log with pub := d.table g.log.pub }, fun i => { d with whole := false, shares := 0 }.state F Z C 0 i (g.state i), g.numbers⟩
def sent (d : Shift) (s : ((silent F Z C).comp (under F Z C)).σ) :=
  (fun r => (d.passes s.2.2.1.1.1, r.1, r.2)) <$> ((fun _ => shifted F Z C d s.1) <$> call (Sum.inl (Wide.Tokens.Call.pass (.add 0)))).serve
    ((under F Z C).inner Cell.Ans) (((d.below s.2.1.1.1, s.2.1.1.2), s.2.1.2),
      ((d.low s.2.2.1.1.1, Keys.WithTokens.store E Z C d.toChange s.2.2.1.1.1 s.2.2.1.1.2.1, s.2.2.1.1.2.2), s.2.2.1.2), s.2.2.2)
abbrev changing : Game (Given E) (Tamper.Named (Moves F Z) Shift) (Forgery types) :=
  late ((silent F Z C).comp (under F Z C)) Move.isOracle (dealer F Z C).refusal false (sent F Z C)
/-- The view and the state below the layer toWide at the start. -/
abbrev blanked (y : Two.Up.Given (setup E Z C) × (under F Z C).σ) : Two.Up.Given (setup E Z C) × Unit × (under F Z C).σ :=
  (((blank y.2.1.1.1).toPublic, y.1.2), (), ((blank y.2.1.1.1, y.2.1.1.2), y.2.1.2), y.2.2)
abbrev filled (b : Halves) (s : Holding F Z) : Holding F Z :=
  let g := (dealer F Z C).filled b ⟨s.log, s.state, ()⟩; ⟨g.log, g.state, s.numbers⟩
abbrev redrawn (κ : Up.Keys engine) (s : (under F Z C).σ) : (under F Z C).σ :=
  (((IdealKeygen.below (halves κ) s.1.1.1, s.1.1.2), s.1.2), ((κ, s.2.1.1.2), s.2.1.2), s.2.2)
def joined : Game (Given E) (Reply o (Moves F Z) Shift) (Forgery types) := IdealKeygen.drawn (I'' := Unit) (changing F Z C)
  (onBelow Move.isOracle) (dealer F Z C).early (fun i => Common.right (blanked F Z C <$> (under F Z C).first i) >>= fun y =>
    (fun r => ((dealer F Z C).hide r.1.1, (), none, r.1.2, r.2)) <$> ((silent F Z C).first y.1).serve ((under F Z C).inner Cell.Ans) y.2.2)
  fun (c : o.Choice) _ s => (fun κ => (halves κ, s.1, filled F Z C (halves κ) s.2.1, redrawn F Z C κ s.2.2)) <$> sample (low o c s.2.2.2.1.1.1)
theorem only_silent (y) : Tamper.Only Wide.Tokens.Call.isOra ((silent F Z C).first y) :=
  ⟨rfl, fun _ => ⟨rfl, fun _ => ⟨rfl, fun _ _ _ => trivial⟩⟩⟩
theorem joined_eq (A : Forger F Z o) : (streams' (setup E Z C) true).chance ((storing F Z o C).run
    ((Keys.WithTokens.listing F Z o C).run ((Keys.WithTokens.toWide F Z o C).run A))) = (joined F Z o C).chance A := by
  refine (IdealKeygen.chance_boxed' (no := any) (kept F Z C) (streams' (setup E Z C) true) (fun b m => b && decide (Rename.Matched m))
    (fun _ _ => rfl) (fun _ => rfl)
    (fun (d : Change) s => (d.passes s.1.1, (d.low s.1.1, Keys.WithTokens.store E Z C d s.1.1 s.1.2.1, s.1.2.2), s.2)) (Prod.map blank id)
    (fun (c : o.Choice) _ s => low o c s.1.1) (fun κ s => (halves κ, (κ, s.1.2), s.2)) _).trans ?_
  refine (IdealKeygen.chance_relayed' (no := any) (no' := any) (Pass.control (rosters E Z C) (links F Z C) caps) _
    (Pass.counts_control ..).profile (fun _ => trivial) (fun _ _ => trivial) _ _ _ _ _ _
    (fun b s => ((IdealKeygen.below b s.1.1, s.1.2), s.2)) _ _ _ (blanked F Z C) (fun _ => rfl) _).trans ?_
  refine congrArg odds (congrFun ((IdealKeygen.run_relayed (Tamper.passing (silent F Z C) _ _ _ _ _) _ (onBelow Move.isOracle)
    (onBelow Wide.Tokens.Call.isOra) (dealer F Z C).early any (Tamper.profile_passing profile_toWide)
    (fun _ => ⟨rfl, fun _ => ⟨rfl, fun _ => ⟨rfl, fun _ _ _ => trivial⟩⟩⟩) (fun a s => ?_) _ _ _ _ _ A).trans
      (IdealKeygen.drawn_abs (IdealKeygen.apart (silent F Z C) (under F Z C))
      (IdealKeygen.passing_host (silent F Z C) (under F Z C) Move.isOracle Wide.Tokens.Call.isOra _ _ none false profile_toWide _ _ _)
      (IdealKeygen.passing_last (silent F Z C) (under F Z C) Move.isOracle Wide.Tokens.Call.isOra _ _ none false _ _ _)
      (fun i => ?_) (fun d t s => rfl) A)) ())
  · obtain ⟨_ | b, s⟩ := s <;> trivial
  · refine (congrArg (· >>= _) (right_map ..)).trans ((bm ..).trans (Eq.trans (bind_congr fun y => ?_) (mb ..).symm))
    refine (congrArg _ ((Common.serve_map ..).trans (congrArg _ (Tamper.serve_widen (under F Z C) Wide.Tokens.Call.isOra _ false _ _ none
      (.inr (only_silent F Z C _)) _)))).trans ?_
    refine ((mm ..).trans (mm ..)).trans (Eq.symm ?_); exact mm ..
end Graupel.Turns.Whole.Mirror.Picked
