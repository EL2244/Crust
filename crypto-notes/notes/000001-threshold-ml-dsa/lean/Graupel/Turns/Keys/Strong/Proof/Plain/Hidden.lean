import Graupel.Turns.Keys.Strong.Proof.Plain.Plan
import Graupel.Turns.Keys.Strong.Proof.Tokens.Hidden
open Common.Hop
/-! # After key generation, the strong forms of Graupel: the unlock strings stay hidden -/
noncomputable section
namespace Graupel.Turns.Keys.Strong.Plain
namespace Hides
open Classical Function Common Graupel.Proof Graupel.Proof.Games Graupel.Proof.Sign Graupel.Proof.Sign.Boxed Graupel.Proof.Hops.Keygen
open Common (Gains)
open Graupel.Proof.Hops (tools)
open Graupel.Proof.Two.Sign.Boxed (layer_profile)
open Graupel.Release.Marks (pointed_profile)
open Graupel.Tamper (ora profile_late)
open Cells (triedAt)
open Locked (tried_by onBox onBox_own)
open Tokens.Hides (seeds_eq closes_congr)
variable {C : Caps} {E : Two.Sign.Engine} {o : Origin} {up : Sign.Output → Prop}

theorem seeds_near (B) (v : Gains) (b : v.Bounds ora B) : Common.Near ((triedAt C E o up .ideal).chance B)
    ((triedAt C E o up .hidden).chance B) (v.hideX 1 (Sign.own C) eSeed) (v.hideE 1 (Sign.own C) eSeed) := by
  have u (z) : Law.Calls (onBelow Hide.Call.isOra) (upHide z) 1 := by rcases z with (_ | _) | _ <;> exact calls_one _
  have u' (z) : Law.Calls (onBelow (!Hide.Call.isOra ·)) (upHide z) 0 := by
    rcases z with (_ | _) | _ <;> exact calls_call _ le_rfl
  have calls : (onBox C E o up (sending C E)).Own ora (onBelow Hide.Call.isOra) B (Sign.own C - C.tries) :=
    onBox_own (code := sending C E) (w := 0) (fun _ s y => calls_read s u y) (fun _ x n s => calls_fresh s x n)
      (fun _ _ _ _ _ => trivial) (calls_opens u) (fun _ _ _ => ⟨le_rfl, fun _ _ _ => trivial⟩) (by unfold Sign.own; omega) B
  have sends : (onBox C E o up (sending C E)).Own ora (onBelow (!Hide.Call.isOra ·)) B C.tries :=
    onBox_own (code := sending C E) (w := 1) (fun _ s y => calls_read s u' y) (fun _ x n s => calls_fresh s x n)
      (fun _ _ _ _ _ => trivial) (calls_opens u') (fun _ _ _ => ⟨le_rfl, fun _ _ _ => trivial⟩) (by omega) B
  have shape : (onBox C E o up (sending C E)).Profile ora Hide.Call.isOra id := profile_late (pointed_profile
    (layer_profile (up := upHide) (fun _ => rfl) (by rintro ((_ | _) | _) _ <;> exact weigh_below rfl le_rfl)))
  have e : C.tries + 1 * (Sign.own C - C.tries) = Sign.own C := by unfold Sign.own; omega
  have := Hide.bound tools seeds _ _ C.tries (Pass.bounds_layer (L := onBox C E o up (sending C E))
    (none, ((Two.Sign.holders E).support_nonempty.some, .start, fun _ => none), .start) shape calls b)
    (Hide.sent _ _ _ (Pass.sends_layer shape sends))
  rw [Hide.real, Hide.ideal, seeds_eq, seeds_eq, closes_congr fun g _ => shown_real g, closes_congr fun g _ => shown_ideal g] at this
  simp only [Gains.under, id, e] at this
  rw [tried_by, tried_by]
  exact this
end Hides
theorem hop10 : Hop10 := fun o B v _ b => by
  rw [bare', bare', Cells.tried_at, Cells.tried_at]; exact Hides.seeds_near B v b
end Graupel.Turns.Keys.Strong.Plain
