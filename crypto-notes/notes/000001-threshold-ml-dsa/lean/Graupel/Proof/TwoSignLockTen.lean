import Graupel.Proof.HideTop
import Graupel.Proof.SignLockTen
import Graupel.Proof.TwoSignLockParts
open Common.Hop
namespace Graupel.Proof.Two.Sign
export Graupel.Proof.Sign (Caps Fine code late own)
export Graupel (keyTestRate)
end Graupel.Proof.Two.Sign
namespace Graupel.Proof.Two.Sign.Boxed
export Graupel.Proof.Sign.Boxed (Spent calls_fresh calls_opens calls_read place place_inj route routed same seeds sending sending_follows shown shown_ideal shown_real upHide)
end Graupel.Proof.Two.Sign.Boxed
noncomputable section
namespace Graupel.Proof.Two.Sign.Boxed
open Classical Function Graupel.Proof.Games Common Graupel.Proof.Hops.Keygen
open Common (Game Gains Nothing onBelow)
open Graupel.Proof.Hops (Tools)
open Graupel (Key)
open Graupel.Lock (Stage)
variable {C : Caps} {E : Engine}

variable (C E)
variable {C E} (shut : seeds.Name → Hide.X seeds Fine)
theorem seeds_eq (T : Tools) (B) : (Hide.boxed seeds shut).chance ((layer C E (sending C E)).run B) =
    (triedBy C E fun k => late C E k (shown C shut)).chance B := by
  rw [Hide.boxed, ← on_via (ν' := Sign.Inner.dist) route fun p => T.tables.1 _ _ _ _ _ _ _ place same p place_inj
    (by rintro ((_ | _) | _) <;> exact PMF.map_id _)]
  exact follows_on (pure ((), [])) (routed shut) (fun k _ => k) Spent (fun _ _ => rfl) (fun k _ => sending_follows shut k)
    (.refl _) nofun B
theorem ten (T : Tools) : Hop10 := fun C E B v _ b => by
  have u (z) : Law.Calls (onBelow Hide.Call.isOra) (upHide z) 1 := by rcases z with (_ | _) | _ <;> exact calls_one _
  have u' (z) : Law.Calls (onBelow (!Hide.Call.isOra ·)) (upHide z) 0 := by
    rcases z with (_ | _) | _ <;> exact calls_call _ le_rfl
  have calls : (layer C E (sending C E)).Own Sign.Call.isOra (onBelow Hide.Call.isOra) B (own C - C.tries) :=
    layer_own (code := sending C E) (w := 0) (fun _ s y => calls_read s u y) (fun _ x n s => calls_fresh s x n)
      (fun _ _ _ _ _ => trivial) (calls_opens u) (fun _ _ _ => ⟨le_rfl, fun _ _ _ => trivial⟩) (by unfold own; omega) B
  have sends : (layer C E (sending C E)).Own Sign.Call.isOra (onBelow (!Hide.Call.isOra ·)) B C.tries :=
    layer_own (code := sending C E) (w := 1) (fun _ s y => calls_read s u' y) (fun _ x n s => calls_fresh s x n)
      (fun _ _ _ _ _ => trivial) (calls_opens u') (fun _ _ _ => ⟨le_rfl, fun _ _ _ => trivial⟩) (by omega) B
  obtain ⟨pass, sent, -⟩ := T.passes _ _ _ _ _ _ _ _ (layer C E (sending C E)) _ Hide.Call.isOra _
    (layer_profile (up := upHide) (fun _ => rfl) (by rintro ((_ | _) | _) _ <;> exact weigh_below rfl le_rfl))
  have e : C.tries + 1 * (own C - C.tries) = own C := by unfold own; omega
  have := Hide.bound T seeds _ _ C.tries (pass ⟨((holders E).support_nonempty.some, .start, fun _ => none)⟩ B v _ calls b)
    (Hide.sent _ _ _ (sent B _ sends))
  rw [Hide.real, Hide.ideal, seeds_eq _ T, seeds_eq _ T, closes_congr fun g _ => shown_real g,
    closes_congr fun g _ => shown_ideal g] at this
  simp only [Gains.under, id, e] at this
  rw [tried_eq, tried_eq]
  exact this
end Graupel.Proof.Two.Sign.Boxed
