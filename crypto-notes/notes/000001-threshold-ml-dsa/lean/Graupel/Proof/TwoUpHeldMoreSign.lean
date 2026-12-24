import Graupel.Proof.TwoUpHeldMoreBase
import Graupel.Proof.TwoUpMoreSign
import Graupel.Proof.UpHeldMoreBase
open Common.Hop Graupel.Reductions
namespace Graupel.Proof.Two.Up.Held
export Graupel.Proof.Up.Held (Ends swapped)
end Graupel.Proof.Two.Up.Held
namespace Graupel.Proof.Two.Up
export Graupel.Proof.Up (Fix Keys Part avg_under fin_on first_on first_under fix_comp)
end Graupel.Proof.Two.Up
noncomputable section
namespace Graupel.Proof.Two.Up.Held
open Classical Function Common
open Graupel.Proof.Games
open Common.Hop (val)
open Common (Game)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_map val_pure)
open Graupel.Proof.Sign (Top Caps Public)
open Graupel.Proof.Two.Sign (Engine)
open Graupel.Proof.Up.Sums (Inside tableOf armed)
open Graupel.Proof.Two.Up.Sums (boxed reads_below)
open scoped ENNReal
variable {α : Type} {E : Engine} (C : Caps) {S : Setup E} (R : Rosters S) (H : ℕ) (g : (z : Sign.Top) → z.Ans E) (v : Ends E α)

def layered : Fix (Public E) (Call.Reply (S := S)) α := ((signed C E v).fix g).under (toSign R C H α) fun e => e.elim
def layeredPart : Part ((toSign R C H α).comp (signed C E v)) (Top.dist E) :=
  have : IsEmpty (toSign R C H α).Z := inferInstanceAs (IsEmpty Empty)
  (Up.Part.self (signed C E v)).bare (toSign R C H α)
theorem layered_eq : Game.fix ((toSign R C H α).comp (signed C E v)) ((layeredPart C R H v).pull g) = layered C R H g v :=
  (fix_comp ..).trans (congrArg _ (funext fun e => e.elim))
theorem layered_host (x T s u F) : avg ((layered C R H g v).host x ((T, s), u)) F = val (boxed C g) (fun r u => F (r.1, (T, r.2), u))
    (serve R C H T (fun T r => calling (R.at r) T) (fun _ _ => sample (each 40 fun _ => (gauss (NoiseDraw.deviation .blind)).map Int.cast)) x s)
    u := (avg_under ..).trans (val_map ..)
theorem layered_fin (a s k u) : (layered C R H g v).fin a (s, k, u, ()) = fixed g (v a k.1.pk u.mus) true :=
  (val_pure ..).trans (fin_on ..)
theorem layered_first (F) : avg (layered C R H g v).first F = avg (fixed g (start E)) fun κ =>
    F (κ.table.toPublic, (tableOf g κ.table.toPublic, State.start), ((κ.k, E.key κ.x), Sign.Tries.start, ())) := by
  have e : Sign.start E = (fun κ => (κ.table.toPublic, κ.k, E.key κ.x)) <$> start E := rfl
  refine (first_under ..).trans ((congrArg (avg · _) ((first_on ..).trans (fixed_map ..))).trans ((Hyb.avg_map ..).trans ?_))
  refine (congrArg (avg · _) ((congrArg _ e).trans (fixed_map ..))).trans ((Hyb.avg_map ..).trans (congrArg _ (funext fun κ => ?_)))
  have y {δ} (f : δ → Inside E → ℝ≥0∞) := (reads_below C g).yields f
  exact (y _ _ _ _).trans ((y _ _ _ _).trans ((y _ _ _ _).trans (val_pure ..)))
def lower (κ : Keys E) (h : Kept (With S (Vec 5 Fq))) : With S (Option (Fin P4)) := (some (armed κ h.α h.x.k h.c).v, h.y.2)
def lowered (κ : Keys E) (s : State S (Vec 5 Fq)) : State S (Option (Fin P4)) := ⟨s.e, s.fixed, s.lists, swapped (lower κ) s.t⟩
end Graupel.Proof.Two.Up.Held
