import Graupel.Proof.SignTableVia
import Graupel.Proof.TwoWholeSplitPlan
import Graupel.Proof.UpWaitBase
import Graupel.Proof.WholeWideMoreStream
import Graupel.Proof.WholeWideMoreTool
open Common.Hop Graupel.Proof.Commit Graupel.Proof.Up
namespace Graupel.Proof.Two.Up
export Graupel.Proof.Up (Draws Moment seals val_call)
end Graupel.Proof.Two.Up
namespace Graupel.Proof.Two.Whole
export Graupel.Proof.Whole (Beside Keyed' memo)
end Graupel.Proof.Two.Whole
namespace Graupel.Proof.Two.Whole.Routed
export Graupel.Proof.Whole.Routed (Logged Named chance_flat keeping kept_le play_nest)
end Graupel.Proof.Two.Whole.Routed
noncomputable section
namespace Graupel.Proof
namespace Two
namespace Whole
namespace Routed
open Classical Function Common Graupel.Proof.Hops.Tool Graupel.Proof.Two.Up
open Graupel.Proof.Games
open Common (Game Layer)
open Common.Hop (val play)
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Sign (Caps)
open Graupel.Proof.Two.Sign (Engine)
open Graupel.Proof.Sign.Table (via_via)
open Graupel.Proof.Up.Wait (Reads)
open scoped ENNReal
variable {E : Engine} {S : Up.Setup E} {C : Caps} {β : Type}

abbrev Left (C : Caps) (E : Engine) := Beside C E ⊕ Named
abbrev Left.Ans (S : Up.Setup E) : Left C E → Type := Two (Whole.Beside.Ans C) fun _ => Point S
abbrev Right (C : Caps) (E : Engine) := Wide.Private ⊕ Ora (seals C E)
abbrev Right.Ans (S : Up.Setup E) : Right C E → Type := Two (Wide.Private.Ans S) (Ora.Ans _)
def place : Right C E → Left C E ⊕ Draws
  | .inl (.inl c) => .inr c | .inl (.inr (.inl c)) => .inl (.inl (.inr c))
  | .inl (.inr (.inr c)) => .inl (.inr ((), .inr c)) | .inr z => .inl (.inl (.inl z))
def same : (z : Right C E) → Two (Left.Ans S) Up.Draws.Ans (place z) → z.Ans S
  | .inl (.inl _), v => v | .inl (.inr (.inl _)), v => v | .inl (.inr (.inr _)), v => v | .inr _, v => v
abbrev route (S : Up.Setup E) (z : Right C E) : Prog (Left C E ⊕ Draws) (Two (Left.Ans S) Up.Draws.Ans) (z.Ans S) :=
  same z <$> call (place z)
theorem left_countable : ∀ z : Left C E, Countable (z.Ans S) := by
  rintro (((((((_ | _) | _) | _ | _ | _) | _ | _ | _) | _) | _) | _) <;> infer_instance

variable (g : (z : Left C E) → z.Ans S)
abbrev reading (y : (Unit × Keyed' × Offsets.Cell 128) ⊕ Beside C E) (m : Logged) := fixed g
  (Hop.under (Whole.Beside.Ans C) (Moment.reading (Y := fun _ : Unit => Point S) false) y m)
abbrev Asked (C : Caps) (S : Up.Setup E) := Prog (Call (seals C E) ⊕ Wide.Private) (Two (Call.Reply _) (Wide.Private.Ans S))
theorem served_le (p : Asked C S β) (F : β → ℝ≥0∞) : ∀ s D m,
    val (reading g) (fun r _ => F r.1) (p.serve serving' (s, D)) m ≤ val (keeping Draws.dist g) (fun r _ => F r.1)
      ((p.serve (Hop.under (Wide.Private.Ans S) (realHost _)) s).via (route S)) D := by
  induction p with
  | ret a => exact fun s D m => (val_ret ..).trans_le (Eq.ge (val_ret ..))
  | draw q k ih => exact fun s D m => (val_draw ..).trans_le ((avg_le_avg fun b _ => ih b s D m).trans (val_draw ..).ge)
  | ask y k ih =>
    intro s D m
    refine (val_bind ..).trans_le (le_trans ?_ ((congrArg (val _ _ · D) (Hop.via_bind ..)).trans (val_bind ..)).ge)
    rcases y with x | c | c | c
    · have a : Reads (reading g) (fun z => call (Sum.inr (Sum.inl z))) fun z => g (.inl (.inl z)) :=
        fun _ _ _ => (val_call ..).trans (avg_pure ..)
      have b : Reads (keeping Draws.dist g) (fun z => (call (Sum.inr z) : Prog _ (Right.Ans S) _).via (route S))
          fun z => g (.inl (.inl z)) := fun _ _ _ => (val_ask ..).trans ((avg_pure ..).trans (val_ret ..))
      refine ((val_map ..).trans (a.via ..)).trans_le (le_trans (avg_le_avg fun r _ => ih r.1 r.2 D m) ?_)
      exact Eq.ge ((congrArg (val _ _ · D) (Sign.Table.via_via ..)).trans (b.via ..))
    · refine (val_map ..).trans_le (le_trans ?_ (val_ask ..).ge)
      simp only [memo, place, keeping, keeps]
      cases D c
      · refine ((val_map ..).trans (val_sample ..)).trans_le (le_trans (avg_le_avg fun v _ => ?_)
          ((congrArg (avg · _) ((fixed_map ..).trans (congrArg _ (PadGame.fix_sample' ..)))).trans (Hyb.avg_map ..)).ge)
        exact (ih v s _ m).trans (Eq.ge (val_ret ..))
      · refine (val_pure ..).trans_le ((ih _ s D m).trans (Eq.ge ((avg_pure ..).trans ?_)))
        exact val_ret ..
    all_goals
      refine ((val_map ..).trans ((val_call ..).trans (avg_pure ..))).trans_le ((ih _ s D _).trans (Eq.ge ?_))
      refine (val_ask ..).trans ((avg_pure ..).trans ?_)
      exact val_ret ..
end Routed
open Classical Graupel.Proof.Two.Whole.Routed Graupel.Proof.Hops.Tool Graupel.Proof.Hops.Tool.Hyb Graupel.Proof.Games Common Graupel.Proof.Two.Up in
theorem streamed : Streamed := fun C E S R N H β γ look v B => by
  have := left_countable (C := C) (S := S)
  refine (chance_flat ..).trans_le (le_trans (ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_) (chance_flat ..).ge)
  refine kept_le (V := Left.Ans S) _ Draws.dist place same (by rintro ((_ | _ | _) | _) ((_ | _ | _) | _) e <;> cases e <;> rfl)
    (by rintro ((_ | _ | _) | _) <;> exact PMF.map_id _) _ _ fun g => ?_
  let L := Wide.shares R N C H look v
  have e : play ((store C R N H look v).first ()) (store C R N H look v).host (store C R N H look v).last B =
      (play (L.first ()) L.host L.last B).serve serving' (fun _ => .new, fun _ => none) >>= fun r => pure r.1 :=
    play_nest _ _ _ _ _ (fun r => pure r.1) B
  rw [e]
  have k := served_le g (play (L.first ()) L.host L.last B) indB (fun _ => .new) (fun _ => none) []
  refine (fixed_run g _ (fun b m => second (pure (b && decide (Rename.Matched m)))) ..).trans_le
    (le_trans ?_ (k.trans (Eq.ge ((congrArg (val _ _ · _) (Hop.via_bind ..)).trans ((val_bind ..).trans ?_)))))
  · refine (val_bind ..).trans_le (avg_le_avg fun r _ => (val_pure ..).trans_le ?_)
    show PMF.pure (r.1.1 && _) true ≤ indB r.1.1
    cases r.1.1
    exacts [by simp, PMF.coe_le_one ..]
  · exact congrArg (val _ · _ _) (funext fun r => funext fun _ => Hop.val_ret ..)
end Whole
end Two
end Graupel.Proof
