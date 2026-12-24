import RobustTables.Proof.Sworn.Plan

/-! # Moves that stay do not read the record of ideal signatures -/
noncomputable section
namespace RobustTables.Sworn
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Ledger
open MoulinCores (Chal)
open RobustTools (Checks Accounting Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Ledger} {C : Finset p.Party}
namespace Blinding
variable (C' : Finset p.Party) (Q : ℕ) (key : Key)

/-- The record after the message, without ideal signatures. -/
def wipe (W : X.Held) : X.Held := { W with signed := ∅ }
theorem map_ite {Z α β : Type} {V : Z → Type} (f : α → β) (c : Prop) [Decidable c] (x y : Prog Z V α) :
    f <$> (if c then x else y) = if c then f <$> x else f <$> y := by split_ifs <;> rfl
theorem showing_wipe {β : Type} (j n i k) (W : X.Held) (V : Vault p) (f : Open p → X.Held → X.Rear (β × X.Held))
    (hf : ∀ o W, f o (wipe W) = (fun r => (r.1, wipe r.2)) <$> f o W) :
    onShowing C C' Q key j n i k (wipe W) V f = (fun r => (r.1, wipe r.2.1, r.2.2)) <$> onShowing C C' Q key j n i k W V f := by
  unfold onShowing
  show (W.seen j n).elim _ _ = _
  cases W.seen j n with
  | none => rfl
  | some o =>
    simp only [Option.elim_some, map_ite, _root_.map_bind, map_pure, Functor.map_map]
    refine if_congr Iff.rfl (bind_congr fun t => if_congr Iff.rfl (bind_congr fun u => ?_) rfl) rfl
    exact (congrArg _ (hf o { W with desk := u.2.1 })).trans (Functor.map_map ..)
theorem step_wipe (x : X.Step) (hx : ¬ Gone (.late x)) (W : X.Held) (V : Vault p) :
    step C C' Q key x (wipe W, V) = (fun r => (r.1, wipe r.2.1, r.2.2)) <$> step C C' Q key x (W, V) := by
  cases x with
  | hash | ask | masks | probe | «show» => simp only [step, Functor.map_map] <;> rfl
  | pads | sign | pair | judge => exact (hx trivial).elim
  | dismiss => rfl
  | call x named =>
    simp only [step, map_ite, _root_.map_bind, map_pure]
    refine if_congr Iff.rfl (bind_congr fun u => ?_) rfl
    show (match (W.toCore.note named u.1.2 x u.1.1).2 with | some (j, l, chals) => _ | none => _) = _
    cases (W.toCore.note named u.1.2 x u.1.1).2 with
    | none => rfl
    | some y => simp only [_root_.map_bind, map_pure]; rfl
  | dispute j n h dl ch =>
    simp only [step]
    show (W.seen j n).elim _ _ = _
    cases W.seen j n with
    | none => rfl
    | some o => simp only [Option.elim_some, map_ite, _root_.map_bind, map_pure]; rfl
  | lanes j n i k s =>
    rw [step, step]
    exact showing_wipe C' Q key j n i k W V _ fun o W => by simp only [_root_.map_bind, map_pure]; rfl
  | places j n i k =>
    rw [step, step]
    exact showing_wipe C' Q key j n i k W V _ fun o W => rfl
theorem lift_map {Z Z' α β : Type} {A : Z → Type} {V : Z' → Type} (f : α → β) (c : Prog Z A α) : lift (V := V) (f <$> c) = f <$> lift c := via_map ..
theorem move_unsign (x : X.Move) (hx : ¬ Gone x) (s : X.State) :
    Firm.move C C' Q key x (unsign s) = (fun r => (r.1, unsign r.2)) <$> Firm.move C C' Q key x s := by
  obtain ⟨F, W, V⟩ := s
  show Firm.move C C' Q key x (F, wipe W, V) = _
  have late (y : X.Step) (hy : ¬ Gone (.late y)) {β : Type} (f : y.Reply → β) (F' : X.Front) :
      (fun r => (f r.1, F', r.2)) <$> lift (V := Ahead.Val (X := X)) (step C C' Q key y (wipe W, V)) =
        (fun r => (r.1, unsign r.2)) <$> (fun r => (f r.1, F', r.2)) <$> lift (V := Ahead.Val (X := X)) (step C C' Q key y (W, V)) := by
    rw [step_wipe C' Q key y hy, lift_map, Functor.map_map, Functor.map_map]; rfl
  cases x with
  | ask | keys => simp only [Firm.move, Functor.map_map] <;> rfl
  | shown | name | spoil | ready | pass | dismiss => rfl
  | judge => exact (hx trivial).elim
  | lock | audit | sums | single => simp only [Firm.move, map_ite, _root_.map_bind, map_pure, Functor.map_map] <;> rfl
  | hold j y =>
    simp only [Firm.move, map_ite, map_pure]
    exact if_congr Iff.rfl (late (.call (.hold j y) F.at') id (fun _ => ()) F) rfl
  | commit j a =>
    simp only [Firm.move, map_ite, _root_.map_bind, map_pure]
    refine if_congr Iff.rfl (bind_congr fun u => congrArg pure ?_) rfl
    split_ifs <;> rfl
  | late y =>
    cases y with
    | call y named => cases y <;> first | exact late _ hx id _ | rfl
    | _ => exact late _ hx id _

end Blinding
end RobustTables.Sworn
