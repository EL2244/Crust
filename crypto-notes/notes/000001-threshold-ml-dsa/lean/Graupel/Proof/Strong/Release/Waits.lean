import Graupel.Proof.Strong.Release.Steer
import Graupel.Proof.TwoWholeWideWaitAll
open Common.Hop Graupel.Proof Graupel.Proof.Commit Graupel.Reductions
/-! # Graupel: committed values are chosen at their opening, for the list of released attempts -/
noncomputable section
namespace Graupel.Release.Marks.Wait
open Classical Finset Function Common Graupel.Proof.Games Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_map val_pure)
open Graupel.Proof.Two Graupel.Proof.Two.Up Graupel.Proof.Two.Whole Graupel.Proof.Two.Whole.Wide
open Graupel.Proof.Two.Whole.Wide.Wait
open Graupel.Proof.Two.Up.Held (Rosters)
open Graupel.Proof.Up (Fix avg_under first_under fix_comp fix_on compare' seals)
variable {E : Two.Sign.Engine} {S : Two.Up.Setup E} (R : Rosters S) (N : Links S) {C : Sign.Caps} (H : ℕ)
  (g : (z : Both C E) → z.Ans S)

theorem safe_map {γ δ : Type} {f : γ → δ} {p : Above C S γ} {P d} (h : Safe (f <$> p) P d) : Safe p (fun a => P (f a)) d := by
  induction p generalizing d with
  | ret a => exact h
  | draw q k ih => exact fun b m => ih b (h b m)
  | ask x k ih => exact ⟨h.1, fun r d' a b => ih r (h.2 r d' a b)⟩
abbrev sooner := ((earlyBox g).under (shares R N C H) fun z => g (.inl z)).under (control R N C) fun e => e.elim
abbrev later := ((lateBox R N g).under (middle R N C H) (cells g)).under (control R N C) fun e => e.elim
theorem sooner_le (A) : (sooner R N H g).worth A ≤ (later R N H g).worth A := by
  let look : Held.Look S Sign.Output Sign.Output := fun a _ _ => a
  refine Fix.le (sooner R N H g) (later R N H g)
    (fun s t => s.1 = t.1 ∧ Wait.Holding s.1.1.2.run s.2.1.2.1 ∧ Level R N H look (against []) g s.2 t.2)
    (fun _ => False) (fun _ _ d => d.elim) (fun _ _ d => d.elim) (fun F F' le _ => ?_) ?_ ?_ A
  · refine (first_under ..).trans_le (le_trans (first_le R N H look (against []) g _ _ fun i s t e => ?_)
      (le_of_eq_of_le (by rfl) (first_under ..).ge))
    exact (val_pure ..).trans_le ((le _ _ _ ⟨rfl, fun _ _ u => (by cases u), e⟩).trans (Eq.ge (val_pure ..)))
  · rintro x ⟨⟨c, l⟩, s⟩ ⟨_, t⟩ F F' ⟨rfl, h, e⟩ le -
    refine ((avg_under ..).trans (val_map ..)).trans_le (le_trans ?_ ((avg_under ..).trans (val_map ..)).ge)
    exact safe_le (Level R N H look (against []) g) (·.1.2.1) (host_le R N H look (against []) g)
      (fun y s t e h => le y.1.1 (((c.1, y.1.2), _), s) (((c.1, y.1.2), _), t) ⟨rfl, h, e⟩) s t e
      (safe_map (answering_fst R N _ x c.2 ▸ answer_safe R N _ x c.2 h))
  · rintro o ⟨⟨c, l⟩, ⟨κ, d, m⟩, s⟩ ⟨_, ⟨κ', d', m'⟩, t⟩ ⟨rfl, -, e⟩
    obtain rfl : κ = κ' := e.1
    obtain rfl : d = d' := e.2.1
    exact (val_pure ..).trans_le ((last_le R N H look (against (freed R N κ (Up.Held.added κ.table d.1.e) l)) g (o, c.2.log) ((κ, d, m), s) ((κ, d, m'), t) e).trans
      (Eq.ge (val_pure ..)))
theorem _root_.Graupel.Release.Marks.waits : Waits := fun C H E S R N A => by
  have := both_countable (C := C) (S := S)
  have : IsEmpty (control R N C).Z := inferInstanceAs (IsEmpty Empty)
  rw [← chance_comp, ← chance_comp, ← chance_comp, ← chance_comp]
  let p := part R N C H (fun (a : Sign.Output) _ _ => a) (against [])
  let q : Up.Part ((middle R N C H).comp (Up.Pad.real (pads R N))) ((shares R N C H).comp (last (seals C E))).ν :=
    ⟨p.e, p.m, p.inj, p.law⟩
  refine compare' (V := Both.Ans (C := C) S) ((Up.Part.self _).bare _) (q.bare _) A A fun g => ?_
  have none {W : Empty → Type} (f : (e : Empty) → W e) : f = fun e => e.elim := funext fun e => e.elim
  have e : (fun z => q.pull g (.inl z)) = cells g := funext (by rintro (_ | (_ | _) | _) <;> rfl)
  have l := (fix_comp (shares R N C H) (last (seals C E)) g).trans
    (congrArg (Fix.under · _ _) (show (last (seals C E)).fix _ = earlyBox g from fix_on ..))
  have r := (fix_comp (middle R N C H) (Up.Pad.real (pads R N)) (q.pull g)).trans
    (congrArg₂ (Fix.under · _ ·) (show (Up.Pad.real (pads R N)).fix _ = lateBox R N g from fix_on ..) e)
  convert sooner_le R N H g A using 2
  · exact (fix_comp ..).trans (congrArg₂ (Fix.under · _ ·) l (none _))
  · exact (fix_comp ..).trans (congrArg₂ (Fix.under · _ ·) r (none _))
end Graupel.Release.Marks.Wait
