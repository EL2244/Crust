import Graupel.Proof.Tamper.Middle
import Graupel.Proof.Tamper.Plan
import Graupel.Proof.TwoWholeWideCountControl
import Graupel.Proof.TwoWholeWideWaitAll
open Common.Hop Graupel.Proof Graupel.Proof.Commit
/-! # Graupel after a tampered key generation: a party's share of w may be formed at its opening -/
noncomputable section
namespace Graupel.Tamper
open Classical Function Common Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Two Graupel.Proof.Two.Whole Graupel.Proof.Two.Up Graupel.Proof.Two.Whole.Wide Graupel.Proof.Two.Whole.Wide.Wait
open Graupel.Proof.Up.Held (Ends)
open Graupel.Proof.Two.Up.Held (Rosters Look)
variable {α β D : Type} {E : Two.Sign.Engine} {S : Two.Up.Setup E} (R : Rosters S) (N : Links S) {C : Sign.Caps} (H : ℕ)
  (look : Look S α β) (v : Ends E β)

section
variable (g : (z : Both C E) → z.Ans S)
abbrev soon := (sooner R N H look v g).under (Reductions.control R N C α) fun e => e.elim
abbrev tardy := (later R N H look v g).under (Reductions.control R N C α) fun e => e.elim
/-- The state of the layer control with no run. -/
abbrev blank : Memory S := ⟨none, 0, fun _ => .none, 0, fun _ _ => .new, []⟩
theorem waits_val (p) (T κ d) : val (soon R N H look v g).host (soon R N H look v g).fin p
    ((T, blank), (κ, d, []), .start _, fun _ => none) ≤
      val (tardy R N H look v g).host (tardy R N H look v g).fin p ((T, blank), (κ, d, .start _, fun _ => none), []) := by
  refine val_le_rel (fun s t => s.1 = t.1 ∧ Wait.Holding s.1.2.run s.2.1.2.1 ∧ Level R N H look v g s.2 t.2) ?_ ?_ p _ _
    ⟨rfl, fun _ _ u => (by cases u), rfl, rfl, rfl,
      fun _ => rfl, fun _ _ => rfl, fun _ _ _ _ e => (by cases e), fun _ _ e => (by cases e), fun _ => id⟩
  · rintro o ⟨c, s⟩ ⟨_, t⟩ ⟨rfl, -, e⟩
    exact (val_pure ..).trans_le ((last_le R N H look v g _ s t e).trans (Eq.ge (val_pure ..)))
  · rintro x ⟨c, s⟩ ⟨_, t⟩ F F' ⟨rfl, h, e⟩ le
    refine ((avg_under ..).trans (val_map ..)).trans_le (le_trans ?_ ((avg_under ..).trans (val_map ..)).ge)
    exact safe_le (Level R N H look v g) (·.1.2.1) (host_le R N H look v g)
      (fun y s t e h => le y.1 ((c.1, y.2), s) ((c.1, y.2), t) ⟨rfl, h, e⟩) s t e (answer_safe R N _ x c.2 h)
theorem waits_ora (z) (c κ d l σ f k m F F') (le : ∀ r, F (r, c, (κ, d, l), σ, f) ≤ F' (r, c, (κ, d, σ, k), m)) :
    avg ((soon R N H look v g).host (.ora z) (c, (κ, d, l), σ, f)) F ≤
      avg ((tardy R N H look v g).host (.ora z) (c, (κ, d, σ, k), m)) F' := by
  refine ((avg_under ..).trans ((val_map ..).trans (val_map ..))).trans_le
    (le_trans ?_ ((avg_under ..).trans ((val_map ..).trans (val_map ..))).ge)
  refine (val_call _ (Sum.inl (Op.ora z)) ..).trans_le (le_trans ?_ (val_call _ (Sum.inl (Op.ora z)) ..).ge)
  refine ((avg_under (earlyBox g) (Wide.shares R N C H look v) _ (.ora z) ..).trans (val_map ..)).trans_le
    (le_trans ?_ ((avg_under (lateBox R N g) (Wide.middle R N C H look v) _ (.ora z) ..).trans (val_map ..)).ge)
  rcases z with z | y
  · exact ((val_map ..).trans ((serves_early R N g).up ..)).trans_le ((le _).trans
      (le_of_eq_of_le (by rfl) ((val_map ..).trans ((serves_late R N g).up ..)).ge))
  · exact ((val_map ..).trans (early_read ..)).trans_le ((avg_le_avg fun _ _ => le _).trans
      (le_of_eq_of_le (by rfl) ((val_map ..).trans (late_read ..)).ge))
end
variable (pass : D → Up.Keys E → Bool) (low : D → Up.Keys E → Up.Keys E) (store : D → Up.Keys E → Store S → Store S)
  (tab : D → Up.Table E → Up.Table E)
section
variable (g : (z : Both C E) → z.Ans S)
abbrev soonMove (d : D) (s : (soon (α := α) R N H look v g).σ) : Bool × (soon (α := α) R N H look v g).σ :=
  (pass d s.2.1.1, (tab d s.1.1, s.1.2), (low d s.2.1.1, store d s.2.1.1 s.2.1.2.1, s.2.1.2.2), s.2.2)
abbrev tardyMove (d : D) (s : (tardy (α := α) R N H look v g).σ) : Bool × (tardy (α := α) R N H look v g).σ :=
  (pass d s.2.1.1, (tab d s.1.1, s.1.2), (low d s.2.1.1, store d s.2.1.1 s.2.1.2.1, s.2.1.2.2), s.2.2)
theorem waits_worth (B : Up.Given S → Prog (Wide.Call C S ⊕ D) (Named Wide.Call.Reply D) α) :
    (avg (soon R N H look v g).first fun y => since _ Wide.Call.isOra any (soonMove R N H look v pass low store tab g) (B y.1) y.2) ≤
      avg (tardy R N H look v g).first fun y =>
        since _ Wide.Call.isOra any (tardyMove R N H look v pass low store tab g) (B y.1) y.2 := by
  have a := serves_early R N g; have b := serves_late R N g
  refine ((first_under ..).trans (first_under ..)).trans_le (le_trans ?_ ((first_under ..).trans (first_under ..)).ge)
  refine (avg_pure ..).trans_le (le_trans ?_ (Eq.ge (avg_pure ..)))
  refine (val_bind ..).trans_le (le_trans ?_ (val_bind ..).ge)
  refine (a.up.via ..).trans_le (le_trans (avg_le_avg fun κ _ => ?_) (b.up.via ..).ge)
  refine ((val_bind ..).trans (val_sample ..)).trans_le (le_trans (avg_le_avg fun y _ => ?_) ((val_bind ..).trans (val_sample ..)).ge)
  refine (val_pure ..).trans_le (le_trans ?_ (Eq.ge (val_pure ..)))
  refine (val_pure ..).trans_le (le_trans ?_ (Eq.ge (val_pure ..)))
  refine early_all (M := soon R N H look v g) (M' := tardy R N H look v g) (fun x F F' hx le => ?_) (fun d q h => ⟨h, ?_⟩) _
  swap; · exact waits_val R N H look v g q _ _ _
  cases x <;> first | exact waits_ora R N H look v g _ _ _ _ _ _ _ _ _ _ _ le | cases hx
end
/-- The layer control, which changes its table. -/
abbrev controlling (C : Sign.Caps) (lost : α) := passing (Reductions.control R N C α) Wide.Call.isOra any (lost, []) id
  fun (d : D) s => pure (tab d s.1, s.2)
theorem waits_le (lost : α) (B) :
    (Commit.last (Up.seals C E)).chance ((late (Wide.shares R N C H look v) Op.isOra any false fun d s =>
      pure (pass d s.1, low d s.1, store d s.1 s.2.1, s.2.2)).run ((controlling R N tab C lost).run B)) ≤
    (Up.Pad.real (pads R N)).chance ((late (Wide.middle R N C H look v) Op.isOra any false fun d s =>
      pure (pass d s.1, low d s.1, store d s.1 s.2.1, s.2.2)).run ((controlling R N tab C lost).run B)) := by
  have := both_countable (C := C) (S := S)
  have : IsEmpty (Reductions.control R N C α).Z := inferInstanceAs (IsEmpty Empty)
  have pr := (counts_control R N C α).profile
  refine (chance_box _ (Commit.last (Up.seals C E)) (fun b s => b && !s.1.clash) (fun _ _ => rfl) (fun _ => rfl) _ _).trans_le (le_of_le_of_eq ?_
    (chance_box _ (Up.Pad.real (pads R N)) (fun b s => b && decide (Up.Pad.Clear (pads R N) s)) (fun _ _ => rfl) (fun _ => rfl) _ _).symm)
  refine (chance_passing _ _ pr (fun _ => trivial) _ _ _ _ _).trans_le (le_of_le_of_eq ?_
    (chance_passing _ _ pr (fun _ => trivial) _ _ _ _ _).symm)
  have none {W : Empty → Type} (f : (e : Empty) → W e) : f = fun e => e.elim := funext fun e => e.elim
  refine late_compare' (V := Both.Ans (C := C) S) ((Up.Part.self _).bare _) ((part R N C H look v).bare _) B (soon R N H look v)
    (tardy R N H look v) (fun g => ?_) (fun g => ?_) (soonMove R N H look v pass low store tab)
    (tardyMove R N H look v pass low store tab) (fun _ => .rfl) (fun _ => .rfl) fun g => waits_worth R N H look v pass low store tab g B
  · have l := (fix_comp (Wide.shares R N C H look v) (Commit.last (Up.seals C E)) g).trans
      (congrArg (Up.Fix.under · _ _) (show (Commit.last (Up.seals C E)).fix _ = earlyBox g from fix_on ..))
    exact (fix_comp ..).trans (congrArg₂ (Up.Fix.under · _ ·) l (none _))
  · have e : (fun z => (part R N C H look v).pull g (.inl z)) = cells g := funext (by rintro (_ | (_ | _) | _) <;> rfl)
    have r := (fix_comp (Wide.middle R N C H look v) (Up.Pad.real (pads R N)) ((part R N C H look v).pull g)).trans
      (congrArg₂ (Up.Fix.under · _ ·) (show (Up.Pad.real (pads R N)).fix _ = lateBox R N g from fix_on ..) e)
    exact (fix_comp ..).trans (congrArg₂ (Up.Fix.under · _ ·) r (none _))
theorem waits : Waits := fun _ _ _ _ _ _ B => waits_le _ _ _ _ _ _ _ _ _ _ B
end Graupel.Tamper
