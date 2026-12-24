import Graupel.Proof.Strong.Release.Waits
import Graupel.Proof.Tamper.Release.Five
import Graupel.Proof.Tamper.Release.Fresh
import Graupel.Proof.Tamper.Release.Relayed
import Graupel.Proof.Tamper.Strong.Guard
import Graupel.Proof.Tamper.Waits
open Common.Hop Graupel.Proof Graupel.Proof.Commit
/-! # Graupel after a tampered key generation: from the commitments down to the noisy sums, for the list of released attempts -/
noncomputable section
namespace Graupel.Tamper.Strong
open Classical Function Common Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Two Graupel.Proof.Two.Whole Graupel.Proof.Two.Up Graupel.Proof.Two.Whole.Wide Graupel.Proof.Two.Whole.Wide.Wait
open Graupel.Proof.Two.Up.Held (Rosters)
open Graupel.Release.Marks (against freed answering_fst)
namespace Waits
variable {D : Type} {E : Two.Sign.Engine} {S : Two.Up.Setup E} (R : Rosters S) (N : Links S) {C : Sign.Caps} (H : ℕ)
section
variable (g : (z : Both C E) → z.Ans S)
abbrev soon := Graupel.Release.Marks.Wait.sooner R N H g
abbrev tardy := Graupel.Release.Marks.Wait.later R N H g
theorem rest (p) (T κ d) : val (soon R N H g).host (soon R N H g).fin p 
    (((T, Tamper.blank), [], []), (κ, d, []), .start _, fun _ => none) ≤
    val (tardy R N H g).host (tardy R N H g).fin p (((T, Tamper.blank), [], []), (κ, d, .start _, fun _ => none), []) := by
  refine val_le_rel (fun s t => s.1 = t.1 ∧ Wait.Holding s.1.1.2.run s.2.1.2.1 ∧ Level R N H given (against []) g s.2 t.2) ?_ ?_ p _ _
    ⟨rfl, fun _ _ u => (by cases u), rfl, rfl, rfl,
      fun _ => rfl, fun _ _ => rfl, fun _ _ _ _ e => (by cases e), fun _ _ e => (by cases e), fun _ => id⟩
  · rintro o ⟨⟨c, l⟩, ⟨κ, d, m⟩, s⟩ ⟨_, ⟨κ', d', m'⟩, t⟩ ⟨rfl, -, e⟩
    obtain rfl : κ = κ' := e.1
    obtain rfl : d = d' := e.2.1
    exact (val_pure ..).trans_le ((last_le R N H given (against (freed R N κ (Up.Held.added κ.table d.1.e) l)) g (o, c.2.log)
      ((κ, d, m), s) ((κ, d, m'), t) e).trans (Eq.ge (val_pure ..)))
  · rintro x ⟨⟨c, l⟩, s⟩ ⟨_, t⟩ F F' ⟨rfl, h, e⟩ le
    refine ((avg_under ..).trans (val_map ..)).trans_le (le_trans ?_ ((avg_under ..).trans (val_map ..)).ge)
    exact safe_le (Level R N H given (against []) g) (·.1.2.1) (host_le R N H given (against []) g)
      (fun y s t e h => le y.1.1 (((c.1, y.1.2), _), s) (((c.1, y.1.2), _), t) ⟨rfl, h, e⟩) s t e
      (Graupel.Release.Marks.Wait.safe_map (answering_fst R N _ x c.2 ▸ answer_safe R N _ x c.2 h))
theorem ora (z) (c L κ d l σ f k m F F') (le : ∀ r, F (r, (c, L), (κ, d, l), σ, f) ≤ F' (r, (c, L), (κ, d, σ, k), m)) :
    avg ((soon R N H g).host (.ora z) ((c, L), (κ, d, l), σ, f)) F ≤ avg ((tardy R N H g).host (.ora z) ((c, L), (κ, d, σ, k), m)) F' := by
  refine ((avg_under ..).trans ((val_map ..).trans ((val_map ..).trans ((avg_under (Wait.sooner R N H given (against []) g)
    (Reductions.control R N C Sign.Output) (fun e => e.elim) (.ora z) c _ fun r => F (r.1, (r.2.1, L), r.2.2)).trans
      (val_map ..)).symm))).trans_le
    (le_of_le_of_eq ?_ ((avg_under ..).trans ((val_map ..).trans ((val_map ..).trans ((avg_under (Wait.later R N H given (against []) g)
      (Reductions.control R N C Sign.Output) (fun e => e.elim) (.ora z) c _ fun r => F' (r.1, (r.2.1, L), r.2.2)).trans
        (val_map ..)).symm))).symm)
  exact waits_ora R N H given (against []) g z c κ d l σ f k m _ _ le
end
variable (pass : D → Up.Keys E → Bool) (low : D → Up.Keys E → Up.Keys E) (store : D → Up.Keys E → Store S → Store S)
  (tab : D → Up.Table E → Up.Table E)
section
variable (g : (z : Both C E) → z.Ans S)
abbrev soonMove (d : D) (s : (soon R N H g).σ) : Bool × (soon R N H g).σ :=
  (pass d s.2.1.1, ((tab d s.1.1.1, s.1.1.2), s.1.2), (low d s.2.1.1, store d s.2.1.1 s.2.1.2.1, s.2.1.2.2), s.2.2)
abbrev tardyMove (d : D) (s : (tardy R N H g).σ) : Bool × (tardy R N H g).σ :=
  (pass d s.2.1.1, ((tab d s.1.1.1, s.1.1.2), s.1.2), (low d s.2.1.1, store d s.2.1.1 s.2.1.2.1, s.2.1.2.2), s.2.2)
theorem worth (B : Up.Given S → Prog (Wide.Call C S ⊕ D) (Named Wide.Call.Reply D) Sign.Output) :
    (avg (soon R N H g).first fun y => since _ Wide.Call.isOra any (soonMove R N H pass low store tab g) (B y.1) y.2) ≤
      avg (tardy R N H g).first fun y => since _ Wide.Call.isOra any (tardyMove R N H pass low store tab g) (B y.1) y.2 := by
  have a := serves_early R N g; have b := serves_late R N g
  refine ((first_under ..).trans (first_under ..)).trans_le (le_trans ?_ ((first_under ..).trans (first_under ..)).ge)
  refine (avg_pure ..).trans_le (le_trans ?_ (Eq.ge (avg_pure ..)))
  refine (val_bind ..).trans_le (le_trans ?_ (val_bind ..).ge)
  refine (a.up.via ..).trans_le (le_trans (avg_le_avg fun κ _ => ?_) (b.up.via ..).ge)
  refine ((val_bind ..).trans (val_sample ..)).trans_le (le_trans (avg_le_avg fun y _ => ?_) ((val_bind ..).trans (val_sample ..)).ge)
  refine (val_pure ..).trans_le (le_trans ?_ (Eq.ge (val_pure ..)))
  refine (val_pure ..).trans_le (le_trans ?_ (Eq.ge (val_pure ..)))
  refine early_all (M := soon R N H g) (M' := tardy R N H g) (fun x F F' hx le => ?_) (fun d q h => ⟨h, ?_⟩) _
  swap; · exact rest R N H g q _ _ _
  cases x <;> first | exact ora R N H g _ _ _ _ _ _ _ _ _ _ _ _ le | cases hx
end
/-- The layer that lists last messages and picked points, which changes its table. -/
abbrev lists (C : Sign.Caps) := passing (Graupel.Release.Marks.control R N C) Wide.Call.isOra any ((none, [], []), []) id
  fun (d : D) s => pure ((tab d s.1.1, s.1.2), s.2)
theorem waits_le (B) :
    (Commit.last (Up.seals C E)).chance ((late (Graupel.Release.Marks.shares R N C H) Op.isOra any false fun d s =>
      pure (pass d s.1, low d s.1, store d s.1 s.2.1, s.2.2)).run ((lists R N tab C).run B)) ≤
    (Up.Pad.real (pads R N)).chance ((late (Graupel.Release.Marks.middle R N C H) Op.isOra any false fun d s =>
      pure (pass d s.1, low d s.1, store d s.1 s.2.1, s.2.2)).run ((lists R N tab C).run B)) := by
  have := both_countable (C := C) (S := S)
  have : IsEmpty (Graupel.Release.Marks.control R N C).Z := inferInstanceAs (IsEmpty Empty)
  have pr := (Graupel.Release.Marks.counts_control R N C).profile
  refine (chance_box _ (Commit.last (Up.seals C E)) (fun b s => b && !s.1.clash) (fun _ _ => rfl) (fun _ => rfl) _ _).trans_le
    (le_of_le_of_eq ?_ (chance_box _ (Up.Pad.real (pads R N)) (fun b s => b && decide (Up.Pad.Clear (pads R N) s)) (fun _ _ => rfl)
      (fun _ => rfl) _ _).symm)
  refine (chance_passing _ _ pr (fun _ => trivial) _ _ _ _ _).trans_le (le_of_le_of_eq ?_
    (chance_passing _ _ pr (fun _ => trivial) _ _ _ _ _).symm)
  have none {W : Empty → Type} (f : (e : Empty) → W e) : f = fun e => e.elim := funext fun e => e.elim
  let p := part R N C H given (against [])
  let q : Up.Part ((Graupel.Release.Marks.middle R N C H).comp (Up.Pad.real (pads R N)))
    ((Graupel.Release.Marks.shares R N C H).comp (Commit.last (Up.seals C E))).ν := ⟨p.e, p.m, p.inj, p.law⟩
  refine late_compare' (V := Both.Ans (C := C) S) ((Up.Part.self _).bare _) (q.bare _) B (soon R N H) (tardy R N H)
    (fun g => ?_) (fun g => ?_) (soonMove R N H pass low store tab) (tardyMove R N H pass low store tab) (fun _ => .rfl)
    (fun _ => .rfl) fun g => worth R N H pass low store tab g B
  · have l := (fix_comp (Graupel.Release.Marks.shares R N C H) (Commit.last (Up.seals C E)) g).trans
      (congrArg (Up.Fix.under · _ _) (show (Commit.last (Up.seals C E)).fix _ = earlyBox g from fix_on ..))
    exact (fix_comp ..).trans (congrArg₂ (Up.Fix.under · _ ·) l (none _))
  · have e : (fun z => q.pull g (.inl z)) = cells g := funext (by rintro (_ | (_ | _) | _) <;> rfl)
    have r := (fix_comp (Graupel.Release.Marks.middle R N C H) (Up.Pad.real (pads R N)) (q.pull g)).trans
      (congrArg₂ (Up.Fix.under · _ ·) (show (Up.Pad.real (pads R N)).fix _ = lateBox R N g from fix_on ..) e)
    exact (fix_comp ..).trans (congrArg₂ (Up.Fix.under · _ ·) r (none _))
end Waits
theorem waits : Waits := fun _ _ _ _ _ _ B => Waits.waits_le _ _ _ _ _ _ _ B
theorem freshly : Fresh := fun _ _ _ _ _ _ B => Release.Fresh.fresh_le _ _ _ _ _ B
theorem avoids : Avoids := fun E _ T N C _ B free i => by
  have a : Free (guard E T N C) (onBelow hands) (onBelow hands) := by
    refine (free_guard _).passing fun _ _ => ?_; trivial
  rw [resharing_eq] at free ⊢
  exact a.run free i
theorem relays : Relayed := fun E _ T N C fits B free => Release.Relayed.relayed_le (rosters E T N C) caps 0
  Graupel.Release.Marks.given Change.passes Change.low (Change.records E T N C) (·.disks E T N C 0) Change.below fits (none, [])
  (fun _ _ => rfl) (fun _ _ => rfl) lifted_records B (resharing_eq ▸ free)
theorem hop5 : Hop5 := fun _ _ _ _ _ fits _ pos rare B => Release.Five.five_le _ _ _ _ _ _ fits le_rfl pos rare B
end Graupel.Tamper.Strong
