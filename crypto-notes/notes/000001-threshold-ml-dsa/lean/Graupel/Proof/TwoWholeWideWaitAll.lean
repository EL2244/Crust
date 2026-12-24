import Graupel.Proof.TwoWholeWideWaitStep
open Common.Hop Graupel.Proof.Commit Graupel.Proof.Up Graupel.Reductions
namespace Graupel.Proof.Two.Up
export Graupel.Proof.Up (Fix Pads Part among avg_under beside compare' first_under fix_comp fix_on seals)
export Graupel (Party)
end Graupel.Proof.Two.Up
noncomputable section
namespace Graupel.Proof
namespace Two
namespace Whole
namespace Wide
namespace Wait
open Classical Finset Function Graupel.Proof.Games Common Graupel.Proof.Hops.Tool
open Graupel.Proof.Two.Up
open Common.Hop (val)
open Common (Game)
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Sign (Top Caps)
open Graupel.Proof.Two.Sign (Engine)
open Graupel.Proof.Up.Held (added Ends)
open Graupel.Proof.Two.Up.Held (Rosters Values Look)
open scoped ENNReal
variable {α β : Type} {E : Engine} {S : Up.Setup E} (R : Rosters S) (N : Links S) {C : Caps} (H : ℕ) (look : Look S α β)
  (v : Ends E β) (g : (z : Both C E) → z.Ans S)

theorem both_countable : ∀ z : Both C E, Countable (z.Ans S) := by
  rintro ((⟨_, _, _ | _⟩ | _ | _) | ((((_ | _) | _) | _ | _ | _) | _ | _ | _) | _ | _) <;> infer_instance
variable (C) in
def part : Up.Part ((middle R N C H look v).comp (Up.Pad.real (pads R N))) ((shares R N C H look v).comp (last (seals C E))).ν where
  e := fun
    | .inl (.inl c) => .inl (.inl c) | .inl (.inr (.inl (.inl z))) => .inr (.inl z)
    | .inl (.inr (.inl (.inr c))) => .inl (.inr (.inr c)) | .inl (.inr (.inr z)) => .inr (.inr z) | .inr c => .inl (.inr (.inl c))
  m := fun
    | .inl (.inl _), v => v | .inl (.inr (.inl (.inl _))), v => v | .inl (.inr (.inl (.inr _))), v => v
    | .inl (.inr (.inr _)), v => v | .inr _, v => v
  inj := by rintro ((_ | (_ | _) | _) | _) ((_ | (_ | _) | _) | _) e <;> cases e <;> rfl
  law := by rintro ((_ | (_ | _) | _) | _) <;> exact PMF.map_id _
def earlyBox : Up.Fix Unit (Commit.Call.Reply (seals C E)) Bool :=
  .on (low g) (pure ((), .start _, fun _ => none)) (lastHost _) fun b s => pure (b && !s.1.clash)
def lateBox : Up.Fix Unit (fun _ : Input S × Graupel.Party => Pads) Bool :=
  .on (V := fun _ => Pads) (spots g) (pure ((), ([] : List (Input S))))
    (fun c m => (·, c.1 :: m) <$> among call (c.1.spot N) (c.1.hon R) c.2) fun b m => pure (b && decide (Up.Pad.Clear (pads R N) m))
abbrev sooner := (earlyBox g).under (shares R N C H look v) fun z => g (.inl z)
abbrev later := (lateBox R N g).under (middle R N C H look v) (cells g)
def Level (s : (sooner R N H look v g).σ) (t : (later R N H look v g).σ) : Prop :=
  s.1.1 = t.1.1 ∧ s.1.2.1 = t.1.2.1 ∧ s.2.1 = t.1.2.2.1 ∧ Holds R N g s.1.1.table s.1.2.1 s.2.1 s.2.2 t.1.2.2.2 s.1.2.2 t.2
theorem first_le (F F') (le : ∀ i s t, Level R N H look v g s t → F (i, s) ≤ F' (i, t)) :
    avg (sooner R N H look v g).first F ≤ avg (later R N H look v g).first F' := by
  have a := serves_early R N g; have b := serves_late R N g
  refine (first_under ..).trans_le (le_trans ?_ (first_under ..).ge)
  refine (avg_pure ..).trans_le (le_trans ?_ (Eq.ge (avg_pure ..)))
  refine (val_bind ..).trans_le (le_trans ?_ (val_bind ..).ge)
  refine (a.up.via ..).trans_le (le_trans (avg_le_avg fun κ _ => ?_) (b.up.via ..).ge)
  refine ((val_bind ..).trans (val_sample ..)).trans_le (le_trans (avg_le_avg fun y _ => ?_) ((val_bind ..).trans (val_sample ..)).ge)
  refine (val_pure ..).trans_le (le_trans (le _ _ _ ⟨rfl, rfl, rfl, ?_⟩) (Eq.ge (val_pure ..)))
  exact ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ _ e => (by cases e), fun _ _ e => (by cases e), fun _ => id⟩
theorem host_le (x : Op C S ⊕ Empty) (s t F F') (e : Level R N H look v g s t) (need : Needs x s.1.2.1)
    (le : ∀ r s' t', Level R N H look v g s' t' → Grows s.1.2.1 s'.1.2.1 → Gives x r s'.1.2.1 → F (r, s') ≤ F' (r, t')) :
    avg (Up.beside (fun e : Empty => e.elim) (sooner R N H look v g).host x s) F ≤
      avg (Up.beside (fun e : Empty => e.elim) (later R N H look v g).host x t) F' := by
  obtain ⟨⟨κ, d, l⟩, σ, f⟩ := s
  obtain ⟨⟨_, _, _, k⟩, m⟩ := t
  obtain ⟨rfl, rfl, rfl, t⟩ := e
  rcases x with x | x; swap; · exact x.elim
  refine (avg_under (earlyBox g) (shares R N C H look v) _ x ..).trans_le
    (le_trans ?_ (avg_under (lateBox R N g) (middle R N C H look v) _ x ..).ge)
  refine (val_map ..).trans_le (le_trans ?_ (val_map ..).ge)
  exact step R N g κ.table x t need _ _ fun r d σ f k l m t => le r ((κ, d, l), σ, f) ((κ, d, σ, k), m) ⟨rfl, rfl, rfl, t⟩
theorem last_le (o s t) (e : Level R N H look v g s t) : (sooner R N H look v g).fin o s ≤ (later R N H look v g).fin o t := by
  have a := serves_early R N g; have b := serves_late R N g
  obtain ⟨⟨κ, d, l⟩, σ, f⟩ := s
  obtain ⟨⟨_, _, _, k⟩, m⟩ := t
  obtain ⟨rfl, rfl, rfl, t⟩ := e
  refine (val_map ..).trans_le (le_trans ?_ (val_map ..).ge)
  refine (val_map ..).trans_le (le_trans ?_ (val_map ..).ge)
  refine (a.up.via ..).trans_le (le_trans (avg_le_avg fun r _ => ?_) (b.up.via ..).ge)
  have key (r : Bool) : PMF.pure (r && decide (∀ x ∈ l, ∀ y ∈ l, ¬ Clash N x y) && !σ.clash) true ≤
      PMF.pure (r && !σ.clash && decide (Up.Pad.Clear (pads R N) m)) true := by
    by_cases c : ∀ x ∈ l, ∀ y ∈ l, ¬ Clash N x y
    · have c' : Up.Pad.Clear (pads R N) m := fun x i y j => c x (t.inside x i) y (t.inside y j)
      simp [decide_eq_true c, c']
    · simp [decide_eq_false c]
  exact key _
theorem worth_le (A) : ((sooner R N H look v g).under (Reductions.control R N C α) fun e => e.elim).worth A ≤
    ((later R N H look v g).under (Reductions.control R N C α) fun e => e.elim).worth A := by
  refine Up.Fix.le ((sooner R N H look v g).under (Reductions.control R N C α) _) ((later R N H look v g).under (Reductions.control R N C α) _)
    (fun s t => s.1 = t.1 ∧ Holding s.1.2.run s.2.1.2.1 ∧ Level R N H look v g s.2 t.2)
    (fun _ => False) (fun _ _ d => d.elim) (fun _ _ d => d.elim) (fun F F' le _ => ?_) ?_ ?_ A
  · refine (first_under ..).trans_le (le_trans (first_le R N H look v g _ _ fun i s t e => ?_)
      (le_of_eq_of_le (by rfl) (first_under ..).ge))
    exact (val_pure ..).trans_le ((le _ _ _ ⟨rfl, fun _ _ u => (by cases u), e⟩).trans (Eq.ge (val_pure ..)))
  · rintro x ⟨c, s⟩ ⟨_, t⟩ F F' ⟨rfl, h, e⟩ le -
    refine ((avg_under ..).trans (val_map ..)).trans_le (le_trans ?_ ((avg_under ..).trans (val_map ..)).ge)
    exact safe_le (Level R N H look v g) (·.1.2.1) (host_le R N H look v g)
      (fun y s t e h => le y.1 ((c.1, y.2), s) ((c.1, y.2), t) ⟨rfl, h, e⟩) s t e (answer_safe R N _ x c.2 h)
  · rintro o ⟨c, s⟩ ⟨_, t⟩ ⟨rfl, -, e⟩
    exact (val_pure ..).trans_le ((last_le R N H look v g _ s t e).trans (Eq.ge (val_pure ..)))
end Wait
open Graupel.Proof.Two.Whole.Wide.Wait Graupel.Proof.Hops.Tool Graupel.Proof.Two.Up in
theorem waits : Waits := fun C H E S R N α β look v A _ _ _ => by
  have := both_countable (C := C) (S := S)
  have : IsEmpty (Reductions.control R N C α).Z := inferInstanceAs (IsEmpty Empty)
  beta_reduce
  rw [← chance_comp, ← chance_comp, ← chance_comp, ← chance_comp]
  refine compare' (V := Both.Ans (C := C) S) ((Up.Part.self _).bare _) ((part R N C H look v).bare _) A A fun g => ?_
  have none {W : Empty → Type} (f : (e : Empty) → W e) : f = fun e => e.elim := funext fun e => e.elim
  have e : (fun z => (part R N C H look v).pull g (.inl z)) = cells g := funext (by rintro (_ | (_ | _) | _) <;> rfl)
  have l := (fix_comp (shares R N C H look v) (last (seals C E)) g).trans
    (congrArg (Up.Fix.under · _ _) (show (last (seals C E)).fix _ = earlyBox g from fix_on ..))
  have r := (fix_comp (middle R N C H look v) (Up.Pad.real (pads R N)) ((part R N C H look v).pull g)).trans
    (congrArg₂ (Up.Fix.under · _ ·) (show (Up.Pad.real (pads R N)).fix _ = lateBox R N g from fix_on ..) e)
  convert worth_le R N H look v g A using 2
  · exact (fix_comp ..).trans (congrArg₂ (Up.Fix.under · _ ·) l (none _))
  · exact (fix_comp ..).trans (congrArg₂ (Up.Fix.under · _ ·) r (none _))
end Wide
end Whole
end Two
end Graupel.Proof
