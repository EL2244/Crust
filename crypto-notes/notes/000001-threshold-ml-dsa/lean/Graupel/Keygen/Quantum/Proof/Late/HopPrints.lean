import Graupel.Keygen.Quantum.Proof.Late.HopVowsBase
import Graupel.Keygen.Links.Proof.LaysBase
import Graupel.Keygen.Quantum.Proof.Factors
/-! # The pad as a function of the first part -/
noncomputable section
namespace Graupel.Keygen.Quantum.Late
open Classical Function Common Common.Hop Links Links.Prints
open Common.Channels (win win_ret win_draw win_ask)
open MoulinUnaided.EngineWire (value value_some_r value_none_r value_early)
open scoped ENNReal
namespace Splitting
variable {X Id Rnd Fp W : Type} [Fintype Fp] [Inhabited Fp] [Fintype W] [Inhabited W]

theorem early (A : Prog (Prints.Call X Id Rnd Fp) (Prints.Call.Ans W) Prop) {p : X × Id × Rnd → Option Fp} {d : X × Id × Fp → Option W} {l : Prop}
    {z : X × Id × Fp} (h : d z = none) :
    win unread A ⟨p, d, l⟩ = mean (unif W) fun v => win unread A ⟨p, update d z (some v), l⟩ := by
  induction A generalizing p d l with
  | ret a => simp only [win_ret, mean_const]
  | draw q k ih => simp only [win_draw]; rw [mean_comm]; exact mean_congr _ fun b _ => ih b h
  | ask c k ih =>
    simp only [win_ask]
    cases c with
    | G x =>
      simp only [unread, ideal, mean_bind, mean_map]
      rw [mean_comm]
      refine mean_congr _ fun a _ => ?_
      convert value_early _ h (x.1, x.2.1, a.1) (fun b => win unread (k (a.1, b.1))
        ⟨a.2, b.2, l ∨ p x = none ∧ ∃ r, p (x.1, x.2.1, r) = some a.1⟩) fun y T h => by convert ih _ h
    | peek x =>
      simp only [unread, ideal, mean_map]
      convert value_early _ h x (fun b => win unread (k ()) ⟨p, b.2, l⟩) fun y T h => by convert ih _ h
    | lost => simp only [unread, mean_pure]; exact ih _ h
theorem win_peek (z : X × Id × Fp) (k : Unit → Prog (Prints.Call X Id Rnd Fp) (Prints.Call.Ans W) Prop) (s : Prints.Ideal X Id Rnd Fp W) :
    win unread (.ask (.peek z) k) s = win unread (k ()) s := by
  obtain ⟨p, d, l⟩ := s
  simp only [win_ask, unread, ideal, mean_map]
  cases h : d z with
  | some y => rw [value_some_r _ h, mean_pure]
  | none => rw [value_none_r _ h, mean_map, early _ h]; congr!
/-- Only a call of G goes on. -/
def onward : (x : Prints.Call X Id Rnd Fp) → Prog (X × Id × Rnd) (fun _ => Fp × W) (x.Ans W)
  | .G x => call x | .peek _ => pure () | .lost => pure False
abbrev Cells (X Id Rnd Fp W : Type) := SmallRange.Cell (P := X × Id) (X × Id × Rnd) Fp fun _ => W
def firsts (T : Tab (Cells X Id Rnd Fp W)) (x : X × Id × Rnd) : Option Fp := T (.inl x)
def seconds (T : Tab (Cells X Id Rnd Fp W)) (z : X × Id × Fp) : Option W := T (.inr ((z.1, z.2.1), z.2.2))
variable {ν : (c : (X × Id × Rnd) ⊕ (X × Id) × Fp) → PMF (Cells X Id Rnd Fp W c)}
omit [Fintype W] [Inhabited W] in
theorem read_first (e : ∀ x, ν (.inl x) = unif Fp) (T x) (φ : Fp → (X × Id × Rnd → Option Fp) → (X × Id × Fp → Option W) → ℝ≥0∞) :
    mean (ro ν (.inl x) T) (fun r => φ r.1 (firsts r.2) (seconds r.2)) = mean (value (unif Fp) (firsts T) x) fun a => φ a.1 a.2 (seconds T) := by
  rcases h : T (.inl x) with _ | y
  · rw [ro_none ν h, value_none_r _ (show firsts T x = none from h), mean_map, mean_map, e]
    refine mean_congr _ fun y _ => congrArg₂ (φ y) (funext fun z => ?_) (funext fun z => by simp [seconds])
    by_cases c : z = x
    · subst c; simp [firsts]
    · simp [firsts, c]
  · rw [ro_some ν h, value_some_r _ (show firsts T x = some y from h), mean_pure, mean_pure]
omit [Fintype Fp] [Inhabited Fp] in
theorem read_second (e : ∀ c, ν (.inr c) = unif W) (T) (z : X × Id × Fp)
    (φ : W → (X × Id × Rnd → Option Fp) → (X × Id × Fp → Option W) → ℝ≥0∞) :
    mean (ro ν (.inr ((z.1, z.2.1), z.2.2)) T) (fun r => φ r.1 (firsts r.2) (seconds r.2)) =
      mean (value (unif W) (seconds T) z) fun b => φ b.1 (firsts T) b.2 := by
  rcases h : T (.inr ((z.1, z.2.1), z.2.2)) with _ | y
  · rw [ro_none ν h, value_none_r _ (show seconds T z = none from h), mean_map, mean_map, e]
    refine mean_congr _ fun y _ => congrArg₂ (φ y) (funext fun z => by simp [firsts]) (funext fun z' => ?_)
    by_cases c : z' = z
    · subst c; simp [seconds]
    · have : ¬ ((z'.1 = z.1 ∧ z'.2.1 = z.2.1) ∧ z'.2.2 = z.2.2) := fun e => c (Prod.ext e.1.1 (Prod.ext e.1.2 e.2))
      simp [seconds, c, this]
  · rw [ro_some ν h, value_some_r _ (show seconds T z = some y from h), mean_pure, mean_pure]
theorem factored (e : ∀ x, ν (.inl x) = unif Fp) (e' : ∀ c, ν (.inr c) = unif W) (A : Prog (Prints.Call X Id Rnd Fp) (Prints.Call.Ans W) Prop) (T l) :
    win (under (ro ν) fun x (u : Unit) => (·, u) <$> SmallRange.factored (fun x : X × Id × Rnd => (x.1, x.2.1)) x) (A.via onward) ((), T) =
      win unread A ⟨firsts T, seconds T, l⟩ := by
  induction A generalizing T l with
  | ret a => exact (win_ret ..).trans (win_ret ..).symm
  | draw q k ih => exact (win_draw ..).trans ((mean_congr _ fun b _ => ih b T l).trans (win_draw ..).symm)
  | ask c k ih =>
    cases c with
    | peek z => rw [win_peek]; exact ih () T l
    | lost => rw [win_ask, unread, mean_pure]; exact ih False T l
    | G x =>
      refine (win_ask _ x _ _).trans ?_
      rw [Common.under, mean_map, lawWith_map, mean_map, SmallRange.factored]
      simp only [win_ask, unread, ideal, mean_bind, mean_map, lawWith, mean_pure]
      let L (a : Fp) := l ∨ firsts T x = none ∧ ∃ r, firsts T (x.1, x.2.1, r) = some a
      refine (mean_congr _ fun a _ => (mean_congr _ fun b _ => ih (a.1, b.1) b.2 (L a.1)).trans
        (read_second e' a.2 (x.1, x.2.1, a.1) fun w p d => win unread (k (a.1, w)) ⟨p, d, L a.1⟩)).trans ?_
      exact read_first e T x fun a p d => mean (value (unif W) d (x.1, x.2.1, a)) fun b => win unread (k (a, b.1)) ⟨p, b.2, L a⟩
theorem plain (A : Prog (Prints.Call X Id Rnd Fp) (Prints.Call.Ans W) Prop) (T) :
    win (under (ro fun _ => unif (Fp × W)) fun x (u : Unit) => (·, u) <$> call x) (A.via onward) ((), T) = win real A T := by
  induction A generalizing T with
  | ret a => exact (win_ret ..).trans (win_ret ..).symm
  | draw q k ih => exact (win_draw ..).trans ((mean_congr _ fun b _ => ih b T).trans (win_draw ..).symm)
  | ask c k ih =>
    cases c with
    | peek z => rw [win_ask, real, mean_pure]; exact ih () T
    | lost => rw [win_ask, real, mean_pure]; exact ih False T
    | G x =>
      refine (win_ask _ x _ _).trans ?_
      rw [win_ask, real, Common.under, mean_map, lawWith_map, lawWith_call, mean_map]
      rw [Laying.value_eq]
      exact mean_congr _ fun r _ => ih r.1 r.2
end Splitting
/-- The chance of a program in a box, for any caller with the distribution of its verdict. -/
theorem box_win {Q Z σ : Type} {R : Q → Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (s : σ) (host : (x : Q) → σ → Prog Z V (R x × σ))
    {p : Prog Q R Prop} {B : Caller R} (e : Quantum.Same ((decide ·) <$> p) (B ())) :
    (Hop.box ν s host fun _ => True).chance B = (win (under (ro ν) host) p (s, fun _ => none)).toReal := by
  rw [Hiding.box_chance, ← e, mean_lawWith_map, win]; simp only [decide_eq_true_eq]
open Splitting in
theorem splits : Splits := fun X Id Rnd Fp W _ _ _ _ A q d h u => by
  have : ∀ x : Prints.Call X Id Rnd Fp, Nonempty (x.Ans W) := fun x => by cases x <;> infer_instance
  have g := u.code (c := fun _ => false) (M := 0) (o' := fun _ => true) (R' := fun _ : X × Id × Rnd => Fp × W)
    ⟨Unit, fun _ : Unit => pure ((), ()), fun x s => (·, s) <$> onward x, fun a _ => pure (decide a)⟩ (w₁ := 0) (w := 0) (w₃ := 0)
    (B := fun _ => True) (by
      rintro (x | _ | _) s hx <;> try cases hx
      exact ⟨call x, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩) (fun _ => calls_none _) (fun _ => trivial) (by
      rintro (x | _ | _) s hx - <;> first | exact absurd rfl hx | trivial) fun _ _ _ => trivial
  have := factors (X × Id × Rnd) (X × Id) Fp (fun _ => W) (fun x => (x.1, x.2.1)) _ _ _ _ (Fintype.card Fp) false Fintype.card_pos le_rfl g
  generalize hB : Quantum.Code.run _ _ = B at this
  have e' : Quantum.Same ((decide ·) <$> A.via onward) (B ()) := fun σ k s => congrArg (lawWith k · s) (by
    rw [← hB]
    show _ = A.serve (fun x s => (·, s) <$> onward x) () >>= _
    rw [serve_still, bind_map_left]; rfl)
  rwa [Bool.not_false, factoring, factoring, box_win _ _ _ e', box_win _ _ _ e', plain, factored (fun _ => rfl) (fun _ => rfl) A _ False] at this
end Graupel.Keygen.Quantum.Late
