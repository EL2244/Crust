import Graupel.Adaptive.Keygen.Proof.ManyBack.Parts.Plan
import Graupel.Adaptive.Keygen.Proof.NetBack.Early
import Graupel.Adaptive.Keygen.Proof.Pads
/-! # Pads above the layer of sessions, or split by it: the two towers of hosts -/
noncomputable section
namespace Graupel.Adaptive.Keygen.ManyBack.Part
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Names Padded)
open Graupel.Keygen.Whole.Mirror (map_same bind_same)
open NetBack (beside beside_left beside_some beside_none)
open Pads (Cover Edge)
open Plays (Real)
open scoped ENNReal

/-- Two hosts that answer all unmarked calls alike serve a program with no marked call alike. -/
theorem run_on {Q α σ τ : Type} {R : Q → Type} {H : (x : Q) → σ → PMF (R x × σ)} {H' : (x : Q) → τ → PMF (R x × τ)} {Rel : σ → τ → Prop}
    {mark : Q → Bool} (step : ∀ x, mark x = false → ∀ s t, Rel s t → Coupled (fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2) 1 0 (H x s) (H' x t))
    {p : Prog Q R α} (few : Law.Calls mark p 0) {s t} (e : Rel s t) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2) 1 0 (lawWith H p s) (lawWith H' p t) := by
  induction p generalizing s t with
  | ret a => exact Coupled.pure ⟨rfl, e⟩
  | draw q k ih => exact bind_same _ fun b m => ih b (few b m) e
  | ask x k ih =>
    have off : mark x = false := by have := few.1; cases q : mark x <;> simp_all
    refine Coupled.mono ((step x off s t e).bind (k₂ := 1) (ε₂ := 0) ?_) (fun _ _ => id) (one_mul _).le (add_zero _).le
    rintro ⟨a, s'⟩ ⟨_, t'⟩ ⟨rfl, e⟩
    exact ih a (by simpa using few.2 a) e
variable {T N : ℕ} {loads : Table → Prop} {D : Tape} {E : Evaluator} {F : Primitives E} {c : Count} {τ : Type}
def falls : Call T N F ⊕ Names → Bool | .inl (.fall _) => true | _ => false
theorem answer_still (fell) {x : Pads.Call T N F} (q : ∀ i, x ≠ .inl (.inl (.fall i))) (k : Cover) :
    Law.Calls (onBelow falls) (Pads.answer T N D F fell x k) 0 := by
  have := Pads.answer_calls (D := D) (c := falls) (a := 0) (n := fun x => (onBelow falls x).toNat) (fun _ => le_rfl) (fun _ => le_rfl)
    (fun _ => le_rfl) (fun _ _ _ _ _ => le_rfl) fell x k
  rcases x with ((x | z | ⟨i, r, O, u⟩ | i) | σ) | z
  exacts [this, this, this, (q i rfl).elim, this, this]

/-! ## The hosts -/
variable (g : (x : Bare T N F) → τ → PMF (x.Ans T N D F × τ))
abbrev Looks := Tab fun _ : Look => Padded
abbrev Edges := Tab fun _ : Edge => Padded
variable (loads c) in
/-- The layer with no pads, and one table for all pads. -/
abbrev above := beside (Z := Look) (under g (plain T N loads D F c)) (unif Padded)
/-- The pads of the chosen session. -/
def cov : (x : Focus T N F) → Cover → Prog (Bare T N F ⊕ Edge) (Two (Bare.Ans T N D F) fun _ => Padded) (x.Ans T N D F × Cover)
  | .inl x, k => (Net.Padded.answer T N D F x k).via fun | .inl y => call (Sum.inl (Sum.inl y)) | .inr z => call (Sum.inr z)
  | .inr x, k => (·, k) <$> call (Sum.inl (Sum.inr x))
abbrev first := beside (Z := Edge) g (unif Padded)
abbrev below := beside (Z := Look) (under (first g) cov) (unif Padded)
/-- The calls of the layer of Pads in session j, above the layer, and in the chosen session below it. -/
def inward (j : ℕ) : (x : (Call T N F ⊕ Names) ⊕ Edge) → Prog (Many.Move T N F ⊕ Look) (Two (Many.Move.Ans T N D F) fun _ => Padded)
    (Two (Tamper.Named (Call.Ans T N D F) Names) (fun _ => Padded) x)
  | .inl (.inl y) => (fun r : Option (y.Ans T N D F) => r.getD (unread T N D F y)) <$> call (Sum.inl (Many.Move.within j y))
  | .inl (.inr _) => pure () | .inr z => call (Sum.inr (j, z))
def chosen : (x : (Call T N F ⊕ Names) ⊕ Edge) → Edges × τ → PMF (Two (Tamper.Named (Call.Ans T N D F) Names) (fun _ => Padded) x × Edges × τ)
  | .inl (.inl y), t => first g (.inl (.inl (.base y))) t | .inl (.inr _), t => .pure ((), t) | .inr z, t => first g (.inr z) t
variable {g} (a : Looks) (k : Cover) (b : Edges) (u : τ)
theorem below_pads (x : Pads.Call T N F) : lawWith (first g) ((Net.Padded.lifted T N D F (Pads.answer T N D F Cover.fell x k)).via
    fun | .inl y => call (Sum.inl (Sum.inl y)) | .inr z => call (Sum.inr z)) (b, u) = lawWith (chosen g) (Pads.answer T N D F Cover.fell x k) (b, u) := by
  rw [lawWith_via, Net.Padded.lifted, lawWith_via]
  congr 1
  funext x t
  rcases x with (y | σ) | z
  exacts [(lawWith_call ..).trans (lawWith_call ..), rfl, (lawWith_call ..).trans (lawWith_call ..)]
theorem below_base (y : Call T N F) : below g (.inl (.inl (.inl (.base y)))) (a, k, b, u) =
    (lawWith (chosen g) (Pads.answer T N D F Cover.fell (.inl (.inl y)) k) (b, u)).map fun r => (r.1.1, a, r.1.2, r.2) :=
  (beside_left ..).trans ((congrArg (PMF.map _) (congrArg (PMF.map _) (below_pads k b u _))).trans (PMF.map_comp ..))
theorem below_look (z : Edge) : below g (.inl (.inl (.inr z))) (a, k, b, u) =
    (lawWith (chosen g) (Pads.answer T N D F Cover.fell (.inr z) k) (b, u)).map fun r => (r.1.1, a, r.1.2, r.2) :=
  (beside_left ..).trans ((congrArg (PMF.map _) (congrArg (PMF.map _) (below_pads k b u _))).trans (PMF.map_comp ..))
theorem chosen_game (y : Call T N F) : chosen g (.inl (.inl y)) (b, u) = (g (.inl (.base y)) u).map fun r => (r.1, b, r.2) := beside_left ..
/-- A move that the pads do not touch. -/
def Open : Net.Move T N F → Prop | .base (.reply ..) | .base (.fall _) => False | _ => True
theorem below_move {x : Net.Move T N F} (q : Open x) : below g (.inl (.inl (.inl x))) (a, k, b, u) =
    (g (.inl x) u).map fun r => (r.1, a, k, b, r.2) := by
  have pass (x : Net.Move T N F) (e : Net.Padded.answer T N D F (.inl x) k = (·, k) <$> call (Sum.inl x)) :
      below g (.inl (.inl (.inl x))) (a, k, b, u) = (g (.inl x) u).map fun r => (r.1, a, k, b, r.2) := by
    refine (beside_left ..).trans ?_
    simp only [under, cov, e, via_map, via_call, lawWith_map, lawWith_call, keeps, PMF.map_comp]; rfl
  rcases x with (x | z | ⟨i, r, O, v⟩ | i) | j | ⟨j, i, r, held⟩ | ⟨e, d⟩ | d | j
  exacts [pass _ rfl, pass _ rfl, q.elim, q.elim, pass _ rfl, pass _ rfl, pass _ rfl, pass _ rfl, pass _ rfl]
theorem below_side (x) : below g (.inl (.inr x)) (a, k, b, u) = (g (.inr x) u).map fun r => (r.1, a, k, b, r.2) := by
  refine (beside_left ..).trans ?_
  simp only [under, cov, lawWith_map, lawWith_call, keeps, PMF.map_comp]; rfl
theorem below_fall (i) : below g (.inl (.inl (.inl (.base (.fall i))))) (a, k, b, u) =
    (g (.inl (.base (.fall i))) u).map fun r => (r.1, a, if r.1.isSome then k.fell i else k, b, r.2) := by
  rw [below_base]
  simp only [Pads.answer, Pads.game, lawWith_map]
  erw [lawWith_call, chosen_game, PMF.map_comp, PMF.map_comp]; rfl
theorem below_down {α : Type} (p : Keygen.Code α) : lawWith (below g) (down T N D F p) (a, k, b, u) =
    (lawWith g (code T N D F p) u).map fun r => (r.1, a, k, b, r.2) := by
  rw [down, code, lawWith_via, lawWith_via]
  refine (lawWith_abs (fun u => (a, k, b, u)) (fun x u => ?_) p u).symm
  rcases x with z | z <;> exact ((congrArg (PMF.map _) (lawWith_call ..)).trans ((lawWith_call ..).trans (below_move a k b u (by trivial))).symm)
theorem above_move (x : Many.Move T N F) (v : Sheet T N D F) : above loads c g (.inl x) (a, v, u) =
    (lawWith g (plain T N loads D F c x v) u).map fun r => (r.1.1, a, r.1.2, r.2) := (beside_left ..).trans (PMF.map_comp ..)
end Graupel.Adaptive.Keygen.ManyBack.Part
