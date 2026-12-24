import MoulinMajority.Adaptive.Counted.Proof.Code.GameOwn
/-! # New values for chosen cells of a table -/
open Common Cost Moulin Moulin.Proof
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinMajority.Adaptive.Code.Fall
attribute [local instance] Bad.none
open Classical Finset Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
variable {α γ : Type} {E : Library} {v t₀ : Val} {c c' c'' : Code} {b m m' m'' n : ℕ}

/-- The value at place i of the second part of the input. -/
theorem ev_part (i : ℕ) {w : Val} : Ev E (pair v w) () (same (place i w)) (.comp (placeCode i) .snd) (2 * i + 3) :=
  ((ev_snd (r := same w) (x := ()) rfl).place (y := ()) (r' := same (place i w)) i fun _ e => congrArg _ (show _ = w from e)).le (by omega)
theorem _root_.Cost.Ev.holds {u : Val} {x : α} {s : Rep α} (h : Ev E v () (same u) c m) (e : s x u) : Ev E v x s c m :=
  h.as fun _ g => (show _ = u from g) ▸ e
theorem _root_.Cost.Ev.paid {x : α} {s : Rep α} {q : ℕ} (h : Ev E v x s c (m + n * m' + b)) (e : m' ≤ q) : Ev E v x s c (m + n * q + b) :=
  h.le (by have := Nat.mul_le_mul_left n e; omega)

variable {r : Rep γ} {f : ℕ → γ} {D : ℕ → Prop}
/-- The cells at the numbers in D hold the values of f. Each other cell does so too, or it is as in t₀. -/
def Touched (r : Rep γ) (f : ℕ → γ) (t₀ : Val) (D : ℕ → Prop) : Rep Unit := fun _ t =>
  ∀ i : ℕ, r (f i) (t.get (code i).path) ∨ ¬ D i ∧ t.get (code i).path = t₀.get (code i).path
theorem Touched.start : Touched r f t₀ (fun _ => False) () t₀ := fun _ => .inr ⟨id, rfl⟩
theorem Touched.table {t : Val} (h : Touched r f t₀ D () t) (e : ∀ i, ¬ D i → r (f i) (t₀.get (code i).path)) : table r f t :=
  fun i => (h i).elim id fun g => g.2 ▸ e i g.1
theorem ev_touch {L : List ℕ} (h : Ev E v L (many (sized b) n) c m) (h' : Ev E v () (Touched r f t₀ D) c' m')
    (h'' : ∀ i ∈ L, ∀ u, sized b i u → Ev E (pair v u) (f i) r c'' m'') :
    Ev E v () (Touched r f t₀ fun i => D i ∨ i ∈ L) (walk c c' (ap .put (.comp .snd .fst) (.pair .snd (atCell c''))))
      (m + m' + n * (m'' + 2 * b + 13 + n.size + 23) + 16) :=
  Ev.walk (fun d => Touched r f t₀ (fun i => D i ∨ i ∈ d) ()) h h' (fun _ g => by simpa using g)
    (fun d y _ e u s q g => ((Ev.soFar (s := same s) (e := ()) rfl).op (k := 2 * b) .put
      ((ev_snd q).two (h'' y (by simp [e]) u q).atCell) (by
        rintro t _ (e₀ : t = s) ⟨_, x, rfl, ⟨rfl, a⟩, a'⟩
        refine ⟨fun i => ?_, Nat.mul_le_mul_left 2 a⟩
        show r _ ((t.put (code y).path x).get _) ∨ _ ∧ (t.put (code y).path x).get _ = _
        rw [get_put, e₀]; split_ifs with e'
        · rw [Inj.out e']; exact .inl a'
        · exact (g i).imp_right fun o => ⟨by simpa [show i ≠ y from fun q => e' (q ▸ rfl)] using o.1, o.2⟩)).le (by omega)) fun _ => id
end MoulinMajority.Adaptive.Code.Fall
