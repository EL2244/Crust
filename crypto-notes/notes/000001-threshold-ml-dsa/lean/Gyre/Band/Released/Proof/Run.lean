import Gyre.Band.Released.Statement
import Gyre.Online.Proof.Hybrid
import Common.Tools.Calls
/-! # The two-step run as a recursion -/
noncomputable section
namespace Gyre.Band.Released
open Classical Common.Regularity
open Finset hiding image
open Common hiding law
open Gyre.Online hiding Shown Forger Starts attempt game
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal

/-- What a forger is, once it has its key. -/
abbrev Steps := Prog (Empty ⊕ Call) (Two (fun _ : Empty => Unit) Call.Reply) (Bytes × Sig)
abbrev Last := Bytes × Sig → List Entry → ℝ≥0∞
/-- The mean of `last` at the end of the run. -/
def value (ans : AnswersOf Shown) (last : Last) : Steps → List Entry → ℝ≥0∞
  | .ret o, es => last o es
  | .draw p k, es => mean p fun b => value ans last (k b) es
  | .ask (.inl y) _, _ => y.elim
  | .ask (.inr (.inl x)) k, es =>
    mean (ans es.length x.1 x.2) fun r => value ans last (k (early r.1)) (es ++ [⟨x.2, r.1, r.2, false⟩])
  | .ask (.inr (.inr i)) k, es => value ans last (k (openAt i es).1) (openAt i es).2
variable {f f' : AnswersOf Shown} {last last' : Last}

theorem length_openAt (i : ℕ) (es : List Entry) : (openAt i es).2.length = es.length := by
  unfold openAt; cases es[i]? <;> simp

theorem value_le {c : ℝ≥0∞} (h : ∀ o es, last o es ≤ c) (p : Steps) (es : List Entry) : value f last p es ≤ c := by
  induction p generalizing es with
  | ret o => exact h o es
  | draw p k ih => exact mean_le p fun b _ => ih b es
  | ask x k ih => rcases x with y | x | i; exacts [y.elim, mean_le _ fun r _ => ih (early r.1) _, ih _ _]

theorem value_add (p : Steps) (es : List Entry) :
    value f (fun o es => last o es + last' o es) p es = value f last p es + value f last' p es := by
  induction p generalizing es with
  | ret o => rfl
  | draw p k ih => simp only [value, ih, mean_add]
  | ask x k ih =>
    rcases x with y | x | i; · exact y.elim
    · simp only [value, ih, mean_add]
    · exact ih _ _

theorem value_sum {ι : Type} (s : Finset ι) (g : ι → Last) (p : Steps) (es : List Entry) :
    value f (fun o es => ∑ i ∈ s, g i o es) p es = ∑ i ∈ s, value f (g i) p es := by
  induction p generalizing es with
  | ret o => rfl
  | draw p k ih => simp only [value, ih, mean_sum]
  | ask x k ih =>
    rcases x with y | x | i; · exact y.elim
    · simp only [value, ih, mean_sum]
    · exact ih _ _

/-- Two ends need to be compared only on lists that the run can reach. -/
theorem value_mono (p : Steps) (es : List Entry) (n : ℕ) (hp : p.Calls isStart n)
    (h : ∀ o es', es'.length ≤ es.length + n → last o es' ≤ last' o es') : value f last p es ≤ value f last' p es := by
  induction p generalizing es n with
  | ret o => exact h o es (Nat.le_add_right _ _)
  | draw p k ih => exact mean_mono p fun b _ => ih b es n (hp b) h
  | ask x k ih =>
    rcases x with y | x | i; · exact y.elim
    · have h1 : 1 ≤ n := hp.1
      exact mean_mono _ fun r _ => ih (early r.1) _ (n - 1) (hp.2 _) fun o es' he => h o es' (by simp at he; omega)
    · exact ih _ _ n (hp.2 _) fun o es' he => h o es' (by rwa [length_openAt] at he)

theorem serve_value (h : (x : Empty ⊕ Call) → List Entry → Closed (Two (fun _ : Empty => Unit) Call.Reply x × List Entry))
    (ans : ℕ → Vec 6 Fq → Bytes → Closed (Shown × Option Sig))
    (h1 : ∀ x es, h (.inr (.inl x)) es = (ans es.length x.1 x.2).bind fun r => .ret (early r.1, es ++ [⟨x.2, r.1, r.2, false⟩]))
    (h2 : ∀ i es, h (.inr (.inr i)) es = .ret (openAt i es)) (p : Steps) (es : List Entry) :
    mean (law (p.serve h es)) (fun r => last r.1 r.2) = value (fun j d m => law (ans j d m)) last p es := by
  induction p generalizing es with
  | ret o => rw [Prog.serve, law_ret, mean_pure]; rfl
  | draw p k ih => rw [Prog.serve, law_draw, mean_bind]; exact congrArg _ (funext fun b => ih b es)
  | ask x k ih =>
    rcases x with y | x | i; · exact y.elim
    · simp only [value, ← ih, Prog.serve, h1, Law.bind_assoc]
      rw [law_bind', mean_bind]; rfl
    · simp only [value, ← ih, Prog.serve, h2]; rfl

/-- The real answers. -/
def real (H : Bytes → Out) (A : Mat) (s : Pair) (pk : PK) : AnswersOf Shown :=
  fun _ d m => law (attempt (fixedHash H) A s d (muOf H pk m))
theorem run_eq (H : Bytes → Out) (expandA : Rho → Mat) (B : Forger (.plain H expandA)) (a : Rho × Mat) (s : Pair) :
    mean (law (run (.plain H expandA) B a s)) (fun r => last r.1 r.2) =
      value (real H a.2 s (.of a (image a.2 s))) last (B (a, image a.2 s)) [] :=
  serve_value _ (fun _ d m => attempt (fixedHash H) a.2 s d (muOf H (.of a (image a.2 s)) m)) (fun _ _ => rfl)
    (fun _ _ => rfl) _ _

/-- The log of the game of `Gyre.Band` that a list of attempts stands for. -/
def logOf (es : List Entry) : Log := (es.map fun e => (e.msg, e.sig)).reverse
theorem openAt_same (i : ℕ) (es : List Entry) : (openAt i es).1 = ((es.map (·.shown))[i]?).bind (·.2.2) ∧
    (openAt i es).2.map (·.shown) = es.map (·.shown) ∧ logOf (openAt i es).2 = logOf es := by
  unfold openAt logOf
  cases h : es[i]? with
  | none => simp [h]
  | some e =>
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 h
    refine ⟨by simp [hi], ?_, congrArg _ ?_⟩ <;> simp only [Option.elim_some, List.map_set] <;>
      exact List.ext_getElem (by simp) fun j _ _ => by
        rw [List.getElem_set]; split_ifs with e <;> simp [e]

/-- The run of `toBand` in the game of `Gyre.Band` is this run, read through its log. -/
theorem val_online {g : Bytes × Sig → Log → ℝ≥0∞}
    (h : (x : Empty ⊕ Call) → List Shown → Prog (Empty ⊕ Ask) (Two (fun _ : Empty => Unit) fun _ => Shown)
      (Two (fun _ : Empty => Unit) Call.Reply x × List Shown))
    (h1 : ∀ x xs, h (.inr (.inl x)) xs = .ask (.inr x) fun r => .ret (early r, xs ++ [r]))
    (h2 : ∀ i xs, h (.inr (.inr i)) xs = .ret ((xs[i]?).bind (·.2.2), xs)) (p : Steps) (es : List Entry) :
    val f g ((p.serve h (es.map (·.shown))).bind fun r => .ret r.1) (logOf es) = value f (fun o es => g o (logOf es)) p es := by
  induction p generalizing es with
  | ret o => rfl
  | draw p k ih => exact congrArg _ (funext fun b => ih b es)
  | ask x k ih =>
    rcases x with y | x | i; · exact y.elim
    · have len : (logOf es).length = es.length := by simp [logOf]
      simp only [value, Prog.serve, h1, Prog.bind, Online.val, len]
      refine congrArg _ (funext fun r => ?_)
      rw [← ih]
      simp [logOf]
    · obtain ⟨e1, e2, e3⟩ := openAt_same i es
      simp only [value, ← ih, Prog.serve, h2, Prog.bind, e1, e2, e3]
end Gyre.Band.Released
