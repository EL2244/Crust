import Quantum.Proof.SearchWorlds
import Common.OracleGames.Proof.Move
import Common.OracleGames.Proof.Relabel
import Common.Prog
import Common.Oracle
import Common.Laws
/-! # Search at fixed values of the other oracles

A bound that holds for each fixed value of the other oracles holds when they are drawn (resolve_le). At such a value
the game Search is the test of the list of looks (resolve_test). -/
noncomputable section
namespace Quantum.Hiding.Seek
open Classical Function Common MeasureTheory
open scoped ENNReal
variable {X Z α β : Type} {Y : X → Type} {V : Z → Type}

/-- The program with its calls of other oracles answered from g. -/
def resolve (g : (z : Z) → V z) : Prog (Z ⊕ X) (Search.Both V Y) α → Prog X Y α
  | .ret a => .ret a
  | .draw p k => .draw p fun b => resolve g (k b)
  | .ask (.inl z) k => resolve g (k (g z))
  | .ask (.inr x) k => .ask x fun r => resolve g (k r)
/-- The same value, under the other order of the two families. -/
def back : (c : Z ⊕ X) → Two Y V c.swap → Search.Both V Y c
  | .inl _, v => v
  | .inr _, v => v
/-- The program with the other oracles on the right. -/
def swapped (P : Prog (Z ⊕ X) (Search.Both V Y) α) : Prog (X ⊕ Z) (Two Y V) α :=
  Prod.fst <$> P.serve (fun c _ => (fun v => (back c v, ())) <$> call (R := Two Y V) c.swap) ()
theorem fixSide_swapped (g : (z : Z) → V z) (P : Prog (Z ⊕ X) (Search.Both V Y) α) :
    fixSide g (swapped P) = resolve g P := by
  induction P with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
  | ask c k ih =>
    cases c with
    | inl z => exact ih (g z)
    | inr x => exact congrArg (Prog.ask x) (funext ih)
theorem lawWith_tab (μ : (x : X) → PMF (Y x)) (q : Prog X Y α) (T : Tab Y) :
    lawWith (fun x T => lazyT μ (call x) T) q T = lazyT μ q T := by
  induction q generalizing T with
  | ret a => rfl
  | draw p k ih => simp only [lawWith, lazyT_draw, ih]
  | ask x k ih =>
    simp only [lawWith, ih]
    exact (lazyT_bind (call x) k T).symm
theorem mean_tab (μ : (x : X) → PMF (Y x)) (q : Prog X Y Bool) (T : Tab Y) :
    mean (fun x T => lazyT μ (call x) T) q T (fun r => if r.1 then 1 else 0) = lazy μ q T true := by
  rw [mean, lawWith_tab, lazy_eq_map, PMF.map_apply]
  refine tsum_congr fun r => ?_
  cases r.1 <;> simp
/-- A bound at each fixed value of the other oracles is a bound when they are drawn. -/
theorem resolve_le (sm : SideMean) (ν : (c : Z ⊕ X) → PMF (Search.Both V Y c)) (P : Prog (Z ⊕ X) (Search.Both V Y) Bool)
    (B : ℝ≥0∞) (hB : ∀ g, lazy (V := Y) (fun x => ν (.inr x)) (resolve g P) (fun _ => none) true ≤ B) :
    lazy ν P (fun _ => none) true ≤ B := by
  obtain ⟨Ω, _, m, _, val, -, hv⟩ := sm Z V fun z => ν (.inl z)
  have r := relabelled (Z ⊕ X) (X ⊕ Z) Bool (Search.Both V Y) (Two Y V) ν
    (fun c => match c with | .inl x => ν (.inr x) | .inr z => ν (.inl z)) Sum.swap back P Sum.swap_leftInverse.injective
    fun c => by cases c <;> exact PMF.map_id _
  have e : lazy (V := Y) (fun x => ν (.inr x)) (aside (V' := V) (fun z => ν (.inl z)) (swapped P)) (fun _ => none) =
      lazy ν P fun _ => none := by
    refine (moved X Z Bool Y V _ _ (swapped P) _ _).trans (Eq.trans ?_ r)
    congr 1
    funext c; cases c <;> rfl
  rw [← e, ← mean_tab, (hv X Bool _ Y (swapped P) _ _ _).2]
  calc _ ≤ ∫⁻ _, B ∂m := lintegral_mono fun g => by rw [mean_tab, fixSide_swapped]; exact hB _
    _ = B := by simp

variable (g : (z : Z) → V z)
theorem resolve_bind (p : Prog (Z ⊕ X) (Search.Both V Y) α) (f : α → Prog (Z ⊕ X) (Search.Both V Y) β) :
    resolve g (p.bind f) = (resolve g p).bind fun a => resolve g (f a) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask c k ih =>
    cases c with
    | inl z => exact ih (g z)
    | inr x => exact congrArg (Prog.ask x) (funext ih)
/-- The value of a program with no draw at g. -/
def value : Prog Z V α → Option α
  | .ret a => some a
  | .draw .. => none
  | .ask z k => value (k (g z))
theorem resolve_others {P : α → Prop} {p : Prog Z V α} (hp : NoDraw p) (hl : Leaves P p) :
    ∃ a, value g p = some a ∧ P a ∧ resolve g (Search.others (Y := Y) p) = .ret a := by
  induction p with
  | ret a => exact ⟨a, rfl, hl, rfl⟩
  | draw q k ih => exact hp.elim
  | ask z k ih => exact ih (g z) (hp _) (hl _)
/-- Both readings of the player's run agree: through Search's answers at g, and through hH and the oracle. -/
theorem resolve_serve (p : Prog (Search.Call Z X) (Search.Call.Reply V Y) α) (l : Looks X Y) :
    resolve g (p.serve Search.answer l) = Prod.fst <$> (p.serve (hH g) l).serve pointH () := by
  induction p generalizing l with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b l)
  | ask c k ih =>
    rcases c with z | x | x
    · exact ih (g z) l
    · exact congrArg (Prog.ask x) (funext fun y => ih y l)
    · exact congrArg (Prog.ask x) (funext fun y => ih y _)
theorem resolve_test (rare : (x : X) → Prog Z V (Set (Y x))) (A : (x : X) → Set (Y x))
    (hA : ∀ x, resolve g (Search.others (Y := Y) (rare x)) = .ret (A x)) (l : Looks X Y) :
    resolve g (l.anyM fun y => (fun A => decide (y.2 ∈ A)) <$> Search.others (Y := Y) (rare y.1)) = .ret (test A l) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.anyM, bind_eq, Law.map_bind, resolve_bind, hA]
    show resolve g (match decide (a.2 ∈ A a.1) with | true => pure true | false => _) = _
    by_cases h : a.2 ∈ A a.1
    · simp only [h, decide_true, test, List.any_cons, Bool.true_or]; rfl
    · simp only [h, decide_false, test, List.any_cons, Bool.false_or]; exact ih
end Quantum.Hiding.Seek
