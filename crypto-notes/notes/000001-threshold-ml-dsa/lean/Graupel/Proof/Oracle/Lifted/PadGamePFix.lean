import Common.OracleGames.Proof.Move
noncomputable section
namespace Common.PadGame
open Classical Function
open scoped ENNReal
variable {Z Z' A B Q α β σ : Type} {V : Z → Type} {V' : Z' → Type}

theorem fix_sample' (g : (z : Z) → V z) (p : PMF α) : fixed g (sample p : Prog Z V α) = p := PMF.bind_pure p

def both' (g : (z : Z) → V z) (g' : (z : Z') → V' z) : (c : Z ⊕ Z') → Two V V' c | .inl z => g z | .inr z => g' z
def plug' (g : (z : Z) → V z) : Prog (Z ⊕ Z') (Two V V') α → Prog Z' V' α
  | .ret a => .ret a
  | .draw p k => .draw p fun b => plug' g (k b)
  | .ask (.inl z) k => plug' g (k (g z))
  | .ask (.inr z) k => .ask z fun v => plug' g (k v)
theorem fixed_plug' (g : (z : Z) → V z) (g' : (z : Z') → V' z) (p : Prog (Z ⊕ Z') (Two V V') α) :
    fixed g' (plug' g p) = fixed (both' g g') p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask c k ih => cases c <;> exact ih _
theorem fixed_keeps' (g : (z : Z) → V z) (ν' : (z : Z') → PMF (V' z)) (p : Prog (Z ⊕ Z') (Two V V') α) (T : Tab V') :
    fixed g (Prod.fst <$> p.serve (keeps ν') T) = lazy ν' (plug' g p) T := by
  show fixed g ((p.serve (keeps ν') T).bind fun r => .ret r.1) = _
  induction p generalizing T with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext fun b => ih b T)
  | ask c k ih =>
    cases c with
    | inl z => exact ih _ T
    | inr z =>
      cases h : T z with
      | some v => rw [plug', lazy_ask_some _ h, ← ih, Prog.serve, keeps, h]; rfl
      | none =>
        rw [plug', lazy_ask_none _ h, Prog.serve, keeps, h]
        exact congrArg (ν' z).bind (funext fun v => ih v (update T z (some v)))
def laws' (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z)) : (c : Z ⊕ Z') → PMF (Two V V' c)
  | .inl z => ν z | .inr z => ν' z
theorem lazy_two' (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z)) (p : Prog (Z ⊕ Z') (Two V V') α) :
    lazy (laws' ν ν') p (fun _ => none) =
      lazy ν (Prod.fst <$> p.serve (keeps ν') fun _ => none) fun _ => none := by
  refine ((moved _ _ _ _ _ ν ν' p (fun _ => none) fun _ => none).trans ?_).symm
  congr 1
  funext c; cases c <;> rfl
end Common.PadGame
