import RobustTables.Statement.Claims
import Common.KeyOnly.Proof.Fixed
import Common.Tools.Law

/-! # Runs under fixed oracles -/
noncomputable section
namespace RobustTables.Pairs
open Common Common.KeyOnly

section Fixed
variable {Z α β : Type} {Y : Z → Type} {g : (z : Z) → Y z}
theorem mem_pure {a r : α} : r ∈ (fixed g (pure a : Prog Z Y α)).support ↔ r = a := PMF.mem_support_pure_iff _ _
theorem mem_seq {c : Prog Z Y α} {f : α → Prog Z Y β} {r} :
    r ∈ (fixed g (c >>= f)).support ↔ ∃ a ∈ (fixed g c).support, r ∈ (fixed g (f a)).support := by
  rw [fixed_bind, PMF.mem_support_bind_iff]
theorem mem_map {c : Prog Z Y α} {f : α → β} {r} : r ∈ (fixed g (f <$> c)).support ↔ ∃ a ∈ (fixed g c).support, f a = r := by
  rw [fixed_map, PMF.mem_support_map_iff]
theorem fixed_seq {c : Prog Z Y α} {a} (h : fixed g c = .pure a) (f : α → Prog Z Y β) : fixed g (c >>= f) = fixed g (f a) := by
  rw [fixed_bind, h, PMF.pure_bind]
theorem fixed_each {n : ℕ} {f : Fin n → Prog Z Y α} {v : Fin n → α} (h : ∀ i, fixed g (f i) = .pure (v i)) : fixed g (each n f) = .pure v := by
  induction n with
  | zero => exact congrArg PMF.pure (Subsingleton.elim _ _)
  | succ n ih => rw [each, fixed_seq (h 0), fixed_seq (ih fun i => h i.succ)]; exact congrArg PMF.pure (Fin.cons_self_tail v)
theorem fixed_mapM {f : α → Prog Z Y β} {v : α → β} (h : ∀ a, fixed g (f a) = .pure (v a)) (l : List α) : fixed g (l.mapM f) = .pure (l.map v) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.mapM_cons, fixed_seq (h a), fixed_seq ih]; rfl
theorem fixed_serve {Q σ : Type} {A : Q → Type} (h : (x : Q) → σ → Prog Z Y (A x × σ)) (c : Prog Q A α) (s : σ) :
    fixed g (c.serve h s) = lawWith (fun x s => fixed g (h x s)) c s := by
  induction c generalizing s with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext fun b => ih b s)
  | ask x k ih => exact (fixed_bind ..).trans (congrArg _ (funext fun r => ih r.1 r.2))
theorem fixed_lift {Z' : Type} {Y' : Z' → Type} (g : (z : Z ⊕ Z') → Two Y Y' z) (c : Prog Z Y α) :
    fixed g (lift c) = fixed (fun z => g (.inl z)) c := fixed_via g _ _ (fun _ => rfl) c
theorem fixed_own {Z' : Type} {Y' : Z' → Type} (g : (z : Z ⊕ Z') → Two Y Y' z) (z : Z') : fixed g (own z) = .pure (g (.inr z)) := rfl
end Fixed

end RobustTables.Pairs
