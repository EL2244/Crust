import Common.OracleGames.Proof.Mean
import Common.OracleGames.Proof.Move
import Common.OracleGames.Proof.Relabel
import Ml87.Common.Tools.Law
import Ml87.Common.Tools.Mean
-- A copy of `Nilas.Proof.SplitTools` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Tools for the split: private oracles around a program, and bounds at fixed oracles -/
noncomputable section
namespace Nilas.Split
open Common Classical Function MeasureTheory
open scoped ENNReal
variable {Q Z Z' α β γ σ : Type} {R : Q → Type} {V : Z → Type} {V' : Z' → Type}

/-! ## Private oracles -/
/-- A program on the first family of calls, as a program on both. -/
def left (p : Prog Z V α) : Prog (Z ⊕ Z') (Two V V') α := p.via fun z => call (R := Two V V') (.inl z)
variable (ν' : (z : Z') → PMF (V' z))
theorem serve_left (p : Prog Z V α) (T) : (left p).serve (keeps ν') T = (·, T) <$> p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask z k ih => exact congrArg (Prog.ask z) (funext ih)
/-- Steps before and after a program with private oracles may run inside it. -/
theorem aside_around (p : Prog Z V α) (X : α → Prog (Z ⊕ Z') (Two V V') β) (f : α → β → Prog Z V γ) :
    (p >>= fun a => aside ν' (X a) >>= f a) = aside ν' (left p >>= fun a => X a >>= fun b => left (f a b)) := by
  simp only [aside, serve_seq, serve_left, bind_map_left, map_bind, Functor.map_map, id_map']
/-- A host of the first family that passes the calls of the second family on. -/
def beside (h : (x : Q) → σ → Prog Z V (R x × σ)) :
    (c : Q ⊕ Z') → σ → Prog (Z ⊕ Z') (Two V V') (Two R V' c × σ)
  | .inl x, s => left (h x s)
  | .inr z, s => (·, s) <$> call (R := Two V V') (.inr z)
theorem serve_keeps (h : (x : Q) → σ → Prog Z V (R x × σ)) (p : Prog (Q ⊕ Z') (Two R V') α) (T s) :
    (Prod.fst <$> p.serve (keeps ν') T).serve h s = Prod.fst <$> (p.serve (beside h) s).serve (keeps ν') T := by
  induction p using Prog.induction_do generalizing T s with
  | hp a => rfl
  | hs β l k ih => simp only [serve_seq, serve_sample, bind_map_left, map_bind, ih]
  | hc c k ih =>
    rcases c with x | z
    · simp only [serve_seq, serve_call, beside, serve_left, keeps, bind_map_left, map_bind, ih]
    · cases e : T z <;>
        simp only [serve_seq, serve_call, beside, keeps, e, bind_map_left, map_bind, serve_sample, pure_bind, ih]
theorem serve_aside (h : (x : Q) → σ → Prog Z V (R x × σ)) (p : Prog (Q ⊕ Z') (Two R V') α) (s) :
    (aside ν' p).serve h s = aside ν' (p.serve (beside h) s) := serve_keeps ν' h p _ s
/-- The distributions of both families. -/
def both (ν : (z : Z) → PMF (V z)) : (c : Z ⊕ Z') → PMF (Two V V' c) | .inl z => ν z | .inr z => ν' z
/-- A program whose points are split among the oracles below and private ones has the distribution of the program. -/
theorem lazy_aside_via {Y : Type} {U : Y → Type} (ν : (z : Z) → PMF (V z)) (μ : (y : Y) → PMF (U y)) (e : Y → Z ⊕ Z')
    (m : (y : Y) → Two V V' (e y) → U y) (he : Injective e) (hm : ∀ y, (both ν' ν (e y)).map (m y) = μ y) (p : Prog Y U α) :
    lazy ν (aside ν' (p.via fun y => m y <$> call (e y))) (fun _ => none) = lazy μ p fun _ => none := by
  rw [aside, moved, ← lazy_renamed (ν := μ) (ν' := both ν' ν) he hm p (fun _ => none) (fun _ => none) fun _ => rfl]
  congr 1
  · have := serve_still (fun y => m y <$> call (R := Two V V') (e y)) p ()
    simp only [Functor.map_map] at this
    rw [renamed, this, Functor.map_map, id_map']
  · funext c; cases c <;> rfl

/-! ## Fixed oracles -/
section Fixed
variable (g : (z : Z) → V z)
theorem fixed_seq (p : Prog Z V α) (f : α → Prog Z V β) : fixed g (p >>= f) = (fixed g p).bind fun a => fixed g (f a) := by
  induction p with
  | ret a => exact (PMF.pure_bind a fun a => fixed g (f a)).symm
  | draw p k ih => exact (congrArg p.bind (funext ih)).trans (PMF.bind_bind ..).symm
  | ask z k ih => exact ih _
theorem fixed_pure (a : α) : fixed g (pure a : Prog Z V α) = .pure a := rfl
theorem fixed_map (f : α → β) (p : Prog Z V α) : fixed g (f <$> p) = (fixed g p).map f := fixed_seq g p _
theorem fixed_call (z : Z) : fixed g (call z) = .pure (g z) := rfl
theorem fixed_sample (p : PMF α) : fixed g (sample p) = p := PMF.bind_pure p
theorem fixed_each {n : ℕ} (f : Fin n → Prog Z V α) : fixed g (each n f) = each n fun i => fixed g (f i) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [each, fixed_seq, ih, fixed_pure]; rfl
theorem fixed_serve (h : (x : Q) → σ → Prog Z V (R x × σ)) (p : Prog Q R α) (s : σ) :
    fixed g (p.serve h s) = lawWith (fun x t => fixed g (h x t)) p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw p k ih => simp only [Prog.serve, fixed, lawWith, ih]
  | ask x k ih => exact (fixed_seq g (h x s) _).trans (congrArg _ (funext fun r => ih r.1 r.2))
theorem fixed_mapM_pure {f : α → Prog Z V β} {F : α → β} (e : ∀ a, fixed g (f a) = .pure (F a)) (l : List α) :
    fixed g (l.mapM f) = .pure (l.map F) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.mapM_cons, fixed_seq, e, ih, PMF.pure_bind, fixed_pure, List.map_cons]
theorem fixed_leaves {X : α → Prop} {p : Prog Z V α} (h : Leaves X p) : ∀ a ∈ (fixed g p).support, X a := by
  induction p with
  | ret a => intro b hb; rwa [(PMF.mem_support_pure_iff _ _).1 hb]
  | draw q k ih => intro a ha; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha; exact ih b (h b) a hb
  | ask z k ih => exact ih _ (h _)
/-- All tests of a list pass no more often than one of them. -/
theorem all_le_one {f : α → Prog Z V Prop} {l : List α} {a : α} (ha : a ∈ l) :
    mean (fixed g (l.mapM f)) (fun r => ind (∀ x ∈ r, x)) ≤ fixed g (f a) True := by
  induction l with
  | nil => cases ha
  | cons b l ih =>
    simp only [List.mapM_cons, fixed_seq, fixed_pure, mean_bind, mean_pure, List.forall_mem_cons]
    rcases List.mem_cons.1 ha with rfl | ha
    · rw [← mean_ind_true]
      exact mean_mono _ fun x _ => mean_le _ fun r _ => ind_mono And.left
    · exact mean_le _ fun x _ => (mean_mono _ fun r _ => ind_mono And.right).trans (ih ha)
end Fixed
/-- A bound by a sum that holds at each fixed oracle holds for random oracles. -/
theorem le_sum_of_fixed [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {ι : Type} (s : Finset ι) (p : Prog Z V Prop)
    (q : ι → Prog Z V Prop) (h : ∀ g, fixed g p True ≤ ∑ i ∈ s, fixed g (q i) True) :
    lazy ν p (fun _ => none) True ≤ ∑ i ∈ s, lazy ν (q i) (fun _ => none) True := by
  let : ∀ z, MeasurableSpace (V z) := fun _ => ⊤
  have : ∀ z, DiscreteMeasurableSpace (V z) := fun _ => ⟨fun _ => trivial⟩
  have e (p : Prog Z V Prop) : lazy ν p (fun _ => none) True = ∫⁻ g, avg (fixed (cover (fun _ => none) g) p) ind ∂whole ν := by
    rw [← lazy_eq_integral, avg_eq_mean, mean_ind_true]
  simp only [e]
  rw [← lintegral_finsetSum (f := fun i g => avg (fixed (cover (fun _ => none) g) (q i)) ind) _
    fun i _ => (measurable_fixed (q i) ind).comp (measurable_cover _)]
  refine lintegral_mono fun g => ?_
  simp only [avg_eq_mean, mean_ind_true]
  exact h _
end Nilas.Split
