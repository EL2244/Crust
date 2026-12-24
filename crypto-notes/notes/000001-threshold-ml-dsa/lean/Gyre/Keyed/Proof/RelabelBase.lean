import Gyre.Keyed.Proof.FollowBase
import Gyre.Keyed.Proof.Hosted
import Common.Ladder.Proof.Convolve
/-! # Tables that are whole on one part and drawn as read on the other -/
noncomputable section
namespace Gyre.Keyed.Shape
open Common Classical Function
open scoped ENNReal
variable {Z α β : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (P : Z → Prop)

/-- The host that answers from `g` on `P`, and as a random oracle elsewhere. -/
def mixed (g : (z : Z) → V z) (z : Z) (T : Tab V) : PMF (V z × Tab V) := if P z then .pure (g z, T) else ro ν z T
def passes (z : Z) (T : Tab V) : Prog Z V (V z × Tab V) := if P z then (·, T) <$> call z else match T z with
  | some v => pure (v, T)
  | none => (fun v => (v, update T z (some v))) <$> sample (ν z)
theorem fixed_passes (g : (z : Z) → V z) (c : Prog Z V α) (T : Tab V) :
    fixed g (c.serve (passes ν P) T) = lawWith (mixed ν P g) c T := by
  have bd {α β : Type} (c : Prog Z V α) (f : α → Prog Z V β) : fixed g (c >>= f) = (fixed g c).bind fun x => fixed g (f x) := by
    induction c with
    | ret x => exact (PMF.pure_bind x fun x => fixed g (f x)).symm
    | draw l k ih => exact (congrArg l.bind (funext ih)).trans (PMF.bind_bind ..).symm
    | ask x k ih => exact ih _
  have sv : fixed g (c.serve (passes ν P) T) = lawWith (fun x s => fixed g (passes ν P x s)) c T := by
    induction c generalizing T with
    | ret x => rfl
    | draw l k ih => exact congrArg l.bind (funext fun b => ih b T)
    | ask x k ih => exact (bd _ _).trans (congrArg _ (funext fun r => ih r.1 r.2))
  rw [sv]; congr 1; funext z T
  unfold passes mixed; split
  · rfl
  · cases e : T z with
    | none => rw [ro_none ν e]; rfl
    | some v => rw [ro_some ν e]; rfl
theorem lazy_passes (c : Prog Z V α) (T U : Tab V) :
    lazy ν (Prod.fst <$> c.serve (passes ν P) T) U = lazy ν c fun z => if P z then U z else T z := by
  induction c generalizing T U with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext fun b => ih b T U)
  | ask x k ih =>
    by_cases h : P x
    · have : Prod.fst <$> (Prog.ask x k).serve (passes ν P) T = .ask x fun r => Prod.fst <$> (k r).serve (passes ν P) T := by
        simp only [Prog.serve, passes, if_pos h]; rfl
      rw [this]; simp only [lazy, if_pos h, ih]
      cases U x with
      | some v => rfl
      | none =>
        refine congrArg (ν x).bind (funext fun v => congrArg _ (funext fun z => ?_))
        by_cases e : z = x
        · subst e; simp [h]
        · simp [update_of_ne e]
    · simp only [lazy, if_neg h]
      cases e : T x with
      | some v =>
        have : Prod.fst <$> (Prog.ask x k).serve (passes ν P) T = Prod.fst <$> (k v).serve (passes ν P) T := by
          simp only [Prog.serve, passes, if_neg h, e]; rfl
        rw [this, ih]
      | none =>
        have : Prod.fst <$> (Prog.ask x k).serve (passes ν P) T =
            .draw (ν x) fun v => Prod.fst <$> (k v).serve (passes ν P) (update T x (some v)) := by
          simp only [Prog.serve, passes, if_neg h, e]; rfl
        rw [this]; simp only [lazy, ih]
        refine congrArg _ (funext fun v => congrArg _ (funext fun z => ?_))
        by_cases e : z = x
        · subst e; simp [h]
        · simp [update_of_ne e]
theorem lazy_map (f : α → β) (c : Prog Z V α) (T : Tab V) : lazy ν (f <$> c) T = (lazy ν c T).map f := by
  induction c generalizing T with
  | ret a => exact (PMF.pure_map f a).symm
  | draw l k ih => exact (congrArg l.bind (funext fun b => ih b T)).trans (PMF.map_bind ..).symm
  | ask x k ih =>
    show lazy ν (.ask x fun r => f <$> k r) T = _
    simp only [lazy, ih]; split
    · rfl
    · rw [PMF.map_bind]
theorem lazy_le_of_mixed [∀ z, Countable (V z)] (c : Prog Z V α) (c' : Prog Z V β) (F : α → ℝ≥0∞) (F' : β → ℝ≥0∞)
    (h : ∀ g, mean (lawWith (mixed ν P g) c fun _ => none) (fun r => F r.1) ≤ mean (lawWith (mixed ν P g) c' fun _ => none) fun r => F' r.1) :
    mean (lazy ν c fun _ => none) F ≤ mean (lazy ν c' fun _ => none) F' := by
  have e {γ : Type} (c : Prog Z V γ) : (lazy ν c fun _ => none) = (lazy ν (c.serve (passes ν P) fun _ => none) fun _ => none).map Prod.fst := by
    rw [← lazy_map, lazy_passes]; simp
  rw [e c, e c', mean_map, mean_map]
  exact lazy_le_of_fixed ν _ _ _ _ fun g => by rw [fixed_passes, fixed_passes]; exact h g
/-- A program on the first family of tables, among all tables. -/
theorem lazy_inl {Z' : Type} {V' : Z' → Type} (ν : (z : Z ⊕ Z') → PMF (Two V V' z)) (c : Prog Z V α) (T : Tab (Two V V')) :
    lazy ν (c.via fun a => call (R := Two V V') (.inl a)) T = lazy (fun a => ν (.inl a)) c fun a => T (.inl a) := by
  induction c generalizing T with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext fun b => ih b T)
  | ask x k ih =>
    show lazy ν (.ask (.inl x) fun r => (k r).via _) T = _
    simp only [lazy, ih]
    cases T (.inl x) with
    | some v => rfl
    | none =>
      refine congrArg (ν (.inl x)).bind (funext fun v => congrArg _ (funext fun z => ?_))
      by_cases e : z = x
      · subst e; simp
      · rw [update_of_ne e, @update_of_ne _ _ (fun _ _ => propDecidable _) _ _ (by simpa using e)]
theorem Path.and {Q : Type} {R : Q → Type} {ok ok' : Q → Prop} {ans : (x : Q) → R x → Prop} {post : α → Prop} {c : Prog Q R α}
    (h : Path ok ans post c) (h' : Path ok' (fun _ _ => True) (fun _ => True) c) : Path ok' ans post c := by
  induction c with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b) (h' b)
  | ask x k ih => exact ⟨h'.1, fun r a => ih r (h.2 r a) (h'.2 r trivial)⟩
theorem cthen {γ δ : Type} {Rel : α → β → Prop} {Rel₂ : γ → δ → Prop} {a : PMF α} {b : PMF β} {f : α → PMF γ} {g : β → PMF δ}
    (c : Coupled Rel 1 0 a b) (c₂ : ∀ x y, Rel x y → Coupled Rel₂ 1 0 (f x) (g y)) : Coupled Rel₂ 1 0 (a.bind f) (b.bind g) := by
  simpa using c.bind c₂
theorem cleft {γ : Type} {Rel : α → β → Prop} {a : PMF γ} {f : γ → PMF α} {b : PMF β} (h : ∀ u ∈ a.support, Coupled Rel 1 0 (f u) b) :
    Coupled Rel 1 0 (a.bind f) b := fun F F' h1 h2 => by rw [mean_bind]; exact mean_le _ fun u hu => h u hu F F' h1 h2
theorem each_det {Q σ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {n : ℕ} {c : Fin n → Prog Q R α} {v : Fin n → α} {t : σ}
    (e : ∀ i, lawWith h (c i) t = .pure (v i, t)) : lawWith h (each n c) t = .pure (v, t) := by
  induction n with
  | zero => exact congrArg (fun a => PMF.pure (a, t)) (Subsingleton.elim _ _)
  | succ n ih =>
    rw [each_succ, lawWith_seq, e 0, PMF.pure_bind, lawWith_seq, ih fun i => e i.succ, PMF.pure_bind]
    exact congrArg (fun a => PMF.pure (a, t)) (Fin.cons_self_tail v)
/-- A uniform vector, from two uniform vectors. -/
theorem unif_mix {n : ℕ} {X : Type} [Fintype X] [Nonempty X] (Q : Fin n → Prop) [DecidablePred Q] : unif (Fin n → X) =
    (unif (Fin n → X)).bind fun w => (each n fun _ => unif X).map fun s c => if Q c then s c else w c := ext_mean fun φ => by
  let e : (Fin n → X) × (Fin n → X) ≃ (Fin n → X) × (Fin n → X) := ⟨fun y => (fun c => if Q c then y.2 c else y.1 c, fun c => if Q c then y.1 c else y.2 c),
    fun y => (fun c => if Q c then y.2 c else y.1 c, fun c => if Q c then y.1 c else y.2 c),
    fun y => by ext c <;> dsimp only <;> split_ifs <;> rfl, fun y => by ext c <;> dsimp only <;> split_ifs <;> rfl⟩
  have h := mean_unif_equiv e fun y => φ y.1
  rw [mean_unif_prod, mean_unif_prod] at h
  simp only [mean_const] at h
  simp only [mean_bind, mean_map, Ladder.each_unif]
  exact h.symm
end Gyre.Keyed.Shape
