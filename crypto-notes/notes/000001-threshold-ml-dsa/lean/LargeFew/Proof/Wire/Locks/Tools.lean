import LargeFew.Proof.Wire.Halt
import LargeTables.Proof.Wire.ThinTools
import LargeTables.Proof.Wire.SwapTools
import MoulinTables.Proof.Wire.Locks.Rare.Tools
import Common.KeyOnly.Proof.Whole

/-! # General steps: rules along a run, cells that are fixed ahead, and a cell that is split -/
noncomputable section
namespace LargeFew.Wire.Locks
open Common Common.KeyOnly Function Classical
open MoulinCores (Blur coupled_seq coupled_maps coupled_binds)
open MoulinCores.Wire.Locks (Reads)
open MoulinCores.Wire.Pads (ro_eq)
open scoped ENNReal
variable {X ρ σ τ α β Z Z' : Type} {Y : X → Type} {V : Z → Type} {V' : Z' → Type} {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)}

/-- Two hosts that are coupled at each allowed post until a bad state, at errors that a potential on the record pays. -/
theorem fair_le {P : ρ → X → Prop} {after : ρ → (x : X) → Y x → ρ} {h : (x : X) → σ → PMF (Y x × σ)} {h' : (x : X) → τ → PMF (Y x × τ)}
    {Inv : ρ → σ → τ → Prop} {Bad : τ → Prop} {Ψ : ρ → ℝ≥0∞}
    (step : ∀ B x s t, P B x → Inv B s t → ∃ δ, (∀ r, Ψ (after B x r) + δ ≤ Ψ B) ∧
      Coupled (fun r r' => Bad r'.2 ∨ r.1 = r'.1 ∧ Inv (after B x r.1) r.2 r'.2) 1 δ (h x s) (h' x t))
    (stays : ∀ x t, Bad t → ∀ r ∈ (h' x t).support, Bad r.2) {F : α × σ → ℝ≥0∞} {G : α × τ → ℝ≥0∞} (one : ∀ r, F r ≤ 1)
    (ends : ∀ a B s t, Inv B s t → F (a, s) ≤ G (a, t)) (bad : ∀ r, Bad r.2 → 1 ≤ G r) (D : Prog X Y α) {B s t}
    (fair : Fair P (fun _ _ => True) after D B) (i : Inv B s t) : mean (lawWith h D s) F ≤ mean (lawWith h' D t) G + Ψ B := by
  induction D generalizing B s t with
  | ret a => simp only [lawWith, mean_pure]; exact (ends a B s t i).trans le_self_add
  | draw l k ih => simp only [lawWith, mean_bind]; rw [← mean_add_const]; exact mean_mono l fun b hb => ih b (fair b hb) i
  | ask x k ih =>
    obtain ⟨δ, pay, c⟩ := step B x s t fair.1 i
    simp only [lawWith, mean_bind]
    refine (c _ (fun r => mean (lawWith h' (k r.1) r.2) G + Ψ (after B x r.1)) (fun _ => mean_le_one _ one) fun r r' e => ?_).trans ?_
    · rcases e with e | ⟨e, e'⟩
      · exact (mean_le_one _ one).trans ((le_mean _ fun u hu => bad u (lawWith_inv (Inv := Bad) stays _ e u hu)).trans le_self_add)
      · rw [← e]; exact ih _ (fair.2 _ trivial) e'
    · rw [one_mul, ← mean_add_const, ← mean_add_const]
      exact mean_mono _ fun r _ => by rw [add_assoc]; exact add_le_add_right (pay r.1) _
theorem coupled_congr {Rel : α → β → Prop} {k ε} {a a' : PMF α} {b b' : PMF β} (e : a = a') (e' : b = b') (c : Coupled Rel k ε a' b') : Coupled Rel k ε a b :=
  e ▸ e' ▸ c
theorem coupled_then {α' β' : Type} {Rel : α → β → Prop} {Rel₂ : α' → β' → Prop} {μ μ' ε} {f : α → PMF α'} {f' : β → PMF β'} (c : Coupled Rel 1 ε μ μ')
    (c₂ : ∀ a b, Rel a b → Coupled Rel₂ 1 0 (f a) (f' b)) : Coupled Rel₂ 1 ε (μ.bind f) (μ'.bind f') := by simpa using c.bind c₂
/-- Steps in a row, with an invariant that reads the index. -/
theorem coupled_each {h : (z : Z) → σ → PMF (V z × σ)} {h' : (z : Z') → τ → PMF (V' z × τ)} {n : ℕ} {f : Fin n → Prog Z V α} {f' : Fin n → Prog Z' V' β}
    (Inv : ℕ → σ → τ → Prop) (Q : Fin n → α → β → Prop) (one : ∀ (i : Fin n) s t, Inv i s t →
      Coupled (fun r r' => Q i r.1 r'.1 ∧ Inv (i + 1) r.2 r'.2) 1 0 (lawWith h (f i) s) (lawWith h' (f' i) t)) {s t} (i : Inv 0 s t) :
    Coupled (fun r r' => (∀ i, Q i (r.1 i) (r'.1 i)) ∧ Inv n r.2 r'.2) 1 0 (lawWith h (each n f) s) (lawWith h' (each n f') t) := by
  induction n generalizing Inv s t with
  | zero => exact Coupled.pure ⟨fun i => i.elim0, i⟩
  | succ n ih =>
    rw [each, each, lawWith_seq, lawWith_seq]
    refine coupled_seq (one 0 s t i) fun a b e => ?_
    rw [lawWith_seq, lawWith_seq]
    refine coupled_seq (ih (fun k => Inv (k + 1)) (fun i => Q i.succ) (fun i => one i.succ) e.2) fun c d e' => Coupled.pure ⟨fun i => ?_, e'.2⟩
    cases i using Fin.cases
    exacts [e.1, e'.1 _]
theorem coupled_fold {γ : Type} {h : (z : Z) → σ → PMF (V z × σ)} {h' : (z : Z') → τ → PMF (V' z × τ)} {f : α → γ → Prog Z V α} {f' : β → γ → Prog Z' V' β}
    (Inv : List γ → α × σ → β × τ → Prop) (one : ∀ c l r r', Inv (c :: l) r r' → Coupled (Inv l) 1 0 (lawWith h (f r.1 c) r.2) (lawWith h' (f' r'.1 c) r'.2))
    (l : List γ) {a s b t} (i : Inv l (a, s) (b, t)) : Coupled (Inv []) 1 0 (lawWith h (l.foldlM f a) s) (lawWith h' (l.foldlM f' b) t) := by
  induction l generalizing a s b t with
  | nil => exact Coupled.pure i
  | cons c l ih =>
    rw [List.foldlM_cons, List.foldlM_cons, lawWith_seq, lawWith_seq]
    exact coupled_seq (one c l _ _ i) fun r r' e => ih e

/-! ## Cells that are fixed ahead -/
section Mix
variable (ν) (Soft : Z → Prop) (g : (z : Z) → V z)
/-- Soft cells are drawn late, and all others have the values g. -/
def mix (z : Z) (T : Tab V) : PMF (V z × Tab V) := if Soft z then ro ν z T else .pure (g z, T)
def veil (q : Prog Z V α) (S : Tab V) : Prog Z V α := Prod.fst <$> q.serve (fun z S => if Soft z then sample (ro ν z S) else (·, S) <$> call z) S
variable {ν Soft g}
theorem mix_soft {z : Z} (h : Soft z) (T : Tab V) : mix ν Soft g z T = ro ν z T := if_pos h
theorem mix_hard {z : Z} (h : ¬ Soft z) (T : Tab V) : mix ν Soft g z T = .pure (g z, T) := if_neg h
theorem fixed_veil (q : Prog Z V α) (S : Tab V) : fixed g (veil ν Soft q S) = (lawWith (mix ν Soft g) q S).map Prod.fst := by
  induction q generalizing S with
  | ret a => exact (PMF.pure_map ..).symm
  | draw l k ih => simp only [lawWith, PMF.map_bind, ← ih]; rfl
  | ask z k ih =>
    by_cases c : Soft z
    · simp only [lawWith, PMF.map_bind, ← ih, mix_soft c, veil, Prog.serve, if_pos c]; rfl
    · simp only [lawWith, mix_hard c, PMF.pure_bind, ← ih, veil, Prog.serve, if_neg c]; rfl
theorem lazy_veil (q : Prog Z V α) {T K S : Tab V} (a : ∀ z, Soft z → T z = S z) (b : ∀ z, ¬ Soft z → T z = K z) :
    lazy ν q T = lazy ν (veil ν Soft q S) K := by
  induction q generalizing T K S with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext fun c => ih c a b)
  | ask z k ih =>
    have up {T K : Tab V} (A : Z → Prop) (e : ∀ z, A z → T z = K z) (v y) (hy : A y) : update T z v y = update K z v y := by
      by_cases c : y = z
      · subst c; simp
      · simp [update_of_ne c, e y hy]
    by_cases c : Soft z
    · have e : lazy ν (veil ν Soft (.ask z k) S) K = (ro ν z S).bind fun r => lazy ν (veil ν Soft (k r.1) r.2) K := by
        simp only [veil, Prog.serve, if_pos c]; rfl
      rw [e, lazy, a z c]
      rcases d : S z with _ | v
      · rw [ro_none _ d, PMF.bind_map]
        exact congrArg (ν z).bind (funext fun v => ih v (up _ a (some v)) fun y hy =>
          (update_of_ne (show y ≠ z by rintro rfl; exact hy c) (some v) T).trans (b y hy))
      · rw [ro_some _ d, PMF.pure_bind]; exact ih v a b
    · have e : veil ν Soft (.ask z k) S = .ask z fun v => veil ν Soft (k v) S := by simp only [veil, Prog.serve, if_neg c]; rfl
      rw [e, lazy, lazy, b z c]
      rcases K z with _ | v
      · exact congrArg (ν z).bind (funext fun v => ih v (fun y hy => (update_of_ne (show y ≠ z by rintro rfl; exact c hy) (some v) T).trans (a y hy))
          (up _ b (some v)))
      · exact ih v a b
/-- A bound for each choice of the hard cells holds when all cells are drawn late. -/
theorem lift_mix [∀ z, Countable (V z)] (q q₁ q₂ : Prog Z V Prop) (d : ℝ≥0∞) (h : ∀ g, mean (lawWith (mix ν Soft g) q fun _ => none) (ind ·.1) ≤
      mean (lawWith (mix ν Soft g) q₁ fun _ => none) (ind ·.1) + mean (lawWith (mix ν Soft g) q₂ fun _ => none) (ind ·.1) + d) :
    lazy ν q (fun _ => none) True ≤ lazy ν q₁ (fun _ => none) True + lazy ν q₂ (fun _ => none) True + d := by
  have e (q : Prog Z V Prop) : lazy ν q (fun _ => none) = lazy ν (veil ν Soft q fun _ => none) fun _ => none := lazy_veil q (fun _ _ => rfl) fun _ _ => rfl
  have := Whole.lift ν (veil ν Soft q fun _ => none) (veil ν Soft q₁ fun _ => none) (veil ν Soft q₂ fun _ => none) (pure False) 1 d fun g => by
    simp only [fixed_veil, ← mean_ind_true, mean_map, one_mul]
    exact (h g).trans (add_le_add_left le_self_add _)
  rwa [one_mul, show lazy ν (pure False) (fun _ => none) True = 0 from by rw [← mean_ind_true]; exact (mean_pure _ _).trans ind_false, add_zero, ← e, ← e, ← e] at this
/-- Code that reads hard cells alone leaves the table. -/
theorem law_hard {q : Prog Z V α} (h : Reads (¬ Soft ·) q) (T : Tab V) : lawWith (mix ν Soft g) q T = (fixed g q).map (·, T) := by
  induction q with
  | ret a => exact (PMF.pure_map (fun x => (x, T)) a).symm
  | draw l k ih => simp only [lawWith, fixed, PMF.map_bind]; exact congrArg _ (funext fun b => ih b (h b))
  | ask z k ih => simp only [lawWith, fixed, mix_hard h.1, PMF.pure_bind]; exact ih _ (h.2 _)
end Mix

/-! ## Cells of two types -/
/-- Code on the cells e z runs as on the cells z. -/
theorem coupled_via (e : Z → Z') (inj : Injective e) (c : (z : Z) → V' (e z) ≃ V z) (law : ∀ z, (ν' (e z)).map (c z) = ν z) (q : Prog Z V α) {K : Tab V'} {T : Tab V}
    (h : ∀ z, (K (e z)).map (c z) = T z) :
    Coupled (fun r r' => r.1 = r'.1 ∧ (∀ z, (r.2 (e z)).map (c z) = r'.2 z) ∧ ∀ y, (∀ z, y ≠ e z) → r.2 y = K y) 1 0
      (lawWith (ro ν') (q.via fun z => c z <$> call (e z)) K) (lawWith (ro ν) q T) := by
  induction q generalizing K T with
  | ret a => exact Coupled.pure ⟨rfl, h, fun _ _ => rfl⟩
  | draw l k ih => exact coupled_binds l fun b _ => ih b h
  | ask z k ih =>
    have e₁ : lawWith (ro ν') ((Prog.ask z k).via fun z => c z <$> call (e z)) K =
        (ro ν' (e z) K).bind fun r => lawWith (ro ν') ((k (c z r.1)).via fun z => c z <$> call (e z)) r.2 := rfl
    rw [e₁, lawWith]
    refine coupled_seq (Rel := fun r r' => c z r.1 = r'.1 ∧ (∀ y, (r.2 (e y)).map (c y) = r'.2 y) ∧ ∀ y, (∀ z, y ≠ e z) → r.2 y = K y) ?_ ?_
    · rcases d : K (e z) with _ | v
      · rw [ro_none _ d, ro_none _ ((h z).symm.trans (by rw [d]; rfl)), ← law, PMF.map_comp]
        refine coupled_maps _ fun v _ => ⟨rfl, fun y => ?_, fun y hy => update_of_ne (hy z) ..⟩
        by_cases a : y = z
        · subst a; simp
        · simp only [Function.comp, update_of_ne a, update_of_ne (inj.ne a), h]
      · rw [ro_some _ d, ro_some _ ((h z).symm.trans (by rw [d]; rfl))]
        exact Coupled.pure ⟨rfl, h, fun _ _ => rfl⟩
    · rintro ⟨v, K'⟩ ⟨_, T'⟩ ⟨rfl, a, b⟩
      exact (ih _ a).mono (fun r r' k => ⟨k.1, k.2.1, fun y hy => (k.2.2 y hy).trans (b y hy)⟩) le_rfl le_rfl
/-- New cells may be drawn ahead, all at once. -/
theorem fill_ahead {O W : Type} [Fintype O] [DecidableEq O] [Fintype W] [Fintype (O → W)] [AddCommGroup W] (F : (O → Option W) → ℝ≥0∞)
    (early : ∀ t o, t o = none → F t = mean (unif W) fun v => F (update t o (some v))) : F (fun _ => none) = mean (unif (O → W)) fun w => F fun o => some (w o) := by
  have H (s : Finset O) : F (fun _ => none) = mean (unif (O → W)) fun w => F fun o => if o ∈ s then some (w o) else none := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert o s ho ih =>
      have sh (v : W) : mean (unif (O → W)) (fun w => F fun y => if y ∈ insert o s then some (w y) else none) =
          mean (unif (O → W)) fun w => F (update (fun y => if y ∈ s then some (w y) else none) o (some (v + w o))) := by
        rw [← mean_unif_equiv (Equiv.addLeft (Pi.single o v))]
        refine congrArg _ (funext fun w => congrArg F (funext fun y => ?_))
        by_cases c : y = o
        · subst c; simp
        · simp [c]
      rw [ih, ← mean_const (unif W) (mean (unif (O → W)) fun w => F fun y => if y ∈ insert o s then some (w y) else none), funext sh, mean_comm]
      refine congrArg _ (funext fun w => ?_)
      rw [early _ o (if_neg ho)]
      exact (mean_unif_equiv (Equiv.addRight (w o)) fun v => F (update _ o (some v))).symm
  simpa using H Finset.univ

end LargeFew.Wire.Locks
