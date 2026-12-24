import RobustTables.Proof.Batches.Over.Basic
import MoulinTables.Proof.Engine.Kernel
import Common.KeyOnly.Proof.Whole

/-! # Random oracles that are nested, renamed or set first -/
noncomputable section
namespace RobustTables.Batch.Over.Norm
open Common Common.KeyOnly Common.Prog Function Classical
open MoulinCores (Blur)
open scoped ENNReal
variable {Z Z' Q Q' α β σ I : Type} {V : Z → Type} {V' : Z' → Type} {R : Q → Type} {R' : Q' → Type}

/-! ## Private oracles -/
/-- The laws of two families. -/
def two (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z)) : (z : Z ⊕ Z') → PMF (Two V V' z) | .inl z => ν z | .inr z => ν' z
/-- Two tables as one. -/
def join (T : Tab V) (T' : Tab V') : Tab (Two V V') | .inl z => T z | .inr z => T' z
theorem off {z y : Z} (h : y ≠ z) (T : Tab V) (v) : @update _ _ (fun _ _ => propDecidable _) T z v y = T y := update_of_ne h _ _
variable (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z))
theorem ro_left (z : Z) (T : Tab V) (T' : Tab V') : ro (two ν ν') (.inl z) (join T T') = (ro ν z T).map fun r => (r.1, join r.2 T') := by
  rcases h : T z with _ | v
  · rw [ro_none _ h, ro_none (two ν ν') (z := .inl z) h, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun v => Prod.ext rfl (funext fun y => ?_))
    rcases y with y | y
    · by_cases e : y = z
      · subst e; simp only [comp, join, update_self]
      · simp only [comp, join, update_of_ne e]; exact off (V := Two V V') (z := Sum.inl z) (y := Sum.inl y) (Sum.inl_injective.ne e) _ _
    · exact off (V := Two V V') (z := Sum.inl z) (y := Sum.inr y) Sum.inr_ne_inl _ _
  · rw [ro_some _ h, ro_some (two ν ν') (z := .inl z) h, PMF.pure_map]
theorem ro_right (z : Z') (T : Tab V) (T' : Tab V') : ro (two ν ν') (.inr z) (join T T') = (ro ν' z T').map fun r => (r.1, join T r.2) := by
  rcases h : T' z with _ | v
  · rw [ro_none _ h, ro_none (two ν ν') (z := .inr z) h, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun v => Prod.ext rfl (funext fun y => ?_))
    rcases y with y | y
    · exact off (V := Two V V') (z := Sum.inr z) (y := Sum.inl y) Sum.inl_ne_inr _ _
    · by_cases e : y = z
      · subst e; simp only [comp, join, update_self]
      · simp only [comp, join, update_of_ne e]; exact off (V := Two V V') (z := Sum.inr z) (y := Sum.inr y) (Sum.inr_injective.ne e) _ _
  · rw [ro_some _ h, ro_some (two ν ν') (z := .inr z) h, PMF.pure_map]
theorem join_none : join (V := V) (V' := V') (fun _ => none) (fun _ => none) = fun _ => none := funext fun z => by cases z <;> rfl
theorem lawWith_lift (x : Prog Z V α) (T : Tab V) (T' : Tab V') :
    lawWith (ro (two ν ν')) (lift x) (join T T') = (lawWith (ro ν) x T).map fun r => (r.1, join r.2 T') := by
  rw [lift, lawWith_via]
  exact (lawWith_abs (fun T => join T T') (fun z T => by rw [lawWith_call, ro_left]) x T).symm
/-- A private oracle beside a random oracle is one random oracle. -/
theorem lazy_aside (c : Prog (Z ⊕ Z') (Two V V') α) : lazy ν (aside ν' c) (fun _ => none) = lazy (two ν ν') c fun _ => none := by
  have a := lawWith_abs (h := Common.under (ro ν) (keeps ν')) (h' := ro (two ν ν')) (fun s : Tab V' × Tab V => join s.2 s.1) (fun z s => by
    obtain ⟨T', T⟩ := s
    rcases z with z | z
    · rw [ro_left]
      simp only [Common.under, keeps, lawWith_map, lawWith_call, PMF.map_comp]; rfl
    · rw [ro_right]
      rcases h : T' z with _ | v
      · rw [ro_none ν' h]
        simp only [Common.under, keeps, h, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
      · rw [ro_some ν' h]
        simp only [Common.under, keeps, h, lawWith_pure, PMF.pure_map]) c (fun _ => none, fun _ => none)
  rw [join_none] at a
  refine ext_mean fun φ => ?_
  rw [Blur.lazy_ro, Blur.lazy_ro, ← a, aside, mean_map, mean_map, mean_map, mean_lawWith_map, mean_lawWith_serve]
theorem serve_lift (x : Prog Z V α) (T : Tab V') : (lift x).serve (keeps ν') T = (·, T) <$> x := by
  rw [lift, serve_via]
  conv_rhs => rw [← via_self x, ← serve_still]
  congr 1
theorem aside_bind (c : Prog (Z ⊕ Z') (Two V V') α) (k : α → Prog Z V β) : aside ν' c >>= k = aside ν' (c >>= fun a => lift (k a)) := by
  simp only [aside, serve_seq, serve_lift, bind_map_left, _root_.map_bind, Functor.map_map, id_map']
theorem aside_map (f : α → β) (c : Prog (Z ⊕ Z') (Two V V') α) : f <$> aside ν' c = aside ν' (f <$> c) := by
  simp only [aside, serve_map, Functor.map_map]
/-- A host for the first family, with the second family handed on. -/
def plus (k : (x : Q) → σ → Prog Z V (R x × σ)) : (x : Q ⊕ Z') → σ → Prog (Z ⊕ Z') (Two V V') (Two R V' x × σ)
  | .inl x, s => lift (k x s)
  | .inr z, s => (·, s) <$> own z
theorem serve_keeps (k : (x : Q) → σ → Prog Z V (R x × σ)) (c : Prog (Q ⊕ Z') (Two R V') α) (s : σ) (T : Tab V') :
    (c.serve (plus k) s).serve (keeps ν') T = (fun r => ((r.1.1, r.2), r.1.2)) <$> (c.serve (keeps ν') T).serve k s := by
  induction c using Prog.induction_do generalizing s T with
  | hp a => rfl
  | hs γ l f ih => simp only [serve_seq, serve_sample, bind_map_left, _root_.map_bind, ih]
  | hc x f ih =>
    rcases x with x | z
    · simp only [serve_seq, serve_call, plus, keeps, serve_lift, serve_map, bind_map_left, _root_.map_bind, ih]
    · simp only [serve_seq, serve_call, plus, own, serve_map, bind_map_left, _root_.map_bind, ih, keeps]
      rcases T z with _ | v
      · simp only [serve_map, serve_sample, bind_map_left, Functor.map_map]
      · simp only [serve_pure, pure_bind]
theorem serve_aside (k : (x : Q) → σ → Prog Z V (R x × σ)) (c : Prog (Q ⊕ Z') (Two R V') α) (s : σ) :
    (aside ν' c).serve k s = aside ν' (c.serve (plus k) s) := by
  simp only [aside, serve_keeps, serve_map, Functor.map_map]

/-! ## Renamed cells, and cells that are set first -/
/-- A call is answered from the table, or else under its new name. -/
def route (e : Z → Z') (d : (z : Z) → V' (e z) → V z) (T : Tab V) (z : Z) : Prog Z' V' (V z) := (T z).elim (d z <$> call (e z)) pure
theorem lazy_route {e : Z → Z'} (inj : Injective e) {d : (z : Z) → V' (e z) → V z} (law : ∀ z, ν z = (ν' (e z)).map (d z)) (T : Tab V) (x : Prog Z V α) :
    lazy ν x T = lazy ν' (x.via (route e d T)) fun _ => none := by
  have a := lawWith_abs (h := fun z U => lawWith (ro ν') (route e d T z) U) (h' := ro ν)
    (fun (U : Tab V') z => (T z).or ((U (e z)).map (d z))) (fun z U => by
      rcases h : T z with _ | v
      · simp only [route, h, Option.elim_none, lawWith_map, lawWith_call]
        rcases h' : U (e z) with _ | w
        · rw [ro_none ν' h', ro_none ν (by simp [h, h']), law, PMF.map_comp, PMF.map_comp, PMF.map_comp]
          refine congrArg (PMF.map · _) (funext fun w => Prod.ext rfl (funext fun y => ?_))
          by_cases q : y = z
          · subst q; simp [h]
          · simp only [comp, update_of_ne q, update_of_ne (inj.ne q)]
        · rw [ro_some ν' h', ro_some ν (v := d z w) (by simp [h, h']), PMF.pure_map, PMF.pure_map]
      · simp only [route, h, Option.elim_some, lawWith_pure, PMF.pure_map]
        rw [ro_some ν (v := v) (by simp [h])]) x fun _ => none
  simp only [Option.map_none, Option.or_none] at a
  rw [Blur.lazy_ro, Blur.lazy_ro, lawWith_via, ← a, PMF.map_comp]; rfl
theorem fixed_route (e : Z → Z') (d : (z : Z) → V' (e z) → V z) (T : Tab V) (G : (z : Z') → V' z) (x : Prog Z V α) :
    fixed G (x.via (route e d T)) = fixed (fun z => (T z).getD (d z (G (e z)))) x :=
  fixed_via G _ _ (fun z => by rw [route]; cases T z <;> rfl) x
section Preset
variable (cell : I → Z) (d : (i : I) → β → V (cell i))
/-- The table with the values at the listed cells. -/
def laid (l : List I) (ρ : I → β) (T : Tab V) : Tab V := l.foldr (fun i T => update T (cell i) (some (d i (ρ i)))) T
variable {cell}
theorem laid_off {l : List I} (ρ : I → β) (T : Tab V) {z : Z} (h : ∀ i ∈ l, z ≠ cell i) : laid cell d l ρ T z = T z := by
  induction l with
  | nil => rfl
  | cons a l ih => exact (update_of_ne (h a List.mem_cons_self) _ _).trans (ih fun i m => h i (List.mem_cons_of_mem _ m))
theorem laid_at (inj : Injective cell) {l : List I} (ρ : I → β) (T : Tab V) {i : I} (h : i ∈ l) : laid cell d l ρ T (cell i) = some (d i (ρ i)) := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    by_cases e : i = a
    · subst e; exact update_self (cell i) _ _
    · exact (update_of_ne (inj.ne e) _ _).trans (ih ((List.mem_cons.1 h).resolve_left e))
theorem laid_update {l : List I} {a : I} (h : a ∉ l) (ρ : I → β) (b : β) (T : Tab V) : laid cell d l (update ρ a b) T = laid cell d l ρ T := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    have e : c ≠ a := fun e => h (e ▸ List.mem_cons_self)
    show update (laid cell d l (update ρ a b) T) _ (some (d c (update ρ a b c))) = update (laid cell d l ρ T) _ _
    rw [ih fun m => h (List.mem_cons_of_mem _ m), update_of_ne e]
theorem lazy_laid [Fintype I] [Fintype β] [Nonempty β] (inj : Injective cell) (law : ∀ i, ν (cell i) = (unif β).map (d i)) (x : Prog Z V α) (T : Tab V)
    (new : ∀ i, T (cell i) = none) {l : List I} (nd : l.Nodup) : lazy ν x T = (unif (I → β)).bind fun ρ => lazy ν x (laid cell d l ρ T) := by
  induction l with
  | nil => exact (PMF.bind_const _ _).symm
  | cons a l ih =>
    letI := plain
    obtain ⟨na, nd⟩ := List.nodup_cons.1 nd
    rw [ih nd]
    conv_rhs => rw [← MoulinTables.Run.Kernel.unif_update a, PMF.bind_bind]
    refine congrArg _ (funext fun ρ => ?_)
    have e : laid cell d l ρ T (cell a) = none := (laid_off d ρ T fun i m q => na ((inj q : a = i).symm ▸ m)).trans (new a)
    rw [← Blur.touch (cell a) x (laid cell d l ρ T), ro_none ν e, law, PMF.bind_map, PMF.bind_map, PMF.bind_map]
    refine congrArg _ (funext fun b => ?_)
    show _ = lazy ν x (update (laid cell d l (update ρ a b) T) _ (some (d a (update ρ a b a))))
    rw [laid_update d na, update_self]; rfl
end Preset

/-- Two games on different families compare as they do under fixed functions of a common family. -/
theorem compare {Z₁ Z₂ A₁ A₂ : Type} {V₁ : Z₁ → Type} {V₂ : Z₂ → Type} [∀ z, Countable (V z)] {ν₁ : (z : Z₁) → PMF (V₁ z)} {ν₂ : (z : Z₂) → PMF (V₂ z)}
    {e₁ : Z₁ → Z} (i₁ : Injective e₁) {d₁ : (z : Z₁) → V (e₁ z) → V₁ z} (l₁ : ∀ z, ν₁ z = (ν (e₁ z)).map (d₁ z))
    {e₂ : Z₂ → Z} (i₂ : Injective e₂) {d₂ : (z : Z₂) → V (e₂ z) → V₂ z} (l₂ : ∀ z, ν₂ z = (ν (e₂ z)).map (d₂ z))
    {x₁ : Prog Z₁ V₁ Prop} {x₂ : Prog Z₂ V₂ Prop} {μ₁ : PMF A₁} {μ₂ : PMF A₂} {T₁ : A₁ → Tab V₁} {T₂ : A₂ → Tab V₂}
    (h₁ : lazy ν₁ x₁ (fun _ => none) = μ₁.bind fun a => lazy ν₁ x₁ (T₁ a)) (h₂ : lazy ν₂ x₂ (fun _ => none) = μ₂.bind fun a => lazy ν₂ x₂ (T₂ a))
    (h : ∀ G : (z : Z) → V z, mean μ₁ (fun a => fixed (fun z => (T₁ a z).getD (d₁ z (G (e₁ z)))) x₁ True) ≤
      mean μ₂ fun a => fixed (fun z => (T₂ a z).getD (d₂ z (G (e₂ z)))) x₂ True) :
    lazy ν₁ x₁ (fun _ => none) True ≤ lazy ν₂ x₂ (fun _ => none) True := by
  have z (G : (z : Z) → V z) : fixed G (pure False : Prog Z V Prop) True = 0 := PMF.pure_apply_of_ne _ _ (by simp)
  have z' : lazy ν (pure False : Prog Z V Prop) (fun _ => none) True = 0 := PMF.pure_apply_of_ne _ _ (by simp)
  have := Whole.lift ν (sample μ₁ >>= fun a => x₁.via (route e₁ d₁ (T₁ a))) (sample μ₂ >>= fun a => x₂.via (route e₂ d₂ (T₂ a))) (pure False) (pure False)
    1 0 fun G => by
      simp only [z, add_zero, one_mul, fixed_bind, fixed_sample, fixed_route, ← mean_ind_true, mean_bind] at h ⊢
      exact h G
  simp only [z', add_zero, one_mul] at this
  rw [h₁, h₂]
  simp only [lazy_route ν₁ ν i₁ l₁, lazy_route ν₂ ν i₂ l₂]
  exact this

end RobustTables.Batch.Over.Norm
