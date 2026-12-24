import RobustTables.Proof.Ahead.Plan
import RobustTables.Proof.Ahead.Expand

/-! # All oracles beside the hash, read from cells -/
noncomputable section
namespace RobustTables.Ahead
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open MoulinCores (Blur)
open MoulinCores.Wire.Locks (Reads lazy_congr)
namespace Flattening

section Kept
variable {Q Z α : Type} {R : Q → Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))
/-- The program with private oracles that start from the table `T`. -/
def kept (c : Prog (Q ⊕ Z) (Two R V) α) (T : Tab V) : Prog Q R α := Prod.fst <$> c.serve (keeps ν) T
theorem kept_draw {γ : Type} (l : PMF γ) (k : γ → Prog (Q ⊕ Z) (Two R V) α) (T) : kept ν (.draw l k) T = .draw l fun b => kept ν (k b) T := rfl
theorem kept_left (x : Q) (k : R x → Prog (Q ⊕ Z) (Two R V) α) (T) : kept ν (.ask (.inl x) k) T = .ask x fun v => kept ν (k v) T := rfl
theorem kept_some {z : Z} (k : V z → Prog (Q ⊕ Z) (Two R V) α) {T : Tab V} {v} (h : T z = some v) : kept ν (.ask (.inr z) k) T = kept ν (k v) T := by
  rw [kept, Prog.serve, keeps, h]; rfl
theorem kept_none {z : Z} (k : V z → Prog (Q ⊕ Z) (Two R V) α) {T : Tab V} (h : T z = none) :
    kept ν (.ask (.inr z) k) T = .draw (ν z) fun v => kept ν (k v) (update T z (some v)) := by
  rw [kept, Prog.serve, keeps, h]; rfl
end Kept

section Three
variable {Q Z₁ Z₂ Z₃ τ α : Type} {R : Q → Type} {V₁ : Z₁ → Type} {V₂ : Z₂ → Type} {V₃ : Z₃ → Type}
  (ν₁ : (z : Z₁) → PMF (V₁ z)) (ν₂ : (z : Z₂) → PMF (V₂ z)) (ν₃ : (z : Z₃) → PMF (V₃ z)) (h : (x : Q) → τ → PMF (R x × τ))
def laws : (z : (Z₁ ⊕ Z₂) ⊕ Z₃) → PMF (Two (Two V₁ V₂) V₃ z) | .inl (.inl z) => ν₁ z | .inl (.inr z) => ν₂ z | .inr z => ν₃ z
/-- The first family of calls is answered by draws from the host. -/
def absorb : (x : ((Q ⊕ Z₁) ⊕ Z₂) ⊕ Z₃) → τ → Prog ((Z₁ ⊕ Z₂) ⊕ Z₃) (Two (Two V₁ V₂) V₃) (Two (Two (Two R V₁) V₂) V₃ x × τ)
  | .inl (.inl (.inl x)), t => sample (h x t)
  | .inl (.inl (.inr z)), t => (·, t) <$> call (R := Two (Two V₁ V₂) V₃) (.inl (.inl z))
  | .inl (.inr z), t => (·, t) <$> call (R := Two (Two V₁ V₂) V₃) (.inl (.inr z))
  | .inr z, t => (·, t) <$> call (R := Two (Two V₁ V₂) V₃) (.inr z)
theorem three (c : Prog (((Q ⊕ Z₁) ⊕ Z₂) ⊕ Z₃) (Two (Two (Two R V₁) V₂) V₃) α) (t : τ) (T₁ : Tab V₁) (T₂ : Tab V₂) (T₃ : Tab V₃) :
    lawWith h (kept ν₁ (kept ν₂ (kept ν₃ c T₃) T₂) T₁) t = lazy (laws ν₁ ν₂ ν₃) (c.serve (absorb h) t) (join (join T₁ T₂) T₃) := by
  induction c generalizing t T₁ T₂ T₃ with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext fun b => ih b t T₁ T₂ T₃)
  | ask x k ih =>
    rcases x with ((x | z) | z) | z
    · exact congrArg (h x t).bind (funext fun r => ih r.1 r.2 T₁ T₂ T₃)
    · rw [kept_left, kept_left]
      show _ = lazy _ (.ask (.inl (.inl z)) fun v => (k v).serve (absorb h) t) _
      rcases e : T₁ z with _ | v
      · rw [kept_none _ _ e, lazy_ask_none _ (show join (join T₁ T₂) T₃ (.inl (.inl z)) = none from e)]
        exact congrArg (ν₁ z).bind (funext fun v => (ih v t _ T₂ T₃).trans (congrArg _ ((congrArg (join · T₃) (join_left ..)).trans (join_left ..))))
      · rw [kept_some _ _ e, lazy_ask_some _ (show join (join T₁ T₂) T₃ (.inl (.inl z)) = some v from e)]; exact ih v t T₁ T₂ T₃
    · rw [kept_left]
      show _ = lazy _ (.ask (.inl (.inr z)) fun v => (k v).serve (absorb h) t) _
      rcases e : T₂ z with _ | v
      · rw [kept_none _ _ e, lazy_ask_none _ (show join (join T₁ T₂) T₃ (.inl (.inr z)) = none from e)]
        exact congrArg (ν₂ z).bind (funext fun v => (ih v t T₁ _ T₃).trans (congrArg _ ((congrArg (join · T₃) (join_right ..)).trans (join_left ..))))
      · rw [kept_some _ _ e, lazy_ask_some _ (show join (join T₁ T₂) T₃ (.inl (.inr z)) = some v from e)]; exact ih v t T₁ T₂ T₃
    · show _ = lazy _ (.ask (.inr z) fun v => (k v).serve (absorb h) t) _
      rcases e : T₃ z with _ | v
      · rw [kept_none _ _ e, lazy_ask_none _ (show join (join T₁ T₂) T₃ (.inr z) = none from e)]
        exact congrArg (ν₃ z).bind (funext fun v => (ih v t T₁ T₂ _).trans (congrArg _ (join_right ..)))
      · rw [kept_some _ _ e, lazy_ask_some _ (show join (join T₁ T₂) T₃ (.inr z) = some v from e)]; exact ih v t T₁ T₂ T₃
end Three

section Every
variable {Z O β : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)}
theorem noDraw_bind {α : Type} {q : Prog Z V α} {f : α → Prog Z V β} (h : NoDraw q) (h' : ∀ a, NoDraw (f a)) : NoDraw (q >>= f) := by
  induction q with
  | ret a => exact h' a
  | draw l k ih => exact h.elim
  | ask x k ih => exact fun v => ih v (h v)
theorem noDraw_each {n : ℕ} {f : Fin n → Prog Z V β} (h : ∀ i, NoDraw (f i)) : NoDraw (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact noDraw_bind (h 0) fun _ => noDraw_bind (ih fun i => h i.succ) fun _ => trivial
theorem reads_each {A : Z → Prop} {n : ℕ} {f : Fin n → Prog Z V β} (h : ∀ i, Reads A (f i)) : Reads A (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => trivial
theorem noDraw_every [Fintype O] {f : O → Prog Z V β} (h : ∀ o, NoDraw (f o)) : NoDraw (every f) := noDraw_bind (noDraw_each fun _ => h _) fun _ => trivial
theorem reads_every [Fintype O] {A : Z → Prop} {f : O → Prog Z V β} (h : ∀ o, Reads A (f o)) : Reads A (every f) := (reads_each fun _ => h _).map _
theorem lazy_map {α : Type} (f : α → β) (q : Prog Z V α) (T : Tab V) : lazy ν (f <$> q) T = (lazy ν q T).map f := by
  rw [Blur.lazy_ro, Blur.lazy_ro, lawWith_map, PMF.map_comp, PMF.map_comp]; rfl
end Every

section Cells
variable {K I : Type} {Y : K → Type} {μ : (k : K) → PMF (Y k)}
/-- Reads of new cells of one kind are independent draws. -/
theorem lazy_each (k : K) {n : ℕ} (i : Fin n → I) (inj : Injective i) (T : Tab fun c : K × I => Y c.1) (h : ∀ j, T (k, i j) = none) :
    lazy (fun c : K × I => μ c.1) (each n fun j => call (R := fun c : K × I => Y c.1) (k, i j)) T = each n fun _ => μ k := by
  induction n generalizing T with
  | zero => rfl
  | succ n ih =>
    show lazy _ (.ask (k, i 0) fun v => each n (fun j => call (R := fun c : K × I => Y c.1) (k, i j.succ)) >>= fun w => pure (Fin.cons (α := fun _ => Y k) v w)) T = _
    rw [lazy_ask_none _ (h 0)]
    refine congrArg (μ k).bind (funext fun v => ?_)
    rw [bind_pure_comp, lazy_map, ih (fun j => i j.succ) (inj.comp (Fin.succ_injective n)) _ fun j => ?_]
    · rfl
    · exact (@update_of_ne _ _ (_) (k, i j.succ) (k, i 0) (fun e => Fin.succ_ne_zero j (inj (Prod.ext_iff.1 e).2)) _ T).trans (h _)
theorem lazy_every {O : Type} [Fintype O] (k : K) {_ : Fintype (Y k)} [Nonempty (Y k)] {_ : Fintype (O → Y k)}
    (u : μ k = unif (Y k)) (i : O → I) (inj : Injective i) :
    lazy (fun c : K × I => μ c.1) (every fun o => call (R := fun c : K × I => Y c.1) (k, i o)) (fun _ => none) = unif (O → Y k) := by
  rw [every, lazy_map, lazy_each k (fun j => i ((Fintype.equivFin O).symm j)) (inj.comp (Equiv.injective _)) _ fun _ => rfl, u, ← unif_pi]
  exact unif_map_equiv (Equiv.arrowCongr (Fintype.equivFin O).symm (.refl _))
end Cells

variable {p : Profile} {X : Firm p} (ν : Shares → PMF Pair)
/-- The code on cells for each oracle. -/
def reader (wired : Bool) : (z : (Table X.R ⊕ X.After) ⊕ X.Ahead) → Code X (Two (Two Table.Val After.Val) Firm.Ahead.Val z)
  | .inl (.inl z) => lowCell wired z
  | .inl (.inr z) => cell (.base (.inr z)) .unit
  | .inr (.inl z) => table z
  | .inr (.inr a) => allKeys a
/-- The oracle to which a cell belongs. -/
def owner : Cell X → Option ((Table X.R ⊕ X.After) ⊕ X.Ahead)
  | (.base z, .unit) => some (.inl z)
  | (_, .table z) => some (.inr (.inl z))
  | (_, .key a _) => some (.inr (.inr a))
  | (_, .wire a _) => some (.inl (.inl (.pads (.commit a))))
  | _ => none
theorem lazy_cell (k : Kind X) (i : Spot X) : lazy (fun c : Cell X => c.1.law ν) (cell k i) (fun _ => none) = k.law ν :=
  (lazy_ask_none _ rfl).trans (PMF.bind_pure _)
theorem reader_reads (wired : Bool) (z) : Reads (fun c => owner c = some z) (reader (X := X) wired z) := by
  rcases z with (z | z) | z | a
  · rcases z with z | ⟨a | l | v⟩ | n | n
    case pads.commit =>
      cases wired
      · exact ⟨rfl, fun _ => trivial⟩
      · exact reads_every (f := fun e => cell .pad (.wire a e)) fun _ => ⟨rfl, fun _ => trivial⟩
    all_goals exact ⟨rfl, fun _ => trivial⟩
  · exact ⟨rfl, fun _ => trivial⟩
  · cases z <;> exact ⟨rfl, fun _ => trivial⟩
  · exact reads_every (f := fun o => cell .key (.key a o)) fun _ => ⟨rfl, fun _ => trivial⟩
theorem reader_plain (wired : Bool) (z) : NoDraw (reader (X := X) wired z) := by
  rcases z with (z | z) | z | a
  · rcases z with z | ⟨a | l | v⟩ | n | n
    case pads.commit =>
      cases wired
      · exact fun _ => trivial
      · exact noDraw_every (f := fun e => cell .pad (.wire a e)) fun _ _ => trivial
    all_goals exact fun _ => trivial
  · exact fun _ => trivial
  · exact fun _ => trivial
  · exact noDraw_every (f := fun o => cell .key (.key a o)) fun _ _ => trivial
theorem reader_law (wired : Bool) (z) : lazy (fun c : Cell X => c.1.law ν) (reader wired z) (fun _ => none) =
    laws Table.law After.law (Firm.Ahead.law ν) z := by
  rcases z with (z | z) | z | a
  · rcases z with z | ⟨a | l | v⟩ | n | n
    case pads.commit =>
      cases wired
      · exact lazy_cell ν _ _
      · exact lazy_every (μ := Kind.law ν) .pad rfl (Spot.wire a) fun _ _ e => by injection e
    all_goals exact lazy_cell ν _ _
  · exact lazy_cell ν _ _
  · refine (lazy_map _ _ _).trans ?_
    rw [lazy_cell]
    cases z <;> exact PMF.map_id _
  · exact lazy_every (μ := Kind.law ν) .key rfl (Spot.key a) fun _ _ e => by injection e
theorem spread_eq {τ β : Type} (h : (x : Bytes) → τ → PMF (Out × τ)) (wired : Bool) (c : X.Whole β) (t : τ) :
    spread h wired c t = (c.serve (absorb h) t).via (reader wired) := by
  rw [via_serve, spread]
  congr 1
  funext x t
  rcases x with ((x | z) | z) | z | a
  · rfl
  all_goals simp only [absorb, via_map, via_call, reader]
end Flattening
open Flattening

theorem flat : Flat := fun p X ν τ β h wired c t => by
  rw [spread_eq, drawn, expand _ _ _ _ _ _ _ (reader wired) (fun z c => owner c = some z) _
    (fun _ _ _ a b => Option.some.inj (a.symm.trans b)) (reader_reads wired) (reader_plain wired) (reader_law ν wired)]
  refine (three Table.law After.law (Firm.Ahead.law ν) h c t _ _ _).trans (congrArg _ (funext fun z => ?_))
  rcases z with (z | z) | z <;> rfl

end RobustTables.Ahead
