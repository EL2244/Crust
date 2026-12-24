import Ogive.Proof.Three.BareInv
/-! # A Score reads each cell of a kit once, and has one law in both games -/
noncomputable section
namespace Ogive.Three.Proof.BareStep
open Classical Finset Function Common Common.Hop Three.Front
open scoped ENNReal
variable {Γ : Setting} {α β' γ : Type} {A : Mat} {g : Table Γ} {w : Written Γ}

section
variable {Z : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {sp : Z → Prop} {g : (z : Z) → V z} {p : Prog Z V α}
theorem once_only (h : Only (¬ sp ·) p) (S) : Once sp g p S (· = Hop.eval g p) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact h.elim
  | ask z k ih => simp only [Once, if_neg h.1]; exact ih _ (h.2 _)
theorem anew_only (h : Only (¬ sp ·) p) : anew ν sp g p = .pure (Hop.eval g p) := (anew_none (once_only h ∅)).trans (fixed_eval g h.noDraw)
end
theorem only_spared {p : Three.Code Γ α} (h : Only (fun z => False ∨ ¬ KitAt z) p) : Only (¬ KitCell ·) (low .late A w p) :=
  (spared_low (cmt := True) h).mono fun _ s => s.1.resolve_left id
theorem only_sparedPub {p : Three.Code Γ α} (h : Only (fun z => False ∨ ¬ KitAt z) p) : Only (¬ KitCell ·) (p.via (pub w)) :=
  only_viaPub (h.mono fun _ s => s.resolve_left id)
theorem low_kit {x : Keyed Γ} (h : KitAt (ky x)) : low .late A w (F x) = call (R := Cell.Ans) (.ora (ky x)) := by
  rw [low, F]; refine (Common.via_call ..).trans ?_
  cases x <;> first | exact h.elim | rfl
variable (A g w) in
/-- Code that writes nothing and reads special cells of S once. -/
def OnceC (p : C Γ α) (S : Set (Cell Γ)) (P : α → Prop) : Prop := Once KitCell g (under .late A w p) S fun y => y.2 = w ∧ P y.1
variable (A g w) in
def newC (p : C Γ α) : PMF (α × Written Γ) := anew (Cell.law true) KitCell g (under .late A w p)
namespace OnceC
variable {p : C Γ α} {f : α → C Γ β'} {S S' : Set (Cell Γ)} {P P' : α → Prop} {Q : β' → Prop}
theorem mono (h : OnceC A g w p S P) (s : S ⊆ S') (i : ∀ a, P a → P' a) : OnceC A g w p S' P' := Once.mono h s fun _ y => ⟨y.1, i _ y.2⟩
theorem bind (h : OnceC A g w p S P) (k : ∀ a, P a → OnceC A g w (f a) S' Q) (d : Disjoint S S') : OnceC A g w (p >>= f) (S ∪ S') Q := by
  unfold OnceC; rw [under_bind]; exact Once.bind h (fun y hy => hy.1 ▸ k _ hy.2) d
theorem after (h : OnceC A g w p ∅ P) (k : ∀ a, P a → OnceC A g w (f a) S Q) : OnceC A g w (p >>= f) S Q := (h.bind k (by simp)).mono (by simp) fun _ => id
theorem before (h : OnceC A g w p S P) (k : ∀ a, P a → OnceC A g w (f a) ∅ Q) : OnceC A g w (p >>= f) S Q := (h.bind k (by simp)).mono (by simp) fun _ => id
theorem pure' {a : α} (h : P a) : OnceC A g w (pure a) S P := ⟨rfl, h⟩
theorem map {j : α → β'} (h : OnceC A g w p S fun a => Q (j a)) : OnceC A g w (j <$> p) S Q := h.before fun _ => pure'
theorem sample' (q : PMF α) : OnceC A g w (sample q) S fun _ => True := fun _ => ⟨rfl, trivial⟩
theorem low' {q : Three.Code Γ α} (h : Once KitCell g (low .late A w q) S P) : OnceC A g w (run q) S P := by
  unfold OnceC; rw [under_run]; exact Once.map (h.mono subset_rfl fun _ y => ⟨rfl, y⟩)
theorem run' {q : Three.Code Γ α} (h : Only (fun z => False ∨ ¬ KitAt z) q) : OnceC A g w (run q) S (· = Hop.eval (seen .late A g w) q) :=
  low' ((once_only (only_spared h) S).mono subset_rfl fun _ y => y.trans (eval_low ..))
theorem open'' {q : Three.Code Γ α} (h : Only (fun z => False ∨ ¬ KitAt z) q) : OnceC A g w (open' q) S (· = Hop.eval (seenPub g w) q) := by
  unfold OnceC; rw [under_open]; exact Once.map ((once_only (only_sparedPub h) S).mono subset_rfl fun _ y => ⟨rfl, y.trans (eval_viaPub ..)⟩)
theorem cell' {z : Cell Γ} (h : KitCell z) : OnceC A g w (sec (.cell z)) {z} fun _ => True := by
  unfold OnceC; rw [under_sec]; exact Once.map ((Once.special h).mono subset_rfl fun _ _ => ⟨rfl, trivial⟩)
theorem kit {x : Keyed Γ} (h : KitAt (ky x)) : OnceC A g w (run (F x)) {.ora (ky x)} fun _ => True :=
  low' (by rw [low_kit h]; exact Once.special (z := Cell.ora (ky x)) h)
theorem each' {n : ℕ} {f : Fin n → C Γ α} {U : Fin n → Set (Cell Γ)} (h : ∀ i, OnceC A g w (f i) (U i) fun _ => True) (d : Pairwise (Disjoint on U)) :
    OnceC A g w (each n f) (⋃ i, U i) fun _ => True := by
  induction n with
  | zero => exact pure' trivial
  | succ n ih =>
    refine ((h 0).bind (fun _ _ => (ih (fun i => h i.succ) fun i j e => d (Fin.succ_injective _ |>.ne e)).before fun _ _ => pure' trivial) ?_).mono ?_ fun _ => id
    · exact Set.disjoint_iUnion_right.2 fun i => d (Fin.succ_ne_zero i).symm
    · exact Set.union_subset (Set.subset_iUnion U 0) (Set.iUnion_subset fun i => Set.subset_iUnion U i.succ)
/-- One cell for each entry of a list, where the cells differ. -/
theorem staged' [Zero α] {l : List γ} {x : Fin 64 → γ → C Γ α} (c : Fin 64 → γ → Cell Γ) (h : ∀ k y, OnceC A g w (x k y) {c k y} fun _ => True)
    (d : ∀ k k' y y', l[k.val]? = some y → l[k'.val]? = some y' → c k y = c k' y' → k = k') :
    OnceC A g w (stagedC l x) {z | ∃ k y, l[k.val]? = some y ∧ z = c k y} fun _ => True := by
  refine (each' (U := fun k => {z | ∃ y, l[k.val]? = some y ∧ z = c k y}) (fun k => ?_) fun k k' ne => ?_).mono (by simp [Set.subset_def]) fun _ => id
  · cases e : l[k.val]? with
    | none => exact pure' trivial
    | some y => exact (h k y).mono (by simp) fun _ => id
  · exact Set.disjoint_left.2 fun z ⟨y, a, b⟩ ⟨y', a', b'⟩ => ne (d k k' y y' a a' (b.symm.trans b'))
end OnceC
@[simp] theorem newC_pure (a : α) : newC A g w (pure a) = .pure (a, w) := rfl
@[simp] theorem newC_bind (p : C Γ α) (f : α → C Γ β') : newC A g w (p >>= f) = (newC A g w p).bind fun y => newC A g y.2 (f y.1) := by
  rw [newC, under_bind, anew_bind]; rfl
@[simp] theorem newC_map (f : α → β') (p : C Γ α) : newC A g w (f <$> p) = (newC A g w p).map fun y => (f y.1, y.2) := by rw [newC, under_map, anew_map]; rfl
theorem newC_low (p : Three.Code Γ α) : newC A g w (run p) = (anew (Cell.law true) KitCell g (low .late A w p)).map (·, w) := by rw [newC, under_run, anew_map]
theorem newC_run {p : Three.Code Γ α} (h : Only (fun z => False ∨ ¬ KitAt z) p) : newC A g w (run p) = .pure (Hop.eval (seen .late A g w) p, w) := by
  rw [newC_low, anew_only (only_spared h), eval_low, PMF.pure_map]
theorem newC_each {n : ℕ} {f : Fin n → C Γ α} {q : Fin n → PMF α} (h : ∀ i, newC A g w (f i) = (q i).map (·, w)) : newC A g w (each n f) = (each n q).map (·, w) := by
  induction n with
  | zero => simp only [each, newC_pure, Ladder.pmf_pure, PMF.pure_map]
  | succ n ih =>
    simp only [each, newC_bind, h, ih fun i => h i.succ, newC_pure, PMF.bind_map, Function.comp_def, Ladder.pmf_bind, Ladder.pmf_pure, PMF.map_bind, PMF.pure_map]
theorem run_staged [Zero α] (l : List γ) (x : Fin 64 → γ → Three.Code Γ α) : run (staged l x) = stagedC l fun k y => run (x k y) := by
  simp only [run, staged, stagedC, via_each]; congr 1; funext k; cases l[k.val]? <;> rfl
theorem newC_kit {x : Keyed Γ} (h : KitAt (ky x)) : newC A g w (run (F x)) = (x.law).map (·, w) := by
  rw [newC_low, low_kit h, anew_call, if_pos (show KitCell (.ora (ky x)) from h)]; rfl
theorem newC_num (d k) : newC A g w (sec (.cell (.num d k))) = Γ.D.kit.map (·, w) := by
  rw [newC, under_sec]; exact (anew_map _ _).trans (by rw [cell, anew_call, if_pos (show KitCell (.num d k : Cell Γ) from trivial)]; rfl)
end Ogive.Three.Proof.BareStep
