import Common.Hops.Main
import Common.Tools.Same
import Common.Tools.Calls
/-! # Private cells that one step reads first are draws -/
noncomputable section
namespace AllLive.Proof
open Classical Common Common.Hop Function
variable {Z Z' F I Q α β γ σ : Type} {V : Z → Type} {V' : Z' → Type} {R : Q → Type}

/-! ## Programs that agree where they can go -/
theorem bind_leaves {P : α → Prop} {p : Prog Z V α} (l : Leaves P p) {f f' : α → Prog Z V β} (e : ∀ a, P a → f a = f' a) :
    p >>= f = p >>= f' := by
  induction p with
  | ret a => exact e a l
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b (l b))
  | ask x k ih => exact congrArg (Prog.ask x) (funext fun r => ih r (l r))
theorem same_leaves {P : α → Prop} {p : Prog Z V α} (l : Leaves P p) {f f' : α → Prog Z V β}
    (e : ∀ a, P a → (f a).Same (f' a)) : (p >>= f).Same (p >>= f') := by
  induction p with
  | ret a => exact e a l
  | draw q k ih => exact Prog.Same.right (sample q) fun b => ih b (l b)
  | ask x k ih => exact Prog.Same.right (call x) fun r => ih r (l r)
/-- Routes that agree off the marked calls agree on a program that makes none. -/
theorem via_quiet {c : Q → Bool} {p : Prog Q R α} (h : p.Calls c 0) {r r' : (x : Q) → Prog Z V (R x)}
    (e : ∀ x, c x = false → r x = r' x) : p.via r = p.via r' := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b (h b))
  | ask x k ih =>
    have c0 : c x = false := by have := h.1; revert this; cases c x <;> simp
    exact congrArg₂ Prog.bind (e x c0) (funext fun y => ih y (by simpa using h.2 y))

/-! ## Cells and draws -/
/-- A call of the first family. -/
def pub (z : Z) : Prog (Z ⊕ Z') (Two V V') (V z) := call (Sum.inl z)
variable (ν' : (z : Z') → PMF (V' z))
theorem serve_pub (p : Prog Z V α) (T : Tab V') : (p.via pub).serve (keeps ν') T = (·, T) <$> p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
/-- On a table with no value in `S`, the program `p` acts as `q` and writes in `S` alone. -/
def Fresh (S : Set Z') (p : Prog (Z ⊕ Z') (Two V V') α) (q : Prog Z V α) : Prop :=
  ∀ T : Tab V', (∀ z ∈ S, T z = none) → ∀ (β : Type) (k : α × Tab V' → Prog Z V β) (k' : α → Prog Z V β),
    (∀ a T', (∀ z ∉ S, T' z = T z) → (k (a, T')).Same (k' a)) → (p.serve (keeps ν') T >>= k).Same (q >>= k')
variable {ν'}
namespace Fresh
variable {S S' : Set Z'} {p : Prog (Z ⊕ Z') (Two V V') α} {q q' : Prog Z V α}
theorem mono (h : Fresh ν' S p q) (s : S ⊆ S') : Fresh ν' S' p q :=
  fun T n β k k' e => h T (fun z m => n z (s m)) β k k' fun a T' t => e a T' fun z m => t z fun m' => m (s m')
theorem same (h : Fresh ν' S p q) (s : q.Same q') : Fresh ν' S p q' := fun T n β k k' e => (h T n β k k' e).trans (s.left _)
theorem left (q : Prog Z V α) : Fresh ν' S (q.via pub) q := fun T _ β k k' e => by
  rw [serve_pub, bind_map_left]; exact .right _ fun a => e a T fun _ _ => rfl
theorem pure' (a : α) : Fresh ν' S (pure a : Prog (Z ⊕ Z') (Two V V') α) (pure a) := left (pure a)
theorem sample' (l : PMF α) : Fresh ν' S (sample l : Prog (Z ⊕ Z') (Two V V') α) (sample l) := left (sample l)
theorem cell (z : Z') : Fresh ν' {z} (call (Sum.inr z) : Prog (Z ⊕ Z') (Two V V') _) (sample (ν' z)) := fun T n β k k' e => by
  rw [serve_call, keeps, n z rfl, bind_map_left]
  exact .right _ fun a => e a _ fun y m => update_of_ne m ..
theorem bind {f : α → Prog (Z ⊕ Z') (Two V V') β} {g : α → Prog Z V β} (h : Fresh ν' S p q) (h' : ∀ a, Fresh ν' S' (f a) (g a))
    (d : Disjoint S S') : Fresh ν' (S ∪ S') (p >>= f) (q >>= g) := fun T n γ k k' e => by
  rw [serve_seq, LawfulMonad.bind_assoc, LawfulMonad.bind_assoc]
  refine h T (fun z m => n z (.inl m)) γ _ _ fun a T' t => h' a T' (fun z m => ?_) γ k k' fun b T'' t' => e b T'' fun z m => ?_
  · rw [t z fun m' => Set.disjoint_left.1 d m' m, n z (.inr m)]
  · rw [t' z fun m' => m (.inr m'), t z fun m' => m (.inl m')]
/-- The first part reads no cell. -/
theorem after {f : α → Prog (Z ⊕ Z') (Two V V') β} {g : α → Prog Z V β} (h : Fresh ν' ∅ p q) (h' : ∀ a, Fresh ν' S (f a) (g a)) :
    Fresh ν' S (p >>= f) (q >>= g) := (h.bind h' (Set.empty_disjoint _)).mono (by simp)
/-- The second part reads no cell. -/
theorem before {f : α → Prog (Z ⊕ Z') (Two V V') β} {g : α → Prog Z V β} (h : Fresh ν' S p q) (h' : ∀ a, Fresh ν' ∅ (f a) (g a)) :
    Fresh ν' S (p >>= f) (q >>= g) := (h.bind h' (Set.disjoint_empty _)).mono (by simp)
theorem map (f : α → β) (h : Fresh ν' S p q) : Fresh ν' S (f <$> p) (f <$> q) := h.before fun _ => pure' _
theorem ite {c : Prop} {_ : Decidable c} {p' : Prog (Z ⊕ Z') (Two V V') α} (h : Fresh ν' S p q) (h' : Fresh ν' S p' q') :
    Fresh ν' S (if c then p else p') (if c then q else q') := by split_ifs <;> assumption
theorem each {n : ℕ} {f : Fin n → Prog (Z ⊕ Z') (Two V V') α} {g : Fin n → Prog Z V α} {U : Fin n → Set Z'}
    (h : ∀ i, Fresh ν' (U i) (f i) (g i)) (d : ∀ i j, i ≠ j → Disjoint (U i) (U j)) : Fresh ν' (⋃ i, U i) (each n f) (each n g) := by
  induction n with
  | zero => exact pure' _
  | succ n ih =>
    refine ((h 0).bind (fun _ => (ih (fun i => h i.succ) fun i j ne => d _ _ (by simpa using ne)).before fun _ => pure' _)
      (Set.disjoint_iUnion_right.2 fun i => d _ _ (Fin.succ_ne_zero i).symm)).mono ?_
    exact Set.union_subset (Set.subset_iUnion U 0) (Set.iUnion_subset fun i => Set.subset_iUnion U i.succ)
end Fresh

/-! ## A family of cells, drawn at once -/
section Table
variable (e : F → Z')
def toCells : (c : Z ⊕ F) → Prog (Z ⊕ Z') (Two V V') (Two V (fun f => V' (e f)) c)
  | .inl z => call (Sum.inl z) | .inr f => call (Sum.inr (e f))
def fill {U : F → Type} (g : (f : F) → U f) : (c : Z ⊕ F) → Prog Z V (Two V U c) | .inl z => call z | .inr f => pure (g f)
/-- Each entry of a draw from `μ` may be drawn again from its own distribution. -/
def Redrawn {U : F → Type} (μ : PMF ((f : F) → U f)) (ν : (f : F) → PMF (U f)) : Prop :=
  ∀ f, μ = (ν f).bind fun v => μ.map (update · f v)
theorem redrawn_unif {U : F → Type} [Fintype ((f : F) → U f)] [Nonempty ((f : F) → U f)] [∀ f, Fintype (U f)] [∀ f, Nonempty (U f)] :
    Redrawn (unif ((f : F) → U f)) fun f => unif (U f) := fun f => by
  have := Moment.unif_redraw (U := U) f PMF.pure
  rw [PMF.bind_pure, PMF.bind_comm] at this
  exact this.symm
theorem redrawn_one {U : Type} (ν : PMF U) : Redrawn (U := fun _ : Unit => U) (ν.map fun v _ => v) fun _ => ν := fun f => by
  refine congrArg ν.bind (funext fun v => ?_)
  refine .trans (PMF.map_const (ν.map fun v (_ : Unit) => v) _).symm ?_
  congr 1; funext g u; cases u; cases f; simp
variable {e}
theorem Fresh.table (he : Injective e) {μ : PMF ((f : F) → V' (e f))} (hμ : Redrawn μ fun f => ν' (e f))
    (p : Prog (Z ⊕ F) (Two V fun f => V' (e f)) α) :
    Fresh ν' (Set.range e) (p.via (toCells e)) (sample μ >>= fun g => p.via (fill g)) := fun T₀ n β k k' h => by
  have main (T : Tab V') (t : ∀ z ∉ Set.range e, T z = T₀ z) : ((p.via (toCells e)).serve (keeps ν') T >>= k).Same
      (sample μ >>= fun g => p.via (fill fun f => (T (e f)).getD (g f)) >>= k') := by
    induction p using Prog.induction_do generalizing T with
    | hp a => exact (h a T t).trans (Prog.Same.sample_const μ _).symm
    | hs γ l c ih =>
      simp only [Common.via_bind, Common.via_sample, serve_seq, serve_sample, bind_map_left, LawfulMonad.bind_assoc]
      exact (Prog.Same.right _ fun b => ih b T t).trans (.sample_swap _ _ _)
    | hc x c ih =>
      simp only [Common.via_bind, Common.via_call, serve_seq, LawfulMonad.bind_assoc]
      rcases x with z | f
      · simp only [toCells, fill, serve_call, keeps, bind_map_left]
        exact (Prog.Same.right _ fun b => ih b T t).trans (Prog.Same.sample_comm _ _ _).symm
      · simp only [toCells, fill, serve_call, keeps, pure_bind]
        cases o : T (e f) with
        | some v => exact ih v T t
        | none =>
          simp only [bind_map_left, Option.getD_none]
          rw [hμ f]
          refine .trans (.right _ fun v => ?_) (Prog.Same.sample_bind _ _ _).symm
          refine .trans ?_ (Prog.Same.sample_map _ _ _).symm
          refine (ih v _ fun z m => (update_of_ne (fun c => m ⟨f, c.symm⟩) ..).trans (t z m)).trans (.of_eq ?_)
          congr 1; funext g; rw [update_self]; congr 3; funext f'
          by_cases c : f' = f
          · subst c; simp [o]
          · rw [update_of_ne (he.ne c), update_of_ne c]
  have := main T₀ fun _ _ => rfl
  simp only [fun f => n (e f) ⟨f, rfl⟩, Option.getD_none] at this
  rw [LawfulMonad.bind_assoc]; exact this
end Table

/-! ## Games -/
variable (ν : (z : Z) → PMF (V z))
theorem lazy_aside (p : Prog (Z ⊕ Z') (Two V V') α) :
    lazy (laws ν ν') p (fun _ => none) = lazy ν (aside ν' p) fun _ => none := by
  rw [aside, moved]; congr 1 <;> funext z <;> cases z <;> rfl
theorem lazy_fresh {p : Prog (Z ⊕ Z') (Two V V') α} {q : Prog Z V α} {S} (h : Fresh ν' S p q) :
    lazy (laws ν ν') p (fun _ => none) = lazy ν q fun _ => none := by
  rw [lazy_aside]
  exact ((h _ (fun _ _ => rfl) _ (fun r => pure r.1) pure fun _ _ _ => .refl _).trans (.of_eq (bind_pure q))).lazy_eq ..
/-- A host that reads private cells in one step, which runs once, may draw their values. -/
theorem fresh_play (f : Prog Z V (I × σ)) {h : (x : Q) → σ → Prog (Z ⊕ Z') (Two V V') (R x × σ)} {h' : (x : Q) → σ → Prog Z V (R x × σ)}
    (l : α → σ → Prog Z V β) (done : σ → Prop)
    (step : ∀ x s, h x s = (h' x s).via pub ∧ (done s → Leaves (done ·.2) (h' x s)) ∨ ¬ done s ∧
      ∃ (γ : Type) (p : _) (q : Prog Z V γ) (post : γ → R x × σ), h x s = post <$> p ∧ h' x s = post <$> q ∧
        Fresh ν' Set.univ p q ∧ ∀ d, done (post d).2) (A : I → Prog Q R α) :
    lazy (laws ν ν') (play (f.via pub) h (fun a s => (l a s).via pub) A) (fun _ => none) = lazy ν (play f h' l A) fun _ => none := by
  have main (p : Prog Q R α) (s : σ) (T : Tab V') (t : ¬ done s → ∀ z, T z = none) :
      (Prod.fst <$> (p.serve h s >>= fun r => (l r.1 r.2).via pub).serve (keeps ν') T).Same (p.serve h' s >>= fun r => l r.1 r.2) := by
    induction p using Prog.induction_do generalizing s T with
    | hp a => exact .of_eq (by simp [serve_pub])
    | hs γ d c ih =>
      simp only [serve_seq, serve_sample, bind_map_left, LawfulMonad.bind_assoc, _root_.map_bind] at ih ⊢
      exact .right _ fun b => ih b s T t
    | hc x c ih =>
      simp only [serve_seq, serve_call, LawfulMonad.bind_assoc, _root_.map_bind] at ih ⊢
      rcases step x s with ⟨e, k⟩ | ⟨n, γ, p, q, post, e, e', fr, d⟩
      · rw [e, serve_pub, bind_map_left]
        by_cases b : done s
        · exact same_leaves (k b) fun r m => ih r.1 r.2 T fun n => (n m).elim
        · exact .right _ fun r => ih r.1 r.2 T fun _ => t b
      · rw [e, e', serve_map, bind_map_left, bind_map_left]
        exact fr T (fun z _ => t n z) _ _ _ fun a T' _ => ih _ _ T' fun m => (m (d a)).elim
  rw [lazy_aside]
  refine Prog.Same.lazy_eq ?_ ..
  rw [aside, play, play, serve_seq, serve_pub, bind_map_left, _root_.map_bind]
  exact .right _ fun y => main _ _ _ fun _ _ => rfl
end AllLive.Proof
