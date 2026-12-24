import HelpedWhiteout.Proof.Base
import Common.Hops.Main
/-! # Two programs at fixed tables, and the steps of the sessions under two codes -/
noncomputable section
namespace HelpedWhiteout.Sessions.Veil
open Common Common.Hop Classical Function
open scoped ENNReal
variable {I Q Q' Z Z' α β α' β' σ σ' τ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V' : Z' → Type}

/-- Each test of the left result is at most a test of the right result that dominates it along `Rel`. -/
def Twin (g : (z : Z) → V z) (g' : (z : Z') → V' z) (p : Prog Z V α) (p' : Prog Z' V' β) (Rel : α → β → Prop) : Prop :=
  ∀ F F' : _ → ℝ≥0∞, (∀ a b, Rel a b → F a ≤ F' b) → avg (fixed g p) F ≤ avg (fixed g' p') F'
namespace Twin
variable {g : (z : Z) → V z} {g' : (z : Z') → V' z} {p : Prog Z V α} {p' : Prog Z' V' β} {Rel Rel' : α → β → Prop}
theorem mono (h : Twin g g' p p' Rel) (i : ∀ a b, Rel a b → Rel' a b) : Twin g g' p p' Rel' :=
  fun F F' d => h F F' fun a b r => d a b (i a b r)
theorem pure {a : α} {b : β} (h : Rel a b) : Twin g g' (pure a) (pure b) Rel := fun F F' d => by
  rw [fixed_pure, fixed_pure, avg_pure, avg_pure]; exact d a b h
theorem bind {q : Prog Z V α'} {q' : Prog Z' V' β'} {f : α' → Prog Z V α} {f' : β' → Prog Z' V' β} {Mid : α' → β' → Prop}
    (h : Twin g g' q q' Mid) (h' : ∀ a b, Mid a b → Twin g g' (f a) (f' b) Rel) : Twin g g' (q >>= f) (q' >>= f') Rel := fun F F' d => by
  rw [fixed_bind, fixed_bind, avg_bind, avg_bind]; exact h _ _ fun a b m => h' a b m F F' d
theorem map {q : Prog Z V α'} {q' : Prog Z' V' β'} {f : α' → α} {f' : β' → β} (h : Twin g g' q q' fun a b => Rel (f a) (f' b)) :
    Twin g g' (f <$> q) (f' <$> q') Rel := h.bind fun _ _ r => .pure r
theorem mapL {q : Prog Z V α'} {f : α' → α} (h : Twin g g' q p' fun a b => Rel (f a) b) : Twin g g' (f <$> q) p' Rel := by
  simpa using h.map (f' := id)
theorem mapR {q' : Prog Z' V' β'} {f' : β' → β} (h : Twin g g' p q' fun a b => Rel a (f' b)) : Twin g g' p (f' <$> q') Rel := by
  simpa using h.map (f := id)
theorem draw (l : PMF α') {k : α' → Prog Z V α} {k' : α' → Prog Z' V' β} (h : ∀ a, Twin g g' (k a) (k' a) Rel) :
    Twin g g' (.draw l k) (.draw l k') Rel := fun F F' d =>
  (avg_bind ..).trans_le ((avg_le_avg fun a _ => h a F F' d).trans_eq (avg_bind ..).symm)
theorem eval (n : NoDraw p) (n' : NoDraw p') (h : Rel (eval g p) (eval g' p')) : Twin g g' p p' Rel := fun F F' d => by
  rw [fixed_eval g n, fixed_eval g' n', avg_pure, avg_pure]; exact d _ _ h
theorem verdict {p : Prog Z V Bool} {p' : Prog Z' V' Bool} (h : Twin g g' p p' fun a b => a → b) : fixed g p true ≤ fixed g' p' true := by
  rw [← avg_true, ← avg_true]
  exact h _ _ fun a b i => by revert i; cases a <;> cases b <;> simp [indB]
end Twin

theorem fixed_read (e : Z → Z') (m : (z : Z) → V' (e z) → V z) (g : (z : Z') → V' z) (p : Prog Z V α) :
    fixed g (p.via fun z => m z <$> call (e z)) = fixed (fun z => m z (g (e z))) p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext ih)
  | ask z k ih => exact ih _
/-- A simulation at each fixed table, where the left game reads the right game's oracles through a one-to-one map. -/
theorem on_le_read [∀ z, Countable (V' z)] {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)} (e : Z → Z')
    (m : (z : Z) → V' (e z) → V z) (inj : Injective e) (law : ∀ z, (ν' (e z)).map (m z) = ν z)
    {f : Prog Z V (I × σ)} {h : (x : Q) → σ → Prog Z V (R x × σ)} {l : α → σ → Prog Z V Bool}
    {f' : Prog Z' V' (I × τ)} {h' : (x : Q) → τ → Prog Z' V' (R x × τ)} {l' : α → τ → Prog Z' V' Bool} (Rel : σ → τ → Prop)
    (first : ∀ g, Twin (fun z => m z (g (e z))) g f f' fun a b => a.1 = b.1 ∧ Rel a.2 b.2)
    (step : ∀ g x s t, Rel s t → Twin (fun z => m z (g (e z))) g (h x s) (h' x t) fun a b => a.1 = b.1 ∧ Rel a.2 b.2)
    (last : ∀ g a s t, Rel s t → Twin (fun z => m z (g (e z))) g (l a s) (l' a t) fun a b => a → b) (A : I → Prog Q R α) :
    (Game.on ν f h l).chance A ≤ (Game.on ν' f' h' l').chance A := by
  rw [← on_via _ (fun p => tables.1 _ _ _ _ _ ν ν' e m p inj law)]
  refine on_le ν' (fun _ => Rel) (fun g F F' d => ?_) (fun g x s t F F' r d => ?_) (fun g a s t r => ?_) A <;> rw [fixed_read]
  · exact first g F F' fun a b r => by rw [show b = (a.1, b.2) from Prod.ext r.1.symm rfl]; exact d _ _ _ r.2
  · exact step g x s t r F F' fun a b r => by rw [show b = (a.1, b.2) from Prod.ext r.1.symm rfl]; exact d _ _ _ r.2
  · exact (last g a s t r).verdict

/-! ## The test of the openings in two monads -/
section Monads
variable {M M' : Type → Type 1} [Monad M] [LawfulMonad M] [Monad M'] [LawfulMonad M'] (S : ∀ {α : Type}, M α → M' α → Prop)
  (ret : ∀ {α : Type} (a : α), S (pure a) (pure a))
  (seq : ∀ {α β : Type} {p : M α} {p' : M' α} {f : α → M β} {f' : α → M' β},
    S p p' → (∀ a, S (f a) (f' a)) → S (p >>= f) (p' >>= f'))
include ret seq
omit [LawfulMonad M] [LawfulMonad M'] in
theorem rel_each {n : ℕ} {f : Fin n → M α} {f' : Fin n → M' α} (h : ∀ i, S (f i) (f' i)) : S (each n f) (each n f') := by
  induction n with
  | zero => exact ret _
  | succ n ih => exact seq (h 0) fun _ => seq (ih fun i => h i.succ) fun _ => ret _
theorem rel_challenged {G : Setting} (A : Mat) {hash : Bytes → M Out} {hash' : Bytes → M' Out} {com com'} (h : ∀ y, S (hash y) (hash' y))
    (c : ∀ x o, S (com x o) (com' x o)) (J : Finset (Party G)) (rq sd) : S (challenged A hash com J rq sd) (challenged A hash' com' J rq sd) := by
  refine seq (rel_each S ret seq fun j => ?_) fun got => ?_
  · split_ifs; exacts [c .., ret _]
  · split_ifs
    · rw [map_eq_pure_bind, map_eq_pure_bind]
      exact seq (seq (h _) fun _ => seq (h _) fun _ => ret _) fun _ => ret _
    · exact ret _
end Monads

variable {G : Setting}
/-! ## A code over a host -/
def turn (r : (α × σ) × τ) : α × σ × τ := (r.1.1, r.1.2, r.2)
/-- The code with its calls answered by the host `E`. -/
def atop (c : Code G σ R) (E : (x : Q) → τ → Prog Q' R' (R x × τ)) : Code G (σ × τ) R' where
  h y s := Prod.fst <$> (c.h y s.1).serve E s.2
  com x sd s := Prod.fst <$> (c.com x sd s.1).serve E s.2
  lend j β k s := turn <$> (c.lend j β k s.1).serve E s.2
  commit x s := turn <$> (c.commit x s.1).serve E s.2
  bind L i β rq sent s := turn <$> (c.bind L i β rq sent s.1).serve E s.2
  answer i β rq sd s := turn <$> (c.answer i β rq sd s.1).serve E s.2
theorem serve_step (c : Code G σ R) (E : (x : Q) → τ → Prog Q' R' (R x × τ)) (L : Log G) (s : σ) (t : τ)
    (h : ∀ y, ∃ p, (c.h y s).serve E t = (·, t) <$> p) (com : ∀ x sd, ∃ p, (c.com x sd s).serve E t = (·, t) <$> p) (x : Call G) :
    (step c x (L, s)).serve E t = (fun r => ((r.1, r.2.1, r.2.2.1), r.2.2.2)) <$> step (atop c E) x (L, s, t) := by
  cases x with
  | h y => obtain ⟨p, e⟩ := h y; simp only [step, atop, serve_map, e, Functor.map_map]
  | com x sd => obtain ⟨p, e⟩ := com x sd; simp only [step, atop, serve_map, e, Functor.map_map]
  | lend j β k =>
    simp only [step]; split_ifs
    · simp only [atop, serve_map, StateT.run, Functor.map_map, turn]
    · rfl
  | commit i β k =>
    simp only [step]; split_ifs
    · simp only [atop, serve_map, StateT.run, Functor.map_map, turn]
    · rfl
  | bind i β rq =>
    simp only [step]; rcases L.token (rq.rid, rq.k, i) with _ | u
    · rfl
    simp only [Option.elim]; split_ifs
    · simp only [atop, serve_map, StateT.run, Functor.map_map, turn]
    · rfl
  | answer i β k sd =>
    simp only [step]; rcases L.token (β.rid, k, i) with _ | u
    · rfl
    simp only [Option.elim]; rcases u.bound with _ | rq
    · rfl
    dsimp only; split_ifs
    · simp only [atop, serve_map, StateT.run, Functor.map_map, turn]
    · rfl

/-! ## Two codes -/
abbrev Tokens (G : Setting) := Label G → Option (Token G)
/-- A relation between the states of two codes, which reads the tokens, is kept by a step if it is kept by the parts. -/
theorem step_twin {c : Code G σ R} {c' : Code G σ' R'} {g : (z : Q) → R z} {g' : (z : Q') → R' z} (Rel : Tokens G → σ → σ' → Prop)
    {L : Log G} {s : σ} {t : σ'} (r : Rel L.token s t) (h : ∀ y, Twin g g' (c.h y s) (c'.h y t) Eq)
    (com : ∀ x sd, Twin g g' (c.com x sd s) (c'.com x sd t) Eq)
    (lend : ∀ j β k, Twin g g' (c.lend j β k s) (c'.lend j β k t) fun a b => a.1 = b.1 ∧ Rel L.token a.2 b.2)
    (commit : ∀ x, L.token x = none → Twin g g' (c.commit x s) (c'.commit x t) fun a b =>
      a.1 = b.1 ∧ Rel (update L.token x (some ⟨a.1, none, false⟩)) a.2 b.2)
    (bind : ∀ i β rq u, L.token (rq.rid, rq.k, i) = some u → u.bound = none →
      Twin g g' (c.bind L i β rq u.sent s) (c'.bind L i β rq u.sent t) fun a b =>
        a.1 = b.1 ∧ Rel (update L.token (rq.rid, rq.k, i) (some { u with bound := rq })) a.2 b.2)
    (answer : ∀ i β k rq sd u, L.token (β.rid, k, i) = some u → u.bound = some rq →
      Twin g g' (c.answer i β rq sd s) (c'.answer i β rq sd t) fun a b =>
        a.1 = b.1 ∧ Rel (update L.token (β.rid, k, i) (some { u with spent := true })) a.2 b.2) (x : Call G) :
    Twin g g' (step c x (L, s)) (step c' x (L, t)) fun a b => a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ Rel a.2.1.token a.2.2 b.2.2 := by
  cases x with
  | h y => exact .map ((h y).mono fun a b e => ⟨e, rfl, r⟩)
  | com x sd => exact .map ((com x sd).mono fun a b e => ⟨e, rfl, r⟩)
  | lend j β k =>
    simp only [step]; split_ifs
    · exact .map ((lend j β k).mono fun a b e => ⟨congrArg _ e.1, rfl, e.2⟩)
    · exact .pure ⟨rfl, rfl, r⟩
  | commit i β k =>
    simp only [step]; split_ifs with q
    · exact .map ((commit _ q.2.2).mono fun a b e => ⟨congrArg _ e.1, by rw [e.1], e.2⟩)
    · exact .pure ⟨rfl, rfl, r⟩
  | bind i β rq =>
    simp only [step]; rcases e₀ : L.token (rq.rid, rq.k, i) with _ | u
    · exact .pure ⟨rfl, rfl, r⟩
    simp only [Option.elim]; split_ifs with q
    · exact .map ((bind i β rq u e₀ q.2.2.1).mono fun a b e => ⟨congrArg _ e.1, rfl, e.2⟩)
    · exact .pure ⟨rfl, rfl, r⟩
  | answer i β k sd =>
    simp only [step]; rcases e₀ : L.token (β.rid, k, i) with _ | u
    · exact .pure ⟨rfl, rfl, r⟩
    simp only [Option.elim]; rcases e₁ : u.bound with _ | rq
    · exact .pure ⟨rfl, rfl, r⟩
    dsimp only; split_ifs
    · exact .map ((answer i β k rq sd u e₀ e₁).mono fun a b e => ⟨congrArg _ e.1, by rw [e.1], e₁ ▸ e.2⟩)
    · exact .pure ⟨rfl, rfl, r⟩
end HelpedWhiteout.Sessions.Veil
