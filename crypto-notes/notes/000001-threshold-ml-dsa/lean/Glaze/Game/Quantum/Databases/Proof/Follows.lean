import Glaze.Game.Quantum.Databases.Statement
import Quantum.Extract.Proof.ExactFront
/-! # Two fronts: the compressed oracle as a host of the front's code

The vector, the set of cells read classically and the state of the outer host form the state of one host. Code of a front
runs under it, and each step of the adversary moves this state in the same way on both sides. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Glaze.Game.Quantum.Databases.Proof
open Classical Common Matrix Function _root_.Quantum _root_.Quantum.Extract
open scoped ENNReal
variable {P Q C T Y B α β β' γ σ : Type} {RP : P → Type} {R : Q → Type} {S : Regs}

/-- The outcome of an operation, by Born's rule. -/
def outcome [Fintype B] [Nonempty B] (op : B → Matrix S.Basis S.Basis ℂ) (φ : S.Basis → ℂ) : PMF B :=
  let e := (Fintype.equivFinOfCardEq (Nat.succ_pred_eq_of_pos (Fintype.card_pos (α := B))).symm).symm
  (born (fun i => op (e i)) φ).map e
theorem law_measuring [Fintype B] [Nonempty B] (host : (x : Q) → σ → PMF (R x × σ)) (op : B → Matrix S.Basis S.Basis ℂ)
    (k : B → Tree S Q R α) (φ s) : lawWith host ((measuring op k).shadow φ) s =
      (outcome op φ).bind fun b => lawWith host ((k b).shadow (op b *ᵥ φ)) s := by
  rw [outcome, PMF.bind_map]; rfl
variable [Fintype C] [LinearOrder C] [Fintype Y] [Inhabited Y] (mark : C → Y → T) (host : (x : Q) → σ → PMF (R x × σ))
/-- The vector, the cells read classically, and the state of the outer host. -/
abbrev Held (S : Regs) (C Y σ : Type) [Fintype C] [LinearOrder C] [Fintype Y] := ((regs S C Y).Basis → ℂ) × Finset C × σ
/-- The compressed oracle beside the outer host. -/
def inside : (x : Call C T Q) → Held S C Y σ → PMF (x.Reply Y R × Held S C Y σ)
  | .hash c, u => (outcome (look u.2.1 c) u.1).map fun v => (v.elim id id, look u.2.1 c v *ᵥ u.1, insert c u.2.1, u.2.2)
  | .extract τ, u => (outcome (fun v : Option C => onDB (part (first mark τ · = v))) u.1).map fun v =>
      (v, onDB (part (first mark τ · = v)) *ᵥ u.1, u.2)
  | .other x, u => (host x u.2.2).map fun r => (r.1, u.1, u.2.1, r.2)
/-- The law of the simulated game from a given state. -/
def played (t : Player S C T Y R α) (u : Held S C Y σ) : PMF (α × σ) := lawWith host ((compress mark t u.2.1).shadow u.1) u.2.2
theorem played_after (p : Code C T Y R γ) (k : γ → Player S C T Y R α) (u : Held S C Y σ) :
    played mark host (after p k) u = (lawWith (inside mark host) p u).bind fun r => played mark host (k r.1) r.2 := by
  induction p generalizing u with
  | ret b => exact (PMF.pure_bind (b, u) fun r => played mark host (k r.1) r.2).symm
  | draw p f ih => exact (congrArg p.bind (funext fun b => ih b u)).trans (PMF.bind_bind ..).symm
  | ask x f ih =>
    rw [lawWith, PMF.bind_bind]
    cases x with
    | hash c =>
      rw [inside, PMF.bind_map]
      exact (law_measuring host _ _ _ _).trans (congrArg _ (funext fun v => ih _ (_, _, _)))
    | extract τ =>
      rw [inside, PMF.bind_map]
      exact (law_measuring host _ _ _ _).trans (congrArg _ (funext fun v => ih v (onDB (part (first mark τ · = v)) *ᵥ u.1, u.2)))
    | other x =>
      rw [inside, PMF.bind_map]
      exact congrArg (host x u.2.2).bind (funext fun r => ih r.1 (u.1, u.2.1, r.2))
theorem played_act (m op) (u : Held S C Y σ) : ∃ μ : PMF (Fin (m + 1) × Held S C Y σ), ∀ (α : Type) (k : _ → Player S C T Y R α),
    played mark host (.act m op k) u = μ.bind fun r => played mark host (k r.1) r.2 :=
  ⟨(born (S := regs S C Y) (fun i => onOwn (op i)) u.1).map fun i => (i, onOwn (op i) *ᵥ u.1, u.2), fun _ _ => by
    rw [PMF.bind_map]; rfl⟩
theorem played_layer (l f) (u : Held S C Y σ) : ∃ μ : PMF (Held S C Y σ), ∀ (α : Type) (k : Player S C T Y R α),
    played mark host (.layer l f k) u = μ.bind (played mark host k) :=
  ⟨(lawWith host (every (S := regs S C Y) fun x => rest (f x)) u.2.2).map fun r =>
      (shift (S := regs S C Y) l r.1 (query u.2.1 l f *ᵥ u.1), u.2.1, r.2), fun _ k => by
    rw [PMF.bind_map]
    exact (PMF.bind_const _ _).trans (lawWith_bind _ _ _)⟩
/-- From a state that the front never leaves, each result meets `E`. -/
theorem played_surely {F : Front RP α C T Y R β} {Inv : F.σ → Prop} {E : β → Prop}
    (h : ∀ s, Inv s → (∀ x, Surely (Inv ·.2) (F.host x s)) ∧ ∀ r, Surely E (F.last r s)) (t : Tree S P RP α) {s} (hs : Inv s) (u) :
    ∀ r ∈ (played mark host (t.serve F.host F.last s) u).support, E r.1 := by
  induction t generalizing s u with
  | ret a =>
    intro r hr
    rw [Tree.serve, played_after] at hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
    exact (h s hs).2 a _ _ u y hy
  | draw p k ih => intro r hr; obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b hs u r hr
  | ask x k ih =>
    intro r hr
    rw [Tree.serve, played_after] at hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ih _ ((h s hs).1 x _ _ u y hy) _ r hr
  | act m op k ih =>
    intro r hr
    obtain ⟨μ, e⟩ := played_act mark host m op u
    rw [Tree.serve, e] at hr
    obtain ⟨y, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ih _ hs _ r hr
  | layer l f k ih =>
    intro r hr
    obtain ⟨μ, e⟩ := played_layer mark host l (fun x => Prod.fst <$> (f x).serve F.host s) u
    rw [Tree.serve, e] at hr
    obtain ⟨y, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ih hs _ r hr
variable {F : Front RP α C T Y R β} {F' : Front RP α C T Y R β'} {a : P → Bool} {o : Q → Bool} {k : ℕ}
/-- On states where each oracle call has one routine, a routine of the adversary has one served form. -/
theorem served_eq (hF : F.Answers a o k) (hF' : F'.Answers a o k) {s s'}
    (e : ∀ x, a x → Prod.fst <$> F.host x s = Prod.fst <$> F'.host x s') {f : Prog P RP γ} {j} (hf : Law.Plain a f j) :
    ∃ g, f.serve F.host s = (·, s) <$> g ∧ f.serve F'.host s' = (·, s') <$> g := by
  induction f generalizing j with
  | ret v => exact ⟨.ret v, rfl, rfl⟩
  | draw p n => exact hf.elim
  | ask x n ih =>
    obtain ⟨g, -, e₁⟩ := hF x s hf.1
    obtain ⟨g', -, e₂⟩ := hF' x s' hf.1
    have := e x hf.1
    rw [e₁, e₂, Functor.map_map, Functor.map_map] at this
    obtain rfl : g = g' := (id_map g).symm.trans (this.trans (id_map g'))
    choose w h₁ h₂ using fun r => ih r (hf.2.2 r)
    refine ⟨g.bind w, ?_, ?_⟩
    · rw [Prog.serve, e₁, Law.map_bind, Law.map_eq, Law.bind_assoc]; exact congrArg _ (funext h₁)
    · rw [Prog.serve, e₂, Law.map_bind, Law.map_eq, Law.bind_assoc]; exact congrArg _ (funext h₂)
theorem follows_run {δ : ℝ≥0∞} {E : β → Prop} {E' : β' → Prop} {Rel : F.σ → F'.σ → Prop} {Lost : F.σ → Prop} {Won : F'.σ → Prop}
    (hF : F.Answers a o k) (hF' : F'.Answers a o k)
    (same : ∀ x s s', a x → Rel s s' → Prod.fst <$> F.host x s = Prod.fst <$> F'.host x s')
    (link : ∀ x s s', ¬ a x → Rel s s' →
      Linked (fun r r' => Lost r.2 ∨ Won r'.2) (fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2) δ (F.host x s) (F'.host x s'))
    (last : ∀ r s s', Rel s s' → Linked (fun b b' => E b → E' b') (fun _ _ => False) δ (F.last r s) (F'.last r s'))
    (lost : ∀ s, Lost s → (∀ x, Surely (Lost ·.2) (F.host x s)) ∧ ∀ r, Surely (¬ E ·) (F.last r s))
    (won : ∀ s', Won s' → (∀ x, Surely (Won ·.2) (F'.host x s')) ∧ ∀ r, Surely E' (F'.last r s'))
    (t : Tree S P RP α) {q d h N : ℕ} (c : t.Caps a (Law.Plain a · 1) q d h) (hN : Law.Calls (!a ·) t.skel N) {s s'} (rel : Rel s s') (u) :
    Common.mean (played mark host (t.serve F.host F.last s) u) (fun r => ind (E r.1)) ≤
      Common.mean (played mark host (t.serve F'.host F'.last s') u) (fun r => ind (E' r.1)) + (N + 1) * δ := by
  induction t generalizing q d h N s s' u with
  | ret b =>
    simp only [Tree.serve, played_after, Common.mean_bind]
    have := last b s s' rel _ (inside mark host) u (fun r => ind (E r.1)) (fun r => ind (E' r.1)) (fun _ => ind_le_one _)
      fun r r' e => ind_mono (e.resolve_right fun x => x.1)
    rw [one_mul] at this
    simp only [played, compress, Tree.shadow, lawWith, Common.mean_pure]
    exact this.trans (add_le_add le_rfl (le_mul_of_one_le_left' le_add_self))
  | draw p n ih =>
    refine ((Common.mean_bind p _ _).trans_le ?_).trans (add_le_add (Common.mean_bind p _ _).ge le_rfl)
    rw [← mean_add_const]
    exact Common.mean_mono _ fun b hb => ih b (c b hb) (hN b hb) rel u
  | ask x n ih =>
    simp only [Tree.serve, played_after, Common.mean_bind]
    by_cases e : a x
    · obtain ⟨g, e₁, e₂⟩ := served_eq hF hF' (fun y hy => same y s s' hy rel) (f := call x) (j := 1) ⟨e, one_pos, fun _ => trivial⟩
      rw [serve_call] at e₁ e₂
      rw [e₁, e₂, mean_lawWith_map, mean_lawWith_map, ← mean_add_const]
      exact Common.mean_mono _ fun r _ => ih r.1 (c.2 _) (by simpa [e] using hN.2 r.1) rel r.2
    · obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by have := hN.1; simp [e] at this; omega⟩
      have := link x s s' e rel _ (inside mark host) u
        (fun r => Common.mean (played mark host ((n r.1.1).serve F.host F.last r.1.2) r.2) (fun r => ind (E r.1)) - (N + 1) * δ)
        (fun r => Common.mean (played mark host ((n r.1.1).serve F'.host F'.last r.1.2) r.2) fun r => ind (E' r.1))
        (fun _ => tsub_le_self.trans (mean_ind_le_one _ _)) fun r r' x => by
          rcases x with (x | x) | ⟨⟨x₁, x₂⟩, x₃⟩
          · rw [(mean_ind_eq_zero _ _).2 (played_surely mark host lost _ x _)]; simp
          · exact tsub_le_self.trans ((mean_ind_le_one _ _).trans
              (le_mean _ fun y hy => (ind_pos (played_surely mark host won _ x _ y hy)).ge))
          · rw [← x₁, ← x₃]
            exact tsub_le_iff_right.2 (ih _ (c.2 _) (by simpa [e] using hN.2 r.1.1) x₂ _)
      refine (Common.mean_mono _ fun r _ => le_tsub_add (a := (N + 1) * δ)).trans ?_
      rw [mean_add_const]
      refine (add_le_add this le_rfl).trans (le_of_eq ?_)
      push_cast; ring
  | act m op n ih =>
    obtain ⟨μ, e⟩ := played_act mark host m op u
    simp only [Tree.serve, e, Common.mean_bind]
    rw [← mean_add_const]
    exact Common.mean_mono _ fun r _ => ih r.1 (c.2 _) (hN _ (PMF.mem_support_uniformOfFintype _)) rel r.2
  | layer l f n ih =>
    have e' : (fun x => Prod.fst <$> (f x).serve F'.host s') = fun x => Prod.fst <$> (f x).serve F.host s := funext fun x => by
      obtain ⟨g, e₁, e₂⟩ := served_eq hF hF' (fun y hy => same y s s' hy rel) (c.1 x)
      rw [e₁, e₂, Functor.map_map, Functor.map_map]
    obtain ⟨μ, e⟩ := played_layer mark host l (fun x => Prod.fst <$> (f x).serve F.host s) u
    simp only [Tree.serve, e', e, Common.mean_bind]
    rw [← mean_add_const]
    exact Common.mean_mono _ fun r _ => ih c.2.2.2 hN rel r
theorem follows_holds : Follows := by
  intro P Q C T Y α β β' σ RP R _ _ _ _ mark F F' A a o k q d h N δ host s E E' Rel Lost Won c hN hF hF' _ hδ rel same link last lost won
  have := follows_run mark host hF hF' same link last lost won (A.tree ()) (c.2 ()) hN rel (empty A.start, ∅, s)
  rw [mean_ind, mean_ind] at this
  refine (toReal_le_add ?_ (ENNReal.mul_ne_top (by simp) hδ) this).trans_eq ?_
  · rw [← mean_ind]; exact mean_ind_ne_top _ _
  · rw [ENNReal.toReal_mul, ENNReal.toReal_add (by simp) (by simp)]; simp; rfl
end Glaze.Game.Quantum.Databases.Proof
