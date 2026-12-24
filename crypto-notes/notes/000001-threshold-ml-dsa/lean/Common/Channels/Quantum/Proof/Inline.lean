import Common.Channels.Quantum.Proof.Kinds
/-! # A world's game over a box, as the parties' code over the world with the box's cells drawn as read

`g1` turns the chance of a box below a layer `chanLayer` into the chance of `aroundCap` under one host of the channels,
`inlineCore`, which runs the world's answers, then the box, and draws the box's cells as they are read. The joins between
worlds then compare such hosts alone. -/
noncomputable section
namespace Common.Channels.Quantum
open Classical Finset Function Common.Threshold Suite
open scoped ENNReal

section Lazy
variable {Z α : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))
/-- Cells drawn as they are read, as a host of draws. -/
def lazyHost (z : Z) (T : Tab V) : Draws (V z × Tab V) :=
  match T z with
  | some v => pure (v, T)
  | none => (fun v => (v, update T z (some v))) <$> sample (ν z)
/-- The answers of random oracles drawn as they are read, on tables. -/
def lazyAns (z : Z) (T : Tab V) : PMF (V z × Tab V) :=
  match T z with
  | some v => .pure (v, T)
  | none => (ν z).map fun v => (v, update T z (some v))
theorem random_answer : (Env.random ν).answer = lazyAns ν := rfl
theorem lawWith_lazyHost (p : Prog Z V α) (T : Tab V) :
    lawWith (fun x (_ : Unit) => x.elim) (p.serve (lazyHost ν) T) () = (lawWith (lazyAns ν) p T).map fun r => (r, ()) := by
  induction p generalizing T with
  | ret a => simp only [Prog.serve, lawWith, PMF.pure_map]
  | draw p k ih =>
    show p.bind (fun b => lawWith _ ((k b).serve (lazyHost ν) T) ()) = (p.bind fun b => lawWith _ (k b) T).map _
    rw [PMF.map_bind]
    exact congrArg p.bind (funext fun b => ih b T)
  | ask z k ih =>
    show lawWith _ ((lazyHost ν z T).bind fun r => (k r.1).serve (lazyHost ν) r.2) () =
      ((lazyAns ν z T).bind fun r => lawWith _ (k r.1) r.2).map _
    rw [lawWith_bind, PMF.map_bind]
    cases e : T z with
    | some v =>
      have h1 : lazyHost ν z T = pure (v, T) := by simp only [lazyHost, e]
      have h2 : lazyAns ν z T = PMF.pure (v, T) := by simp only [lazyAns, e]
      rw [h1, h2, PMF.pure_bind]
      exact (PMF.pure_bind _ _).trans (ih v T)
    | none =>
      have h1 : lazyHost ν z T = .draw (ν z) fun v => .ret (v, update T z (some v)) := by simp only [lazyHost, e]; rfl
      have h2 : lazyAns ν z T = (ν z).map fun v => (v, update T z (some v)) := by simp only [lazyAns, e]
      rw [h1, h2, PMF.bind_map]
      show ((ν z).bind fun v => PMF.pure ((v, update T z (some v)), ())).bind _ = _
      rw [PMF.bind_bind]
      refine congrArg (ν z).bind (funext fun v => ?_)
      rw [PMF.pure_bind]
      exact ih v _
theorem law_lazyHost (p : Prog Z V α) (T : Tab V) :
    Draws.law (p.serve (lazyHost ν) T) = lawWith (lazyAns ν) p T := by
  rw [Draws.law, lawWith_lazyHost, PMF.map_comp]
  exact PMF.map_id _
theorem lazy_eq_lawAns (p : Prog Z V α) (T : Tab V) : lazy ν p T = (lawWith (lazyAns ν) p T).map Prod.fst :=
  lazy_eq_lawWith ν p T
/-- A host that carries an untouched part of the state. -/
theorem lawWith_frame {Q σ τ' : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (p : Prog Q R α) (c : τ') (s : σ) :
    lawWith (fun x (u : τ' × σ) => (h x u.2).map fun r => (r.1, u.1, r.2)) p (c, s) =
      (lawWith h p s).map fun r => (r.1, c, r.2) := by
  induction p generalizing s with
  | ret a => simp [lawWith, PMF.pure_map]
  | draw p k ih => simp only [lawWith, PMF.map_bind, ih]
  | ask x k ih => simp only [lawWith, PMF.map_bind, PMF.bind_map, Function.comp_def, ih]
theorem mean_lazy_true (p : Prog Z V Bool) (T : Tab V) :
    lazy ν p T true = mean (lawWith (lazyAns ν) p T) fun r => ind (r.1 = true) := by
  rw [lazy_eq_lawAns, PMF.map_apply, mean]
  refine tsum_congr fun r => ?_
  by_cases e : r.1 = true <;> simp [ind, e, eq_comm]
end Lazy

variable {τ : Types} [LinearOrder τ.Id] {O α β : Type} {RO : O → Type} {ρ : Rounds τ.Id} {Γ : Suite ρ}
  {Q : Type} {R : Q → Type} {κ : Type}
/-- A box below the game: its cells and their laws, a state, and its answers. -/
structure Box (Q : Type) (R : Q → Type) where
  (Z : Type) (V : Z → Type) (ν : (z : Z) → PMF (V z)) (β : Type) (b₀ : β) (host : (q : Q) → β → Prog Z V (R q × β))
/-- The parties' code over a world and its box, with the box's cells drawn as they are read. -/
def inlineCore (m : Meets Γ Q R κ) (B : Box Q R) (bad : τ.Id → Prop) (x : Core Γ) (u : WSt Γ κ × B.β × Tab B.V) :
    Draws (x.Ans × WSt Γ κ × B.β × Tab B.V) :=
  (fun r => (r.1.1.1, r.1.1.2, r.1.2, r.2)) <$> (((coreW m bad x u.1).serve B.host u.2.1).serve (lazyHost B.ν) u.2.2)

section Keeps
variable {Z Z' σ : Type} {V : Z → Type} {V' : Z' → Type} (ν' : (z : Z') → PMF (V' z))
theorem lawWith_keeps_inr (h : (x : Z) → σ → PMF (V x × σ)) (o : Z') (T : Tab V') (s : σ) :
    lawWith h (keeps ν' (.inr o) T) s = (lazyAns ν' o T).map fun r => (r, s) := by
  simp only [keeps, lazyAns]
  cases e : T o with
  | some v => simp [lawWith, PMF.pure_map]
  | none =>
    show lawWith h (.draw (ν' o) fun v => .ret (v, update T o (some v))) s = _
    simp only [lawWith, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
theorem lawWith_keeps_inl (h : (x : Z) → σ → PMF (V x × σ)) (q : Z) (T : Tab V') (s : σ) :
    lawWith h (keeps ν' (.inl q) T) s = (h q s).map fun r => ((r.1, T), r.2) := by
  simp only [keeps]
  erw [lawWith_map, lawWith_call]
theorem law_map_draws {γ δ : Type} (f : γ → δ) (p : Draws γ) : Draws.law (f <$> p) = (Draws.law p).map f := by
  simp only [Draws.law]
  erw [lawWith_map, PMF.map_comp, PMF.map_comp]
  rfl
end Keeps

section Steps
variable (m : Meets Γ Q R κ) (B : Box Q R) (ν : (x : O) → PMF (RO x)) (bad : τ.Id → Prop)
/-- The box's answers with its cells drawn as read. -/
def H1 : (q : Q) → B.β × Tab B.V → PMF (R q × B.β × Tab B.V) := under (lazyAns B.ν) B.host
/-- The same beside the protocol's oracles. -/
def H2 : (c : Q ⊕ O) → Tab RO × B.β × Tab B.V → PMF (Two R RO c × Tab RO × B.β × Tab B.V) := under (H1 B) (keeps ν)
theorem law_inlineCore (x : Core Γ) (w : WSt Γ κ) (b : B.β) (tB : Tab B.V) :
    (inlineCore m B bad x (w, b, tB)).law = (lawWith (H1 B) (coreW m bad x w) (b, tB)).map fun r => (r.1.1, r.1.2, r.2.1, r.2.2) := by
  rw [inlineCore, law_map_draws, law_lazyHost, lawWith_serve, PMF.map_comp]
  rfl
theorem inner_step (y : O ⊕ Core Γ) (w : WSt Γ κ) (tO : Tab RO) (b : B.β) (tB : Tab B.V) :
    (under (H2 B ν) (inner m bad) y (w, tO, b, tB)).map (fun r => (r.1, r.2.2.1, r.2.1, r.2.2.2.1, r.2.2.2.2)) =
      beside (Env.random ν) (inlineCore m B bad) y (tO, w, b, tB) := by
  rcases y with o | x
  · simp only [under, inner, beside]
    erw [lawWith_call_seq]
    simp only [H2, under, lawWith_keeps_inr, PMF.map_comp, PMF.bind_map, Function.comp_def]
    rw [lawWith_keeps_inr, PMF.bind_map]
    show PMF.map _ (PMF.map (fun x : RO o × Tab RO => ((x.1, w), x.2, b, tB)) (lazyAns ν o tO)) = _
    rw [PMF.map_comp]
    rfl
  · simp only [under, inner, beside, law_inlineCore]
    rw [lawWith_via]
    have e : (fun (q : Q) (t : Tab RO × B.β × Tab B.V) => lawWith (H2 B ν) (.ask (.inl q) .ret : Prog (Q ⊕ O) (Two R RO) (R q)) t) =
        fun q t => (H1 B q t.2).map fun r => (r.1, t.1, r.2) := by
      funext q t
      simp only [lawWith, H2, under, lawWith_keeps_inl, PMF.map_comp, Function.comp_def]
      erw [PMF.bind_pure]
      rw [lawWith_keeps_inl, PMF.map_comp]
      rfl
    rw [e, lawWith_frame, PMF.map_comp, PMF.map_comp, PMF.map_comp]
    rfl
variable {P : Protocol τ O RO ρ} (M : Model P.onBoard) (C : Finset τ.Id) (cap : ℕ)
theorem chan_step (x : Move (Real P Γ)) (g : Outer P) (w : WSt Γ κ) (c : ℕ) (tO : Tab RO) (b : B.β) (tB : Tab B.V) :
    (under (H2 B ν) (chanHost m M C cap) x ((g, w, c), tO, b, tB)).map
      (fun r => (r.1, (r.2.1.1, r.2.1.2.2), r.2.2.1, r.2.1.2.1, r.2.2.2.1, r.2.2.2.2)) =
    under (beside (Env.random ν) (inlineCore m B (· ∈ C))) (outerCap P M (· ∈ C) cap) x ((g, c), tO, w, b, tB) := by
  have key := lawWith_abs (h := under (H2 B ν) (inner m (· ∈ C))) (h' := beside (Env.random ν) (inlineCore m B (· ∈ C)))
    (fun (u : WSt Γ κ × Tab RO × B.β × Tab B.V) => (u.2.1, u.1, u.2.2)) (fun y u => by
      obtain ⟨w, tO, b, tB⟩ := u; exact inner_step m B ν (· ∈ C) y w tO b tB) (outerCap P M (· ∈ C) cap x (g, c)) (w, tO, b, tB)
  have key' : (lawWith (under (H2 B ν) (inner m (· ∈ C))) (outerCap P M (· ∈ C) cap x (g, c)) (w, tO, b, tB)).map
      (fun r => (r.1, r.2.2.1, r.2.1, r.2.2.2.1, r.2.2.2.2)) =
      lawWith (beside (Env.random ν) (inlineCore m B (· ∈ C))) (outerCap P M (· ∈ C) cap x (g, c)) (tO, w, b, tB) := key
  show ((lawWith (H2 B ν) (chanHost m M C cap x (g, w, c)) (tO, b, tB)).map _).map _ =
    (lawWith (beside (Env.random ν) (inlineCore m B (· ∈ C))) (outerCap P M (· ∈ C) cap x (g, c)) (tO, w, b, tB)).map _
  rw [← key', chanHost, lawWith_map, lawWith_serve]
  simp only [PMF.map_comp]
  refine Eq.trans ?_ (PMF.map_comp _ _ _).symm
  rfl
theorem law_privO {γ : Type} (p : Prog O RO γ) (tO : Tab RO) (u : B.β × Tab B.V) :
    lawWith (H2 B ν) (privO p) (tO, u) = (lawWith (lazyAns ν) p tO).map fun r => (r.1, r.2, u) := by
  induction p generalizing tO with
  | ret a => exact (PMF.pure_map (fun r : γ × Tab RO => (r.1, r.2, u)) (a, tO)).symm
  | draw p k ih => exact (congrArg p.bind (funext fun b => ih b tO)).trans (PMF.map_bind ..).symm
  | ask o k ih =>
    show (H2 B ν (.inr o) (tO, u)).bind (fun r => lawWith (H2 B ν) (privO (k r.1)) r.2) =
      ((lazyAns ν o tO).bind fun r => lawWith (lazyAns ν) (k r.1) r.2).map _
    rw [H2, under, lawWith_keeps_inr, PMF.map_comp, PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun r => ih r.1 r.2)
theorem law_lift {γ σ : Type} (h : (x : Core Γ) → σ → Draws (x.Ans × σ)) (p : Prog O RO γ) (tO : Tab RO) (u : σ) :
    lawWith (beside (Env.random ν) h) (lift p) (tO, u) = (lawWith (lazyAns ν) p tO).map fun r => (r.1, r.2, u) := by
  induction p generalizing tO with
  | ret a => exact (PMF.pure_map (fun r : γ × Tab RO => (r.1, r.2, u)) (a, tO)).symm
  | draw p k ih => exact (congrArg p.bind (funext fun b => ih b tO)).trans (PMF.map_bind ..).symm
  | ask o k ih =>
    show ((lazyAns ν o tO).map fun r => (r.1, r.2, u)).bind (fun r => lawWith (beside (Env.random ν) h) (lift (k r.1)) r.2) =
      ((lazyAns ν o tO).bind fun r => lawWith (lazyAns ν) (k r.1) r.2).map _
    erw [PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun r => ih r.1 r.2)
/-- **A box below the layer is one host of the channels.** -/
theorem g1 (win : LogGoal P α) (k₀ : κ) (A : Adversary (Real P Γ) α) :
    lazy B.ν (((chanLayer m M C win ν k₀ cap).run A ()).serve B.host B.b₀ >>= fun r => pure r.1) (fun _ => none) true =
      chance (Env.random ν) (inlineCore m B (· ∈ C)) (WSt.init k₀, B.b₀, fun _ => none) (aroundCap M C win cap A) := by
  have run (w : Start P Γ) (g : Outer P) (tO : Tab RO) := lawWith_abs (h := under (H2 B ν) (chanHost m M C cap))
    (h' := under (beside (Env.random ν) (inlineCore m B (· ∈ C))) (outerCap P M (· ∈ C) cap))
    (fun u => ((u.1.1, u.1.2.2), u.2.1, u.1.2.1, u.2.2.1, u.2.2.2))
    (fun x u => chan_step m B ν M C cap x u.1.1 u.1.2.1 u.1.2.2 u.2.1 u.2.2.1 u.2.2.2) (A w)
    ((g, WSt.init k₀, 0), tO, B.b₀, fun _ => none)
  rw [mean_lazy_true, mean_lawWith_seq, mean_lawWith_serve]
  simp only [mean_lawWith_pure]
  rw [Layer.run, aside, mean_lawWith_map, mean_lawWith_serve]
  change mean (lawWith (H2 B ν) (_ <$> privO P.setup >>= _) _) _ =
    mean (PMF.pure _) fun e => mean (lawWith _ (lift P.setup >>= _) (e, _)) _
  erw [mean_pure, mean_lawWith_seq, mean_lawWith_map, law_privO, mean_map, mean_lawWith_seq, law_lift, mean_map]
  refine congrArg _ (funext fun s => ?_)
  erw [mean_lawWith_seq, mean_lawWith_serve, mean_lawWith_seq, mean_lawWith_serve, ← run, mean_map]
  refine congrArg _ (funext fun r => ?_)
  erw [mean_lawWith_map, law_privO, mean_map, law_lift, mean_map]
  refine congrArg _ (funext fun v => ?_)
  simp
end Steps
end Common.Channels.Quantum
