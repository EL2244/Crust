import Glaze.Game.Quantum.Databases.Proof.Follows
import Glaze.Game.Proof.Pool.Flat
import Quantum.Extract.Main
/-! # Two fronts over two hosts, step by step

A simulation relates code on the left to code on the right. Both meet the same database, and each has a host of its own for the other calls.
The relation on results carries the error that is left to pay. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Glaze.Game.Quantum.Pool.Sides
open Classical Common Matrix Function _root_.Quantum _root_.Quantum.Extract
open Databases.Proof (played played_after inside outcome)
open scoped ENNReal
variable {P Q Q' Q₀ C T Y α α' β β' γ σ τ τ' : Type} {RP : P → Type} {R : Q → Type} {R' : Q' → Type} {R₀ : Q₀ → Type}

/-- What answers queries and extractions. -/
structure Store (C T Y : Type) where
  (δ : Type) (hash : C → δ → PMF (Y × δ)) (find : T → δ → PMF (Option C × δ))
/-- The store beside a host for the other calls. -/
def Store.beside (D : Store C T Y) (host : (x : Q) → σ → PMF (R x × σ)) : (x : Call C T Q) → D.δ × σ → PMF (x.Reply Y R × D.δ × σ)
  | .hash c, u => (D.hash c u.1).map fun r => (r.1, r.2, u.2)
  | .extract t, u => (D.find t u.1).map fun r => (r.1, r.2, u.2)
  | .other x, u => (host x u.2).map fun r => (r.1, u.1, r.2)
/-- Two hosts, and a class of tests on the state of the left host that means and calls keep. -/
structure Hosts {Q Q' : Type} (R : Q → Type) (R' : Q' → Type) where
  (σ σ' : Type) (host : (x : Q) → σ → PMF (R x × σ)) (host' : (x : Q') → σ' → PMF (R' x × σ'))
  Good : (σ → ℝ≥0∞) → Prop
  const : ∀ c, Good fun _ => c
  mix : ∀ (β : Type) (μ : PMF β) (G : β → σ → ℝ≥0∞), (∀ b, Good (G b)) → Good fun t => Common.mean μ (G · t)
  step : ∀ x (G : R x × σ → ℝ≥0∞), (∀ r, Good fun t => G (r, t)) → Good fun t => Common.mean (host x t) G
/-- Two hosts with all tests. -/
def Hosts.plain {σ σ' : Type} (host : (x : Q) → σ → PMF (R x × σ)) (host' : (x : Q') → σ' → PMF (R' x × σ')) : Hosts R R' :=
  ⟨σ, σ', host, host', fun _ => True, fun _ => trivial, fun _ _ _ _ => trivial, fun _ _ _ => trivial⟩
namespace Hosts
variable (H : Hosts R R')
/-- Each test on the left is at most each test on the right that dominates it along the relation, plus the error e. -/
def Sim (Rel : ℝ≥0∞ → α × H.σ → β × H.σ' → Prop) (e : ℝ≥0∞) (p : Extract.Code C T Y R α) (t : H.σ) (p' : Extract.Code C T Y R' β) (t' : H.σ') : Prop :=
  ∀ (D : Store C T Y) (d : D.δ) (F : α × D.δ × H.σ → ℝ≥0∞) (F' : β × D.δ × H.σ' → ℝ≥0∞), (∀ r, F r ≤ 1) →
    (∀ a d, H.Good fun t => F (a, d, t)) → (∀ e a t b t' d, Rel e (a, t) (b, t') → F (a, d, t) ≤ F' (b, d, t') + e) →
    Common.mean (lawWith (D.beside H.host) p (d, t)) F ≤ Common.mean (lawWith (D.beside H.host') p' (d, t')) F' + e
/-- The left code does no better than a draw from μ and then k b in the state s b. -/
def Left (p : Extract.Code C T Y R α) (t : H.σ) (μ : PMF γ) (k : γ → Extract.Code C T Y R α) (s : γ → H.σ) : Prop :=
  ∀ (D : Store C T Y) (d : D.δ) (F : α × D.δ × H.σ → ℝ≥0∞), (∀ a d, H.Good fun t => F (a, d, t)) →
    Common.mean (lawWith (D.beside H.host) p (d, t)) F ≤ Common.mean μ fun b => Common.mean (lawWith (D.beside H.host) (k b) (d, s b)) F
/-- The right code does no worse. -/
def Right (p : Extract.Code C T Y R' α) (t : H.σ') (μ : PMF γ) (k : γ → Extract.Code C T Y R' α) (s : γ → H.σ') : Prop :=
  ∀ (D : Store C T Y) (d : D.δ) (F : α × D.δ × H.σ' → ℝ≥0∞),
    Common.mean μ (fun b => Common.mean (lawWith (D.beside H.host') (k b) (d, s b)) F) ≤ Common.mean (lawWith (D.beside H.host') p (d, t)) F
/-- Two routines for one oracle call: one query on both sides, or other calls alone with equal answers. -/
def Twins (Rel : ℝ≥0∞ → H.σ → H.σ' → Prop) (e : ℝ≥0∞) (f : Extract.Code C T Y R α) (t : H.σ) (f' : Extract.Code C T Y R' α) (t' : H.σ') : Prop :=
  ((∃ c, ∃ m : Y → α, f = .ask (.hash c) (fun y => .ret (m y)) ∧ f' = .ask (.hash c) fun y => .ret (m y)) ∧ Rel e t t') ∨
  ∃ g g', f = lift g ∧ f' = lift g' ∧ H.Sim (fun e r r' => r.1 = r'.1 ∧ Rel e r.2 r'.2) e f t f' t'
variable {H}
theorem good_law (p : Prog Q R α) {G : α × H.σ → ℝ≥0∞} (h : ∀ a, H.Good fun t => G (a, t)) : H.Good fun t => Common.mean (lawWith H.host p t) G := by
  induction p with
  | ret a => simpa only [lawWith, Common.mean_pure] using h a
  | draw l k ih => simpa only [lawWith, Common.mean_bind] using H.mix _ l _ ih
  | ask x k ih => simpa only [lawWith, Common.mean_bind] using H.step x (fun r => Common.mean (lawWith H.host (k r.1) r.2) G) ih
theorem good_code (D : Store C T Y) (p : Extract.Code C T Y R α) {F : α × D.δ × H.σ → ℝ≥0∞} (h : ∀ a d, H.Good fun t => F (a, d, t)) (d) :
    H.Good fun t => Common.mean (lawWith (D.beside H.host) p (d, t)) F := by
  induction p generalizing d with
  | ret a => simpa only [lawWith, Common.mean_pure] using h a d
  | draw l k ih => simpa only [lawWith, Common.mean_bind] using H.mix _ l _ fun b => ih b d
  | ask x k ih =>
    cases x with
    | hash c => simpa only [lawWith, Common.mean_bind, Store.beside, Common.mean_map] using H.mix _ (D.hash c d) _ fun r => ih r.1 r.2
    | extract c => simpa only [lawWith, Common.mean_bind, Store.beside, Common.mean_map] using H.mix _ (D.find c d) _ fun r => ih r.1 r.2
    | other x =>
      simpa only [lawWith, Common.mean_bind, Store.beside, Common.mean_map] using
        H.step x (fun r => Common.mean (lawWith (D.beside H.host) (k r.1) (d, r.2)) F) fun r => ih r d

/-! ## Rules -/
variable {Rel Rel₂ : ℝ≥0∞ → α × H.σ → β × H.σ' → Prop} {e e' : ℝ≥0∞} {p : Extract.Code C T Y R α} {p' : Extract.Code C T Y R' β} {t : H.σ} {t' : H.σ'}
theorem Sim.pure {a b} (h : Rel e (a, t) (b, t')) : H.Sim Rel e (pure a : Extract.Code C T Y R α) t (pure b) t' := fun _ d _ _ _ _ le => by
  simpa only [lawWith_pure, Common.mean_pure] using le e a t b t' d h
theorem Sim.more (h : H.Sim Rel e p t p' t') (l : e ≤ e') : H.Sim Rel e' p t p' t' := fun D d F F' one good le =>
  (h D d F F' one good le).trans (add_le_add le_rfl l)
/-- The relation may be weakened, and the error that is left may fall. -/
theorem Sim.imp (h : H.Sim Rel e p t p' t') (i : ∀ e a b, Rel e a b → ∃ e' ≤ e, Rel₂ e' a b) : H.Sim Rel₂ e p t p' t' := fun D d F F' one good le =>
  h D d F F' one good fun _ a t b t' d r => let ⟨e', l, r'⟩ := i _ _ _ r; (le e' a t b t' d r').trans (add_le_add le_rfl l)
theorem Sim.mono (h : H.Sim Rel e p t p' t') (i : ∀ e a b, Rel e a b → Rel₂ e a b) : H.Sim Rel₂ e p t p' t' :=
  h.imp fun e a b r => ⟨e, le_rfl, i e a b r⟩
/-- An error of 1 pays for all. -/
theorem Sim.lose (l : 1 ≤ e) : H.Sim Rel e p t p' t' := fun _ _ _ _ one _ _ => (mean_le_one _ one).trans (l.trans le_add_self)
theorem Sim.bind {Rel₂ : ℝ≥0∞ → α' × H.σ → β' × H.σ' → Prop} {f : α → Extract.Code C T Y R α'} {f' : β → Extract.Code C T Y R' β'} (h : H.Sim Rel e p t p' t')
    (k : ∀ e a t b t', Rel e (a, t) (b, t') → H.Sim Rel₂ e (f a) t (f' b) t') : H.Sim Rel₂ e (p >>= f) t (p' >>= f') t' := fun D d F F' one good le => by
  rw [mean_lawWith_seq, mean_lawWith_seq]
  exact h D d _ _ (fun _ => mean_le_one _ one) (fun a d => good_code D (f a) good d) fun e a t b t' d r => k e a t b t' r D d F F' one good le
theorem Sim.map {Rel₂ : ℝ≥0∞ → α' × H.σ → β' × H.σ' → Prop} {f : α → α'} {f' : β → β'}
    (h : H.Sim (fun e r r' => Rel₂ e (f r.1, r.2) (f' r'.1, r'.2)) e p t p' t') : H.Sim Rel₂ e (f <$> p) t (f' <$> p') t' :=
  h.bind (f := fun a => Pure.pure (f a)) (f' := fun b => Pure.pure (f' b)) fun _ _ _ _ _ r => .pure r
theorem Sim.map_left {Rel₂ : ℝ≥0∞ → α' × H.σ → β × H.σ' → Prop} {f : α → α'}
    (h : H.Sim (fun e r r' => Rel₂ e (f r.1, r.2) r') e p t p' t') : H.Sim Rel₂ e (f <$> p) t p' t' := by
  have := Sim.map (f := f) (f' := id) (Rel₂ := Rel₂) h; rwa [id_map] at this
theorem Sim.map_right {Rel₂ : ℝ≥0∞ → α × H.σ → β' × H.σ' → Prop} {f' : β → β'}
    (h : H.Sim (fun e r r' => Rel₂ e r (f' r'.1, r'.2)) e p t p' t') : H.Sim Rel₂ e p t (f' <$> p') t' := by
  have := Sim.map (f := id) (f' := f') (Rel₂ := Rel₂) h; rwa [id_map] at this
theorem Sim.hash (c : C) {k : Y → Extract.Code C T Y R α} {k' : Y → Extract.Code C T Y R' β} (h : ∀ y, H.Sim Rel e (k y) t (k' y) t') :
    H.Sim Rel e (.ask (.hash c) k) t (.ask (.hash c) k') t' := fun D d F F' one good le => by
  simp only [lawWith, Common.mean_bind, Store.beside, Common.mean_map]
  rw [← mean_add_const]; exact Common.mean_mono _ fun r _ => h r.1 D r.2 F F' one good le
theorem Sim.extract (c : T) {k : Option C → Extract.Code C T Y R α} {k' : Option C → Extract.Code C T Y R' β} (h : ∀ y, H.Sim Rel e (k y) t (k' y) t') :
    H.Sim Rel e (.ask (.extract c) k) t (.ask (.extract c) k') t' := fun D d F F' one good le => by
  simp only [lawWith, Common.mean_bind, Store.beside, Common.mean_map]
  rw [← mean_add_const]; exact Common.mean_mono _ fun r _ => h r.1 D r.2 F F' one good le
/-- Both sides open into one draw. The error is the mean of the errors after it. -/
theorem Sim.joint {μ : PMF γ} {k : γ → _} {s : γ → _} {k' : γ → _} {s' : γ → _} {ε : γ → ℝ≥0∞} (l : H.Left p t μ k s) (r : H.Right p' t' μ k' s')
    (h : ∀ b ∈ μ.support, H.Sim Rel (ε b) (k b) (s b) (k' b) (s' b)) (le : Common.mean μ ε ≤ e) : H.Sim Rel e p t p' t' := fun D d F F' one good i =>
  (l D d F good).trans ((Common.mean_mono _ fun b hb => h b hb D d F F' one good i).trans ((Common.mean_add ..).le.trans (add_le_add (r D d F') le)))
/-- The same with one error, and a set of draws that is paid for in full. -/
theorem Sim.unless {μ : PMF γ} {k : γ → _} {s : γ → _} {k' : γ → _} {s' : γ → _} (B : γ → Prop) {δ} (l : H.Left p t μ k s) (r : H.Right p' t' μ k' s')
    (h : ∀ b ∈ μ.support, ¬ B b → H.Sim Rel e' (k b) (s b) (k' b) (s' b)) (rare : Common.mean μ (fun b => ind (B b)) ≤ δ) (le : e' + δ ≤ e) :
    H.Sim Rel e p t p' t' :=
  .joint (ε := fun b => e' + ind (B b)) l r (fun b hb => if c : B b then .lose (by rw [ind_pos c]; exact le_add_self) else (h b hb c).more le_self_add)
    (by rw [Common.mean_add, Common.mean_const]; exact (add_le_add le_rfl rare).trans le)
theorem Sim.both {μ : PMF γ} {k : γ → _} {s : γ → _} {k' : γ → _} {s' : γ → _} (l : H.Left p t μ k s) (r : H.Right p' t' μ k' s')
    (h : ∀ b ∈ μ.support, H.Sim Rel e (k b) (s b) (k' b) (s' b)) : H.Sim Rel e p t p' t' := .joint l r h (Common.mean_const ..).le
theorem Left.stay (μ : PMF γ) : H.Left p t μ (fun _ => p) fun _ => t := fun _ _ _ _ => (Common.mean_const ..).ge
theorem Right.stay (μ : PMF γ) : H.Right p' t' μ (fun _ => p') fun _ => t' := fun _ _ _ => (Common.mean_const ..).le
theorem Left.draw (μ : PMF γ) (k : γ → Extract.Code C T Y R α) : H.Left (.draw μ k) t μ k fun _ => t := fun _ _ _ _ => (Common.mean_bind ..).le
theorem Right.draw (μ : PMF γ) (k : γ → Extract.Code C T Y R' α) : H.Right (.draw μ k) t' μ k fun _ => t' := fun _ _ _ => (Common.mean_bind ..).ge
theorem Left.call {x : Q} {μ : PMF γ} {r : γ → R x} {s : γ → H.σ} (h : H.host x t = μ.map fun b => (r b, s b)) (k : R x → Extract.Code C T Y R α) :
    H.Left (.ask (.other x) k) t μ (fun b => k (r b)) s := fun _ _ _ _ => by
  simp only [lawWith, Common.mean_bind, Store.beside, Common.mean_map, h, le_refl]
theorem Right.call {x : Q'} {μ : PMF γ} {r : γ → R' x} {s : γ → H.σ'} (h : H.host' x t' = μ.map fun b => (r b, s b)) (k : R' x → Extract.Code C T Y R' α) :
    H.Right (.ask (.other x) k) t' μ (fun b => k (r b)) s := fun _ _ _ => by
  simp only [lawWith, Common.mean_bind, Store.beside, Common.mean_map, h, le_refl]
/-- The left host may draw ahead what good tests do not see. -/
theorem Left.early {μ : PMF γ} {s : γ → H.σ} (h : ∀ G, H.Good G → G t ≤ Common.mean μ fun b => G (s b)) : H.Left p t μ (fun _ => p) s :=
  fun D d _ good => h _ (good_code D p good d)
/-- A draw may be read through a map. -/
theorem Left.through {γ' : Type} {μ : PMF γ'} {g : γ' → γ} {k : γ → _} {s : γ → _} (h : H.Left p t (μ.map g) k s) : H.Left p t μ (fun b => k (g b)) fun b => s (g b) :=
  fun D d F good => (h D d F good).trans_eq (Common.mean_map ..)
theorem Right.through {γ' : Type} {μ : PMF γ'} {g : γ' → γ} {k : γ → _} {s : γ → _} (h : H.Right p' t' (μ.map g) k s) : H.Right p' t' μ (fun b => k (g b)) fun b => s (g b) :=
  fun D d F => (Common.mean_map ..).ge.trans (h D d F)
theorem Sim.draw {μ : PMF γ} {k : γ → Extract.Code C T Y R α} {k' : γ → Extract.Code C T Y R' β} (h : ∀ b ∈ μ.support, H.Sim Rel e (k b) t (k' b) t') :
    H.Sim Rel e (.draw μ k) t (.draw μ k') t' := .both (.draw μ k) (.draw μ k') h
theorem Sim.draw_left {μ : PMF γ} {k : γ → Extract.Code C T Y R α} (h : ∀ b ∈ μ.support, H.Sim Rel e (k b) t p' t') : H.Sim Rel e (.draw μ k) t p' t' :=
  .both (.draw μ k) (.stay μ) h
theorem Sim.draw_right {μ : PMF γ} {k : γ → Extract.Code C T Y R' β} (h : ∀ b ∈ μ.support, H.Sim Rel e p t (k b) t') : H.Sim Rel e p t (.draw μ k) t' :=
  .both (.stay μ) (.draw μ k) h
/-- A call that the left host answers with no draw. -/
theorem Sim.sure_left {x : Q} {r s} (h : H.host x t = .pure (r, s)) {k : R x → Extract.Code C T Y R α} (u : H.Sim Rel e (k r) s p' t') :
    H.Sim Rel e (.ask (.other x) k) t p' t' :=
  .both (μ := .pure ()) (.call (r := fun _ => r) (s := fun _ => s) (h.trans (PMF.pure_map (fun _ => (r, s)) ()).symm) k) (.stay _) fun _ _ => u
theorem Sim.sure_right {x : Q'} {r s} (h : H.host' x t' = .pure (r, s)) {k : R' x → Extract.Code C T Y R' β} (u : H.Sim Rel e p t (k r) s) :
    H.Sim Rel e p t (.ask (.other x) k) t' :=
  .both (μ := .pure ()) (.stay _) (.call (r := fun _ => r) (s := fun _ => s) (h.trans (PMF.pure_map (fun _ => (r, s)) ()).symm) k) fun _ _ => u
theorem Sim.foldl {ι : Type} {f : α → ι → Extract.Code C T Y R α} {f' : β → ι → Extract.Code C T Y R' β} (l : List ι)
    (h : ∀ i ∈ l, ∀ e a t b t', Rel e (a, t) (b, t') → H.Sim Rel e (f a i) t (f' b i) t') {a b} (r : Rel e (a, t) (b, t')) :
    H.Sim Rel e (l.foldlM f a) t (l.foldlM f' b) t' := by
  induction l generalizing e a t b t' with
  | nil => exact .pure r
  | cons i l ih => exact (h i (by simp) _ _ _ _ _ r).bind fun _ _ _ _ _ r => ih (fun j hj => h j (by simp [hj])) r
/-- The same code on both sides, through two routes for the calls. -/
theorem Sim.via {J : ℝ≥0∞ → H.σ → H.σ' → Prop} {r : (x : Q₀) → Extract.Code C T Y R (R₀ x)} {r' : (x : Q₀) → Extract.Code C T Y R' (R₀ x)}
    (h : ∀ x e t t', J e t t' → H.Sim (fun e a b => a.1 = b.1 ∧ J e a.2 b.2) e (r x) t (r' x) t') (p : Prog Q₀ R₀ α) (j : J e t t') :
    H.Sim (fun e a b => a.1 = b.1 ∧ J e a.2 b.2) e (p.via r) t (p.via r') t' := by
  induction p generalizing e t t' with
  | ret a => exact .pure ⟨rfl, j⟩
  | draw l k ih => exact .draw fun b _ => ih b j
  | ask x k ih => exact (h x e t t' j).bind fun _ a _ b _ u => by obtain ⟨rfl, u⟩ : a = b ∧ _ := u; exact ih a u
theorem Twins.sim {J : ℝ≥0∞ → H.σ → H.σ' → Prop} {f : Extract.Code C T Y R α} {f' : Extract.Code C T Y R' α} (h : H.Twins J e f t f' t') :
    H.Sim (fun e r r' => r.1 = r'.1 ∧ J e r.2 r'.2) e f t f' t' := by
  rcases h with ⟨⟨c, m, rfl, rfl⟩, j⟩ | ⟨g, g', -, -, h⟩
  exacts [.hash c fun _ => .pure ⟨rfl, j⟩, h]
theorem Twins.pure {J : ℝ≥0∞ → H.σ → H.σ' → Prop} (a : α) (j : J e t t') : H.Twins J e (Pure.pure a : Extract.Code C T Y R α) t (Pure.pure a) t' :=
  .inr ⟨Pure.pure a, Pure.pure a, rfl, rfl, .pure ⟨rfl, j⟩⟩
theorem Twins.map {J : ℝ≥0∞ → H.σ → H.σ' → Prop} {f : Extract.Code C T Y R α} {f' : Extract.Code C T Y R' α} (h : H.Twins J e f t f' t') (m : α → β) :
    H.Twins J e (m <$> f) t (m <$> f') t' := by
  rcases h with ⟨⟨c, n, rfl, rfl⟩, j⟩ | ⟨g, g', rfl, rfl, h⟩
  · exact .inl ⟨⟨c, m ∘ n, rfl, rfl⟩, j⟩
  · exact .inr ⟨m <$> g, m <$> g', (via_map ..).symm, (via_map ..).symm, .map (h.mono fun _ _ _ u => ⟨congrArg m u.1, u.2⟩)⟩
end Hosts

/-! ## Programs that keep to rules on a ghost state -/
/-- Each call meets ok on the ghost state, which next moves, and each result meets E. -/
def Obeys (ok : Q₀ → γ → Prop) (next : (x : Q₀) → R₀ x → γ → γ) (E : α → γ → Prop) : Prog Q₀ R₀ α → γ → Prop
  | .ret a, g => E a g
  | .draw l k, g => ∀ b ∈ l.support, Obeys ok next E (k b) g
  | .ask x k, g => ok x g ∧ ∀ r, Obeys ok next E (k r) (next x r g)
section
variable {ok : Q₀ → γ → Prop} {next : (x : Q₀) → R₀ x → γ → γ} {E : α → γ → Prop} {E' : β → γ → Prop} {p : Prog Q₀ R₀ α} {g : γ}
theorem Obeys.bind {f : α → Prog Q₀ R₀ β} (h : Obeys ok next E p g) (k : ∀ a g, E a g → Obeys ok next E' (f a) g) : Obeys ok next E' (p >>= f) g := by
  induction p generalizing g with
  | ret a => exact k a g h
  | draw l n ih => exact fun b hb => ih b (h b hb)
  | ask x n ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Obeys.map {f : α → β} (h : Obeys ok next (fun a => E' (f a)) p g) : Obeys ok next E' (f <$> p) g := h.bind fun _ _ u => u
theorem Obeys.imp {E₂ : α → γ → Prop} (h : Obeys ok next E p g) (i : ∀ a g, E a g → E₂ a g) : Obeys ok next E₂ p g := by
  have := h.bind (f := pure) (E' := E₂) i; rwa [bind_pure] at this
/-- Prices are such rules. -/
theorem obeys_paid {c : Q₀ → ℕ} {m n : ℕ} (h : Hybrid.Paid c p m) (l : m ≤ n) :
    Obeys (fun x n => c x ≤ n) (fun x _ n => n - c x) (fun _ k => n - m ≤ k) p n := by
  induction p generalizing m n with
  | ret a => exact Nat.sub_le ..
  | draw l k ih => exact fun b hb => ih b (h b hb) l
  | ask x k ih => have := h.1; exact ⟨h.1.trans l, fun r => (ih r (n := n - c x) (h.2 r) (by omega)).imp fun _ _ u => by omega⟩
/-- One program under two hosts of code. -/
theorem Obeys.serve {H : Hosts R R'} {h : (x : Q₀) → τ → Extract.Code C T Y R (R₀ x × τ)} {h' : (x : Q₀) → τ' → Extract.Code C T Y R' (R₀ x × τ')}
    {J : ℝ≥0∞ → γ → τ × H.σ → τ' × H.σ' → Prop} (step : ∀ x e g s t s' t', ok x g → J e g (s, t) (s', t') →
      H.Sim (fun e r r' => r.1.1 = r'.1.1 ∧ J e (next x r.1.1 g) (r.1.2, r.2) (r'.1.2, r'.2)) e (h x s) t (h' x s') t')
    (u : Obeys ok next E p g) {e s t s' t'} (j : J e g (s, t) (s', t')) :
    H.Sim (fun e r r' => r.1.1 = r'.1.1 ∧ ∃ g, E r.1.1 g ∧ J e g (r.1.2, r.2) (r'.1.2, r'.2)) e (p.serve h s) t (p.serve h' s') t' := by
  induction p generalizing e g s t s' t' with
  | ret a => exact .pure ⟨rfl, g, u, j⟩
  | draw l k ih => exact .draw fun b hb => ih b (u b hb) j
  | ask x k ih =>
    refine (step x e g s t s' t' u.1 j).bind fun e ⟨r, s⟩ t ⟨r', s'⟩ t' v => ?_
    obtain ⟨rfl, v⟩ : r = r' ∧ _ := v
    exact ih r (u.2 r) v
end

/-! ## The whole run -/
variable [Fintype C] [LinearOrder C] [Fintype Y] [Inhabited Y] (mark : C → Y → T) {S : Regs}
/-- The compressed oracle as a store. -/
def compressed (S : Regs) : Store C T Y where
  δ := ((regs S C Y).Basis → ℂ) × Finset C
  hash c u := (outcome (look u.2 c) u.1).map fun v => (v.elim id id, look u.2 c v *ᵥ u.1, insert c u.2)
  find τ u := (outcome (fun v : Option C => onDB (part (first mark τ · = v))) u.1).map fun v => (v, onDB (part (first mark τ · = v)) *ᵥ u.1, u.2)
theorem mean_inside (host : (x : Q) → σ → PMF (R x × σ)) (p : Extract.Code C T Y R α) (φ L t) (F : α × Databases.Proof.Held S C Y σ → ℝ≥0∞) :
    Common.mean (lawWith (inside mark host) p (φ, L, t)) F =
      Common.mean (lawWith ((compressed mark S).beside host) p ((φ, L), t)) fun r => F (r.1, r.2.1.1, r.2.1.2, r.2.2) := by
  rw [← lawWith_abs (h := (compressed mark S).beside host) (fun u => (u.1.1, u.1.2, u.2)) (h' := inside mark host) (fun x u => ?_) p ((φ, L), t),
    Common.mean_map]
  cases x <;> simp only [Store.beside, compressed, inside, PMF.map_comp] <;> rfl
theorem law_lift (D : Store C T Y) (host : (x : Q) → σ → PMF (R x × σ)) (g : Prog Q R α) (d t) (F : α × D.δ × σ → ℝ≥0∞) :
    Common.mean (lawWith (D.beside host) (lift g) (d, t)) F = Common.mean (lawWith host g t) fun r => F (r.1, d, r.2) := by
  induction g generalizing t with
  | ret a => exact (Common.mean_pure ..).trans (Common.mean_pure (a, t) fun r => F (r.1, d, r.2)).symm
  | draw l k ih => exact (Common.mean_bind ..).trans (.trans (congrArg _ (funext fun b => ih b t)) (Common.mean_bind ..).symm)
  | ask x k ih =>
    exact (Common.mean_bind ..).trans ((Common.mean_map ..).trans (.trans (congrArg _ (funext fun r => ih r.1 r.2)) (Common.mean_bind ..).symm))
theorem played_layer (host : (x : Q) → σ → PMF (R x × σ)) (l f) (k : Player S C T Y R α) (φ L t) :
    played mark host (.layer l f k) (φ, L, t) = (lawWith host (every (S := regs S C Y) fun x => rest (f x)) t).bind fun r =>
      played mark host k (shift (S := regs S C Y) l r.1 (query L l f *ᵥ φ), L, r.2) := (PMF.bind_const _ _).trans (lawWith_bind _ _ _)
theorem sim_each {H : Hosts R R'} {J : ℝ≥0∞ → H.σ → H.σ' → Prop} {n : ℕ} {f : Fin n → Extract.Code C T Y R α} {f' : Fin n → Extract.Code C T Y R' α}
    (h : ∀ i e t t', J e t t' → H.Sim (fun e a b => a.1 = b.1 ∧ J e a.2 b.2) e (f i) t (f' i) t') {e t t'} (j : J e t t') :
    H.Sim (fun e a b => a.1 = b.1 ∧ J e a.2 b.2) e (each n f) t (each n f') t' := by
  induction n generalizing e t t' with
  | zero => exact .pure ⟨rfl, j⟩
  | succ n ih =>
    exact (h 0 e t t' j).bind fun _ _ _ _ _ u => (ih (fun i => h i.succ) u.2).bind fun _ _ _ _ _ v => .pure ⟨congrArg₂ (fun (a : α) (w : Fin n → α) => (Fin.cons a w : Fin (n + 1) → α)) u.1 v.1, v.2⟩
variable {H : Hosts R R'} {F : Front RP α C T Y R β} {F' : Front RP α C T Y R' β'} {a : P → Bool} {E : β → Prop} {E' : β' → Prop}
/-- A relation on the states of two fronts and their hosts, with the error and the number of messages that are left. -/
structure Along (H : Hosts R R') (F : Front RP α C T Y R β) (F' : Front RP α C T Y R' β') (a : P → Bool) (E : β → Prop) (E' : β' → Prop)
    (J : ℝ≥0∞ → ℕ → F.σ × H.σ → F'.σ × H.σ' → Prop) : Prop where
  call : ∀ x s s', a x → ∃ f f', F.host x s = (·, s) <$> f ∧ F'.host x s' = (·, s') <$> f' ∧
    ∀ e n t t', J e n (s, t) (s', t') → H.Twins (fun e t t' => J e n (s, t) (s', t')) e f t f' t'
  send : ∀ x e n s t s' t', ¬ a x → J e (n + 1) (s, t) (s', t') →
    H.Sim (fun e r r' => r.1.1 = r'.1.1 ∧ J e n (r.1.2, r.2) (r'.1.2, r'.2)) e (F.host x s) t (F'.host x s') t'
  last : ∀ b e n s t s' t', J e n (s, t) (s', t') → H.Sim (fun _ r r' => E r.1 → E' r'.1) e (F.last b s) t (F'.last b s') t'
theorem good_played (p : Player S C T Y R β) (φ L) : H.Good fun t => Common.mean (played mark H.host p (φ, L, t)) fun r => ind (E r.1) :=
  Hosts.good_law (G := fun r => ind (E r.1)) ((compress mark p L).shadow φ) fun b => H.const (ind (E b))
theorem Along.tree {J} (h : Along H F F' a E E' J) (A : Tree S P RP α) {q d c n : ℕ} (caps : A.Caps a (Law.Plain a · 1) q d c)
    (sends : Law.Calls (!a ·) A.skel n) {e s t s' t'} (j : J e n (s, t) (s', t')) (φ L) :
    Common.mean (played mark H.host (A.serve F.host F.last s) (φ, L, t)) (fun r => ind (E r.1)) ≤
      Common.mean (played mark H.host' (A.serve F'.host F'.last s') (φ, L, t')) (fun r => ind (E' r.1)) + e := by
  induction A generalizing q d c n e s t s' t' φ L with
  | ret b =>
    simp only [Tree.serve, played_after, Common.mean_bind, mean_inside]
    simp only [played, compress, Tree.shadow, lawWith, Common.mean_pure]
    exact h.last b e n s t s' t' j (compressed mark S) (φ, L) (fun r => ind (E r.1)) (fun r => ind (E' r.1)) (fun _ => ind_le_one _)
      (fun b _ => H.const (ind (E b))) fun _ _ _ _ _ _ u => (ind_mono u).trans le_self_add
  | draw p k ih =>
    refine ((Common.mean_bind p _ _).trans_le ?_).trans (add_le_add (Common.mean_bind p _ _).ge le_rfl)
    rw [← mean_add_const]
    exact Common.mean_mono _ fun b hb => ih b (caps b hb) (sends b hb) j φ L
  | ask x k ih =>
    simp only [Tree.serve, played_after, Common.mean_bind, mean_inside]
    by_cases u : a x
    · obtain ⟨f, f', e₁, e₂, w⟩ := h.call x s s' u
      rw [e₁, e₂, mean_lawWith_map, mean_lawWith_map]
      refine (w e n t t' j).sim (compressed mark S) (φ, L) _ _ (fun _ => mean_ind_le_one _ _) (fun r d => good_played mark (Tree.serve F.host F.last (k r) s) d.1 d.2)
        fun e r t r' t' d v => ?_
      obtain ⟨rfl, v⟩ : r = r' ∧ _ := v
      exact ih r (caps.2 _) (by simpa [u] using sends.2 r) v _ _
    · obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have := sends.1; simp [u] at this; omega⟩
      refine h.send x e n s t s' t' u j (compressed mark S) (φ, L) _ _ (fun _ => mean_ind_le_one _ _)
        (fun r d => good_played mark (Tree.serve F.host F.last (k r.1) r.2) d.1 d.2) fun e ⟨r, s⟩ t ⟨r', s'⟩ t' d v => ?_
      obtain ⟨rfl, v⟩ : r = r' ∧ _ := v
      exact ih r (caps.2 _) (by simpa [u] using sends.2 r) v _ _
  | act m op k ih =>
    refine ((Common.mean_bind _ _ _).trans_le ?_).trans (add_le_add (Common.mean_bind _ _ _).ge le_rfl)
    rw [← mean_add_const]
    exact Common.mean_mono _ fun i _ => ih i (caps.2 i) (sends _ (PMF.mem_support_uniformOfFintype _)) j (onOwn (op i) *ᵥ φ) L
  | layer l f k ih =>
    have one (x : S.X) : ∃ g g', Prod.fst <$> (f x).serve F.host s = g ∧ Prod.fst <$> (f x).serve F'.host s' = g' ∧
        ∀ e t t', J e n (s, t) (s', t') → H.Twins (fun e t t' => J e n (s, t) (s', t')) e g t g' t' := by
      have := caps.1 x
      generalize f x = r at this
      cases r with
      | ret v => exact ⟨_, _, rfl, rfl, fun _ _ _ j => .pure v j⟩
      | draw => exact this.elim
      | ask y m =>
        have all : ∀ r, ∃ v, m r = .ret v := fun r => by
          have := this.2.2 r
          cases e : m r with
          | ret v => exact ⟨v, rfl⟩
          | draw => rw [e] at this; exact this.elim
          | ask => rw [e] at this; exact absurd this.2.1 (by simp)
        choose v hv using all
        obtain ⟨g, g', e₁, e₂, w⟩ := h.call y s s' this.1
        refine ⟨v <$> g, v <$> g', ?_, ?_, fun e t t' j => (w e n t t' j).map v⟩
        · rw [Prog.serve, e₁, Law.map_bind, Law.map_eq, Law.bind_assoc]; exact congrArg g.bind (funext fun r => by rw [hv]; rfl)
        · rw [Prog.serve, e₂, Law.map_bind, Law.map_eq, Law.bind_assoc]; exact congrArg g'.bind (funext fun r => by rw [hv]; rfl)
    choose g g' e₁ e₂ w using one
    have same : query L l g = query L l g' := by
      refine congrArg (fun M => onDB (turn L) * M * onDB (turn L)) (funext fun z => funext fun z' => ?_)
      have eq (x) (D : DB C Y) : hashed (g x) D = hashed (g' x) D := by
        rcases w x e t t' j with ⟨⟨c, m, u, u'⟩, -⟩ | ⟨_, _, u, u', -⟩ <;> rw [u, u']
        exacts [rfl, (hashed_lift ..).trans (hashed_lift ..).symm]
      simp only [adds, eq]
    have all : H.Sim (fun e a b => a.1 = b.1 ∧ J e n (s, a.2) (s', b.2)) e (lift (every (S := regs S C Y) fun x => rest (g x)) : Extract.Code C T Y R _) t
        (lift (every (S := regs S C Y) fun x => rest (g' x))) t' := by
      simp only [every, lift, via_map, via_each]
      refine .map ((sim_each (J := fun e t t' => J e n (s, t) (s', t')) (fun i e t t' j => ?_) j).mono fun _ _ _ u => ⟨by rw [u.1], u.2⟩)
      rcases w _ e t t' j with ⟨⟨c, m, u, u'⟩, -⟩ | ⟨_, _, u, u', v⟩
      · rw [u, u']; exact .pure ⟨rfl, j⟩
      · rw [u, u'] at v ⊢
        rwa [rest_lift (S := regs S C Y), rest_lift (S := regs S C Y)]
    rw [Tree.serve, Tree.serve, funext e₁, funext e₂, played_layer, played_layer, Common.mean_bind, Common.mean_bind, same]
    have := all (compressed mark S) (φ, L)
      (fun r => Common.mean (played mark H.host (k.serve F.host F.last s) (shift (S := regs S C Y) l r.1 (query L l g' *ᵥ φ), L, r.2.2)) fun r => ind (E r.1))
      (fun r => Common.mean (played mark H.host' (k.serve F'.host F'.last s') (shift (S := regs S C Y) l r.1 (query L l g' *ᵥ φ), L, r.2.2)) fun r => ind (E' r.1))
      (fun _ => mean_ind_le_one _ _) (fun r _ => good_played mark (k.serve F.host F.last s) (shift (S := regs S C Y) l r (query L l g' *ᵥ φ)) L) fun e r t r' t' d v => by
        obtain ⟨rfl, v⟩ : r = r' ∧ _ := v
        exact ih caps.2.2.2 sends v _ _
    exact (law_lift (compressed mark S) H.host _ (φ, L) t _).ge.trans (this.trans (add_le_add (law_lift (compressed mark S) H.host' _ (φ, L) t' _).le le_rfl))

/-! ## A box beside private oracles -/
section Box
open Common.Hop
variable {G Z I : Type} {RG : G → Type} {V : Z → Type}
/-- The host of a box on its oracles, beside private oracles. -/
def boxed (ν₀ : (z : G) → PMF (RG z)) (ν : (z : Z) → PMF (V z)) (h : (x : Q) → σ → Prog Z V (R x × σ)) :
    (x : Q ⊕ G) → Tab RG × σ × Tab V → PMF (Two R RG x × Tab RG × σ × Tab V)
  | .inl x, u => (lawWith (ro ν) (h x u.2.1) u.2.2).map fun r => (r.1.1, u.1, r.1.2, r.2)
  | .inr z, u => (ro ν₀ z u.1).map fun r => (r.1, r.2, u.2)
/-- A quantum adversary with a drawn input and private oracles is a caller with its gains. -/
theorem caller (μ : PMF I) (ν₀ : (z : G) → PMF (RG z)) (A : Attacker I (Q ⊕ G) (Two R RG) Prop) {o : Q → Bool} {q d n : ℕ}
    (caps : A.Caps (Sum.elim o fun _ => true) 1 q d n) : ∃ (B : Caller R) (v : Gains), v.Bounds o B ∧
      (∀ m ε, v.hideX 1 0 ε = 2 * √(d * q * ε) ∧ v.hideE 1 0 ε = n * ε ∧ v.freshX 1 0 m ε = √((q + n) * m * ε) ∧ v.freshE 1 0 m ε = (q + n) * m * ε) ∧
      ∀ (Z σ : Type) (V : Z → Type) (ν : (z : Z) → PMF (V z)) (s : σ) h, (Hop.box ν s h fun _ => True).chance B = (Common.mean μ fun u =>
        Common.mean (lawWith (boxed ν₀ ν h) (A.shadow u) (fun _ => none, s, fun _ => none)) fun r => ind r.1).toReal := by
  let L : Layer I (Two R RG) Prop Unit R Bool := ⟨Unit, G, RG, ν₀, fun _ => (·, ()) <$> sample μ, fun x s => (·, s) <$> call x, fun b _ => pure (decide b)⟩
  have own (p : Prog (Q ⊕ G) (Two R RG) Prop) : L.Mine (Sum.elim o fun _ => true) (onBelow o) p () 0 := by
    induction p with
    | ret => trivial
    | draw l k ih => exact fun b _ => ih b
    | ask x k ih =>
      unfold Layer.Mine
      split_ifs with u
      · exact ih
      · rcases x with x | x
        · have z : (onBelow (Z := G) o (.inl x)).toNat = 0 := by simpa using u
          exact ⟨z.le, fun r => (Nat.zero_sub _).symm ▸ ih r⟩
        · exact absurd rfl u
  refine ⟨L.run A.shadow, (Gains.quantum q d n).under (max · 1) 0, (passes _ _ _ _ _ _ _ _ L (Sum.elim o fun _ => true) o (max · 1) ?_).1 ⟨()⟩ _ _ 0
    (fun _ _ _ => own _) ((meets _ _ _ _ _).2 A q d n caps), fun m ε => by simp [Gains.under, Gains.quantum], fun Z σ V ν s h => ?_⟩
  · rintro (x | x) s u
    exacts [⟨call _, rfl, fun k => weigh_below u (le_max_left ..)⟩, ⟨call _, rfl, fun k => weigh_side _ (le_max_right ..)⟩]
  have e : Common.under (Common.under (ro ν) h) (keeps ν₀) = boxed ν₀ ν h := by
    funext x u
    rcases x with x | x
    · simp only [Common.under, keeps, lawWith_map, lawWith_call, PMF.map_comp, boxed]; rfl
    · simp only [Common.under, keeps, boxed, ro, Env.random]
      cases u.1 x
      · simp only [lawWith_map, lawWith_sample, PMF.map_comp]; rfl
      · simp only [lawWith_pure, PMF.pure_map]
  have l (p : Prog Z V Bool) : lazy ν p (fun _ => none) = (lawWith (σ := Tab V) (ro ν) p fun _ => none).map Prod.fst := lazy_eq_lawWith ..
  rw [Hop.box, chance_on, l, map_true, Common.avg_eq_mean, play, pure_bind, mean_lawWith_seq, mean_lawWith_serve, Layer.run, aside, mean_lawWith_map,
    mean_lawWith_serve, e]
  simp only [L, bind_map_left, mean_lawWith_sample_seq, serve_still, via_self, mean_lawWith_seq, lawWith_pure, Common.mean_pure, mean_lawWith_sample]
  refine congrArg _ (congrArg _ (funext fun u => congrArg _ (funext fun r => ?_)))
  by_cases c : r.1 <;> simp [indB, c]
end Box
end Glaze.Game.Quantum.Pool.Sides
