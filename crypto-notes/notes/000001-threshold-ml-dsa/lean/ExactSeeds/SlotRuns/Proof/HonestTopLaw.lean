import ExactSeeds.SlotRuns.Proof.HonestPlay
import ExactSeeds.SlotRuns.Proof.BoxHopFront
/-! The outcome on slots as a mean over the hidden streams, and the asks that pass on to the rules. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof.Trial
open Classical Finset Function Common Engine Relation
open ExactSeeds.Proof.Runs (Scene liveOf)
open scoped ENNReal
open Completes (Outcome)
open LowerBounds.Exact (law)
variable {Y : Trial} {α β : Type} {ε ε' : ℝ≥0∞} {m : Y.Mem} {st : Y.St} {T : Y.Tb}

/-- The first state. -/
def start (Y : Trial) : Y.Full := ((Mem.start Y.G Y.ρ, .start (Held.empty Y.ρ)), fun _ => none)
/-- The outcome that a result and a last state give. -/
def result (o : Option Sig) (s : Y.St) : Outcome := (o, {y | y ∈ s.given}, {m | m ∈ s.signed})

theorem mean_aside {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) (φ : α → ℝ≥0∞) :
    mean (law (aside ν (p.via fun z => call (R := Two (fun _ : Empty => Unit) V) (Sum.inr z)))) φ =
      mean (lawWith (ro ν) p fun _ => none) fun r => φ r.1 := by
  have e := lawWith_abs (h := under Env.closed.answer fun z T => keeps (Z := Empty) (V := fun _ => Unit) ν (.inr z) T) (h' := ro ν)
    Prod.fst (fun z u => ?_) p (fun _ => none, ())
  · rw [LowerBounds.Exact.law, Env.mean_law, aside, serve_via]
    simp only [serve_call]
    erw [mean_pure]
    erw [mean_lawWith_map, mean_lawWith_serve, ← e, mean_map]
  obtain ⟨T, s⟩ := u
  rcases e : T z with _ | v
  · simp only [under, keeps, e, ro_none ν e, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
  · simp only [under, keeps, e, ro_some ν e, lawWith_pure, PMF.pure_map]
theorem mean_outcome (X : Setup) (E : Rho → Mat) (known : X.G.Streams) (points : X.G.H → X.G.Wires)
    (B : Driver X.H E X.G X.ρ (Option Sig)) (φ : Outcome → ℝ≥0∞) :
    mean (outcome X.H E X.C X.cap X.a X.s B) φ = mean (unif X.G.Streams) fun μ =>
      mean (lawWith (play ⟨X, E, μ, known, points⟩) B (start ⟨X, E, μ, known, points⟩)) fun r =>
        φ (result (Y := ⟨X, E, μ, known, points⟩) r.1 r.2.1.2) := by
  rw [outcome, Env.law_map, mean_map, onShares, Env.law_sample_seq, mean_bind]
  refine congrArg _ (funext fun μ => ?_)
  let Y : Trial := ⟨X, E, μ, known, points⟩
  let g (z : X.G.Hash) := call (R := Two (World.plain X.H E).R Hash.Ans) (Sum.inr z)
  have e (x s) : front (fun y : (World.plain X.H E).Q => call (R := Two (World.plain X.H E).R (Hash.Ans (G := X.G))) (Sum.inl y)) g
      (fun x => ((World.plain X.H E).hash x).via fun y => call (R := Two (World.plain X.H E).R (Hash.Ans (G := X.G))) (Sum.inl y))
      (X.a, image X.a.2 X.s) (parties X.ρ X.C X.cap (fun x => ((World.plain X.H E).hash x).via fun y =>
        call (R := Two (World.plain X.H E).R (Hash.Ans (G := X.G))) (Sum.inl y)) X.a X.s μ) x s = (Y.acts x s).via g := by
    rw [acts, Hop.via_front]
    congr 1
    · exact funext fun y => Empty.elim y
    · unfold Hop.sideVia side parties
      dsimp only
      congr 1
      funext y x
      exact (Hop.via_memory g X.C X.cap (fun y => pure (X.H y)) X.a X.s y x).symm
  dsimp only
  rw [funext₂ e, ← via_serve, ← via_map]
  refine (mean_aside _ _ _).trans ?_
  rw [mean_lawWith_map, mean_lawWith_serve]
  rfl
/-- A coupling for each table of hidden streams gives one for the outcome. -/
theorem coupled_outcome (X : Setup) (E : Rho → Mat) (known : X.G.Streams) (points : X.G.H → X.G.Wires)
    {B : Driver X.H E X.G X.ρ (Option Sig)} {p : PMF Outcome}
    (h : ∀ μ, Near ⟨X, E, μ, known, points⟩ ε B (start _) p fun o s b => result o s.1.2 = b) :
    Coupled Eq 1 ε (outcome X.H E X.C X.cap X.a X.s B) p := fun F F' h1 hF => by
  rw [mean_outcome X E known points]
  exact mean_le _ fun μ _ => h μ _ F' (fun _ => h1 _) fun r b e => hF _ b e

/-! ## Further rules -/

theorem Near.likely {α' : Type} {P : Y.Drive α} {s : Y.Full} {p : PMF β} {A : α → Y.Full → β → Prop} {B : α' → Y.Full → β → Prop}
    {f : α → Y.Drive α'} (h : Y.Near ε P s p A) (k : ∀ a s' b, A a s' b → Y.Likely ε' (f a) s' fun a' s'' => B a' s'' b) :
    Y.Near (ε + ε') (P >>= f) s p B := by
  have := h.bind (g := PMF.pure) fun a s' b r => (k a s' b r).toNear
  rwa [PMF.bind_pure] at this
theorem law_closed {Q σ : Type} {R : Q → Type} (g : (y : Q) → σ → PMF (R y × σ)) (p : Prog Empty (fun _ => Unit) α)
    (k : (x : Empty) → Prog Q R Unit) (s : σ) : lawWith g (p.via k) s = (law p).map (·, s) := by
  induction p using Prog.induction_do with
  | hp a => rw [ExactSeeds.Proof.Loop.law_pure, PMF.pure_map]; rfl
  | hs _ l f ih =>
    rw [via_bind, via_sample, lawWith_sample_seq, ExactSeeds.Proof.Loop.law_sample_seq, PMF.map_bind]; simp only [ih]
  | hc x => exact x.elim
/-- An ask that draws values and makes no call. -/
theorem near_ask {x : Y.G.Ask Y.ρ} {p : Prog Empty (fun _ => Unit) β} {f : β → Y.G.Answer Y.ρ × Y.Mem × Y.St}
    {A : Y.G.Answer Y.ρ → Y.Full → β → Prop} (e : Y.acts (.inr x) (m, st) = f <$> p.via (·.elim))
    (h : ∀ b ∈ (law p).support, A (f b).1 ((f b).2, T) b) : Y.Near 0 (ask Y.H Y.E x) ((m, st), T) (law p) A := fun F F' _ hF => by
  rw [law_ask, e, lawWith_map, law_closed, mean_map, mean_map, mean_map, one_mul, add_zero]
  exact mean_mono _ fun b hb => hF _ b (h b hb)
theorem Near.toLikely {P : Y.Drive α} {s : Y.Full} {p : PMF β} {A : α → Y.Full → Prop} (h : Y.Near ε P s p fun a s' _ => A a s') :
    Y.Likely ε P s A := fun F F' h1 hF => by simpa using h F (fun _ => F' ()) h1 fun r _ e => hF r () e

/-- The asks on which the parties follow the rules of the ideal engine. -/
def Passes : Protocol.Ask Y.Γ.N Y.ρ → Prop | .start .. | .approved .. | .reply .. => False | _ => True
theorem rules_eq {x : Protocol.Ask Y.Γ.N Y.ρ} (h : Passes x) (st : Y.St) :
    Y.side.rules x st = (Y.scene.host (.inr x) st).via (·.elim) := by
  refine (Hop.via_memory (G := Y.G) (R' := Hash.Ans) (·.elim) Y.C Y.cap
    (fun y => (pure (Y.H y) : Prog Empty (fun _ => Unit) Out)) Y.a Y.s x st).symm.trans (congrArg _ ?_)
  cases x <;> first | exact h.elim | rfl
/-- Only the offers have changed. -/
def Keeps (m m' : Y.Mem) : Prop := m' = { m with offers := m'.offers }
/-- A loop whose asks each change the memory of one party and nothing else. -/
theorem sure_put (S : Finset Y.G.H) (x : Y.G.H → Protocol.Ask Y.Γ.N Y.ρ) (f : Y.G.H → Protocol.Local Y.Γ.N → Protocol.Local Y.Γ.N)
    (pass : ∀ j, Passes (x j)) (hx : ∀ j m st, ∃ m', Keeps m m' ∧
      Y.acts (.inr (.plain (x j))) (m, st) = (fun y => (.plain y.1, m', y.2)) <$> Y.side.rules (x j) st)
    (h : ∀ j ∈ S \ Y.C, ∀ s : Y.St, s.party j = st.party j → s.batches = st.batches →
      Y.scene.host (.inr (x j)) s = pure (.done, { s with party := update s.party j (f j (st.party j)) })) :
    Y.Likely 0 (toAll Y.H Y.E Y.C S fun j => .plain (x j)) ((m, st), T) fun _ s =>
      s.1.2 = Y.scene.putAll st (S \ Y.C) f ∧ Keeps m s.1.1 ∧ s.2 = T :=
  sure_toAll S _ (fun D s => s.1.2 = Y.scene.putAll st D f ∧ Keeps m s.1.1 ∧ s.2 = T)
    ⟨(ExactSeeds.Proof.Runs.putAll_empty (E := Y.scene) f).symm, rfl, rfl⟩ fun D _ j hj nj ⟨⟨m₁, s⟩, T₁⟩ ⟨e, k, t⟩ => by
    obtain ⟨m', k', e'⟩ := hx j m₁ s
    dsimp only at e k t
    subst e
    rw [rules_eq (pass j), h j hj _ (ExactSeeds.Proof.Runs.putAll_out (E := Y.scene) nj) rfl, via_pure, map_pure] at e'
    refine likely_ask e' ⟨?_, ?_, t⟩
    · dsimp only
      rw [ExactSeeds.Proof.Runs.update_putAll (E := Y.scene)]; rfl
    · unfold Keeps at k k' ⊢
      dsimp only
      rw [k', k]
end ExactSeeds.SlotRuns.Proof.Trial
