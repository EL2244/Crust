import ExactSeeds.SlotBatch.Proof.Joined.KeysPlan
import Common.Tools.OracleTable
/-! # Many keys: tools for the two ends of the proof -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Keys.Ends
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Setting (Call Hash)
open scoped ENNReal

section General
variable {Q Z α σ τ β : Type} {R : Q → Type} {V : Z → Type}
/-- A part of the state that no answer reads or changes. -/
theorem lawWith_still (g : (x : Q) → σ → PMF (R x × σ)) (p : Prog Q R α) (s : σ) (w : τ) :
    lawWith (fun x (u : σ × τ) => (g x u.1).map fun r => (r.1, r.2, u.2)) p (s, w) = (lawWith g p s).map fun r => (r.1, r.2, w) := by
  induction p generalizing s with
  | ret a => simp only [lawWith, PMF.pure_map]
  | draw l k ih => simp only [lawWith, PMF.map_bind, ih]
  | ask x k ih => simp only [lawWith, PMF.map_bind, PMF.bind_map, ← ih]; rfl
theorem under_abs {Q' σ' : Type} {R' : Q' → Type} (g : (y : Q') → τ → PMF (R' y × τ)) {k : (x : Q) → σ → Prog Q' R' (R x × σ)}
    {k' : (x : Q) → σ' → Prog Q' R' (R x × σ')} (f : σ → σ') {x : Q} {s : σ} (e : (fun r => (r.1, f r.2)) <$> k x s = k' x (f s))
    (t : τ) : (under g k x (s, t)).map (fun r => (r.1, f r.2.1, r.2.2)) = under g k' x (f s, t) := by
  simp only [under, ← e, lawWith_map, PMF.map_comp]
  rfl
/-- Private oracles under any host. -/
theorem lawWith_keeps (g : (x : Q) → σ → PMF (R x × σ)) (ν : (z : Z) → PMF (V z)) (p : Prog Z V α)
    (T : Tab V) (s : σ) :
    lawWith g ((p.via fun z => call (R := Two R V) (.inr z)).serve (keeps ν) T) s =
      (lawWith (ro ν) p T).map fun r => (r, s) := by
  induction p using Prog.induction_do generalizing T with
  | hp a => simp only [via_pure, serve_pure, lawWith_pure, PMF.pure_map]
  | hs β l k ih =>
    simp only [via_bind, via_sample, serve_seq, serve_sample, bind_map_left, lawWith_sample_seq, ih, PMF.map_bind]
  | hc z k ih =>
    simp only [via_bind, via_call, serve_seq, serve_call, lawWith_call_seq, PMF.map_bind]
    cases e : T z with
    | some v =>
      simp only [keeps, ro_some ν e, e, pure_bind, PMF.pure_bind]
      exact ih v T
    | none =>
      simp only [keeps, ro_none ν e, e, bind_map_left, lawWith_sample_seq, PMF.bind_map]
      exact congrArg _ (funext fun v => ih v _)
/-- The host `g`, with its first state drawn at the first call. -/
def lazily (g : (x : Q) → σ → PMF (R x × σ)) (start : PMF σ) (x : Q) (u : Option σ) : PMF (R x × Option σ) :=
  ((u.elim start pure).bind (g x)).map fun z => (z.1, some z.2)
theorem mean_lazily (g : (x : Q) → σ → PMF (R x × σ)) (start : PMF σ) (see : σ → β) (b : β) (hb : ∀ s ∈ start.support, see s = b)
    (p : Prog Q R α) (φ : α → β → ℝ≥0∞) :
    mean start (fun s => mean (lawWith g p s) fun r => φ r.1 (see r.2)) =
      mean (lawWith (lazily g start) p none) fun r => φ r.1 (r.2.elim b see) := by
  have later (p : Prog Q R α) (s : σ) : mean (lawWith g p s) (fun r => φ r.1 (see r.2)) =
      mean (lawWith (lazily g start) p (some s)) fun r => φ r.1 (r.2.elim b see) := by
    rw [← lawWith_abs (h := g) some (fun x s => by simp [lazily, Option.elim, pure, PMF.pure_bind]) p s, mean_map]
    rfl
  induction p with
  | ret a =>
    simp only [lawWith, mean_pure]
    exact (mean_congr _ fun s hs => by rw [hb s hs]; rfl).trans (mean_const _ _)
  | draw l k ih =>
    simp only [lawWith, mean_bind]
    rw [mean_comm]
    exact congrArg _ (funext ih)
  | ask x k _ =>
    simp only [lawWith, mean_bind, lazily, mean_map, Option.elim, later]
end General

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G}
section Parties
variable {Q τ : Type} {R : Q → Type} (engine : (c : S.E.Call) → Prog Q R (Call.Ans S.E c)) (C : Finset G.H)
  (below : (kid : S.Kid) → (G.H → G.Wires) → (x : kid.J.Calls) → τ → Prog Q R (kid.J.Answers x × τ))
/-- The engine, and what runs under keys, as one host. -/
def both : (c : S.Down) → τ → Prog Q R (c.Ans × τ)
  | .inl c, w => (·, w) <$> engine c
  | .inr ⟨kid, key, x⟩, w => below kid key x w
theorem parties_serve (x : S.Calls) (m : S.Memory) (w : τ) :
    (fun r => (r.1.1, r.1.2.1, r.2)) <$> (parties C x (m, ())).serve (both engine below) w = host engine C below x (m, w) := by
  rcases x with z | x
  · simp [parties, host, both]
  cases x with
  | fix t => simp [parties, host, both]
  | draw i =>
    simp only [parties, host, both, serve_map, serve_call, Functor.map_map]
    exact congrArg (· <$> _) (funext fun a => by cases a <;> rfl)
  | start i y =>
    simp only [parties, host, both, serve_map, serve_call, Functor.map_map]
    exact congrArg (· <$> _) (funext fun a => by rcases a with _ | ⟨_, _⟩ <;> rfl)
  | join i n y =>
    simp only [parties, host]
    split
    · simp only [both, serve_map, serve_call, Functor.map_map]
      exact congrArg (· <$> _) (funext fun a => by cases a <;> rfl)
    · rfl
  | round i n y =>
    simp only [parties, host]
    split
    · simp only [both, serve_map, serve_call, Functor.map_map]
      exact congrArg (· <$> _) (funext fun a => by cases a <;> rfl)
    · rfl
  | verdict i n y =>
    simp only [parties, host]
    split
    · simp only [both, serve_seq, serve_call, bind_map_left, map_bind]
      exact congrArg _ (funext fun _ => congrArg _ (funext fun a => by cases a <;> rfl))
    · rfl
  | under kid y =>
    simp only [parties, host]
    split
    · simp [both]
    · rfl
theorem serve_host {α : Type} (B : S.Caller α) (m : S.Memory) (w : τ) :
    (fun r => (r.1.1, r.1.2.1, r.2)) <$> (B.serve (parties C) (m, ())).serve (both engine below) w =
      B.serve (host engine C below) (m, w) := by
  rw [serve_serve_pair, Functor.map_map]
  exact serve_abs (fun u : (S.Memory × Unit) × τ => (u.1.1, u.2)) (fun x u => by
    rw [Functor.map_map]; exact parties_serve engine C below x u.1.1 u.2) B ((m, ()), w)
end Parties

/-- A call of the engine under a host that hands such calls to the ideal step and keeps a further state, seen through `see`. -/
theorem upper_engine {γ β : Type} (g : (c : Low S) → γ → PMF (Low.Ans S c × γ)) (desk : γ → Desk S × Tape S) (see : γ → β)
    (o : Option (Rho × Pair)) (k : ℕ)
    (hg : ∀ z u, (g (.inl z) u).map (fun r => (r.1, desk r.2, see r.2)) = (base o k z (desk u)).map fun r => (r.1, r.2, see u))
    (c : S.E.Call) (u : Upper S) (y : γ) :
    (under g upper (.inl c) (u, y)).map (fun r => (r.1, r.2.1, desk r.2.2, see r.2.2)) =
      (lawWith (base o k) (layers c u) (desk y)).map fun r => (r.1.1.1, (r.1.1.2, r.1.2), r.2, see y) := by
  have e := lawWith_abs (h := fun z u => g (.inl z) u) (fun u => (desk u, see u))
    (h' := fun z (v : (Desk S × Tape S) × β) => (base o k z v.1).map fun r => (r.1, r.2, v.2)) hg (layers c u) y
  rw [lawWith_still] at e
  have e' := congrArg (PMF.map fun r => (r.1.1.1, ((r.1.1.2, r.1.2) : Upper S), r.2)) e
  rw [PMF.map_comp, PMF.map_comp] at e'
  refine Eq.trans ?_ e'
  simp only [under, upper, lawWith_map, lawWith_via, lawWith_call, PMF.map_comp]
  rfl
end ExactSeeds.SlotBatch.Joined.Proof.Keys.Ends
