import Glaze.Centred.Streams.Statement
import Glaze.Finer.Game.Proof.Streams.Guess
import Glaze.Centred.Game.Proof.Fixed.FactorCoins
/-! # The layers of a step, with the oracles of the protocol fixed and the streams left open -/
noncomputable section
namespace Glaze.Game.Streams
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open Fixed.Factor (Took Grows)
open scoped ENNReal
variable {Γ : Setting} {P : Routine Γ.Δ Γ.R} (N : Tapes P.draws)

/-! ## Keys -/
inductive Key (Γ : Setting)
  | pool (id : B32) (i : Party Γ.ρ) | salt (id : B32) (i : Party Γ.ρ) | commit (b : Name Γ) | score (b : Name Γ) | start (b : Name Γ)
def key : Ora₅ Γ → Key Γ
  | .pool _ id i .. => .pool id i | .salt _ id i => .salt id i | .commit _ b => .commit b | .score _ b _ => .score b
  | .start _ b _ => .start b | .block _ b => .pool b.1 b.2.1
def Key.owner : Key Γ → Party Γ.ρ | pool _ i | salt _ i => i | commit b | score b | start b => b.2.1
def rank : Stage Γ → ℕ | .fresh => 0 | .committed _ => 1 | .bound .. => 2 | .scored .. => 3 | .proved .. => 4 | .used => 5
def level (l : Ledger Γ) (id : B32) (b : ℕ) : ℕ := (l.pools id).elim 0 fun p => rank (p.stage b)
def Taken (z : Ideal Γ) (id : B32) (i : Party Γ.ρ) : Prop := ∃ B, Took z (id, B) i
/-- The owner of the key, in the state `s`, will not use it. -/
def Spent (s : State₂ Γ) (z : Ideal Γ) : Key Γ → Prop
  | .pool id i => Taken z id i | .salt id _ => ∃ p, s.2 id = some p ∧ 5 ≤ p.step
  | .commit b => 1 ≤ level s.1.2.1 b.1 b.2.2 | .score b => 3 ≤ level s.1.2.1 b.1 b.2.2 | .start b => 4 ≤ level s.1.2.1 b.1 b.2.2
def Held₂ (i : Party Γ.ρ) (s : State₂ Γ) (z : Ideal Γ) : Prop := ∀ id, s.2 id ≠ none → Taken z id i

/-! ## Layers -/
abbrev Open := Prog (Ora₅ Γ) (Ans N)
abbrev Fix (Γ : Setting) := (y : Bytes ⊕ (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ) → Hashes₃ Γ y
abbrev Low (Γ : Setting) := (Kept × Option Opening) × Ideal Γ
variable (g : Fix Γ) (bad : Party Γ.ρ → Prop) (i : Party Γ.ρ) (os : Party Γ.ρ → Option Opening)
def fixing : (y : (Bytes ⊕ (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ) ⊕ Ora₅ Γ) → Open N (Hashes₅ N y) | .inl y => pure (g y) | .inr z => call z
def link₀ : (x : ((Bytes ⊕ (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ) ⊕ Ora₅ Γ) ⊕ Ask₃ Γ) → Ideal Γ →
    Open N (Two (Hashes₅ N) (fun x : Ask₃ Γ => x.1.Ans) x × Ideal Γ)
  | .inl y, z => (·, z) <$> fixing N g y | .inr x, z => sample (ideal₂ bad (some i) x.1 z)
def link₁ : (x : (Bytes ⊕ (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ) ⊕ Ask₃ Γ) → Ideal Γ → Open N (Two (Hashes₃ Γ) (fun x : Ask₃ Γ => x.1.Ans) x × Ideal Γ)
  | .inl y, z => pure (g y, z) | .inr x, z => sample (ideal₂ bad (some i) x.1 z)
/-- A step on streams, and a step with direct draws. -/
def real (run x s) (z : Ideal Γ) := sample (Common.unif B32) >>= fun seed => ((scheme N).step i run x seed s).serve (link₀ N g bad i) z
def direct (run x s) (z : Ideal Γ) := (P.draws.scheme.step i run x () s).serve (link₁ N g bad i) z

variable {N} (u : Supply N) (pair : Party Γ.ρ → B32) (sent : Party Γ.ρ → Option Four) (k : Public) (run : ℕ)
def arg₀ (y : (Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) ⊕ Ask₂ Γ) (l : Low Γ) : Open N (Two (Hashes₂ Γ) Ask₂.Ans y × Low Γ) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (argue u i os y l.1).serve (link₀ N g bad i) l.2
def mid₀ (x : (Bytes ⊕ Ora Γ) ⊕ Ask Γ) (m : Rounds Γ × Low Γ) : Open N (Two (Hashes Γ) Ask.Ans x × Rounds Γ × Low Γ) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (feed u.secrets (adapt i pair sent x m.1) 0).serve (arg₀ g bad i os u) m.2
def top₀ (x : Op Γ) (a : ((Vault Γ × P.draws.Store) × ℕ) × Rounds Γ × Low Γ) :
    Open N (x.Ans × ((Vault Γ × P.draws.Store) × ℕ) × Rounds Γ × Low Γ) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (operate u k i x a.1).serve (mid₀ g bad i os u pair sent) a.2
def inner₀ (y : Inner Γ) (a : P.draws.Store × Low Γ) : Open N ((Said Γ × State₂ Γ) × P.draws.Store × Low Γ) :=
  let s := y.2.2
  (fun r => ((r.1.1, (s.1.1, r.1.2, r.2.1.1.1), r.2.2.1), r.2.1.1.2, r.2.2.2)) <$>
    (control s.1.1 i run y.2.1 s.1.2.1).serve (top₀ g bad i os u s.1.2.2.pair y.1 s.1.1) (((s.1.2.2, a.1), 0), s.2, a.2)
def outer₀ : (y : ((Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) ⊕ Ask₂ Γ) ⊕ Inner Γ) → P.draws.Store × Low Γ → Open N (Steps.Ans Γ y × P.draws.Store × Low Γ)
  | .inl y, a => (fun r => (r.1, a.1, r.2)) <$> arg₀ g bad i os u y a.2 | .inr y, a => inner₀ g bad i os u run y a
def body₀ (x) (s : State₂ Γ) (a : P.draws.Store × Low Γ) := (feed u.secrets (outer i x s) 0).serve (outer₀ g bad i os u run) a
variable (N)
def arg₁ (y : (Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) ⊕ Ask₂ Γ) (l : Low Γ) : Open N (Two (Hashes₂ Γ) Ask₂.Ans y × Low Γ) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (Game.argue i os y l.1).serve (link₁ N g bad i) l.2
def mid₁ (x : (Bytes ⊕ Ora Γ) ⊕ Ask Γ) (m : Rounds Γ × Low Γ) : Open N (Two (Hashes Γ) Ask.Ans x × Rounds Γ × Low Γ) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (adapt i pair sent x m.1).serve (arg₁ N g bad i os) m.2
def top₁ (x : Op Γ) (a : (Vault Γ × P.draws.Store) × Rounds Γ × Low Γ) : Open N (x.Ans × (Vault Γ × P.draws.Store) × Rounds Γ × Low Γ) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (P.draws.operate k i x a.1).serve (mid₁ N g bad i os pair sent) a.2
def inner₁ (y : Inner Γ) (a : P.draws.Store × Low Γ) : Open N ((Said Γ × State₂ Γ) × P.draws.Store × Low Γ) :=
  let s := y.2.2
  (fun r => ((r.1.1, (s.1.1, r.1.2, r.2.1.1), r.2.2.1), r.2.1.2, r.2.2.2)) <$>
    (control s.1.1 i run y.2.1 s.1.2.1).serve (top₁ N g bad i os s.1.2.2.pair y.1 s.1.1) ((s.1.2.2, a.1), s.2, a.2)
def outer₁ : (y : ((Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) ⊕ Ask₂ Γ) ⊕ Inner Γ) → P.draws.Store × Low Γ → Open N (Steps.Ans Γ y × P.draws.Store × Low Γ)
  | .inl y, a => (fun r => (r.1, a.1, r.2)) <$> arg₁ N g bad i os y a.2 | .inr y, a => inner₁ N g bad i os run y a
def body₁ (x) (s : State₂ Γ) (a : P.draws.Store × Low Γ) := (outer i x s).serve (outer₁ N g bad i os run) a
/-- The seed and the read of a step. -/
def supplied (K : B32 → ℕ) (x : Command (types Γ) ⊕ In₂ Γ) : Open N (Supply N) := sample (Common.unif B32) >>= fun seed =>
  match x with
  | .inr (.pool1 id _ B) => (fun x => { fixing := along x.1, seeds := along x.2.1, salts := along x.2.2.1, secrets := along x.2.2.2 }) <$>
      call (R := Ans N) (.pool seed id i B.blocks B.K)
  | .inr (.pool5 id _) => (fun x => { secrets _ := x }) <$> call (R := Ans N) (.salt seed id i)
  | .inr (.commit id b) => (fun x => { tape := some x }) <$> call (R := Ans N) (.commit seed (id, i, b))
  | .inr (.score id b _) => (fun x => { dithers := along x }) <$> call (R := Ans N) (.score seed (id, i, b) (K id))
  | .inr (.prove id b k _) => (fun x => { start := x }) <$> call (R := Ans N) (.start seed (id, i, b) k)
  | _ => pure {}
/-- The attempts in a block of each pool that the party holds. -/
abbrev sizes (s : State₂ Γ) (id : B32) : ℕ := (s.1.2.1.pools id).elim 0 (·.order.K)

theorem raised_link {α : Type} (p : Calls₃ Γ α) (z) : (raised N p).serve (link₀ N g bad i) z = p.serve (link₁ N g bad i) z := by
  rw [raised, serve_via]
  refine congrArg (p.serve · z) (funext fun y => funext fun z => ?_)
  rcases y with y | y <;> exact serve_call ..
/-- The end of a step. -/
def shaped (r : (Said₂ Γ × State₂ Γ) × P.draws.Store × Low Γ) : ((P.draws.scheme.Out × List (Note (types Γ))) × P.draws.scheme.State) × Ideal Γ :=
  ((((r.1.1, r.2.2.1.2), []), (r.1.2, r.2.2.1.1), r.2.1), r.2.2.2)
theorem real_body {x} (e : ¬ Empty₃ x) (s z) : real N g bad i run x s z = shaped <$> (supplied N i (sizes s.1.1) (x.map id (·.1)) >>= fun u =>
    body₀ g bad i (x.elim (fun _ _ => none) (·.2)) u run (x.map id (·.1)) s.1.1 (s.2, (s.1.2, none), z)) := by
  have body (os u x) : (((step₂ u i run x s.1.1 s.2).serve (argue u i os) (s.1.2, none)).serve (link₀ N g bad i) z) =
      (fun r => (((r.1, r.2.1), r.2.2.1), r.2.2.2)) <$> body₀ g bad i os u run x s.1.1 (s.2, (s.1.2, none), z) := by
    rw [serve_serve_pair, step₂, serve_serve_pair, Functor.map_map, body₀]
    refine congrArg (fun h => _ <$> Prog.serve h _ _) (funext fun y => funext fun a => ?_)
    rcases y with y | ⟨sent, y, s⟩
    · simp only [serve_map, serve_call, Functor.map_map, outer₀, arg₀]
    · simp only [serve_map, outer₀, inner₀]
      rw [serve_serve_pair, serve_serve_pair]
      simp only [Functor.map_map]; rfl
  simp only [real, supplied, if_neg e, serve_seq, serve_map, _root_.map_bind, LawfulMonad.bind_assoc]
  refine bind_congr fun seed => ?_
  generalize x.map id (·.1) = y, x.elim (fun _ _ => none) (·.2) = os
  have (z' : Ora₅ Γ) : (ora₅ N z').serve (link₀ N g bad i) z = (·, z) <$> call z' := serve_call ..
  rcases y with y | y
  · simp only [supply, serve_pure, pure_bind, body, Functor.map_map]; rfl
  cases y <;> simp only [supply, serve_pure, pure_bind, serve_map, this, bind_map_left, body, Functor.map_map] <;> rfl
theorem direct_body {x} (e : ¬ Empty₃ x) (s z) : direct N g bad i run x s z = shaped <$>
    body₁ N g bad i (x.elim (fun _ _ => none) (·.2)) run (x.map id (·.1)) s.1.1 (s.2, (s.1.2, none), z) := by
  simp only [direct, if_neg e, serve_map]
  rw [serve_serve_pair, Draws.step₂, serve_serve_pair, Functor.map_map, Functor.map_map, body₁]
  refine congrArg (fun h => _ <$> Prog.serve h _ _) (funext fun y => funext fun a => ?_)
  rcases y with y | ⟨sent, y, s⟩
  · simp only [serve_map, serve_call, Functor.map_map, outer₁, arg₁]
  · simp only [serve_map, outer₁, inner₁, Draws.inner]
    rw [serve_serve_pair, serve_serve_pair]
    simp only [Functor.map_map]; rfl

/-! ## The parts -/
abbrev Sims {α : Type} := Sim (α := α) (law N) key ((2 : ℝ≥0∞) ^ 256)⁻¹
/-- The step for the input `x` uses at most a key of its party that was not spent, and spends it. -/
def Matches (x : Command (types Γ) ⊕ In₂ Γ) : Prop := ∀ (s : State₂ Γ) (a : P.draws.Store × Low Γ) (S : Set (Key Γ)),
  (∀ κ ∈ S, κ.owner = i → Spent s a.2.2 κ) →
  Sims N S (supplied N i (sizes s) x >>= fun u => body₀ g bad i os u run x s a) (body₁ N g bad i os run x s a)
    fun r S' => ∀ κ ∈ S', κ ∈ S ∨ κ.owner = i ∧ Spent r.1.2 r.2.2.2 κ
/-- A spent key stays spent. -/
def Stays : Prop := ∀ x (s : State₂ Γ) (a : P.draws.Store × Low Γ), Held₂ i s a.2.2 →
  Ends (fun r => Held₂ i r.1.2 r.2.2.2 ∧ Grows a.2.2 r.2.2.2 ∧ ∀ κ, Spent s a.2.2 κ → Spent r.1.2 r.2.2.2 κ) (body₁ N g bad i os run x s a)

end Glaze.Game.Streams
