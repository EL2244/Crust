import Ml87.Glaze.Centred.Game.Statement.Whole
-- A copy of `Glaze.Centred.Game.Statement.Draws` at the constants of ML-DSA-87.
/-! # Glaze with other draws

`Draws` are the three private draws of a signer in one attempt, and `Draws.scheme` is `scheme₃` with other draws. `Redrawn` is Game 6 of the proof in proofs/glaze.md, taken
on the whole protocol: draws near the exact ones cost a small term, a factor and a power of the advantage. Coins, dealer, matrix, oracles and
masks stay as in `Statement/Whole`. `h` counts the honest members of a pool. It is the `min(T', m)` of that file at the largest listed size `T'` if `T - 1` parties are corrupt, and up to
this size if fewer are. -/
noncomputable section
namespace Glaze.Game
open Common hiding Vec
open Common.Threshold Common.KeyOnly MeasureTheory ProbabilityTheory Function Classical JointTest
open Finset hiding image
open scoped Matrix
variable {Γ : Setting} {ρ : Row} {R : Rotation}

/-! ## The protocol with other draws -/
/-- The draws of a signer for one attempt at one row, in the form of `listed`, `committed` and `scored`, with what it keeps between them. -/
structure RowDraws (ρ : Row) (R : Rotation) where
  (Fixed Latent : Type)
  listed : (Fin 128 → ℤ) → PMF (Entry × Fixed)
  committed : Mat → Pair → Entry × Fixed → Twist R → PMF ((ℤ × Latent) × Pair)
  scored : Pair → (Fin 128 → ℤ) → Latent → Chal → PMF ℤ
def RowDraws.exact (ρ : Row) (R : Rotation) : RowDraws ρ R := ⟨_, _, Game.listed, Game.committed ρ, Game.scored ρ⟩
/-- Such draws for each number of a row, which keep values of one form. -/
structure Draws (Δ : Dealer ρ) (R : Rotation) where
  (Fixed Latent : Type)
  listed : ℕ → (Fin 128 → ℤ) → PMF (Entry × Fixed)
  committed : ℕ → Mat → Pair → Entry × Fixed → Twist R → PMF ((ℤ × Latent) × Pair)
  scored : ℕ → Pair → (Fin 128 → ℤ) → Latent → Chal → PMF ℤ
abbrev Draws.row {Δ : Dealer ρ} (D : Draws Δ R) (t : ℕ) : RowDraws (Δ.row t) R := ⟨_, _, D.listed t, D.committed t, D.scored t⟩
def Draws.exact (Δ : Dealer ρ) (R : Rotation) : Draws Δ R :=
  ⟨_, _, fun _ => Game.listed, fun t => Game.committed (Δ.row t), fun t => Game.scored (Δ.row t)⟩

namespace Draws
variable (D : Draws Γ.Δ Γ.R)
/-- The drawn values of a party. They take the place of those in its `Vault`. -/
structure Store where
  listed : B32 × ℕ → Option (Entry × D.Fixed) := fun _ => none
  drawn : B32 × ℕ → Option ((ℤ × D.Latent) × Pair) := fun _ => none
/-- `Game.operate` with these draws. -/
def operate (k : Public) (i : Party Γ.ρ) : (x : Op Γ) → Vault Γ × D.Store → Calls Γ (x.Ans × Vault Γ × D.Store)
  | .join id S B, (s, t) => do
    if ← ask (.join id S B) then
      let d ← sample (each B.size fun _ => D.listed B.row (Γ.Δ.shape B.row (Γ.Δ.rest s.key S i)))
      let d (n : ℕ) := if h : n < B.size then some (d ⟨n, h⟩) else none
      if ∀ n, ∀ e ∈ d n, e.1.Fits then
        ask (.enter id fun n => (d n).map (·.1))
        pure (true, s, { t with listed := fun x => if x.1 = id then d x.2 else t.listed x })
      else pure (false, s, t)
    else pure (false, s, t)
  | .commit id S B b, (s, t) => do
    let sd ← sample (Common.unif B32); let cm ← ora (.padCommit id i b sd)
    let r ← each B.K fun n => do
      match ← ask (.twist id (B.number b n)), t.listed (id, B.number b n) with
      | some w, some p => do
        let d ← sample (D.committed B.row k.1.2 (Γ.Δ.rest s.key S i) p (w i))
        pure (some d, cellsAt B.rules.ten (image k.1.2 d.2) + (← ora (.cellPad id i b sd n)))
      | _, _ => pure (none, 0)
    pure ((cm, padWith 0 fun n => (r n).2), { s with seed := update s.seed (id, b) sd },
      { t with drawn := fun x => if h : ∃ n : Fin B.K, x = (id, B.number b n) then (r h.choose).1 else t.drawn x })
  | .score id S B n c, (s, t) => do
    match ← ask (.share id n), t.listed (id, n), t.drawn (id, n) with
    | some E, some p, some d => (fun x : ℤ => (E + x, s, t)) <$> sample (D.scored B.row (Γ.Δ.rest s.key S i) p.1.κ d.1.2 c)
    | _, _, _ => pure (0, s, t)
  | .prove id n ct c o, (s, t) => (·, s, t) <$> ask (.prove id n ct c o ((t.drawn (id, n)).elim 0 (·.1.1)))
  | .respond id S n ct c _, (s, t) => do
    let r ← masks (fun l => ora (.mask (s.pair l) ct n)) S i
    pure (modq ((t.drawn (id, n)).elim 0 (·.2.1)) + timesShare (Γ := Γ) c (s.key.share S i) + r, s, t)
  | x, (s, t) => (fun r => (r.1, r.2, t)) <$> Game.operate k i x s
/-- `Game.inner` with these draws. -/
def inner (i : Party Γ.ρ) (run : ℕ) (y : Inner Γ) (t : D.Store) : Calls₂ Γ ((Said Γ × State₂ Γ) × D.Store) :=
  let s := y.2.2
  (fun r => ((r.1.1.1, (s.1.1, r.1.1.2, r.1.2.1), r.2), r.1.2.2)) <$>
    ((control s.1.1 i run y.2.1 s.1.2.1).serve (D.operate s.1.1 i) (s.1.2.2, t)).serve (adapt i s.1.2.2.pair y.1) s.2
/-- `Game.step₂` with these draws. -/
def step₂ (i : Party Γ.ρ) (run : ℕ) (x : Command (types Γ) ⊕ In₂ Γ) (s : State₂ Γ) (t : D.Store) :
    Calls₂ Γ ((Said₂ Γ × State₂ Γ) × D.Store) :=
  (outer i x s).serve (fun | .inl y, t => (·, t) <$> call y | .inr y, t => D.inner i run y t) t
/-- `scheme₃` with these draws. -/
abbrev scheme : Scheme (types Γ) (Bytes ⊕ (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ) (Hashes₃ Γ) := { scheme₃ Γ with
  State := (scheme₃ Γ).State × D.Store
  setup := (fun r => (r.1, fun i => (r.2.1 i, {}), r.2.2)) <$> (scheme₃ Γ).setup
  step i run x _ s := if Empty₃ x then pure (((.inner .refused, none), []), s) else
    (fun r => (((r.1.1.1, r.2.2), []), (r.1.1.2, r.2.1), r.1.2)) <$>
      (D.step₂ i run (x.map id (·.1)) s.1.1 s.2).serve (argue i (x.elim (fun _ _ => none) (·.2))) (s.1.2, none) }
/-- The same log. -/
def log (w : Log D.scheme) : Log (scheme₃ Γ) :=
  ⟨w.pub, w.events.map fun | .step i run x y n => .step i run x y n | .corrupt i => .corrupt i⟩
/-- The caps of `model₃`. -/
def model (Qa Qs Qr : ℕ) : Model D.scheme := { Model.static fun c => c.T - 1 with allows w := (model₃ Γ Qa Qs Qr).allows (D.log w) }
/-- The same adversary against `scheme₃`, move by move. -/
def recast {α : Type} (A : Adversary D.scheme α) : Adversary (scheme₃ Γ) α := fun (pub, st) =>
  let move (x : Move (scheme₃ Γ)) : Prog (Move (scheme₃ Γ)) Move.Reply x.Reply := call x
  (A (pub, fun i => (st i).map (·, {}))).via fun
    | .oracle x => move (.oracle x) | .step i run x => move (.step i run x) | .ideal c x => move (.ideal c x) | .corrupt _ => pure none
variable (C : Finset (Party Γ.ρ)) (n : Numbers) (Qr : ℕ) (A : Adversary D.scheme (Forgery (types Γ)))
/-- The chance of a forgery. -/
def advantage : ℝ := let M := D.model n.Qa n.Qs Qr; M.adv (world₃ Γ).env C (M.unapproved 0) A
def Counted : Prop := ∀ x, Law.Calls Move.isOracle (A x) n.q ∧ Law.Calls (!·.isOracle) (A x) n.qM
end Draws

/-! ## Draws near the exact ones -/
/-- The rest `x/D` passes the key check of the proof with `κ`. -/
def Row.Passes (ρ : Row) (x : Pair) (κ : Fin 128 → ℤ) : Prop := Short κ ∧ (ρ.checked x κ).Passes 60 54.9 0.0159925
/-- Entry, radius, nonce and score of one attempt, where the rule `w` picks the twist and the rule `c` picks the challenge or asks for no score. -/
def RowDraws.shows (D : RowDraws ρ R) (A : Mat) (x : Pair) (κ : Fin 128 → ℤ) (w : Entry → Twist R) (c : Entry → ℤ × Pair → Option Chal) :
    PMF (Entry × (ℤ × Pair) × ℤ) := do
  let p ← D.listed κ; let d ← D.committed A x p (w p.1)
  pure (p.1, (d.1.1, d.2), ← (c p.1 (d.1.1, d.2)).elim (pure 0) (D.scored x p.1.κ d.1.2))
/-- At each matrix with even cosets and each rest that passes, the first two draws lie within `ε` in all of draws under which an attempt has a
divergence of order `a` of at most `d` from the exact attempt, for all rules with admissible challenges. -/
def RowDraws.Near (D : RowDraws ρ R) (ε a d : ℝ) : Prop := ∀ A x κ, Smoothing.Even (1 / 2 ^ 110) (√32 * 941) 941 A → ρ.Passes x κ →
  ∃ listed committed ε₁ ε₂, ε₁ + ε₂ ≤ ε ∧ statDist (D.listed κ) (listed κ) ≤ ε₁ ∧
    (∀ p w, statDist (D.committed A x p w) (committed A x p w) ≤ ε₂) ∧ ∀ w c, (∀ e y, ∀ c' ∈ c e y, Fit c') →
      renyi a (shows (ρ := ρ) { D with listed, committed } A x κ w c) ((exact ρ R).shows A x κ w c) ≤ .ofReal (Real.exp ((a - 1) * d))
/-- The draws of each row in use are near. -/
def Draws.Near {Δ : Dealer ρ} (D : Draws Δ R) (ε a d : ℝ) : Prop := ∀ t, Δ.Uses t → (D.row t).Near ε a d
/-- The size of the largest listed set. -/
def Dealer.largest (Δ : Dealer ρ) : ℕ := ({S | ∃ r, #S = (Δ.row r).T' ∧ Δ.listed S r} : Finset (Finset (Party ρ))).sup card
/-- `h`, a bound on the honest members of a pool. -/
def honest (C : Finset (Party Γ.ρ)) : ℕ := min Γ.Δ.largest (Γ.ρ.N - #C)
/-- The bound on the advantage with other draws in `N` attempts of single parties, for the advantage `x` with exact ones. The first term pays for a matrix that does not smooth. -/
def redrawn (N : ℕ) (ε a d x : ℝ) : ℝ := 2⁻¹ ^ 290 + N * ε + Real.exp (N * d) * x ^ (1 - 1 / a)
/-- **Other draws.** -/
def Redrawn : Prop := ∀ (Γ : Setting) (D : Draws Γ.Δ Γ.R) C (n : Numbers) Qr A (ε a d : ℝ), Γ.Δ.Sound n.R → 0 ≤ ε → 1 < a → 0 ≤ d →
  D.Near ε a d → D.advantage C n Qr A ≤ redrawn (n.Qa * honest C) ε a d (advantage₃ C n Qr (D.recast A))
/-- **With exact draws the copy is `scheme₃`.** -/
def Copies : Prop := ∀ (Γ : Setting) C n Qr A,
  (Draws.exact Γ.Δ Γ.R).advantage C n Qr A = advantage₃ C n Qr ((Draws.exact Γ.Δ Γ.R).recast A)
/-- **The recast keeps the counts.** -/
def RecastCounts : Prop := ∀ (Γ : Setting) (D : Draws Γ.Δ Γ.R) n A, D.Counted n A → Counted₃ n (D.recast A)

/-- **Control.** Draws that always give the radius zero are near at no distance below one and at no divergence. -/
def ZeroRadiusFar : Prop := ∀ ρ ∈ rows, ∀ (R : Rotation) (D : RowDraws ρ R) ε d, ε < 1 →
  (∀ A x p w, ∀ y ∈ (D.committed A x p w).support, y.1.1 = 0) → ¬ D.Near ε 16384 d

end Glaze.Game
