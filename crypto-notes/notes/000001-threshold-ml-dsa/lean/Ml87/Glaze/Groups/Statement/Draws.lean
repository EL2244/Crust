import Ml87.Glaze.Groups.Statement.Dealt
-- A copy of `Ml87.Glaze.Joined.Statement.Draws` for keys on small groups.
/-! # The joined form with other draws

`Draws` are the three private draws of a signer in one attempt and the two draws of a trial of the test. `Draws.argued` is the protocol of `Statement/Extract` with these draws. `Redrawn` is the step of
Corollary A1, taken on the whole protocol: draws near the exact ones cost a small term, a factor and a power of the advantage, with one use of Hölder's inequality for attempts and trials.

**Differences from proofs/glaze-joined.md.** The proof of Corollary A1 there changes the draws where proofs are ideal. Here the power falls on the whole
advantage, and the price covers entry, radius, mask and verdict as if they showed. All
`N - #C` honest parties count, since a session need not tie a set to its name. The matrix of a trial comes from the oracle here, so each test is priced at its
cap of `2¹²` trials, where that proof stops
the game at `2 Q_t M / p_b` trials. Coins, dealer, oracles and masks stay as in `Statement/Extract`. -/
noncomputable section
namespace Glaze.Game.Joined
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Matrix
open Finset hiding image
variable {Γ : Setting} {R : Rotation}

/-! ## The protocol with other draws -/
/-- The draws of a signer for one attempt at one line, in the form of `listed`, `committed` and `scored`, with what it keeps between them. -/
structure LineDraws (R : Rotation) where
  (Fixed Latent : Type)
  listed : (Fin 128 → ℤ) → PMF (Entry × Fixed)
  committed : Mat → Pair → Entry × Fixed → Twist R → PMF ((ℤ × Latent) × Pair)
  scored : Pair → (Fin 128 → ℤ) → Latent → Chal → PMF ℤ
def LineDraws.exact (L : Line) (R : Rotation) : LineDraws R := ⟨_, _, Joined.listed, Joined.committed L, Joined.scored L⟩
/-- The draws of a trial: the mask `y`, and the verdict on `y` and `z`. -/
structure Tester where (mask : PMF (Fin 70 → ℤ)) (keeps : (Fin 70 → ℤ) → (Fin 70 → ℤ) → PMF Bool)
def Tester.exact : Tester := ⟨testMask, Joined.keeps⟩
/-- Draws for each number of a row, which keep values of one form, and those of the test. -/
structure Draws (R : Rotation) where
  (Fixed Latent : Type)
  listed : ℕ → (Fin 128 → ℤ) → PMF (Entry × Fixed)
  committed : ℕ → Mat → Pair → Entry × Fixed → Twist R → PMF ((ℤ × Latent) × Pair)
  scored : ℕ → Pair → (Fin 128 → ℤ) → Latent → Chal → PMF ℤ
  test : Tester
abbrev Draws.line (D : Draws R) (t : ℕ) : LineDraws R := ⟨_, _, D.listed t, D.committed t, D.scored t⟩
def Draws.exact (Γ : Setting) : Draws Γ.R := ⟨_, _, fun _ => Joined.listed, fun t => Joined.committed (Γ.line t), fun t => Joined.scored (Γ.line t), .exact⟩

namespace Tester
variable (T : Tester)
/-- `Page.trial`, `Made.prove` and `argue` with these draws. -/
def trial (g : Page) (b : Name Γ) (s : Shown) (o : Opened × B32) (a : Fin 257 → ℤ) : Code₃ Γ (Option ((Fin 70 → Score) × Wide × (Fin 70 → ℤ))) := do
  let y ← sample T.mask; let d (j : Fin 70) : Score := y j - held g.sealed.col (spot (533 + j))
  let G : Wide ← ora₃ (.matrix ⟨b, g.front.tree.top, g.front.test, .early s o.1 o.2 d⟩); let z := y + G *ᵥ a
  pure (if ← sample (T.keeps y z) then some (d, G, z) else none)
def prove (m : Made) (id : Sid) (i : Party Γ.ρ) (s : FullClaim Γ) (r : ℤ) : Code₃ Γ (Option (Trial × Opening)) :=
  let b : Name Γ := (id, i, s.n / m.K)
  (m.page b.2.2).elim (pure none) fun g => (anyOf (Able Γ m.sheet s r)).elim (pure none) fun (x, w) => do
    let o := g.leaf (s.n % m.K); let u := held g.sealed.col
    (← trials (T.trial g b s.shown o x.entry.a) 4096 1).elim (pure none) fun (count, d, G, z) => do
      let later : Later := fun c => w c - u c; let bits (i : Fin 215) : Bool := w (spot (603 + i)) ≠ u (spot (603 + i))
      let π ← g.sealed.prove g.front b ⟨s.shown, o.1, o.2, d, G, z, later, bits⟩
      pure (some ((count, G, z), ⟨o.1, o.2, d, z, later, bits, π, g.tree.path (Nat.clog 2 m.K) (s.n % m.K)⟩))
def argue (i : Party Γ.ρ) (os : Party Γ.ρ → Option Evidence) : (y : (Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) ⊕ Ask₂ Γ) → Kept × Option Evidence →
    Calls₃ Γ (Two (Hashes₂ Γ) Ask₂.Ans y × Kept × Option Evidence)
  | .inr (.inr (.prove r c radius _)), s => (fun o => (o.map (·.1), s.1, o.map fun o => .inl o.2)) <$>
      (s.1.2 r.1).elim (pure none) fun m => proving (T.prove m r.1 i c radius)
  | y, s => Joined.argue i os y s
end Tester

namespace Draws
variable (D : Draws Γ.R)
/-- The drawn values of a party. They take the place of those in its `Vault`. -/
structure Store where
  listed : Sid × ℕ → Option (Entry × D.Fixed) := fun _ => none
  drawn : Sid × ℕ → Option ((ℤ × D.Latent) × Pair) := fun _ => none
/-- `operate` with these draws. -/
def operate (k : Public) (i : Party Γ.ρ) : (x : Op Γ) → Vault Γ × D.Store → Calls Γ (x.Ans × Vault Γ × D.Store)
  | .join id S B, (s, t) => do
    if ← ask (.join id S B) then
      let d ← sample (each B.size fun _ => D.listed B.row (Γ.Δ.shape B.row (Γ.Δ.rest s.key S i)))
      let d : ℕ → Option _ := padWith none fun n => some (d n)
      ask (.enter id fun n => (d n).map fun e => ⟨e.1, 0, 0⟩)
      pure (true, s, { t with listed := fun x => if x.1 = id then d x.2 else t.listed x })
    else pure (false, s, t)
  | .commit id S B b, (s, t) => do
    let sd ← sample (Common.unif B32); let cm ← ora (.padCommit id i b sd); let w ← ask (.spin id b)
    let r ← each B.K fun n => do
      match w, t.listed (id, B.number b n) with
      | some w, some p => do
        let d ← sample (D.committed B.row k.1.2 (Γ.Δ.rest s.key S i) p ((w i).at n))
        pure (some d, cells (image k.1.2 d.2) + (← ora (.cellPad id i b sd n)))
      | _, _ => pure (none, 0)
    pure ((cm, padWith 0 fun n => (r n).2), { s with seed := update s.seed (id, b) sd },
      { t with drawn := fun x => if h : ∃ n : Fin B.K, x = (id, B.number b n) then (r h.choose).1 else t.drawn x })
  | .score id S B n c, (s, t) => do
    match ← ask (.share id n), t.listed (id, n), t.drawn (id, n) with
    | some E, some p, some d => (fun x : ℤ => (E + x, s, t)) <$> sample (D.scored B.row (Γ.Δ.rest s.key S i) p.1.κ d.1.2 c)
    | _, _, _ => pure (0, s, t)
  | .prove id n ct x o, (s, t) => do
    let ℓ := (← ask (.link id (n / 4))).elim 0 (·.2 i)
    (fun ok : Bool => (if ok then some ℓ else none, s, t)) <$> ask (.prove id ⟨n, i, ct, x, o, ℓ⟩ ((t.drawn (id, n)).elim 0 (·.1.1)))
  | .respond id S n _ label x .., (s, t) => do
    let r ← masks (fun l => ora (.mask (s.pair l) label)) S i
    pure (modp ((t.drawn (id, n)).elim 0 (·.2.1)) + timesShare (Γ := Γ) x.2 (s.key.share S i) + r, s, t)
  | x, (s, t) => (fun r => (r.1, r.2, t)) <$> Joined.operate k i x s
/-- `inner`, `step₂` and `step₃` with these draws. -/
def inner (i : Party Γ.ρ) (run : ℕ) (y : Inner Γ) (t : D.Store) : Calls₂ Γ ((Said Γ × State₂ Γ) × D.Store) :=
  let s := y.2.2
  (fun r => ((r.1.1.1, (s.1.1, r.1.1.2, r.1.2.1), r.2), r.1.2.2)) <$>
    ((control s.1.1 i run y.2.1 s.1.2.1).serve (D.operate s.1.1 i) (s.1.2.2, t)).serve (adapt false i s.1.2.2.pair y.1) s.2
def step₂ (i : Party Γ.ρ) (run : ℕ) (x : Command (types Γ) ⊕ In₂ Γ) (s : State₂ Γ) (t : D.Store) : Calls₂ Γ ((Said₂ Γ × State₂ Γ) × D.Store) :=
  (outer i x s).serve (fun | .inl y, t => (·, t) <$> call y | .inr y, t => D.inner i run y t) t
def step₃ (i : Party Γ.ρ) (run : ℕ) (x : Command (types Γ) ⊕ In₃ Γ) (s : (State₂ Γ × Kept) × D.Store) : Calls₃ Γ (Said₃ Γ × (State₂ Γ × Kept) × D.Store) :=
  (fun r => ((r.1.1.1, r.2.2), (r.1.1.2, r.2.1), r.1.2)) <$>
    (D.step₂ i run (x.map id (·.1)) s.1.1 s.2).serve (D.test.argue i (x.elim (fun _ _ => none) (·.2))) (s.1.2, none)
variable (S : Session Γ)
/-- The protocol over the session `S` with these draws, as a protocol under the layer of names. -/
abbrev argued : Below Γ := { Joined.argued Γ S with
  State := (State₂ Γ × Kept) × D.Store
  setup := (fun r => (r.1, fun i => (r.2.1 i, {}), r.2.2)) <$> (scheme₃ Γ S).setup
  step i run x _ s := (fun r => ((r.1, []), r.2)) <$> (D.step₃ i run x s).via fun
    | .inl y => call (R := Two (Hashes₃ Γ) S.Ans₃) (.inl y) | .inr y => call (R := Two (Hashes₃ Γ) S.Ans₃) (.inr (.inr y)) }
variable {S}
/-- The same adversary beside exact draws, move by move. -/
def recast {α : Type} (A : Adversary (D.argued S).scheme α) : Adversary (Joined.argued Γ S).scheme α := fun (pub, st) =>
  let move (x : Move (Joined.argued Γ S).scheme) : Prog (Move (Joined.argued Γ S).scheme) Move.Reply x.Reply := call x
  (A (pub, fun i => (st i).map (·, {}))).via fun
    | .oracle x => move (.oracle x) | .step i run x => move (.step i run x) | .ideal c x => move (.ideal c x) | .corrupt _ => pure none
end Draws

/-! ## Draws near the exact ones -/
/-- Entry, radius, nonce and score of one attempt, where the rule `w` picks the twist and the rule `c` picks the challenge or asks for no score. -/
def LineDraws.shows (D : LineDraws R) (A : Mat) (x : Pair) (κ : Fin 128 → ℤ) (w : Entry → Twist R) (c : Entry → ℤ × Pair → Option Chal) : PMF (Entry × (ℤ × Pair) × ℤ) := do
  let p ← D.listed κ; let d ← D.committed A x p (w p.1)
  pure (p.1, (d.1.1, d.2), ← (c p.1 (d.1.1, d.2)).elim (pure 0) (D.scored x p.1.κ d.1.2))
/-- At each matrix with even cosets and each rest that passes, the first two draws lie within `ε` in all of draws under which an attempt has a divergence of order `a` of at most `d` from the exact
attempt, for all rules with admissible challenges. -/
def LineDraws.Near (D : LineDraws R) (L : Line) (ε a d : ℝ) : Prop := ∀ A x κ, Smoothing.Even (1 / 2 ^ 110) (√32 * 941) 941 A → L.Passes x κ →
  ∃ listed committed ε₁ ε₂, ε₁ + ε₂ ≤ ε ∧ statDist (D.listed κ) (listed κ) ≤ ε₁ ∧ (∀ p w, statDist (D.committed A x p w) (committed A x p w) ≤ ε₂) ∧
    ∀ w c, (∀ e y, ∀ c' ∈ c e y, Fit c') → renyi a (shows { D with listed, committed } A x κ w c) ((exact L R).shows A x κ w c) ≤ .ofReal (Real.exp ((a - 1) * d))
/-- Mask and verdict have divergences from the exact ones that sum to at most `d`. -/
def Tester.Near (T : Tester) (a d : ℝ) : Prop := ∃ d₁ d₂, 0 ≤ d₁ ∧ 0 ≤ d₂ ∧ d₁ + d₂ ≤ d ∧ renyi a T.mask testMask ≤ .ofReal (Real.exp ((a - 1) * d₁)) ∧
  ∀ y z, renyi a (T.keeps y z) (Joined.keeps y z) ≤ .ofReal (Real.exp ((a - 1) * d₂))
/-- The draws of each row in use are near, and so are those of the test. -/
def Draws.Near (D : Draws Γ.R) (ε a d d' : ℝ) : Prop := (∀ t, Γ.Δ.Uses t → (D.line t).Near (Γ.line t) ε a d) ∧ D.test.Near a d'
/-- The bound on the advantage with other draws in `N` attempts of single parties and `Qt` tests, for the advantage `x` with exact ones. The first term pays for a matrix that does not smooth. -/
def redrawn (N Qt : ℕ) (ε a d d' x : ℝ) : ℝ := 2⁻¹ ^ 290 + N * ε + Real.exp (N * d + 4096 * Qt * d') * x ^ (1 - 1 / a)
/-- **Other draws**, over each session. -/
def Redrawn : Prop := ∀ (Γ : Setting) (S : Session Γ) (D : Draws Γ.R) C (n : Numbers) Qt (A : Adversary (D.argued S).scheme (Forgery (types Γ))) (ε a d d' : ℝ),
  Γ.Sound n.R → Γ.Tests C n.Qa Qt → 0 ≤ ε → 1 < a → 0 ≤ d → D.Near ε a d d' →
  (D.argued S).advantage n C A ≤ redrawn (n.Qa * (Γ.ρ.N - #C)) Qt ε a d d' ((argued Γ S).advantage n C (D.recast A))
/-- **With exact draws the copy has the chance of a forgery of the protocol itself.** -/
def Copies : Prop := ∀ (Γ : Setting) (S : Session Γ) C n A, ((Draws.exact Γ).argued S).advantage n C A = (argued Γ S).advantage n C ((Draws.exact Γ).recast A)
/-- **The recast keeps the counts.** -/
def RedrawnCounts : Prop := ∀ (Γ : Setting) (S : Session Γ) (D : Draws Γ.R) n (A : Adversary (D.argued S).scheme (Forgery (types Γ))), Moves n A → Moves n (D.recast A)
/-- **Control.** A test whose mask is zero is not near at the order `2¹⁴` and the divergence 1. -/
def ZeroMaskFar : Prop := ∀ T : Tester, T.mask = pure 0 → ¬ T.Near 16384 1

end Glaze.Game.Joined
