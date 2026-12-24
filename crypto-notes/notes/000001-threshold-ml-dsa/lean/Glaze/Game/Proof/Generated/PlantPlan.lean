import Glaze.Game.Statement.Generated
import Glaze.Game.Proof.Pool.Defs
/-! # The hops from key generation to shifted deals

The *caller* holds the adversary, the log and `control₅`. The *machine* answers its calls. It notes what happened on each view of step 1, and it raises
`stop` when a call comes out of order. Its five levels lead from the parties' code to the simulator.

1. The parties' code.
2. Honest commitments are uniform, and coins and fresh strings are drawn when they open.
3. Digests, pieces, noises and pair keys that `C` lacks lie in tables apart.
4. A deal is written into the oracles when the last honest coin opens.
5. The honest openings are drawn from their two sums. -/
noncomputable section
namespace Glaze.Game.Generated.Plant
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} {R : ℕ}

abbrev Hash₃ (Γ : Setting) := Bytes ⊕ (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ
abbrev OnHash (Γ : Setting) := Prog (Hash₃ Γ) (Hashes₃ Γ)
inductive Inner (Γ : Setting)
  | hash (z : Hash₃ Γ) | ora (z : Ora₅ Γ.ρ) | ask (c : Option (Party Γ.ρ)) (x : Ask₅ Γ) | act (i : Party Γ.ρ) (run : ℕ) (x : Op₅ Γ)
abbrev Inner.Ans : Inner Γ → Type | hash z => Hashes₃ Γ z | ora z => z.Ans | ask _ x => x.Ans | act _ _ x => x.Ans
abbrev Result (Γ : Setting) := Ident Γ.ρ × Bytes × Sig
abbrev Caller (Γ : Setting) := Prog (Inner Γ) Inner.Ans (Result Γ)
variable (test : Pair → Prop) (C : Finset (Party Γ.ρ)) (n : Numbers) (Qr R₀ : ℕ)

/-! ## The caller -/
abbrev Top (Γ : Setting) (test : Pair → Prop) := Log (scheme₅ Γ test) × (Party Γ.ρ → ℕ → Option (Run Γ.ρ))
def ruling : (x : Move (scheme₅ Γ test)) → Top Γ test → Prog (Inner Γ) Inner.Ans (x.Reply × Top Γ test)
  | .oracle (.inl z), g => (·, g) <$> call (R := Inner.Ans) (.hash z)
  | .oracle (.inr z), g => (·, g) <$> call (R := Inner.Ans) (.ora z)
  | .corrupt _, g => pure (none, g)
  | .ideal c x, g => if ∀ i ∈ c, i ∈ C then (some ·, g) <$> call (R := Inner.Ans) (.ask c x) else pure (none, g)
  | .step i run x, (w, st) => if i ∉ C ∧ (model₅ Γ test True R₀ n.Qa n.Qs Qr).allows w i run x ∧ (x.isLeft → ∀ t, ¬ w.Started i run t) then do
      let (y, r) ← (control₅ True i x (st i run)).via fun o => call (R := Inner.Ans) (.act i run o)
      let notes := match y with | .loaded x => [.key x.k.pk] | _ => []
      pure (some (y, notes), w.add (.step i run x y notes), update st i (update (st i) run r))
    else pure (none, w, st)
def caller (A : Adversary (scheme₅ Γ test) (Result Γ)) : Caller Γ :=
  Prod.fst <$> (A ((), fun i => if i ∈ C then some (fun _ => (none, {}), fun _ => none) else none)).serve (ruling test C n Qr R₀)
    (⟨(), C.toList.map .corrupt⟩, fun _ _ => none)
/-- The points that a call can add to the tables. -/
def cost : Inner Γ → ℕ
  | .ora _ | .act _ _ (.ora _) | .act _ _ .toss | .act _ _ (.open _) => 1
  | .act _ _ (.deal _) | .act _ _ (.digests _) => 2 ^ Γ.ρ.N
  | .act _ _ (.coin _) => 2 ^ (Γ.ρ.N + 2)
  | .act _ _ (.commit ..) => 3 * 2 ^ Γ.ρ.N
  | _ => 0

/-! ## The machine -/
structure Mach (Γ : Setting) (R : ℕ) extends Lab Γ R where
  (secrets : Party Γ.ρ × ℕ → Secrets Γ.ρ := fun _ => {}) (keys : Party Γ.ρ → Loaded Γ := fun _ _ => none)
  /-- The runs that each party started, the digests of their coins, and the run of a party on a view. -/
  (tosses : Party Γ.ρ → ℕ := 0) (sent : Party Γ.ρ × ℕ → Option Dig := fun _ => none) (owner : Entries Γ.ρ × Party Γ.ρ → Option ℕ := fun _ => none)
  /-- The seeds that a party read, the coins that were fixed when the view got its number, and salt and matrix. -/
  (got : Entries Γ.ρ × Party Γ.ρ → Option (SeedList Γ.ρ) := fun _ => none) (coins : Entries Γ.ρ → Party Γ.ρ → B32 := 0)
  (seed : Entries Γ.ρ → Dig × Rho × Mat := 0)
  /-- Honest commitments, the view of steps 1 to 5 at the first opening with the sum of the corrupt contributions, and honest openings. -/
  (made : Entries Γ.ρ × Party Γ.ρ → Option (Trail Γ.ρ × Dig) := fun _ => none) (echo : Entries Γ.ρ → Option (Trail Γ.ρ × Part) := fun _ => none)
  (shown : Entries Γ.ρ × Party Γ.ρ → Option Part := fun _ => none)
  (passed : Set (Party Γ.ρ × Ident Γ.ρ) := ∅) (logs : Ident Γ.ρ → List (Event (scheme₃ Γ)) := fun _ => [])
  /-- The tables apart of level 3. -/
  (pieces : Entries Γ.ρ × PieceSet Γ.ρ → Option Pair := fun _ => none) (noises : Entries Γ.ρ × Finset (Party Γ.ρ) → Option Pair := fun _ => none)
  (pairs : Entries Γ.ρ × Party Γ.ρ × Party Γ.ρ → Option B32 := fun _ => none)
  (stop : Prop := False)
namespace Mach
variable (m : Mach Γ R)
def halt (P : Prop) : Mach Γ R := { m with stop := m.stop ∨ P }
def read (z : Ora₅ Γ.ρ) : OnHash Γ (z.Ans × Mach Γ R) :=
  (m.table z).elim ((fun v => (v, { m with table := update m.table z (some v) })) <$> sample z.law) fun v => pure (v, m)
def ask (c : Option (Party Γ.ρ)) (x : Ask₅ Γ) : OnHash Γ (x.Ans × Mach Γ R) := (fun r => (r.1, { m with board := r.2 })) <$> board (· ∈ C) c x m.board
/-- The one identifier of a view, once all honest parties have opened. -/
def ident (v : Entries Γ.ρ) : Ident Γ.ρ :=
  let y := (m.echo v).elim 0 (·.2) + ∑ l ∈ Cᶜ, trim Γ.ρ ((m.shown (v, l)).getD 0)
  ⟨v, (m.seed v).1, ((m.seed v).2, y.2 - image (m.seed v).2.2 (centredPair y.1)), y.1⟩
def Settled (x : Ident Γ.ρ) : Prop := (∀ l ∉ C, m.shown (x.first, l) ≠ none) ∧ x = m.ident C x.first
def log (x : Ident Γ.ρ) : Log (scheme₃ Γ) := ⟨(x.k, centredPair x.u), m.logs x⟩
/-- The call comes in order. -/
def Allows : Inner Γ → Prop
  | .hash _ | .ora _ => True
  | .ask c x => (∀ i ∈ c, i ∈ C) ∧ match x with | .coins x _ => m.board.Certified x → m.Settled C x | _ => True
  | .act i run x => i ∉ C ∧ match x with
    | .ora z => (z matches .coin .. | .salt .. | .matrix _ | .commit ..)
    | .sign _ | .check .. => True
    | .toss => m.tosses i < R₀ ∧ m.sent (i, run) = none
    | .deal v => m.sent (i, run) = some (v i).digest ∧ (∀ v', m.owner (v', i) ≠ some run) ∧ m.owner (v, i) = none
    | .digests v => m.owner (v, i) = some run ∧ m.got (v, i) = none ∧ ∀ l ∉ C, m.owner (v, l) ≠ none
    | .coin v => m.owner (v, i) = some run ∧ m.opened v i = none ∧ (∀ l ∉ C, m.got (v, l) ≠ none) ∧
        (∀ l ∉ C, ∀ U : PieceSet Γ.ρ, i ∉ U.1 → l ∉ U.1 → (m.got (v, l)).map (· U) = (m.got (v, i)).map (· U)) ∧
        ((∀ l ∉ C, l ≠ i → m.opened v l ≠ none) → m.count < R)
    | .commit t _ _ => let v := t.step 1
        m.owner (v, i) = some run ∧ m.number v ≠ none ∧ m.made (v, i) = none ∧ t.length = 4 ∧ ∀ l, (t.step 4 l).bytes = m.coins v l
    | .open t => let v := t.step 1
        m.owner (v, i) = some run ∧ m.shown (v, i) = none ∧ t.length = 6 ∧ (∀ l ∉ C, m.made (v, l) = some (t.take 4, (t.step 5 l).digest)) ∧
        ∀ e ∈ m.echo v, e.1 = t.take 5
    | .test x => m.owner (x.first, i) = some run ∧ m.Settled C x
    | .load x => m.owner (x.first, i) = some run ∧ m.Settled C x ∧ m.board.Certified x ∧ m.keys i x = none
    | .session x y => m.keys i x ≠ none → (model₃ Γ n.Qa n.Qs Qr).allows (m.log x) i run y ∧
        (y.isLeft → (∀ t, ¬ (m.log x).Started i run t) ∧ y matches .inl (.sign _))
/-- What the machine notes before the call. -/
def before : Inner Γ → Mach Γ R
  | .act _ _ (.open t) => { m with echo := update m.echo (t.step 1) ((m.echo (t.step 1)).or (some (t.take 5, ∑ l ∈ C,
      (anyOf fun x : Part × B32 => m.table (.commit l (t.take 4) x.1 x.2) = some (t.step 5 l).digest).elim 0 (trim Γ.ρ ·.1)))) }
  | _ => m
/-- What the machine notes after the call. -/
def after : (y : Inner Γ) → y.Ans → Mach Γ R
  | .act i run .toss, d => { m with tosses := update m.tosses i (m.tosses i + 1), sent := update m.sent (i, run) (some d) }
  | .act i run (.deal v), _ => { m with owner := update m.owner (v, i) (some run) }
  | .act i run (.digests v), d => if d = none then m else { m with got := update m.got (v, i) (some (m.secrets (i, run)).seeds) }
  | .act i _ (.commit t _ _), d => { m with made := update m.made (t.step 1, i) (some (t, d)) }
  | .act i _ (.open t), x => { m with shown := update m.shown (t.step 1, i) (some x.1) }
  | .act i _ (.test x), ok => if ok then { m with passed := insert (i, x) m.passed } else m
  | .act i _ (.load x), _ => { m with loaded := insert (i, x) m.loaded }
  | .act i run (.session x y), o => o.elim m fun o => { m with logs := update m.logs x (.step i run y o [] :: m.logs x) }
  | _, _ => m
end Mach
/-- How the calls in the code of the honest party `i` are answered at level `k`, on the view `v`. -/
def low (k : ℕ) (i : Party Γ.ρ) (v : Entries Γ.ρ) : (y : (Hash₃ Γ ⊕ Ora₅ Γ.ρ) ⊕ Ask₅ Γ) → Mach Γ R →
    OnHash Γ (Two (Hashes₅ Γ) Ask₅.Ans y × Mach Γ R)
  | .inl (.inl z), m => (·, m) <$> call z
  | .inl (.inr (.coin l c)), m => if 2 ≤ k then (·, m) <$> sample (Common.unif Dig) else m.read (.coin l c)
  | .inl (.inr (.commit l t x s)), m => if 2 ≤ k then (·, m) <$> sample (Common.unif Dig) else m.read (.commit l t x s)
  | .inl (.inr (.digest v U s)), m => if 3 ≤ k ∧ C ⊆ U.1 then
      (fun r => (r.1, { m with hidden := r.2 })) <$> cell m.hidden (v, U) (sample (Common.unif Dig)) else m.read (.digest v U s)
  | .inl (.inr (.piece s salt U)), m => if 3 ≤ k ∧ C ⊆ U.1 then
      (fun r => (r.1, { m with pieces := r.2 })) <$> cell m.pieces (v, U) (sample (wide Γ.ρ.α)) else m.read (.piece s salt U)
  | .inl (.inr (.noiseKey G s)), m => if 3 ≤ k ∧ Disjoint C G then pure (0, m) else m.read (.noiseKey G s)
  | .inl (.inr (.noise x salt G)), m => if 3 ≤ k ∧ Disjoint C G then
      (fun r => (r.1, { m with noises := r.2 })) <$> cell m.noises (v, G) (sample (Ora₅.noise x salt G).law) else m.read (.noise x salt G)
  | .inl (.inr (.pairKey a b s salt)), m => if 3 ≤ k ∧ a ∉ C ∧ b ∉ C then
      (fun r => (r.1, { m with pairs := r.2 })) <$> cell m.pairs (v, a, b) (sample (Common.unif B32)) else m.read (.pairKey a b s salt)
  | .inl (.inr z), m => m.read z
  | .inr x, m => m.ask C (some i) x
/-- A deal with the noise of each party. -/
abbrev Full (Γ : Setting) := Drawn Γ.ρ × (Party Γ.ρ → Pair)
def fullDraw : PMF (Full Γ) := do
  let x ← drawing (deal Γ.ρ); let ψ ← indep fun _ => ownNoise Γ.ρ; let d := x.2.1
  pure ((x.1, ⟨d.piece, update d.estimate ∅ (if Γ.ρ.α₀ = none then 0 else ∑ U, d.piece U + ∑ l ∈ Cᶜ, ψ l)⟩, x.2.2), ψ)
/-- The party's code for the operation. -/
def byCode (k : ℕ) (i : Party Γ.ρ) (run : ℕ) (v : Entries Γ.ρ) (x : Op₅ Γ) (m : Mach Γ R) : OnHash Γ (x.Ans × Mach Γ R) :=
  (fun r => (r.1.1, { r.2 with secrets := update r.2.secrets (i, run) r.1.2.1, keys := update r.2.keys i r.1.2.2 })) <$>
    (operate₅ test i run x (m.secrets (i, run), m.keys i)).serve (low C k i v) m
/-- The points that the deal is written to are free. -/
def Clean (T : (z : Ora₅ Γ.ρ) → Option z.Ans) (v : Entries Γ.ρ) (coins : Party Γ.ρ → B32) (rho : Rho) (salt : Dig) : Prop :=
  T (.salt v coins) = none ∧ T (.matrix rho) = none ∧ (∀ s U, T (.piece s salt U) = none) ∧ (∀ x G, T (.noise x salt G) = none) ∧
    ∀ a b s, T (.pairKey a b s salt) = none
/-- The view gets its number. -/
def numbering (k : ℕ) (X : Fin R → Full Γ) (v : Entries Γ.ρ) (m : Mach Γ R) : OnHash Γ (Mach Γ R) :=
  if h : (∀ l ∉ C, m.opened v l ≠ none) ∧ m.number v = none ∧ m.count < R then do
    let r : Fin R := ⟨m.count, h.2.2⟩
    let coins (l) : B32 := (m.opened v l).elim ((anyOf fun c => m.table (.coin l c) = some (v l).digest).getD 0) (·.1)
    let m' := { m with count := m.count + 1, number := update m.number v (some r), coins := update m.coins v coins }
    if 4 ≤ k then
      let salt ← sample (Common.unif Dig); let κ ← sample (Common.unif _)
      pure ({ m' with table := plant C m.toLab v (early C (X r).1) salt κ }.halt (¬ Clean m.table v coins (X r).1.1.1 salt))
    else pure m'
  else pure m
/-- The masks between honest and corrupt parties, and honest openings that are uniform under their two sums. -/
def drawParts (x : Full Γ) (v : Entries Γ.ρ) (m : Mach Γ R) : OnHash Γ ((Party Γ.ρ → Part) × Mach Γ R) := do
  let (r, b) ← (across (M := Prog (Party Γ.ρ × Party Γ.ρ) fun _ => Part) fun p => if p.1 ∉ C ∧ p.2 ∈ C then call p else pure 0).serve
    (fun p => board (· ∈ C) (some p.1) (.mask v p.2)) m.board
  let σ := ∑ l ∈ Cᶜ, ∑ U with Deals l U, x.1.2.1.piece U
  let parts ← sample (given (Common.unif (Party Γ.ρ → Part)) fun p => (∀ l, trim Γ.ρ (p l) = p l) ∧
    ∑ l ∈ Cᶜ, p l = trim Γ.ρ ((modPair (σ + ∑ l ∈ Cᶜ, x.2 l), image x.1.1.2 σ) + ∑ i ∈ Cᶜ, signed C i fun l => r (i, l)))
  pure (parts, { m with board := b, parts := update m.parts v (some parts) })
/-- The answer to a call at level `k`. -/
def answer (k : ℕ) (X : Fin R → Full Γ) : (y : Inner Γ) → Mach Γ R → OnHash Γ (y.Ans × Mach Γ R)
  | .hash z, m => (·, m) <$> call z
  | .ora z, m | .act _ _ (.ora z), m => m.read z
  | .ask c x, m => m.ask C c x
  | .act i run (.coin v), m => do
    let s := m.secrets (i, run)
    let c ← if 2 ≤ k then sample (Common.unif B32) else pure s.coin
    let m := if 2 ≤ k then { m with table := update m.table (.coin i c) (some (v i).digest) } else m
    (c, ·) <$> numbering C k X v { m with opened := update m.opened v (update (m.opened v) i (some (c, s.seeds))) }
  | .act i run (.commit t salt A), m => do
    let v := t.step 1
    let (y, m) ← m.read (.salt v (m.coins v)); let (A', m) ← m.read (.matrix y.2)
    let m := { m with seed := update m.seed v (y.1, y.2, A') }.halt (salt ≠ y.1 ∨ A ≠ A')
    match if 4 ≤ k then m.number v else none with
    | none => byCode test C k i run v (.commit t salt A) m
    | some r => do
      let x := X r; let d := x.1.2.1.heldBy i; let σ := ∑ U with Deals i U, d.piece U
      let (masks, m) ← if 5 ≤ k then pure (0, m) else
        (forMembers (M := Calls₅ Γ) (univ.erase i) 0 fun l => ask₅ (.mask v l)).serve (low C k i v) m
      let s := { m.secrets (i, run) with
        key := ⟨d.piece, update d.estimate ∅ 0⟩, pair := fun l => x.1.2.2 (min i l) (max i l)
        part := trim Γ.ρ ((modPair (σ + x.2 i), image A σ) + signed univ i masks) }
      (·, { m with secrets := update m.secrets (i, run) s }) <$> sample (Common.unif Dig)
  | .act i run (.open t), m => do
    let v := t.step 1; let s := m.secrets (i, run)
    let (part, m) ← match if 5 ≤ k then m.number v else none with
      | none => pure (s.part, m)
      | some r => (fun y => (y.1 i, y.2)) <$> (m.parts v).elim (drawParts C (X r) v m) fun p => pure (p, m)
    if 2 ≤ k then
      let fresh ← sample (Common.unif B32)
      pure ((part, fresh), { m with table := update m.table (.commit i (t.take 4) part fresh) (some (t.step 5 i).digest) })
    else pure ((part, s.fresh), m)
  | .act i run x, m => byCode test C k i run (fun _ => {}) x m
def machine (k : ℕ) (X : Fin R → Full Γ) (y : Inner Γ) (m : Mach Γ R) : OnHash Γ (y.Ans × Mach Γ R) :=
  (fun r => (r.1, r.2.after y r.1)) <$> answer test C k X y ((m.halt (¬ m.Allows C n Qr R₀ y)).before C y)
/-- The result names the key of a view, all honest checks passed, no approval came under this key, and no call came out of order. -/
def Mach.Won (m : Mach Γ R) (x : Ident Γ.ρ) (M : Bytes) : Prop := ¬ m.stop ∧ m.Settled C x ∧ (∀ i ∉ C, (i, x) ∈ m.passed) ∧
  ∀ i run r, (m.log x).Started i run (.sign r) → r.share = holding x.k → r.msg ≠ M
variable (R) in
def chance (k : ℕ) (D : Caller Γ) : ℝ := (world₃ Γ).Pr do
  let X ← sample (each R fun _ => fullDraw C)
  let ((x, M, σ), m) ← D.serve (machine test C n Qr R₀ k X) ({} : Mach Γ R)
  pure ((← accepts (world₃ Γ).hash 55 x.k.pk M σ) ∧ m.Won C x M)

/-! ## The hops -/
/-- A claim for the game itself. -/
def Games (claim : ∀ (Γ : Setting) (test : Pair → Prop) (_ : Finset (Party Γ.ρ)) (_ : Numbers) (_Qr _R _R₀ : ℕ)
    (_ : Adversary (scheme₅ Γ test) (Result Γ)) (_Q : ℕ), Prop) : Prop :=
  ∀ Γ test C n Qr R R₀ A, Γ.ρ ∈ rows → Γ.ρ.T < Γ.ρ.N → Unweighted Γ.Δ → #C < Γ.ρ.T → Counted₅ n A →
    claim Γ test C n Qr R R₀ A (n.q + 2 ^ (Γ.ρ.N + 2) * n.qM)
/-- From level `k` to the next, for all callers that cost at most `Q`. -/
def Hop (k : ℕ) (loss : (N R₀ Q : ℝ) → ℝ) : Prop := ∀ (Γ : Setting) test (C : Finset (Party Γ.ρ)) n Qr R R₀ D (Q : ℕ),
  Γ.ρ ∈ rows → Γ.ρ.T < Γ.ρ.N → #C < Γ.ρ.T → Hybrid.Paid cost D Q →
  chance R test C n Qr R₀ k D ≤ chance R test C n Qr R₀ (k + 1) D + loss Γ.ρ.N R₀ Q
/-- What caller and simulator cost. -/
def Costs : Prop := Games fun _ test C n Qr R R₀ A Q =>
  Hybrid.Paid cost (caller test C n Qr R₀ A) Q ∧ (planting test C n Qr R₀ R A).Calls n.q n.qM
/-- **One view.** Calls come in order, but for collisions, late preimages and a coin that repeats. -/
def Agrees : Prop := Games fun _ test C n Qr R R₀ A Q => Hybrid.Paid cost (caller test C n Qr R₀ A) Q →
  generated test C n Qr R R₀ A ≤ chance R test C n Qr R₀ 1 (caller test C n Qr R₀ A) + (R₀ * Q / 2 ^ 256 + 2 * Q ^ 2 / 2 ^ 512)
def Commits : Prop := Hop 1 fun N R₀ Q => (2 * N + 2) * R₀ * Q / 2 ^ 256
def Hides : Prop := Hop 2 fun N R₀ Q => (4 * N + 2) * R₀ * Q / 2 ^ 256 + Q ^ 2 / 2 ^ 512
def Writes : Prop := Hop 3 fun _ R₀ Q => 3 * R₀ * Q / 2 ^ 256
def Masks : Prop := Hop 4 fun _ _ _ => 0
/-- The last level is the simulator beside the game with `R` deals. -/
def Simulated : Prop := Games fun _ test C n Qr R R₀ A _ =>
  chance R test C n Qr R₀ 5 (caller test C n Qr R₀ A) ≤ offered test C n Qr (planting test C n Qr R₀ R A)

end Glaze.Game.Generated.Plant
