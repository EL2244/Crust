import Gyre.Keyed.Quantum.Statement.Claims
import Gyre.Late.Proof.Defs
import Gyre.Engine.Proof.Steps
import Common.Tools.Mean
/-! # The games between the typed party and the late game, and the steps of the proof -/
noncomputable section
namespace Gyre.Keyed.Typed.Lifted
open Common Gyre.Circuit Gyre.Engine Classical Finset
open scoped BigOperators ENNReal
variable {p : Setup} {π : Primitives}

/-- In game 0 the adversary reads the private table wherever honest code does. From game 1 on it does so at shown keys alone.
From game 2 on a tag that an honest member did not make is dropped. In game 3 dealers hold polynomials drawn at the start. -/
abbrev Stage := Fin 4
/-- The digests that honest code has made. -/
abbrev Log (p : Setup) (π : Primitives) := List (Node p π × Digest)
/-- Two inputs with one digest, or a digest that is zero, which the code uses for no value. -/
def Clash (l : Log p π) : Prop := ∃ a ∈ l, a.2 = 0 ∨ ∃ b ∈ l, a.1 ≠ b.1 ∧ a.2 = b.2
/-- The code with a list of its digests. -/
def logged {α : Type} (c : Code p π α) (l : Log p π) : Code p π (α × Log p π) := c.serve (fun
  | .inl x, l => (·, l) <$> use x
  | .inr (.hash x), l => (fun d => (d, (x, d) :: l)) <$> hash x
  | .inr x, l => (·, l) <$> ask x) l
variable (g : Stage) (z : Seeds p.N π) (ω : Late.Draws (kinds p π))
  (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
/-- Dealing with the keys of the address. In game 3 the streams follow from the polynomials and uniform items. -/
def dealAt (c : Record p π) (n : ℕ) (x : Proc p π) (M : Hellos p π) (a : Sigs p π) (o : Party p → Sigs p π) (m : Mem p π) (l : Log p π) :
    Tabs p π (Sent p π × Mem p π × Log p π) := do
  let j := x.party; let r := rows x.job M
  let ((some sid, l), _) ← inside z (nth ω.2) (g = 3) m (logged (checkList enc c x M a o) l) | pure ({}, m, l)
  let k ← drawn (sid, j)
  let u := gaps r (listed M) j (← sample (unif (Party p → Rows p Fq)))
  let m' : Mem p π := { m with
    streams := Function.update m.streams (sid, j) (r, fun l t => (trim r (ω.1.of n) t).at l - u l t) }
  let (((o', y), l), book) ← inside z (nth ω.2) (g = 3) m' <| logged (l := l) do
    let s ← each p.N fun l => spread r <$> ask (.stream (k.1 l) sid j l)
    let q : Rows p (Poly p) := fun t => through (listed M) j (s · t)
    let (w, d) ← parcels x sid M o k fun l t => (q t).at l - s l t
    let h : Head p := ⟨d, values (listed M) j (header r q (← gamma sid j d)).sigma⟩
    let σ ← signOn enc j .header (.head sid j h)
    pure (({ head := some (h, w), sigs := fun _ => σ } : Sent p π), ({ x with
      batch := some ⟨sid, M, {y | (o y.1 y.2).isSome}⟩, out := k.1, coins := k.2, own := some (h, w), mine := fun t => (q t).at j } : Proc p π))
  pure (o', { m' with book, state := { m.state with procs := m.state.procs.set n y } }, l)
def moveAt (mv : Move p π) (m : Mem p π) (l : Log p π) : Tabs p π (Sent p π × Mem p π × Log p π) :=
  match mv, m.state.record, m.state.procs[mv.proc]? with
  | .deal n M a o, some c, some x => dealAt g z ω enc c n x M a o m l
  | mv, _, x => (fun y => (y.1.1.1, { m with
      state := y.1.1.2, book := y.2
      opened := if mv matches .disclose .. ∧ y.1.1.1.keys ≠ [] then (x.bind fun x => x.batch.map (·.sid, x.party)).toList ++ m.opened
        else m.opened }, y.1.2)) <$>
    inside z (nth ω.2) (g = 3) m (logged (do
      drive enc mat Γ H E z.public (← if g.val < 2 then pure mv else sieve Γ H E m mv) m.state) l)
/-- After a clash the parties send nothing, and the move that makes it changes only the list. -/
def host : (x : In p π ⊕ Move p π) → Mem p π × Log p π → Tabs p π (Two In.Out (fun _ => Sent p π) x × Mem p π × Log p π)
  | .inl (.nonce ..), s => pure (0, s)
  | .inl x, s => (·, s) <$> look z 0 (g = 0) (g = 3) s.1 x
  | .inr mv, s => if Clash s.2 then pure ({}, s) else
      (fun y => if Clash y.2.2 then ({}, s.1, y.2.2) else y) <$> moveAt g z ω enc mat Γ H E mv s.1 s.2
def law₂ : (x : Late.In (kinds p π) ⊕ Side p π) → PMF (Two Late.In.Out Side.Out x) | .inl x => x.law | .inr x => x.law
/-- The rule for winning, in a run with no clash. -/
def Wins (NG N : ℕ) (y : Digest × Bytes × Sig) (s : Mem p π × Log p π) : Prop := ¬ Clash s.2 ∧ (s.1.state.forged ∨
  ∃ k ∈ s.1.state.disk.find? (·.name = y.1), Valid H (k.rho, E k.rho) k.t y.2.1 y.2.2 ∧
    #p.C + #{j | (j, (k.rho, k.t), y.2.1) ∈ s.1.state.approved} < p.T ∧ s.1.state.born.length ≤ NG ∧ (s.1.state.first.map (·.2.2.2)).sum ≤ N)
/-- The chance of a win in game `g`, on given seeds and draws, and over them, where runs with equal nonces do not count. -/
def winsAt (NG N : ℕ) (𝒜 : Adversary p π) : ℝ≥0∞ :=
  mean (lazy law₂ ((𝒜 z.public).serve (host g z ω enc mat Γ H E) (.empty, [])) fun _ => none) fun y => Common.ind (Wins H E NG N y.1 y.2)
def wins (NG N : ℕ) (𝒜 : Adversary p π) : ℝ := (mean (Env.closed.law (seeds (n := p.N) π)) fun z =>
  mean (unif (Late.Draws (kinds p π))) fun ω => Common.ind (Function.Injective ω.2) * winsAt g z ω enc mat Γ H E NG N 𝒜).toReal

/-! ## The steps -/
def Each (P : (p : Setup) → (π : Primitives) → (Use × Digest → Bytes) → (Rho → Vec 6 Fq → List Fq) → Suite → (Bytes → Out) → (Rho → Mat) →
    Adversary p π → (NG N a : ℕ) → Prop) : Prop :=
  ∀ p π enc mat Γ (_ : Γ.Good) H E 𝒜 NG N a, p.Ok → 2 ≤ p.T → p.rows ≤ 2 ^ 24 → Function.Injective enc → (∀ k, Law.Calls Sum.isRight (𝒜 k) a) →
    P p π enc mat Γ H E 𝒜 NG N a
/-- One table is many on a partition of the inputs, nonces and keys may be drawn ahead, and a clash is a collision among honest calls. -/
def Splits : Prop := Each fun p _ enc mat Γ H E 𝒜 NG N a => ∀ e, 0 ≤ e → (∀ k, Collide.Resists Sum.isLeft (𝒜 k) 2 (2 * busy p * a) (1 / 2 ^ 512) e) →
  chance p.C True (client enc mat Γ H E NG N 𝒜) ≤ wins 0 enc mat Γ H E NG N 𝒜 + e + p.procs ^ 2 / 2 ^ 512
/-- Games 0 and 1 are the two worlds of the game Hide. -/
def Conceals : Prop := Each fun _ _ enc mat Γ H E 𝒜 NG N _ => ∀ x e, 0 ≤ x → 0 ≤ e → (∀ k, Hide.ResistsBy Sum.isLeft (𝒜 k) 1 0 (1 / 2 ^ 256) x e) →
  Near (wins 0 enc mat Γ H E NG N 𝒜) (wins 1 enc mat Γ H E NG N 𝒜) x e
/-- A tag that was not made is a fresh value. -/
def Scrubs : Prop := Each fun p _ enc mat Γ H E 𝒜 NG N a => wins 1 enc mat Γ H E NG N 𝒜 ≤ wins 2 enc mat Γ H E NG N 𝒜 + 2 * p.N * a / 2 ^ 256
/-- Uniform streams give uniform polynomials and items. -/
def Redraws : Prop := Each fun _ _ enc mat Γ H E 𝒜 NG N _ => wins 2 enc mat Γ H E NG N 𝒜 ≤ wins 3 enc mat Γ H E NG N 𝒜
/-- Game 3 is the late game under the simulator. -/
def Follows : Prop := Each fun _ _ enc mat Γ H E 𝒜 NG N _ =>
  wins 3 enc mat Γ H E NG N 𝒜 ≤ Env.closed.Pr (Late.game (format mat) Γ H E NG N (simulator enc mat Γ H E 𝒜))
/-- The format meets the laws, and the rule on hash chains passes to the simulator. -/
def Formats : Prop := ∀ (p : Setup) (π : Primitives) mat, ∃ names, (format (p := p) (π := π) mat).Ok names 3 ((p.N + 1) ^ 2 + 2)
def Passes : Prop := Each fun p π enc mat _ H E 𝒜 _ _ a => ∀ e, 0 ≤ e →
  (∀ k, HashChain.Resists Sum.isLeft hashes (𝒜 k) (sizes p π) (chained p π * a) (parted p * a) e) →
  Late.luckChance (format mat) gyre H E (simulator enc mat gyre H E 𝒜) ≤ e
end Gyre.Keyed.Typed.Lifted
