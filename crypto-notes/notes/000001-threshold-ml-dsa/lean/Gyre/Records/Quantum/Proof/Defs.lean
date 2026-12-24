import Gyre.Records.Quantum.Statement.Claims
import Gyre.Records.Statement.TypedGivers
import Gyre.Records.Late.Proof.Defs
import Gyre.Engine.Proof.Steps
import Common.Tools.Mean
/-! # The games between the typed party and the late game, and the steps of the proof -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (block inlay)
open Gyre.Engine (Valid)
open scoped BigOperators ENNReal
variable {p : Setup} {π : Primitives}

/-- In game 0 the adversary reads the private table wherever honest code does. From game 1 on it does so at shown keys alone.
From game 2 on a tag that an honest member did not make is dropped. In game 3 dealers hold polynomials drawn at the start, and the stream of a gift
between honest parties is read less the share. -/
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
/-- The link keys differ, and so do the ciphertexts of links to different slots. -/
def Apart : Prop := (Function.Injective fun b => (z.kem b).1) ∧ ∀ t b t' b', (z.link t b).1 = (z.link t' b').1 → b = b'
/-- A key that honest code gets for the ciphertext of a link, but not from the link, is the link's hidden key. -/
def Touch (b : Book p.N π) : Prop :=
  (∃ w ∈ b.wraps, secret z w.2.1 = some w.2.2) ∨ ∃ t a a', a' ≠ a ∧ secret z (z.link t a).1 = some (π.opens (z.kem a').2 (z.link t a).1)
/-- Dealing with the keys of the address. In game 3 the streams follow from the polynomials and uniform items. -/
def dealAt (n : ℕ) (x : Proc p π) (M : Hellos p π) (a : Sigs p π) (o : Party p → Sigs p π) (m : Mem p π) (l : Log p π) :
    Tabs p π (Sent p π × Mem p π × Log p π) := do
  let j := x.party; let r := x.duty.rows M; let c := x.duty.who.com
  let ((y, l), book) ← inside z (nth ω.2) (g = 3) m (logged (checkList enc m.state.seeds x M a o) l)
  let some (sid, links) := y | pure ({}, { m with book }, l)
  let k ← keysAt x sid M
  let u := gaps r c (listed M) j (← sample (unif (Party p → Rows p Fq)))
  let m' : Mem p π := { m.deals x sid M (fun l t => c.at (trim r (dealt ω.1 c n) t) l - u l t) with book }
  let (((o', y), l), book) ← inside z (nth ω.2) (g = 3) m' <| logged (l := l) do
    let s ← each p.N fun l => if (M l).isSome then spread r <$> ask (.stream (k.1 l) sid (x.num j) (x.num l)) else pure 0
    let q : Rows p (Poly p) := fun t => through c (listed M) j (s · t)
    let (w, d) ← parcels x sid M o links k fun l t => c.at (q t) l - s l t
    let h : Head p := ⟨d, values c (listed M) j (header r q (← gamma sid (x.num j) d)).sigma⟩
    let σ ← signOn enc j .header (.head sid (x.num j) (h.lines c))
    pure (({ head := some (h, w), sigs := fun _ => σ } : Sent p π), ({ x with
      batch := some ⟨sid, M, {y | (o y.1 y.2).isSome}⟩, out := k.1, coins := k.2, own := some (h, w), mine := fun t => c.at (q t) j } : Proc p π))
  pure (o', { m' with book, state := { m.state with procs := m.state.procs.set n y } }, l)
/-- The ciphertext is that of a link to the slot with the key `ek`. -/
def Links (ct : π.kem.CT) (ek : π.kem.EK) : Prop := ∃ t b, (z.kem b).1 = ek ∧ (z.link t b).1 = ct
/-- The shares for honest newcomers that a release of a resharing sends, noted before it runs, at the links to their keys. -/
def noted (m : Mem p π) : Move p π → Mem p π
  | .release n => match m.state.procs[n]? with
    | some x => match (place Γ H E x).1, x.duty.job, x.batch with
      | .tell v _, .reshare .., some b =>
        let share j ct := byNumber x.duty.next.com (fun l (k : Fin (5 * 256)) =>
          if l ∉ p.C ∧ Links z ct (x.duty.next.keys l) then (slice v l).getD k 0 else 0) j
        { m with gifts := Function.update m.gifts (b.sid, x.num x.party) share }
      | _, _, _ => m
    | none => m
  | _ => m
variable [Inhabited π.kem.EK]
def moveAt (mv : Move p π) (m : Mem p π) (l : Log p π) : Tabs p π (Sent p π × Mem p π × Log p π) :=
  match mv, m.state.procs[mv.proc]? with
  | .deal n M a o, some x => dealAt g z ω enc n x M a o m l
  | mv, x => let m := noted z Γ H E m mv
    (fun y => (y.1.1.1, { m with
      state := y.1.1.2, book := y.2
      opened := if mv matches .disclose .. ∧ y.1.1.1.keys ≠ [] then (x.bind fun x => x.batch.map (·.sid, x.num x.party)).toList ++ m.opened
        else m.opened }, y.1.2)) <$>
    inside z (nth ω.2) (g = 3) m (logged (do
      drive enc mat Γ H E z.public (← if g.val < 2 then pure mv else sieve Γ H E m mv) m.state) l)
/-- After a clash or a touch the parties send nothing. The move that makes one changes only the list and the book. -/
def host : (x : In p π ⊕ Move p π) → Mem p π × Log p π → Tabs p π (Two In.Out (fun _ => Sent p π) x × Mem p π × Log p π)
  | .inl (.nonce ..), s => pure (0, s)
  | .inl x, s => (·, s) <$> look z 0 False (g = 0) (g = 3) s.1 x
  | .inr mv, s => if Clash s.2 ∨ Touch z s.1.book then pure ({}, s) else
      (fun y => if Clash y.2.2 ∨ Touch z y.2.1.book then ({}, { s.1 with book := y.2.1.book }, y.2.2) else y) <$>
        moveAt g z ω enc mat Γ H E mv s.1 s.2
def law₂ : (x : Late.In (kinds p π) ⊕ Side p π) → PMF (Two Late.In.Out Side.Out x) | .inl x => x.law | .inr x => x.law
/-- The process has sent a last vector. -/
def Told (x : Proc p π) : Prop := ∃ W ∈ x.seen, .told ∈ W.rest
/-- The process has released a resharing in the batch `sid` at the view `V`. -/
def Released (l : Log p π) (x : Proc p π) (sid V : Digest) : Prop :=
  x.batch.map (·.sid) = some sid ∧ (∃ a n, x.duty.job = .reshare a n) ∧ Told x ∧
    ∃ u e, ∃ y ∈ x.said, (.body [], e) ∈ l ∧ (.statement u sid V e, y) ∈ l
/-- The shares that members of a fit committee have sent to one honest newcomer, in one batch at one view, lie on no polynomials of the
committee's degree. -/
def Split (m : Mem p π) (l : Log p π) : Prop := ∃ (sid V : Digest) (c : Committee p) (j : Party p), c.Fit ∧ j ∉ p.C ∧
  ¬ ∃ P : Fin (5 * 256) → Poly p, ∀ k, c.cut (P k) = P k ∧ ∀ x ∈ m.state.procs, Released l x sid V → x.duty.who.com = c →
    j ∈ x.duty.next.com.members → ∀ ct, Links z ct (x.duty.next.keys j) →
      c.at (P k) x.party = m.gifts (sid, x.num x.party) (num x.duty.next.com j) ct k
/-- The rule for winning, in a run with no clash. Up to game 1 a touch counts as a win, and from game 2 on as a loss. Without a touch,
shares of honest givers that disagree are a win too. -/
def Wins (NG N : ℕ) (y : Digest × Bytes × Sig) (s : Mem p π × Log p π) : Prop := ¬ Clash s.2 ∧ if Touch z s.1.book then g.val < 2 else
  (∃ k ∈ s.1.state.disk.find? (·.1.name = y.1), Valid H (k.1.rho, E k.1.rho) k.1.t y.2.1 y.2.2 ∧ k.1.fit ∧
    (∀ x ∈ s.1.state.first, x.root = k.1.root → ¬ x.breaks) ∧ ¬ s.1.state.Excused k.1.root y.2.1 ∧ s.1.state.born.length ≤ NG ∧
    (s.1.state.first.map (·.count)).sum ≤ N) ∨ Split z s.1 s.2
/-- The chance of a win in game `g`, on given seeds and draws, and over them, where runs with equal nonces, link keys or ciphertexts do not count. -/
def winsAt (NG N : ℕ) (𝒜 : Adversary p π) : ℝ≥0∞ :=
  mean (lazy law₂ ((𝒜 z.public).serve (host g z ω enc mat Γ H E) (.empty, [])) fun _ => none) fun y => Common.ind (Wins g z H E NG N y.1 y.2)
def wins (NG N : ℕ) (𝒜 : Adversary p π) : ℝ := (mean (Env.closed.law (seeds (n := p.N) π)) fun z =>
  mean (unif (Late.Draws (kinds p π))) fun ω => Common.ind (Apart z ∧ Function.Injective ω.2) * winsAt g z ω enc mat Γ H E NG N 𝒜).toReal

/-! ## The steps -/
def Each (P : (p : Setup) → (π : Primitives) → [Inhabited π.kem.EK] → (Use × Digest → Bytes) → (Rho → Vec 6 Fq → List Fq) → Suite → (Bytes → Out) → (Rho → Mat) →
    Adversary p π → (NG N a : ℕ) → Prop) : Prop :=
  ∀ p π [Inhabited π.kem.EK] enc mat Γ (_ : Γ.Good) H E 𝒜 NG N a, Fair p π enc → (∀ k, Law.Calls Sum.isRight (𝒜 k) a) →
    P p π enc mat Γ H E 𝒜 NG N a
/-- One table is many on a partition of the inputs, nonces and keys may be drawn ahead, and a clash is a collision among honest calls.
A newcomer reads from an honest giver the share that was sent, so the mark gives shares that disagree. -/
def Splits : Prop := Each fun p π _ enc mat Γ H E 𝒜 NG N a => ∀ e, 0 ≤ e → (∀ k, Collide.Resists Sum.isLeft (𝒜 k) 2 (2 * busy p * a) (1 / 2 ^ 512) e) →
  chance p.C True (Givers.client enc mat Γ H E NG N 𝒜) ≤ wins 0 enc mat Γ H E NG N 𝒜 + e + p.procs ^ 2 / 2 ^ 512 +
    π.slots ^ 2 * π.clash + linked π ^ 2 * cross π + busy p * a / 2 ^ 248
/-- Games 0 and 1 are the two worlds of the game Hide. -/
def Conceals : Prop := Each fun _ _ _ enc mat Γ H E 𝒜 NG N _ => ∀ x e, 0 ≤ x → 0 ≤ e → (∀ k, Hide.ResistsBy Sum.isLeft (𝒜 k) 1 0 (1 / 2 ^ 256) x e) →
  Near (wins 0 enc mat Γ H E NG N 𝒜) (wins 1 enc mat Γ H E NG N 𝒜) x e
/-- A tag that was not made is a fresh value, and a touch is a guess of a hidden key. -/
def Scrubs : Prop := Each fun p π _ enc mat Γ H E 𝒜 NG N a =>
  wins 1 enc mat Γ H E NG N 𝒜 ≤ wins 2 enc mat Γ H E NG N 𝒜 + (3 * p.N * a + linked π * π.slots) / 2 ^ 256
/-- Uniform streams give uniform polynomials and items. -/
def Redraws : Prop := Each fun _ _ _ enc mat Γ H E 𝒜 NG N _ => wins 2 enc mat Γ H E NG N 𝒜 ≤ wins 3 enc mat Γ H E NG N 𝒜
/-- Game 3 is the late game under the simulator. -/
def Follows : Prop := Each fun _ π _ enc mat Γ H E 𝒜 NG N _ =>
  wins 3 enc mat Γ H E NG N 𝒜 ≤ Env.closed.Pr do
    let z ← seeds π
    Late.game (format mat z.public) Γ H E NG N (simulator z enc mat Γ H E 𝒜)
/-- The format meets the laws, and the rule on hash chains passes to the simulator. -/
def Formats : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.kem.EK] mat pub, p.N ≤ 2 ^ 20 →
  ∃ names, (format (p := p) (π := π) mat pub).Ok names 7 (2 * (p.f + 1) * (p.T + 1) ^ 2 + 4)
def Passes : Prop := Each fun p π _ enc mat _ H E 𝒜 _ _ a => ∀ e, 0 ≤ e →
  (∀ k, HashChain.Resists Sum.isLeft hashes (𝒜 k) (sizes p π) (chained p π * a) (parted p * a) e) →
  ∀ z, Late.luckChance (format mat z.public) gyre H E (simulator z enc mat gyre H E 𝒜) ≤ e
end Gyre.Records.Typed.Lifted
