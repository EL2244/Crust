import Gyre.Records.Statement.Simulator
/-! # The games between the real parties and the simulator, and the steps of the proof -/
noncomputable section
namespace Gyre.Records
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Suite Note Ext header Coins gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask Bounded luck rowsOf dealt program slice)
open Gyre.Keyed (Key closed Digest Long spread start inlay)
open scoped BigOperators
variable {p : Setup} {π : Primitives}

/-- In game 0 the adversary reads the private table wherever honest code does. From game 1 on it does so at shown keys alone.
From game 2 on a tag that an honest member did not make is dropped. In game 3 dealers hold polynomials drawn at the start, and the stream of a gift between honest parties is drawn less the share. -/
abbrev Stage := Fin 4
structure Mem (p : Setup) (π : Primitives) where
  (state : State p π) (book : Book p.N π) (opened : List ℕ) (streams : ℕ → Party p → Rows p Fq)
  (gifts : ℕ → Party p → Vec 5 Fq)
abbrev Tabs (p : Setup) (π : Primitives) := Prog (In p π ⊕ In p π) (Two In.Out In.Out)
def pub (x : In p π) : Tabs p π x.Out := call (R := Two In.Out In.Out) (.inl x)
def priv (x : In p π) : Tabs p π x.Out := call (R := Two In.Out In.Out) (.inr x)

variable (g : Stage) (z : Seeds p.N π) (keys : ℕ → Party p → Key) (ω : Coins p)
/-- The key that the listed process of the honest party `i` draws for `l`. -/
def drawn (sid : Batch p π) (i l : Party p) : Option Key :=
  if i ∈ p.C then none else ((sid.2 i).filter (· < p.procs)).map (keys · l)
/-- That process has dealt in this batch, and `l` is corrupt or the process has disclosed. -/
def Mem.Shown (m : Mem p π) (sid : Batch p π) (i l : Party p) : Prop :=
  ∃ x ∈ m.state.dealer sid i, l ∈ p.C ∩ sid.1.com.members ∨ x.1 ∈ m.opened
/-- The stream `w` less the share `v`. -/
def less (v : Vec 5 Fq) (w : Long) : Long := fun c => w c - nth v c
/-- A read of the oracle, by honest code or by the adversary. -/
def look (honest : Prop) (m : Mem p π) : (x : In p π) → Tabs p π x.Out :=
  let mine (k : Key) sid i l : Prop := drawn keys sid i l = some k ∧ (honest ∨ g = 0 ∨ m.Shown sid i l)
  fun
  | .mask b K ct sid i l κ =>
    if (honest ∨ g = 0) ∧ b = false ∧ secret z (sid.1.record.keys l) ct = some K then priv (.mask b K ct sid i l κ)
    else pub (.mask b K ct sid i l κ)
  | .give K ct sid V i j =>
    if (honest ∨ g = 0) ∧ secret z (sid.1.taker j) ct = some K then
      (if g = 3 ∧ i ∉ p.C then less (m.gifts ((sid.2 i).getD 0) j) else id) <$> priv (.give K ct sid V i j)
    else pub (.give K ct sid V i j)
  | .kappa k sid i l => if mine k sid i l then priv (.kappa k sid i l) else pub (.kappa k sid i l)
  | .half k sid i l => if mine k sid i l then priv (.half k sid i l) else pub (.half k sid i l)
  | .tagKey k sid i l => if mine k sid i l then priv (.tagKey k sid i l) else pub (.tagKey k sid i l)
  | .tag k sid i l y => match drawn keys sid i l with
    | some a => if honest ∨ g = 0 ∨ m.Shown sid i l then do
        if k = (← priv (.tagKey a sid i l)) then priv (.tag 0 sid i l y) else pub (.tag k sid i l y)
      else pub (.tag k sid i l y)
    | none => pub (.tag k sid i l y)
  | .stream k sid i l => if mine k sid i l then
      (if g = 3 then inlay sid.rows (m.streams ((sid.2 i).getD 0) l) else id) <$> priv (.stream k sid i l) else pub (.stream k sid i l)
  | .pad k sid V G v i l => if i = l then pub (.pad k sid V G v i l) else match drawn keys sid i l, drawn keys sid l i with
    | some a, some b =>
      if honest ∨ g = 0 ∨ (m.Shown sid i l ∧ m.Shown sid l i) then do
        let k' : Key := (← priv (.half a sid i l)) + (← priv (.half b sid l i))
        if k = k' then priv (.pad k sid V G v i l) else pub (.pad k sid V G v i l)
      else pub (.pad k sid V G v i l)
    | _, _ => pub (.pad k sid V G v i l)
  | x => pub x
/-- Honest code in memory `m`. It changes the book alone. -/
def inside {α : Type} (m : Mem p π) (c : Code p π α) : Tabs p π (α × Book p.N π) := c.serve (fun
  | .inl x, b => service p.C True True z x b
  | .inr x, b => (·, b) <$> look g z keys True m x) m.book
def strict (m : Mem p π) (mv : Move p π) : Move p π := if g.val < 2 ∨ mv.proc ∈ m.opened then mv else sieve m.state mv
variable (enc : Text p π → Bytes) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
/-- Dealing with the keys drawn at the start. In game 3 the streams follow from the polynomials and uniform items. -/
def dealAt (n : ℕ) (x : Proc p π) (M : Members p) (e : Party p → π.kem.EK) (a b : Sigs p π) (m : Mem p π) :
    Tabs p π (Sent p π × Mem p π) := do
  let j := x.party; let sid : Batch p π := (x.job, M)
  let coins ← sample (unif (Party p → Key))
  let (links, book) ← inside g z keys m (checkList enc m.state.seeds n x M e a b coins)
  let some links := links | pure ({}, { m with book })
  let u ← sample (unif (Party p → Rows p Fq))
  let v (l : Party p) : Rows p Fq := fun t => x.job.com.at (trim sid.rows (dealt ω x.job.com n) t) l - gaps sid j u l t
  let m' : Mem p π := { m with book := book, streams := Function.update m.streams n v }
  let ((o, y), book) ← inside g z keys m' do
    let κ ← each p.N fun l => ask (.kappa (keys n l) sid j l)
    let s ← each p.N fun l => spread sid.rows <$> ask (.stream (keys n l) sid j l)
    let c : Rows p (Poly p) := fun t => through x.job.com M j (s · t)
    publish enc x M e links (keys n) coins (fun t => x.job.com.at (c t) j) κ (fun l t => x.job.com.at (c t) l - s l t) (fun w => ask (.deal sid j w)) fun γ => (header sid.rows c γ).sigma
  pure (o, { m' with book, state := { m.state with procs := m.state.procs.set n y } })
/-- The shares for honest newcomers that a release of a resharing sends, noted before it runs. -/
def noted (s : State p π) (gifts : ℕ → Party p → Vec 5 Fq) : Move p π → ℕ → Party p → Vec 5 Fq
  | .release n => match s.procs[n]? with
    | some x => match (place Γ H E s x).1, x.job with
      | .tell v _, .reshare .. => Function.update gifts n fun l k => if l ∈ p.C then 0 else (slice v l).getD k 0
      | _, _ => gifts
    | none => gifts
  | _ => gifts
def host : (x : In p π ⊕ Move p π) → Mem p π → Tabs p π (Two In.Out (fun _ => Sent p π) x × Mem p π)
  | .inl x, m => (·, m) <$> look g z keys False m x
  | .inr mv, m => match mv, m.state.procs[mv.proc]? with
    | .deal n M e a b, some x => dealAt g z keys ω enc n x M e a b m
    | mv, _ => let m := { m with gifts := noted Γ H E m.state m.gifts mv }
      (fun y => (y.1.1, { m with
        state := y.1.2, book := y.2
        opened := if mv matches .disclose .. ∧ y.1.1.keys ≠ [] then mv.proc :: m.opened else m.opened })) <$>
      inside g z keys m (drive enc Γ H E (strict g m mv) m.state)
/-- The rule for winning. -/
def Wins (NG N : ℕ) (y : Label p π × Bytes × Sig) (s : State p π) : Prop :=
  Env.closed.Pr (accepts (fun x => (pure (H x) : Prog Empty Keyed.Nil Out)) 55 (.of (y.1.bare.key.1, E y.1.bare.key.1) y.1.bare.key.2) y.2.1 y.2.2) = 1 ∧
    (∃ i, (s.stored i y.1).isSome) ∧ y.1.bare.Fit ∧ s.Protects y.1.root ∧ ¬ s.Excused y.1.root y.2.1 ∧ s.born.length ≤ NG ∧
    (s.first.map (·.2.2)).sum ≤ N
/-- The link keys differ. -/
def Seeds.Apart (z : Seeds p.N π) : Prop := Function.Injective fun b => (z.kem b).1
/-- The chance of a win in game `g`, on link keys that differ. -/
def wins (NG N : ℕ) (𝒜 : Adversary p π) : ℝ := Env.closed.Pr do
  let z ← seeds π
  let keys ← sample (unif (Fin p.procs → Party p → Key)); let ω ← sample (unif (Coins p))
  let y ← sample ((Env.random (R := Two In.Out In.Out) fun | .inl x => x.law | .inr x => x.law).law
    ((𝒜 z.public).serve (host g z (nth keys) ω enc Γ H E) ⟨⟨[], [], [], []⟩, .empty, [], 0, 0⟩))
  pure (z.Apart ∧ Wins H E NG N y.1 y.2.state)

/-! ## The steps -/
def Each (P : (p : Setup) → (π : Primitives) → (Text p π → Bytes) → (Bytes → Out) → (Rho → Mat) → Adversary p π →
    (NG N Q a : ℕ) → Prop) : Prop :=
  ∀ p π enc H E 𝒜 NG N Q a, Fair p π enc 𝒜 Q a → P p π enc H E 𝒜 NG N Q a
/-- One table is two tables on a partition of the inputs, and keys may be drawn at the start. -/
def Splits (Γ : Suite) : Prop := Each fun p π enc H E 𝒜 NG N _ _ =>
  chance p.C True (client enc Γ H E NG N 𝒜) ≤ wins 0 enc Γ H E NG N 𝒜 + π.slots ^ 2 * π.clash
/-- Hidden keys are uniform in game 1. -/
def Conceals (Γ : Suite) : Prop := Each fun _ π enc H E 𝒜 NG N Q _ =>
  wins 0 enc Γ H E NG N 𝒜 ≤ wins 1 enc Γ H E NG N 𝒜 + (4 * Q + 2 * π.slots ^ 2) / 2 ^ 256
/-- A tag that was not made is a fresh value. -/
def Scrubs (Γ : Suite) : Prop := Each fun p _ enc H E 𝒜 NG N _ a => wins 1 enc Γ H E NG N 𝒜 ≤ wins 2 enc Γ H E NG N 𝒜 + 2 * p.N * a / 2 ^ 256
/-- Uniform streams give uniform polynomials and items. -/
def Redraws (Γ : Suite) : Prop := Each fun _ _ enc H E 𝒜 NG N _ _ => wins 2 enc Γ H E NG N 𝒜 ≤ wins 3 enc Γ H E NG N 𝒜
/-- Game 3 and the simulator in the ideal game run alike until a hashed key collides or finds a late preimage. -/
def Mimics (Γ : Suite) : Prop := Each fun p π enc H E 𝒜 NG N Q a => wins 3 enc Γ H E NG N 𝒜 ≤
  (World.plain H E).Pr (Reshare.game Γ H E NG N (simulator enc Γ H E 𝒜)) + 8 * p.N ^ 2 * (π.slots + 2) * (Q + a + 1) ^ 2 / 2 ^ 512
def Counts (Γ : Suite) : Prop := Each fun p _ enc H E 𝒜 _ _ Q a => Bounded (simulator enc Γ H E 𝒜) (Q + p.N * a) a
end Gyre.Records
