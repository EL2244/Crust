import MoulinMajority.Sealed.Adaptive.Moves.Statement
import MoulinMajority.Sealed.Adaptive.OnBytes.Tables.Games
/-! # The plan of the step from bytes to the process with key runs and falls -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {α β : Type}

def Broad.law (G : Setup) : (z : Broad G) → PMF (Broad.Ans G z) := laws (Oracle.law G) (laws Fun.law (laws Spot.law More.law))
/-- The committees with members. -/
abbrev Manned (G : Setup) := {ρ // ρ ∈ univ.image G.committee}
/-- The public keys and the hashes of the committees. -/
abbrev Pinned (G : Setup) := (Party G → Bytes) × (Manned G → Dig)
def Pinned.cx (w : Pinned G) (ρ : ℕ) : Bytes := if h : ρ ∈ univ.image G.committee then List.ofFn (w.2 ⟨ρ, h⟩) else []
/-- Keys have their length and differ, and so do the hashes of the committees. -/
def Pinned.Good (w : Pinned G) : Prop := (∀ j, (w.1 j).length = 1568) ∧ Injective w.1 ∧ Injective w.2
variable (T : Site) (K : MoulinMajority.Kem) (w : Pinned G)
abbrev Site.cohortIn (pk : Party G → Bytes) (ρ : ℕ) : Fun := .hash (encode [label "cohort", T.bytes pk ρ])
/-- The hashes of the committees stand, on bytes and in the process. -/
def pinLeft : (z : Octet G) → Octets G (Octet.Ans G z)
  | .inr (.inl f) => if h : ∃ ρ : Manned G, T.cohortIn w.1 ρ = f then pure (ofBytes f (nth (w.2 h.choose))) else fn f
  | z => call z
def pinRight : (z : Broad G) → Broads G (Broad.Ans G z)
  | .inl (.inl (.inr (.hash x))) => if h : ∃ ρ : Manned G, (cohort (G := G) ρ).raw = x then pure (w.2 h.choose) else .ask (.inl (.inl (.inr (.hash x)))) .ret
  | z => call z

/-! ## The game as one program -/
/-- Calls on bytes, and calls of the process. -/
abbrev Mixed (G : Setup) := Octet G ⊕ Oracle G
abbrev Mixed.Ans (G : Setup) : Mixed G → Type := Two (Octet.Ans G) (Oracle.Ans G)
abbrev Mixeds (G : Setup) := Prog (Mixed G) (Mixed.Ans G)
/-- Both kinds of calls in the game on bytes, and under the relay. -/
def onLeft : (z : Mixed G) → Octets G (Mixed.Ans G z) | .inl z => pinLeft T w z | .inr z => (T.oracle w.1 w.cx z).via (pinLeft T w)
def onRight : (z : Mixed G) → Broads G (Mixed.Ans G z) | .inl z => (back T w.1 w.cx z).via (pinRight w) | .inr z => pinRight w (.inl z)
/-- The names and public parts that a machine holds. -/
def namesOf (d : Desk G) : List (Bytes × KeyInfo) := d.named.map fun y => (y.1, y.2.1)
def ordered (i : Party G) (l : List (Bytes × KeyInfo)) (x : Command (types G Unit) ⊕ Bid) : Octets G (Command (types G Unit) ⊕ Order G) :=
  x.elim (pure ∘ .inl) fun b => .inr <$> order w.1 w.cx i l b
section Par
variable {Q : Type} {R : Q → Type} (r : (z : Mixed G) → Prog Q R (Mixed.Ans G z))
/-- The answer to a move, where r reads both kinds of calls. -/
def answering : (x : Threshold.Move (onBytes T K G)) → Config (onBytes T K G) → Prog Q R (x.Reply × Config (onBytes T K G))
  | .oracle z, g => (·, g) <$> r (.inl z)
  | .step i run x, g => if ¬ g.log.Corrupt i ∧ (x.isLeft → ∀ t, ¬ g.log.Started i run t) then do
      let o ← (ordered w i (namesOf (g.state i).2) x).via fun z => r (.inl z)
      (fun y => (some (y.1, []), stepped g i run x (y.1, []) y.2 g.shared)) <$> (running (gear K G) i (g.state i) o).via fun z => r (.inr z)
    else pure (none, g)
  | .corrupt i, g => pure (if ¬ g.log.Corrupt i then (some (g.state i), { g with log := g.log.add (.corrupt i) }) else (none, g))
  | .ideal c j, g => pure (if ∀ i ∈ c, g.log.Corrupt i then some (g.shared j) else none, g)
variable (win : Goal (layered (gear K G)) α)
/-- The verdict, which asks that keys and hashes differ. -/
def ending (a : α) (g : Config (onBytes T K G)) : Prog Q R Prop := (fun b => w.Good ∧ (b ∨ Twice (asRead g))) <$>
  ((win a (asRead g)).via (T.oracle (fun _ => []) fun _ => [])).via fun z => r (.inl z)
end Par
/-- The input of the adversary and the first state, where all machines are honest. -/
def opened {τ : Types} {O : Type} {RO : O → Type} (S : Scheme τ O RO) (y : τ.Pub × (τ.Id → S.State) × S.Shared) : (τ.Pub × (τ.Id → Option S.State)) × Config S :=
  ((y.1, fun _ => none), ⟨⟨y.1, []⟩, y.2.1, y.2.2⟩)
abbrev Dealt (G : Setup) := (types G Unit).Pub × (Party G → Store G × Desk G) × (Party G → Bytes)
/-- The result of the set-up at the spare keys u, the hedges and the seeds x. -/
def dealt' (u : Party G × Party G → Dig) (hedge x : Party G → Dig) : Dealt G :=
  (([], ()), fun i => (((fun j => u (pairOf i j), hedge i), { seed := x i, pk := publicKeys (gear K G) x }), {}), publicKeys (gear K G) x)
/-- The set-up draws spare keys, hedges, seeds and the hashes of the committees. -/
def drawn {Z : Type} {V : Z → Type} (k : Dealt G → Pinned G → Prog Z V β) : Prog Z V β :=
  .draw (unif (Party G × Party G → Dig)) fun u => .draw (unif (Party G → Dig)) fun hedge => .draw (unif (Party G → Dig)) fun x => .draw (unif (Manned G → Dig)) fun c =>
    k (dealt' K u hedge x) (publicKeys (gear K G) x, c)
section Run
variable (win : Goal (layered (gear K G)) α) {Z : Type} {V : Z → Type}
/-- The run after the set-up y, where w stands. -/
def parRun (r : (z : Mixed G) → Prog Z V (Mixed.Ans G z)) (A : Threshold.Adversary (onBytes T K G) α) (y : Dealt G) : Prog Z V Prop :=
  (A (opened (onBytes T K G) y).1).serve (answering T K w r) (opened (onBytes T K G) y).2 >>= fun e => ending T K w r win e.1 e.2
/-- The chance in the game over the tables ν, with these readings. -/
def parChance (ν : (z : Z) → PMF (V z)) (r : Pinned G → (z : Mixed G) → Prog Z V (Mixed.Ans G z)) (A : Threshold.Adversary (onBytes T K G) α) : ℝ :=
  (lazy ν (drawn K fun y w => parRun T K w win (r w) A y) (fun _ => none) True).toReal
end Run

/-! ## The steps -/
def blankEvent {W : Gear G} : Event (layered W) → Event (layered W)
  | .step i r x y n => .step i r (x.map id fun _ => .copy 0 0) y n | .corrupt i => .corrupt i
/-- The state with the inputs of the network struck from its record. -/
def blank {W : Gear G} (c : Config (layered W)) : Config (layered W) := ⟨⟨c.log.pub, c.log.events.map blankEvent⟩, c.state, c.shared⟩
/-- The goal calls H and ExpandA alone, and reads no input of the network. -/
structure Seemly {W : Gear G} (win : Goal (layered W) α) : Prop where
  calls : ∀ a c, ∃ p : X Prop, win a c = p.via fun z => .ask (.inl (.inl z)) .ret
  same : ∀ a (c : Config (layered W)), Fed c.log → win a (blank c) = win a c
/-- The hashes of the committees are drawn first, and equal keys and hashes are paid for. -/
def Draws : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) (α : Type) (win : Goal (layered (gear K G)) α) A, T.Even K →
  reach T K win A ≤ parChance T K win (Octet.law G) (onLeft T) A + G.n ^ 2 * (sameKey K + 1 / 2 ^ 512)
/-- An input names one atom. -/
def NamesOne : Prop := ∀ (G : Setup) (T : Site) (w : Pinned G), G.Fit → w.Good →
  ∀ (a a' : Atom G) f, a.input T w.1 w.cx = some f → a'.input T w.1 w.cx = some f → a = a'
/-- A program sees the same tables on both sides, but for spent streams. -/
def Swaps : Prop := ∀ (G : Setup) (T : Site) (w : Pinned G), G.Fit → (∀ ρ, (T.context ρ).length = 96) → w.Good → ∀ P : Mixeds G Prop,
  lazy (Octet.law G) (P.via (onLeft T w)) (fun _ => none) True ≤ lazy (Broad.law G) (P.via (onRight T w)) (fun _ => none) True + .ofReal (1 / 2 ^ 1900)
/-- The game under the relay. -/
def Relayed' : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) (α : Type) (win : Goal (layered (gear K G)) α) A, Seemly win →
  parChance T K win (Broad.law G) (onRight T) A ≤ chance (gear K G) win ((relay T K G α).run A)
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making
