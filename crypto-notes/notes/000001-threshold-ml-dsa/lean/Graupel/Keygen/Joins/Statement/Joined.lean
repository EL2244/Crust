import Graupel.Keygen.Joins.Statement.Many
import Graupel.Keygen.Links.Statement.Own
/-! # Rounds 0 to 32 on real messages, followed by any later game: the layers of the reduction

These are the layers of Graupel.Keygen.Links.Statement.Joined and Made, on the game of Many in this folder. They serve the reduction of
Own, and the comments of those two files say what they do. -/
noncomputable section
namespace Graupel.Keygen.Links.Joins
open Classical Finset Function Common Common.Channels Whole _root_.Graupel.Keygen.Joins
open Moulin.Engine (soundnessError)
open MoulinUnaided MoulinUnaided.EngineWire
open MoulinUnaided.EngineWire.Apart (pass)
open MoulinUnaided.Engine.Shared (trapdoorTerms hidingTerms simulator)
open Program (rest rules everyChance draw Sized wireMark)
open Cut (Session session)
variable {T N : ℕ} {C : Finset Party} {R : ℕ} (J : Joint (Program.setup T N C R)) (loads : Table → Prop) {α : Type}
  (F : After J.late.Hist α) (Q : ℕ)

/-! ## What a party carries into round 23 -/
abbrev face := (rest (many J.late T N C loads F Q) T N C R).face
/-- An order to party i in the session s. -/
abbrev ordered (s : J.late.Name) (i : Party) (o : Order J.late) : MoulinUnaided.EngineWire.Move (face J loads F Q) J.engine :=
  .base (.inl (.within s (.inr (.inr (.inr (i, o))))))
/-- **The layer.** It names each session that passes, and it fills in the order to begin. -/
def keeping : (x : MoulinUnaided.EngineWire.Move (face J loads F Q) J.engine ⊕ Small J.engine) → Record J →
    MoulinUnaided.EngineWire.Apart.Moves (face J loads F Q) J.engine (Asking (face J loads F Q) J.engine x × Record J)
  | .inl (.start j t), b => (fun r => (r, if r then { b with runs := b.runs ++ [(j, t)] } else b)) <$> pass (.start j t)
  | .inl (.begin c ns), b => (fun r => (r, if r.isSome then { b with nonces := update b.nonces c ns } else b)) <$> pass (.begin c ns)
  | .inl (.key n i j k), b => (·, { b with named := b.named.set n i j k }) <$> pass (.key n i j k)
  | .inl (.reply c r held sum tags), b => (fun m => (m, match m, b.runs[c]?, b.nonces c with
      | some _, some (i, t), some ns => let r := { r with nonces := if b.seen c = [] then ns else r.nonces }
        { b with seen := update b.seen c ((if i ∈ t.old then J.engine.fill t (bare r) else r) :: b.seen c) }
      | _, _, _ => b)) <$> pass (.reply c r held sum tags)
  | .inl (.pass c v tags), b => match b.runs[c]?, b.nonces c with
    | some (_, t), some ns => do
      let _ ← MoulinUnaided.EngineWire.Apart.pass (F := face J loads F Q) (.base (.inl (.name (t, ns))))
      (fun r => (r, if r.isSome ∧ b.passed (t, ns) = none then { b with passed := update b.passed (t, ns) (b.seen c) } else b)) <$>
        pass (.pass c v tags)
    | _, _ => pure (none, b)
  | .inl (.base (.inl (.name _))), b => pure (some (), b)
  | .inl (.base (.inl (.within s (.inr (.inr (.inr (i, .begin ..))))))), b => match b.passed s with
    | some l => (·, b) <$> pass (ordered J loads F Q s i (.begin s (closingReply :: l) (fun _ => some i) fun j =>
        if h : i.val < N ∧ j.val < N then b.named (keyOf s ⟨i, h.1⟩ ⟨j, h.2⟩) ⟨i, h.1⟩ ⟨j, h.2⟩ else 0))
    | none => pure (some none, b)
  | x, b => (·, b) <$> call x

/-! ## The game with a hand-over of rows -/
variable {X : Type} (RX : X → Type)
/-- An adversary moves in all rounds and makes further calls X. -/
abbrev Player := MoulinUnaided.EngineWire.Named.Beside (face J loads F Q) J.engine RX α
variable {J loads F Q RX}
def kept (A : Player J loads F Q RX) : Player J loads F Q RX := fun y => Prod.fst <$> (A y).serve (fun
  | .inl x, b => (keeping J loads F Q x b).via fun z => .ask (.inl z) .ret
  | .inr z, b => .ask (.inr z) fun r => .ret (r, b)) (.init J)
variable (L : Limits) (n : ℕ)
/-- **The game of all rounds**, for n runs of single parties, with the further calls and the streams of honest pairs left open. A stream
names its side: whether the greater party of the pair reads it. -/
def reading (A : Player J loads F Q RX) : Prog ((Outer J ⊕ X) ⊕ Bool × J.Plain) (Two (Two Outer.Ans RX) fun _ => Broad) Prop :=
  (Cut.opened J.wider (rules T N C R n) L ((rest (many J.late T N C loads F Q) T N C R).after Program.layout) (kept A)).via fun
    | .inl (.inl z) => .ask (.inl (.inl (.inl z))) .ret
    | .inl (.inr (.inl y)) => .ask (.inr (y.1.1 = some y.1.2.2, .inr y.2)) fun r => .ret r.2
    | .inl (.inr (.inr y)) => .ask (.inl (.inl (.inr y))) .ret
    | .inr (.inl z) => .ask (.inl (.inr z)) .ret
    | .inr (.inr y) => .ask (.inr (y.1 = some (session y.2).2.2, .inl y.2)) fun r => .ret r.1

/-! ## From cut sides to the ideal engine -/
/-- Programs that cut sides of sessions. -/
abbrev Cutting (J : Joint (Program.setup T N C R)) (loads) (F : After J.late.Hist α) (Q) := Player J loads F Q fun _ : Crossed.Side J.plan => Unit
/-- Passes each cut on. In the order to begin, it names the key of a pair by the party if its side is cut, and else by none. -/
def relabel : (x : (Move (face J loads F Q) J.engine ⊕ Small J.engine) ⊕ Crossed.Side J.plan) → (Crossed.Side J.plan → Prop) →
    Prog ((Move (face J loads F Q) J.engine ⊕ Small J.engine) ⊕ Cut.Sides (Program.setup T N C R))
      (Two (Asking (face J loads F Q) J.engine) fun _ => Unit) (Two (Asking (face J loads F Q) J.engine) (fun _ => Unit) x × (Crossed.Side J.plan → Prop))
  | .inr s, c => .ask (.inr fun i h => (h, decide (i = h.2.2)) = s) fun _ => .ret ((), fun t => c t ∨ t = s)
  | .inl (.inl (.base (.inl (.within s (.inr (.inr (.inr (i, .begin name past _ keys)))))))), c =>
      .ask (.inl (.inl (ordered J loads F Q s i (.begin name past (fun j =>
        if ∃ h ∈ pairIn (G := Program.setup T N C R) name i j, c (h, decide (j < i)) then some i else none) keys)))) fun r => .ret (r, c)
  | .inl x, c => .ask (.inl x) fun r => .ret (r, c)
/-- The adversary in the engine's network, for a program B that has the layer of Joined inside. -/
def compiled (B : Cutting J loads F Q) := Program.Fixed.compileParts L
  (Cut.guarded J.wider fun y => Prod.fst <$> (B y).serve relabel fun _ => False)
/-- The adversary over the ideal engine. -/
def lowered (B : Cutting J loads F Q) : (many J.late T N C loads F Q).Adversary := Program.translate _ T N C R
  ((simulator (F := face J loads F Q) (naming L (Program.setup T N C R)) (rules T N C R n)).run (compiled L B))
/-- The engine's terms around the chance x over the ideal engine, and the guesses in rounds 0 to 22 for m messages and q calls of G. -/
def total (B : Cutting J loads F Q) (m q : ℕ) (x : ℝ) : ℝ :=
  let ν := naming L (Program.setup T N C R); let ρ := rules T N C R n; let P := (draw (many J.late T N C loads F Q) T N C R).after Program.layout
  trapdoorTerms ν ρ P (compiled L B) + soundnessError n + Moulin.Engine.factor n * (hidingTerms ν ρ P (compiled L B) + x) +
    EngineWire.guesses J.engine m q + 256 * m / 2 ^ 256
/-- The adversary after the ideal key generation, for the guess g of the session. -/
def guessed (B : Cutting J loads F Q) (g : ℕ) : Ideal.Adversary F :=
  Whole.Joins.tied T N C loads F (simulate T N C F (atRun g (lowered L n B)))

/-! ## Counts -/
/-- The adversary makes qH calls of oracles and streams, q₂ calls of G in rounds 30 and 31 and M moves in rounds 23 to 32, in the later game or
for a pass, and it hands m ≤ R messages to parties and makes q₁ calls of G in rounds 0 to 22, as Asks counts them. -/
structure Bounded (A : Player J loads F Q RX) (qH q₂ M m q₁ : ℕ) : Prop where
  oracles : ∀ y, Law.Calls (Sum.elim (wireMark (among' isOracle ∘ .inl) false) fun _ => false) (A y) qH
  vows : ∀ y, Law.Calls (Sum.elim (wireMark (among' isHash ∘ .inl) false) fun _ => false) (A y) q₂
  moves : ∀ y, Law.Calls (Sum.elim (wireMark (among' isMessage ∘ .inl) true) fun _ => false) (A y) M
  messages : ∀ y, (A y).Calls (· matches .inl (.inl (.begin ..)) | .inl (.inl (.reply ..)) | .inl (.inl (.pass ..))) m
  hashes : ∀ y, (A y).Calls (· matches .inl (.inl (.G _)) | .inl (.inr _)) q₁
  tosses : m ≤ R

/-! ## Keys from the KEM -/
variable {K₀ : Type} {κ : Capsule K₀} {σ : Slots} [AddCommGroup Key] (party : Fin σ.U → Fin N)
  (G : K₀ → Written.Input (OnKem.format J) κ → Key) (A : Player J loads F Q (Crossed.Asks.Ans J.plan κ σ (Written.Sender (OnKem.format J) κ) Key))
/-- Runs the ideal exchange, and cuts a side that gets its key after its peer on other capsules. -/
def alone : Cutting J loads F Q := fun y => KeyChain.sided (O := Move (face J loads F Q) J.engine ⊕ Small J.engine) (OnKem.half party G) <|
  (Prod.fst <$> ((kept A y).via fun
    | .inl x => .ask (.inl (.inl x)) .ret | .inr z => .ask (.inl (.inr z)) .ret).serve (Crossed.judge (Y := Unit) party) fun _ => none).via fun
    | .inl z => .ask (.inl z) .ret | .inr (.inl s) => .ask (.inr s) .ret | .inr (.inr _) => pure ()
end Graupel.Keygen.Links.Joins
