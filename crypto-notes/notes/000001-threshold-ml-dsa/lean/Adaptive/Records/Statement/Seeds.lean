import Adaptive.Records.Statement.Link
/-! # One seed for each party

Each party holds one link seed, from which an oracle derives the seed of each key pair that the party makes and the
coins of each encapsulation. The adversary queries that oracle in superposition and gets a seed when its party falls.
The claim brings this game to the game of Statement/Link, where seeds and coins are fresh draws. The price is a search
for a seed, and each label names its party, so no term grows with the number of parties.

The oracle is written in two parts. At the seed of the party that a label names, it holds the values that the links
use. Elsewhere it holds values of queries that the protocol's machine answers. If these are random oracles that no other
code reads, the two parts together are one random oracle (Statement/SeedsDirect). The adversary may also read the coins
toward keys other than the peer's own at any time, so it can name them as an honest party makes them.

*Left out.* The link seed is a fresh draw, and its own derivation from a lasting key is not modelled. Only the keys and
coins of pairs are derived from it, not nonces, secrets that are fresh for a connection, or coins for other links. Each
reveal costs the wrapper two classical calls for each pair. In superposition the wrapper
looks a label up among all pairs, by a scan or a memory that is read in superposition. -/
noncomputable section
namespace Adaptive.Records
open Classical Common Function Quantum Tables Net
variable {G I α K S T : Type} {RG : G → Type} {N : Net G RG I α} [Fintype T] [Nonempty T] {L : Link N K S T}
namespace Link
/-- What is derived: the seed of the key of a pair, and the coins of a pair toward a key. -/
inductive Label (L : Link N K S T) | key (e : L.E) | coin (e : L.E) (ek : L.EK)
abbrev Label.Val : L.Label → Type | .key _ => L.Sd | .coin .. => L.Cn
def Label.owner : L.Label → Fin L.n | .key e => L.lo e | .coin e _ => L.hi e
/-- Seeds, and the queries that hold the rest of the oracle: at a string (some) and at the owner's seed (none). -/
structure Seeds (L : Link N K S T) : Type 1 where
  (Λ : Type) [finite : Fintype Λ] [filled : Nonempty Λ]
  (query : Option Λ → L.Label → N.O) (value : ∀ n x, N.RO (query n x) → x.Val)
attribute [instance] Seeds.finite Seeds.filled
variable (D : L.Seeds)
/-- derive queries the oracle, foreign reads coins toward a key other than the peer's own, and reveal shows a seed. -/
inductive Seeds.Call | old (x : L.Call) | derive (n : D.Λ) (x : L.Label) | foreign (e : L.E) (ek : L.EK) | reveal (j : Fin L.n)
abbrev Seeds.Call.Reply : D.Call → Type
  | .old x => x.Reply | .derive _ x => x.Val | .foreign .. => Option L.Cn | .reveal _ => Option D.Λ
abbrev Seeds.Foe := Attacker L.Input D.Call (Seeds.Call.Reply D) α
namespace Seeds
variable {D} {X : Type} {RX : X → Type}
/-- The value at n and x. hit says that n is the owner's seed, sd and cn give the values in use, and ask queries the machine. -/
def derived (ask : (y : N.O) → Prog X RX (N.RO y)) (pub : L.box.Public) (sd : L.E → L.Sd) (cn : L.E → L.Cn) (hit : Prop) (n : D.Λ) :
    (x : L.Label) → Prog X RX x.Val
  | .key e => if hit then pure (sd e) else D.value _ _ <$> ask (D.query (some n) (.key e))
  | .coin e ek => if hit then if ek = pub.1 e then pure (cn e) else D.value _ _ <$> ask (D.query none (.coin e ek))
      else D.value _ _ <$> ask (D.query (some n) (.coin e ek))
def other (ask : (y : N.O) → Prog X RX (N.RO y)) (pub : L.box.Public) (e : L.E) (ek : L.EK) : Prog X RX (Option L.Cn) :=
  if ek = pub.1 e then pure none else (fun y => some (D.value _ _ y)) <$> ask (D.query none (.coin e ek))
/-- The seeds, the parties whose seeds were shown, the state of machine and links, and the state of the box. -/
abbrev State (D : L.Seeds) := (Fin L.n → D.Λ) × Set (Fin L.n) × (N.St × N.Tally S) × L.box.State
abbrev Under (L : Link N K S T) := Prog (L.Side ⊕ (Fin 1 → K) × L.box.X) (Two (Side.Reply L) fun _ => L.Y)
/-- Code of the links in the real game of the box. -/
def boxed {β : Type} (p : L.Code β) (m : L.box.State) : Under L (β × L.box.State) := p.serve (Box.game Box.State.point Prop).host m
/-- If always holds, the oracle holds the values in use at each seed, and else at the shown seeds alone. -/
def host (always : Prop) : (x : D.Call) → D.State → Under L (x.Reply D × D.State)
  | .old x, s => (fun y => (y.1.1, s.1, s.2.1, y.1.2, y.2)) <$> boxed (code s.2.2.2.pub x s.2.2.1) s.2.2.2
  | .derive n x, s => (fun y => (y.1, s)) <$> boxed (derived (fun y => machine (N.oracle y s.2.2.1.1)) s.2.2.2.pub s.2.2.2.coins.1
      s.2.2.2.coins.2 (n = s.1 x.owner ∧ (always ∨ x.owner ∈ s.2.1)) n x) s.2.2.2
  | .foreign e ek, s => (fun y => (y.1, s)) <$> boxed (D.other (fun y => machine (N.oracle y s.2.2.1.1)) s.2.2.2.pub e ek) s.2.2.2
  | .reveal j, s => pure (if N.fell s.2.2.1.1 (L.who j) then (some (s.1 j), s.1, insert j s.2.1, s.2.2) else (none, s))
variable (D) in
def game (always : Prop) (r : ℕ) : Layer L.Input (Call.Reply D) α Unit (Side.Reply L) Prop :=
  ⟨D.State, (Fin 1 → K) × L.box.X, fun _ => L.Y, fun _ => unif L.Y, fun _ => do
      let z ← sample (unif L.box.Coins); let m := L.box.deal (fun e => (L.gen (z.1 e)).1) z
      let y ← boxed (machine N.start) m; let vk ← boxed (keys (aux (.sig .keys))) m
      pure ((y.1.1, m.pub, vk.1), ← sample (unif (Fin L.n → D.Λ)), ∅, (y.1.2, fun _ => [], 0), m),
    host always, fun a s => (·.1 ∧ s.2.2.1.2.2 ≤ r) <$> boxed (machine (N.win a s.2.2.1.1)) s.2.2.2⟩
/-- **The game on real links with seeds.** -/
def real (E : Env G RG) (r : ℕ) (A : D.Foe) : ℝ := (L.Γ.beside L.n False E).Pr ((D.game True r).run A.shadow ())

/-- One call for each pair. -/
def all {β : Type} (f : L.E → Prog X RX β) : Prog X RX (L.E → β) :=
  (fun v e => v (Fintype.equivFin L.E e)) <$> each _ fun i => f ((Fintype.equivFin L.E).symm i)
/-- The wrapper holds seeds of its own. When it shows one, it fetches the seeds and coins of fallen parties. -/
def wrapper (seed : Fin L.n → D.Λ) (pub : L.box.Public) : (x : D.Call) → Set (Fin L.n) × (L.E → L.Sd) × (L.E → L.Cn) →
    Prog L.Call Link.Call.Reply (x.Reply D × Set (Fin L.n) × (L.E → L.Sd) × (L.E → L.Cn))
  | .old x, s => (·, s) <$> call x
  | .derive n x, s => (·, s) <$> derived (fun y => call (Link.Call.pub (.ask y))) pub s.2.1 s.2.2 (n = seed x.owner ∧ x.owner ∈ s.1) n x
  | .foreign e ek, s => (·, s) <$> D.other (fun y => call (Link.Call.pub (.ask y))) pub e ek
  | .reveal j, s => call (Link.Call.pub .look) >>= fun v => if v.fell (L.who j) then do
      let sd ← all fun e => call (Link.Call.admin (.seed e)); let cn ← all fun e => call (Link.Call.admin (.coins e))
      pure (some (seed j), insert j s.1, fun e => (sd e).getD (s.2.1 e), fun e => (cn e).getD (s.2.2 e))
    else pure (none, s)
/-- The adversary against links with fresh draws. -/
def wrap (A : D.Foe) : L.Foe := ⟨A.S, A.start, fun i => .draw (unif (Fin L.n → D.Λ)) fun seed =>
  (A.tree i).serve (wrapper seed i.2.1) (fun a _ => .ret a) (∅, fun _ => Classical.arbitrary _, fun _ => Classical.arbitrary _)⟩
def queried : D.Call → Bool | .old x => Link.queried x | .derive .. => true | _ => false
def keyed : D.Call → Bool | .old x => Link.keyed x | .derive .. => true | _ => false
end Seeds
end Link
open Link
/-- **Seeds cost a search.** The counts are those of Fits, with the calls of derive among q and h. The wrapped adversary
keeps them, so the claims on lasting links apply to it. -/
def Seeded : Prop := ∀ (G I α K S T : Type) (RG : G → Type) (N : Net G RG I α) [Fintype T] [Nonempty T] [Fintype K] [Nonempty K]
  (L : Link N K S T) (D : L.Seeds) (E : Env G RG) (r : ℕ) (A : D.Foe) (a : G → Bool) (q d h n : ℕ),
  N.Grows → A.Meets Seeds.keyed (Law.Plain Seeds.queried · 1) q d h → (∀ i, Law.Calls (· matches .old (.open ..)) (A.shadow i) n) →
  (∀ y s, Law.Plain a (N.oracle y s) 1) → Tabled E a →
  let find : ℝ := (√((q + h) / Fintype.card D.Λ) + √(q / Fintype.card D.Λ)) ^ 2
  Fits E (Seeds.wrap A) a q d h n ∧ Seeds.real E r A ≤ (√(Link.real E r (Seeds.wrap A) + find) + 2 * √(d * find)) ^ 2
/-- The wrapper answers a query by one call at most, with no draw and no change of state. It makes one query of the
machine for each such query, derive or foreign, and keeps the counts of moves and of calls for signatures. -/
def Wraps : Prop := ∀ (G I α K S T : Type) (RG : G → Type) (N : Net G RG I α) [Fintype T] [Nonempty T] (L : Link N K S T) (D : L.Seeds)
  (A : D.Foe) c q d h, A.Meets c (Law.Plain Seeds.queried · 1) q d h →
  (∀ seed pub, Law.Pointwise Seeds.queried Link.queried 1 (Seeds.wrapper (D := D) seed pub)) ∧ ∀ i m,
  (Law.Calls (· matches .old (.pub (.ask _)) | .derive .. | .foreign ..) (A.shadow i) m →
    Law.Calls (· matches .pub (.ask _)) ((Seeds.wrap A).shadow i) m) ∧
  (Law.Calls (· matches .old (.pub (.act _)) | .old (.pub (.inject ..)) | .old (.open ..)) (A.shadow i) m →
    Law.Calls (· matches .pub (.act _) | .pub (.inject ..) | .open ..) ((Seeds.wrap A).shadow i) m) ∧
  (Law.Calls (· matches .old (.admin (.card _)) | .old (.admin (.wrap ..)) | .old (.admin (.sign ..))) (A.shadow i) m →
    Law.Calls (· matches .admin (.card _) | .admin (.wrap ..) | .admin (.sign ..)) ((Seeds.wrap A).shadow i) m)
end Adaptive.Records
