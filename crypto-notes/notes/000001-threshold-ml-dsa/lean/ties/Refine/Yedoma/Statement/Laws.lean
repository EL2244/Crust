import Refine.Yedoma.Statement.Engine
/-! # What this design needs of the engine

A *net* is what a caller sees of a program: the vectors, public vectors and places that its calls have returned, with their rings,
lanes, rounds and rules. The laws say that each call returns, in the cases and under the caps of its law, if what it names exists and the program has room for its price, and what
stands in a run after each round. They are premises of the claims that exclude panics, and of those on true replies, on accepted
requests and on reached states. The claims that the code follows a step need none. Statement/Code.lean says under which premises the
engine's code meets them.

The laws fix no value that the engine computes, and do not say that it accepts a program: an engine that refuses all programs meets
them. They say nothing of a run or relay after a refusal, since the holder and the coordinator then drop it. A net holds no senders, and of
seals only the guards and the places that a run seals by its word. The laws on runs take plain and sealed keys alike. That true replies meet the rules of a net
is a reading of specs/seed-engine.md, and no law here. -/
noncomputable section
namespace Refine.Yedoma
open Aeneas Aeneas.Std Rust yedoma Classical Function
open _root_.seed_engine (keys.Terms keys.Keys name.Salt name.Request Abort)
open _root_.seed_engine.program (Wire Public Place Tie Picks Early Check Ring Family Parties)
open Refine.SeedEngine (Valid Either degreeOf bit)
open _root_.ExactSeeds (Fp)
open _root_.ExactSeeds.Lines (Bit)
open Common (Fq)

/-! ## Nets -/
/-- How a vector gets its points: from seeds, from the caller, from the holders of a set, as an input, as a kept place, or as a sum. -/
inductive Made | drawn | given | ofSet | input | kept | formed
  deriving DecidableEq
/-- What its values are on true replies. -/
inductive Rule
  | free | zero | not (a : Wire) | and (a : Wire) (p : Public) | concat (l : List (Run Wire)) | pick (l : List Wire) (p : Picks)
  | form (products : List (Wire × Wire)) (linear : Option Wire) | dot (a b : Side Wire) (z : Sizes) (linear : Option Wire)
  | sum (l : List Wire) | early (left a b : Side Wire) (z : Sizes) (linear : Wire)
structure Node where (ring : Ring) (count ready : ℕ) (made : Made) (rule : Rule) (known : U32 := 0#u32) (output : Bool := false)
/-- A public vector is a reply, or else the caller gives it. -/
structure Shown where (ring : Ring) (count ready : ℕ) (reply : Bool) (rule : Rule)
/-- The sides of a vector of ties, end to end, and the numbers that are bound to it, each by its dealer and its digits. -/
abbrev Link := List Wire × List (ℕ × List Wire)
/-- sum gives the lanes and round of a sum place, early the inner dot and round of an early place, check the round of a Verdict, last
the last round of a place, and calls the number of calls so far, with 16 more for each check. refused marks a check with no row, after which no plan grows.
guards gives the guards and whether their seals are lean, sealing whether the program seals by its word, and forced the replies and rounds of
the places that were called under this word. -/
structure Net where
  (terms : keys.Terms) (parties : Parties) (run : Bool)
  (node : Wire → Option Node) (shown : Public → Option Shown) (sum : Place → Option (ℕ × ℕ)) (tie : Tie → Option Link)
  (early : Early → Option (Side Wire × Side Wire × Sizes × ℕ)) (check : Check → Option ℕ) (last calls : ℕ)
  (refused : Prop) (guards : Option (U32 × Bool)) (sealing : Bool) (forced : List (Public × ℕ))

namespace Net
variable (n : Net)
def empty (t : keys.Terms) (p : Parties) (run : Bool) : Net :=
  ⟨t, p, run, fun _ => none, fun _ => none, fun _ => none, fun _ => none, fun _ => none, fun _ => none, 0, 0, False, none, false, []⟩
def Has (w : Wire) : Prop := n.node w ≠ none
def count (w : Wire) : ℕ := (n.node w).elim 0 (·.count)
def ring (w : Wire) : Ring := (n.node w).elim .Bit (·.ring)
/-- The last round after which one of these vectors stands. -/
def ready (l : List Wire) : ℕ := (l.map fun w => (n.node w).elim 0 (·.ready)).foldr max 0
def holders : U32 := word32 (2 ^ n.terms.n.val - 1)
def knows : Family → U32
  | .All => 0#u32
  | .Known j _ => word32 (2 ^ (j.val % 32))
  | .One U => n.holders &&& ~~~U
/-- One more call, after which the tie t is x. -/
def links (t : Tie) (x : Link) : Net := { n with calls := n.calls + 1, tie := update n.tie t (some x) }
/-- One more call, and a place in round r. -/
def tick : Net := { n with calls := n.calls + 1 }
def sends (r : ℕ) : Net := { n with last := max n.last r }
/-- n' is n after a call that made the new vector w, or the new public vector p. -/
def Adds (w : Wire) (x : Node) (n' : Net) : Prop := n.node w = none ∧ n' = { n.tick with node := update n.node w (some x) }
def Shows (p : Public) (x : Shown) (n' : Net) : Prop := n.shown p = none ∧
  n' = { n.tick with shown := update n.shown p (some x), forced := if n.sealing ∧ x.reply then (p, x.ready) :: n.forced else n.forced }
/-- The vectors of a form exist. The first one gives the ring and the lanes. -/
def wires (l : List (Wire × Wire)) (a : Option Wire) : List Wire := (l.flatMap fun p => [p.1, p.2]) ++ a.toList
def Names (l : List (Wire × Wire)) (a : Option Wire) : Prop := wires l a ≠ [] ∧ l.length < 256 ∧ ∀ w ∈ wires l a, n.Has w
def kept (l : List (Wire × Wire)) (a : Option Wire) : Node :=
  ⟨n.ring (wires l a).head!, n.count (wires l a).head!, n.ready (wires l a) + 1, .kept, .form l a, 0#u32, false⟩
/-- The sides of a dot exist, and it has no more columns than a group of the check has lanes. -/
def Dots (a b : Side Wire) (z : Sizes) : Prop :=
  n.Has a.wire ∧ n.Has b.wire ∧ Bounded a b z ∧ z.cols ≤ if n.ring a.wire = .Bit then 256 else 26
end Net
/-- The units that c lanes of a ring take from the seeds, up to one, and the price of a form with l products on these lanes. -/
def span (ring : Ring) (c : ℕ) : ℕ := if ring = .Bit then c / 64 else c
def Node.price (y : Node) (l : ℕ) : ℕ := (l + 1) * (y.count + 1) + span y.ring y.count

/-! ## Values on true replies -/
/-- A value for each lane of each vector and public vector, by ring, and the lists of lanes. -/
structure Values where
  (bit shownBit : Usize → ℕ → Bit) (long shownLong : Usize → ℕ → Fq) (short shownShort : Usize → ℕ → Fp) (list : Picks → ℕ → ℕ)
/-- Lane l under a rule, from the values v and the public values u in one ring. -/
def Rule.at {R : Type} [CommRing R] (n : Net) (list : Picks → ℕ → ℕ) (v u : Usize → ℕ → R) (own : R) (l : ℕ) : Rule → R
  | .free => own
  | .zero => 0
  | .not a => 1 + v a l
  | .and a p => v a l * u p l
  | .concat x => joined v x l
  | .pick x p => joined v (x.map fun w => (w, 0, n.count w)) (list p l)
  | .form x a => formAt v x a l
  | .dot a b z linear => dotAt v a b z (n.count a.wire) (n.count b.wire) l + linear.elim 0 (v · l)
  | .sum x => (x.map (v · l)).sum
  | .early left a b z linear => v linear l + ∑ r ∈ Finset.range z.rows,
      left.at v (n.count left.wire) z.cols 0 r l * dotAt v a b z (n.count a.wire) (n.count b.wire) (r * z.cols + l)
/-- The values x of a vector in this ring meet its rule. -/
def Values.Meets (V : Values) (n : Net) (ring : Ring) (count : ℕ) (rule : Rule) (b : ℕ → Bit) (x : ℕ → Fq) (y : ℕ → Fp) : Prop :=
  ∀ l < count, (ring = .Bit → b l = rule.at n V.list V.bit V.shownBit (b l) l) ∧
    (ring = .Residue → x l = rule.at n V.list V.long V.shownLong (x l) l) ∧
    (ring = .Short → y l = rule.at n V.list V.short V.shownShort (y l) l)
/-- All vectors and public vectors of a net meet their rules. -/
def Values.Agree (V : Values) (n : Net) : Prop :=
  (∀ w, ∀ x ∈ n.node w, V.Meets n x.ring x.count x.rule (V.bit w) (V.long w) (V.short w)) ∧
  ∀ p, ∀ x ∈ n.shown p, V.Meets n x.ring x.count x.rule (V.shownBit p) (V.shownLong p) (V.shownShort p)
/-- The number with these digits in lane i. -/
def Values.number (V : Values) (digits : List Wire) (i : ℕ) : ℕ := Nat.ofDigits 2 (digits.map fun w => (V.bit w i).val)
/-- The numbers of each tie add up to its side, in the ring of the side. The engine's link is meant to check this, and no law here says so. -/
def Values.Tied (V : Values) (n : Net) : Prop := ∀ t, ∀ x ∈ n.tie t, ∀ i < (x.1.map n.count).sum,
  let (runs, total) := (x.1.map fun w => (w, 0, n.count w), (x.2.map fun y => V.number y.2 i).sum)
  (n.ring x.1.head! = .Residue → (total : Fq) = joined V.long runs i) ∧ (n.ring x.1.head! = .Short → (total : Fp) = joined V.short runs i)

/-! ## Programs -/
variable [X : Engine]
/-- The relations between the states of the engine and what a caller sees. A program has a size, which is the sum of the prices of its
calls. A plan has a number of rounds, and a relay the number of its next step too. -/
inductive Stage | joined | ready | sent | verdict | passed
  deriving DecidableEq
structure Seen where (net : Net) (rounds me : ℕ) (stage : Stage) (done : ℕ)
structure Sight where
  Sees : X.Program → Net → ℕ → Prop
  Plans : X.Plan → Net → ℕ → Prop
  Runs : X.Run → Seen → Prop
  Relays : X.Relay → Net → ℕ → ℕ → Prop
variable (E : Sight)
/-- On a program that shows n, with room for the price 64 + k, the step x returns, and the program then shows a net in which post holds. -/
def Sight.Makes {α : Type} (n : Net) (k : ℕ) (x : Build.Makes α) (post : α → Net → Prop) : Prop :=
  ∀ p z, E.Sees p n z → z + (64 + k) ≤ room → ∃ a p' n', x p = some (a, p') ∧ E.Sees p' n' (z + (64 + k)) ∧ post a n'
/-- The step x reads a, and changes nothing. -/
def Reads {σ α : Type} (x : Does σ α) (s : σ) (post : α → Prop) : Prop := ∃ a, x s = some (a, s) ∧ post a

open Build in
/-- The calls that add to a program, read it or finish it. -/
structure Builds : Prop where
  turnTo : ∀ n s, s < n.terms.slots.val → E.Makes n 0 (turnTo s) fun _ n' => n' = n.tick
  plain : ∀ n b rule, E.Makes n 0 follow (fun _ n' => n' = n.tick) ∧ E.Makes n 0 (pack b) (fun _ n' => n' = n.tick) ∧
    E.Makes n 0 (tag rule) fun _ n' => n' = n.tick
  output : ∀ n w x, n.node w = some x →
    E.Makes n 0 (output w) fun _ n' => n' = { n.tick with node := update n.node w (some { x with output := true }) }
  node : ∀ p n z w x, E.Sees p n z → n.node w = some x →
    (x.count < lanes → Reads (count w) p (· = x.count)) ∧ (x.ready < late → Reads (ready w) p (· = x.ready))
  shown : ∀ p n z u x, E.Sees p n z → n.shown u = some x → x.ready < late → Reads (readyPublic u) p (· = x.ready)
  source : ∀ n family ring c, c < lanes → ring = .Bit ∨ ring = .Residue ∨ ring = .Short →
    E.Makes n (span ring c) (source family ring c) fun w => n.Adds w ⟨ring, c, 0, .drawn, .free, n.knows family, false⟩
  given : ∀ n ring c r, c < lanes → r < late → ring = .Bit ∨ ring = .Residue ∨ ring = .Short →
    E.Makes n 0 (given ring c r) fun w => n.Adds w ⟨ring, c, r, .given, .free, 0#u32, false⟩
  ofSet : ∀ n U c r, c < lanes → r < late →
    E.Makes n 0 (ofSet U c r) fun w => n.Adds w ⟨.Bit, c, r, .ofSet, .free, n.knows (.One U), false⟩
  givenPublic : ∀ n c r, c < lanes → r < late → E.Makes n 0 (givenPublic c r) fun u => n.Shows u ⟨.Bit, c, r, false, .free⟩
  xor : ∀ n a b, n.Has a → n.Has b →
    E.Makes n 0 (xor a b) fun w => n.Adds w ⟨.Bit, n.count a, n.ready [a, b], .formed, .sum [a, b], 0#u32, false⟩
  not : ∀ n a, n.Has a → E.Makes n 0 (not a) fun w => n.Adds w ⟨.Bit, n.count a, n.ready [a], .formed, .not a, 0#u32, false⟩
  and : ∀ n a u x, n.Has a → n.shown u = some x →
    E.Makes n 0 (and a u) fun w => n.Adds w ⟨.Bit, x.count, max (n.ready [a]) x.ready, .formed, .and a u, 0#u32, false⟩
  concat : ∀ n l, l.length < lanes → (l.map (·.2.2)).sum < lanes → (∀ x ∈ l, n.Has x.1 ∧ x.2.1 < lanes) →
    E.Makes n 0 (concat l) fun w => n.Adds w ⟨.Bit, (l.map (·.2.2)).sum, n.ready (l.map (·.1)), .formed, .concat l, 0#u32, false⟩
  zeros : ∀ n c, c < lanes → E.Makes n 0 (zeros c) fun w => n.Adds w ⟨.Bit, c, 0, .formed, .zero, 0#u32, false⟩
  picks : ∀ n c r, c < lanes → r < late → E.Makes n 0 (picks c r) fun u => n.Shows u ⟨.Residue, c, r, false, .free⟩
  pick : ∀ n l u x, l.length ≤ 16 → (∀ w ∈ l, n.Has w) → n.shown u = some x → x.ring = .Residue → x.reply = false →
    E.Makes n 0 (pick l u) fun w => n.Adds w ⟨.Bit, x.count, max (n.ready l) x.ready, .formed, .pick l u, 0#u32, false⟩
  input : ∀ n j c r, j < 32 → c < lanes → r < late →
    E.Makes n (c + c / 64) (input j .Bit c r) fun w => (n.sends r).Adds w ⟨.Bit, c, r, .input, .free, word32 (2 ^ j), false⟩
  keep : ∀ n l a U, n.Names l a → E.Makes n ((n.kept l a).price l.length) (keep l a U) fun w => (n.sends (n.kept l a).ready).Adds w (n.kept l a)
  keepIn : ∀ n l a U slots, n.Names l a → let y := n.kept l a
    E.Makes n (y.price (l.length + 1) + 33 * span y.ring y.count + 128) (keepIn l a U slots) fun ws n' =>
    ws.length = 1 + card slots ∧ ws.Nodup ∧ (∀ w ∈ ws, n.node w = none) ∧
      n' = { (n.sends (n.kept l a).ready).tick with node := fun w => if w ∈ ws then some (n.kept l a) else n.node w }
  «open» : ∀ n l a U r, n.Names l a → r < late → let y := n.kept l a
    E.Makes n (y.price (l.length + 1)) («open» l a U r) fun u => (n.sends (max y.ready (r + 1))).Shows u ⟨y.ring, y.count, max y.ready (r + 1), true, y.rule⟩
  openParts : ∀ n l U r, l ≠ [] → l.length < lanes → (∀ w ∈ l, n.Has w) → r < late → let k := max (n.ready l) r + 1
    E.Makes n (l.length + 2 * n.count l.head! + r) (openParts l U r) fun u => (n.sends k).Shows u ⟨n.ring l.head!, n.count l.head!, k, true, .sum l⟩
  keepDot : ∀ n a b z U r, n.Dots a b z → r < late → let k := max (n.ready [a.wire, b.wire]) r + 1
    E.Makes n z.price (keepDot a b z U r) fun w =>
      (n.sends k).Adds w ⟨n.ring a.wire, z.rows * z.cols * z.outer, k, .kept, .dot a b z none, 0#u32, false⟩
  openDot : ∀ n a b z c U r, n.Dots a b z → n.Has c → r < late → let k := max (n.ready [a.wire, b.wire, c]) r + 1
    E.Makes n z.price (openDot a b z c U r) fun u => (n.sends k).Shows u ⟨n.ring a.wire, z.rows * z.cols * z.outer, k, true, .dot a b z (some c)⟩
  sum : ∀ n U c r, c < lanes → r < late → E.Makes n c (sum U c r) fun y n' => n.sum y.1 = none ∧
    Net.Shows { n.sends r with sum := update n.sum y.1 (some (c, r)) } y.2 ⟨.Residue, c, r, true, .free⟩ n'
  ties : ∀ n l, l.length < lanes → (∀ w ∈ l, n.Has w) → ∀ x, x = tieParts l ∨ (∃ w, l = [w] ∧ x = tie w) →
    E.Makes n (l.length + (l.map n.count).sum) x fun t n' => n.tie t = none ∧ n' = n.links t (l, [])
  numbers : ∀ n j l t x, j < 32 → l ≠ [] → l.length ≤ 32 → (∀ w ∈ l, n.Has w) → n.tie t = some x →
    E.Makes n (16 * l.length) (numbers j l t) fun _ n' => n' = n.links t (x.1, x.2 ++ [(j, l)])
  finish : ∀ p n z, E.Sees p n z → ∃ o ∈ finish p, ∀ P ∈ o.toOption, ∃ R, E.Plans P n R
  early : ∀ n left a b z c r, n.Dots a b z → Bounded left left z → n.Has left.wire → n.Has c → n.ready [left.wire, a.wire, b.wire, c] < r → r < late →
    E.Makes n (3 * z.price + r) (early left a b z c r) fun y n' => n.early y.1 = none ∧
      Net.Shows { n.sends r with early := update n.early y.1 (some (a, b, z, r)) } y.2 ⟨.Short, z.cols, r, true, .early left a b z c⟩ n'
open Build in
/-- The same, and the calls that begin a program, name attempts and guards, seal, keep late, check and grow. -/
structure Begins : Prop extends Builds E where
  new : ∀ t p, Valid t → t.slots.val = 1 ∨ p.folds = false → ∃ c ∈ new t p, E.Sees c (.empty t p false) 0
  run : ∀ t U fixed folds, Valid t → ∃ c ∈ run t U fixed folds, E.Sees c (.empty t ⟨U, 0#u32, U, U, folds⟩ true) 0
  named : ∀ n a i, a < lanes → i < 2 ^ 16 → E.Makes n i (named a i) fun _ n' => n' = n.tick
  lateKeep : ∀ n e a b z r' r, n.early e = some (a, b, z, r') → r < late → let k := max (n.ready [a.wire, b.wire]) (max r r') + 1
    E.Makes n (3 * z.price + r) (lateKeep e r) fun w => (n.sends k).Adds w ⟨n.ring a.wire, z.rows * z.cols * z.outer, k, .kept, .dot a b z none, 0#u32, false⟩
  check : ∀ n r, n.run → r < late →
    E.Makes n (2 ^ 18 + r) (check r) fun c n' => ∃ v, n.check c = none ∧ v ≤ max n.last r + 64 ∧
      n' = { n with calls := n.calls + 17, check := update n.check c (some v), refused := n.refused ∨ v ≤ r }
  verdict : ∀ p n z c v, E.Sees p n z → n.check c = some v → v < late → Reads (verdict c) p (· = v)
  grow : ∀ n, E.Makes n 0 grow fun o n' => n' = n.tick ∧ ∀ P ∈ o.toOption, ¬ n.refused ∧ ∃ R, E.Plans P n' R
  guard : ∀ n U b, E.Makes n 0 (guard U b) fun _ n' => n' = { n.tick with guards := some (U, b), sealing := false, forced := [] }
  «seal» : ∀ n b, n.run → n.guards ≠ none → E.Makes n 0 («seal» b) fun _ n' => n' = { n.tick with sealing := b }

/-! ## Runs and relays -/
def modulus : Ring → ℕ
  | .Short => 1021
  | _ => Common.q
/-- The words hold c bits, with zeros after them. -/
def Filled (c : ℕ) (l : List U64) : Prop := l.length = (c + 63) / 64 ∧ ∀ i, c ≤ i → bit l i = false
/-- All replies up to round r stand, in their rings. -/
def Replies.Stand (y : Replies) (n : Net) (r : ℕ) : Prop := ∀ p, ∀ x ∈ n.shown p, x.reply → x.ready ≤ r → x.count < lanes →
  (x.ring = .Bit → ∃ l ∈ y.bits p, Filled x.count l) ∧
  (x.ring = .Residue ∨ x.ring = .Short → ∃ l ∈ y.residues (modulus x.ring) p, l.length = x.count)
namespace Seen
variable (x : Seen)
/-- The points of y stand: those of sources after Join, those of kept places after their round, and the others after their round and the pass. -/
def Stands (y : Node) : Prop :=
  x.stage ≠ .joined ∧ (y.made = .drawn ∨ y.ready ≤ x.done ∧ (y.made = .kept ∨ x.stage = .passed))
/-- A reply was taken last, that of round r or an earlier one, or the run has just opened. -/
def Until (r : ℕ) : Prop := x.stage = .ready ∧ x.done ≤ r
def Knows (y : Node) : Prop := y.known.val.testBit x.me
end Seen
/-- On a run that shows x, the step returns, and post holds of its value and of the run after it. -/
def Sight.Plays {α : Type} (x : Seen) (s : Play.Plays α) (post : α → X.Run → Prop) : Prop :=
  ∀ r, E.Runs r x → ∃ a r', s r = some (a, r') ∧ post a r'

open Play in
/-- The calls on a run that has begun. -/
structure Serves : Prop where
  plan : ∀ P n R, E.Plans P n R → Valid n.terms ∧ n.last ≤ R ∧ R < 2 ^ 40 ∧ (n.run → R < 256)
  state : ∀ r x, E.Runs r x → x.done ≤ x.rounds ∧ x.net.last ≤ x.rounds ∧ x.rounds < 2 ^ 40 ∧ (x.net.run → x.rounds < 256) ∧
    (x.stage = .passed → x.done = x.rounds) ∧ Valid x.net.terms ∧ x.me < x.net.terms.n.val ∧ x.net.parties.preparers.val.testBit x.me ∧
    Reads done r (· = x.done) ∧ Reads rid r (fun _ => True) ∧ Reads waits r (· = decide (x.stage = .verdict)) ∧
    Reads terms r (· = x.net.terms) ∧ Reads preparers r (· = x.net.parties.preparers) ∧
    (x.stage ≠ .joined → (replies r).Stand x.net x.done)
  take : ∀ x k reply, Either k → E.Plays x (take k reply) fun o r => o = .ok () →
    x.stage = .joined ∧ E.Runs r { x with stage := .ready } ∨ x.stage = .sent ∧ E.Runs r { x with stage := .ready, done := x.done + 1 }
  send : ∀ x k, Either k → E.Plays x (send k) fun o r => o.toOption ≠ none →
    x.stage = .ready ∧ E.Runs r { x with stage := if x.done = x.rounds then .verdict else .sent }
  grow : ∀ x k P n R, Either k → E.Plans P n R → E.Plays x (grow k P) fun o r => o = .ok () →
    x.stage = .ready ∧ E.Runs r { x with net := n, rounds := R }
  finish : ∀ x reply, E.Plays x (finish reply) fun o r => o.toOption ≠ none → x.stage = .verdict ∧ E.Runs r { x with stage := .passed }
  points : ∀ r x w y, E.Runs r x → x.net.node w = some y → y.count < lanes → Reads (count w) r (· = y.count) ∧ (x.Stands y →
    (y.ring = .Residue ∨ y.ring = .Short → Reads (residues (modulus y.ring) w) r (·.length = y.count)) ∧
    (y.ring = .Bit → y.output → degreeOf x.net.terms * ((y.count + 63) / 64) < lanes →
      Reads (bits w) r (·.length = degreeOf x.net.terms * ((y.count + 63) / 64))))
  values : ∀ r x w y, E.Runs r x → x.net.node w = some y → y.count < lanes → y.made = .drawn → x.stage ≠ .joined →
    (y.ring = .Residue ∨ y.ring = .Short → Reads (knownResidues (modulus y.ring) w) r (·.length = if x.Knows y then y.count else 0)) ∧
    (y.ring = .Bit → Reads (knownBits w) r fun l => if x.Knows y then Filled y.count l else l = [])
  gives : ∀ x w y, x.net.node w = some y → y.count < lanes →
    (∀ l, y.ring = .Bit → y.made = .given → x.Until y.ready → l.length = degreeOf x.net.terms * ((y.count + 63) / 64) → l.length < lanes →
      E.Plays x (giveBits w l) fun _ r => E.Runs r x) ∧
    (∀ l, y.ring = .Residue ∨ y.ring = .Short → y.made = .given → x.Until y.ready → l.length = y.count → (∀ a ∈ l, a < modulus y.ring) →
      E.Plays x (giveResidues w l) fun _ r => E.Runs r x) ∧
    ∀ l, y.ring = .Bit → x.Knows y → y.made = .ofSet ∧ x.Until y.ready ∨ y.made = .input ∧ 1 ≤ y.ready ∧ x.Until (y.ready - 1) →
      l.length = (y.count + 63) / 64 → E.Plays x (enterBits w l) fun _ r => E.Runs r x
  shows : ∀ x p y, x.net.shown p = some y → y.reply = false → y.count < lanes → x.Until y.ready →
    (∀ l, y.ring = .Bit → l.length = (y.count + 63) / 64 → E.Plays x (givePublic p l) fun _ r => E.Runs r x) ∧
    ∀ l, y.ring = .Residue → l.length = y.count → Fit32 l → E.Plays x (givePicks p l) fun _ r => E.Runs r x
  hands : ∀ x p c k l, x.net.sum p = some (c, k) → c < lanes → 1 ≤ k → x.Until (k - 1) → l.length = c → (∀ a ∈ l, a < Common.q) →
    E.Plays x (handResidues p l) fun _ r => E.Runs r x
open Play in
/-- The same, and the calls that begin a run. -/
structure Starts : Prop extends Serves E where
  start : ∀ k s q held P n R, Either k → q.body.val.length < 2 ^ 32 → held.length < lanes → E.Plans P n R → n.run = false → n.parties.outsiders = 0#u32 →
    ∃ o ∈ start k s q held P, ∀ a ∈ o.toOption, E.Runs a.1 ⟨n, R, k.me.val, .joined, 0⟩
  admits : ∀ k s q held P n R a, Either k → E.Plans P n R → Play.start k s q held P = some (.ok a) →
    SeedEngine.Admits q k s ∧ q.preparers = n.parties.preparers ∧ q.outsiders = n.parties.outsiders
  «open» : ∀ k g names P n R, Either k → names.length < lanes → E.Plans P n R → n.run →
    ∃ o ∈ «open» k g names P, ∀ r ∈ o.toOption, E.Runs r ⟨n, R, k.me.val, .ready, 0⟩
  guarded : ∀ k s q held P n R a, E.Plans P n R → Play.start k s q held P = some (.ok a) → n.guards.isSome → k.«seal».isSome

open Pass in
structure Passes : Prop where
  new : ∀ P n R g, E.Plans P n R → (∃ c ∈ new P g, E.Relays c n R 0) ∧ ∃ c ∈ «open» P g, E.Relays c n R 1
  state : ∀ c n R k, E.Relays c n R k → Reads ended c (· = decide (k = R + 2)) ∧ Reads digest c (fun _ => True) ∧
    (1 ≤ k → (relayed c).Stand n (k - 1))
  round : ∀ c n R k m, E.Relays c n R k → ∃ o c', round m c = some (o, c') ∧
    ∀ l ∈ o.toOption, k ≤ R + 1 ∧ (n.run → k ≤ R) ∧ E.Relays c' n R (k + 1)
  grow : ∀ c n R k P n' R', E.Relays c n R k → E.Plans P n' R' → ∃ o c', grow P c = some (o, c') ∧ (o = .ok () → E.Relays c' n' R' k)

/-- **The laws of the engine.** -/
structure Laws : Prop where (builds : Begins E) (serves : Starts E) (passes : Passes E)

end Refine.Yedoma
