import Refine.Yedoma.Statement.Deal
/-! # A dealing against the net of its program

What holds of entries, bins and lines while a program is built and while it runs, and the claims that the steps return. -/
noncomputable section
namespace Refine.Yedoma.Deal
open Aeneas Aeneas.Std Rust yedoma Classical
open _root_.seed_engine.program (Wire)
open yedoma.deal (Late)
open Common (q)

/-- w has this ring, these lanes, this round and this kind, and the holders who know e know its values. -/
def Entry.Holds (e : Entry) (n : Net) (w : Wire) (ring : seed_engine.program.Ring) (r : ℕ) (made : Made) : Prop :=
  ∃ y ∈ n.node w, y.ring = ring ∧ y.count = e.count ∧ y.ready = r ∧ y.made = made ∧
    (made ≠ .given → ∀ me < n.terms.n.val, y.known.val.testBit me ↔ e.Knows me)
/-- The entry has a dealer, and is early or late. -/
def Entry.binned (e : Entry) (late : Bool) : Bool := match e.owner with
  | .dealer .. => e.late = late
  | .outside _ => false
/-- The lanes that the entries before number k of a bin fill. -/
def Dealing.before (D : Dealing) (b : Bin) (k : ℕ) : ℕ := ((b.entries.take k).map (D.entries[·]!.count)).sum
/-- The lanes of all entries. -/
def Dealing.load (D : Dealing) : ℕ := (D.entries.map (·.count)).sum

/-- Each entry has its residues, unless it is late, and each bin lists the entries of its dealer end to end. -/
structure Dealt (D : Dealing) (n : Net) : Prop where
  sets : D.code.Known ∧ D.preparers = n.parties.preparers ∧ 0 < card D.preparers ∧ n.terms.n.val ≤ 31
  small : D.turn ≤ D.entries.length ∧ D.entries.length ≤ n.calls ∧ D.load < lanes ∧
    ∀ late, D.bins.countP (·.late = late) ≤ D.entries.countP (·.binned late)
  entries : ∀ i < D.entries.length, let e := D.entries[i]!
    e.bitSlot < n.terms.slots.val ∧ e.slot < n.terms.slots.val ∧ (e.source = none → e.late) ∧
    (∀ w ∈ e.source, e.Holds n w (ringOf e.long) 0 .drawn) ∧ (∀ U, e.owner = .outside U → D.code.leadersOf ≠ 0) ∧
    ∀ j b a, e.owner = .dealer j b a → b < D.bins.length ∧ ∃ k, D.bins[b]!.entries[k]? = some i ∧ a = D.before D.bins[b]! k
  bins : ∀ i < D.bins.length, let b := D.bins[i]!
    b.owner < 32 ∧ b.slot < n.terms.slots.val ∧ b.count = D.before b b.entries.length ∧ b.entries.Nodup ∧ ∀ k ∈ b.entries,
      k < D.entries.length ∧ D.entries[k]!.long = b.long ∧ D.entries[k]!.late = b.late ∧ ∃ a, D.entries[k]!.owner = .dealer b.owner i a
/-- The early or the late entries and bins are not yet open. -/
def Shut (D : Dealing) (late : Bool) : Prop :=
  (∀ e ∈ D.entries, e.late = late → e.side = none ∧ e.bits = []) ∧ ∀ b ∈ D.bins, b.late = late → b.inputs = []
/-- They are open, with the inputs in round r. All their bits stand by the last round. -/
def Opened (D : Dealing) (n : Net) (late : Bool) (r : ℕ) : Prop := 1 ≤ r ∧
  (∀ e ∈ D.entries, e.late = late → match e.owner with
    | .outside _ => e.side = none ∧ e.bits.length = width e.long ∧ ∀ w ∈ e.bits, e.Holds n w .Bit (r - 1) .ofSet ∧ r - 1 ≤ n.last
    | _ => e.bits = [] ∧ if late then ∃ w ∈ e.side, e.Holds n w (ringOf e.long) (r - 1) .given else e.side = e.source) ∧
  ∀ b ∈ D.bins, b.late = late → b.inputs.length = width b.long ∧ r ≤ n.last ∧
    ∀ w ∈ b.inputs, ∃ y ∈ n.node w, y.ring = .Bit ∧ y.count = b.count ∧ y.ready = r ∧ y.made = .input ∧ y.known = word32 (2 ^ b.owner)
/-- The sides of the entries of a bin, and the bins whose inputs are the only numbers bound to them. -/
def Dealing.sides (D : Dealing) (b : Bin) : List Wire := b.entries.filterMap (D.entries[·]!.side)
def Bound (D : Dealing) (n : Net) (late : Bool) : Prop :=
  ∀ b ∈ D.bins, b.late = late → ∃ t, n.tie t = some (D.sides b, [(b.owner, b.inputs)])
/-- Each word of the lines covers their lanes with runs of entries of their modulus. -/
def Covers (D : Dealing) (L : Lines) : Prop := L.each = D.code.lines ∧ L.words.length = D.code.words ∧ L.count < lanes ∧
  ∀ w ∈ L.words, w.length < lanes ∧ (w.map (·.2.2)).sum = L.count ∧
    ∀ x ∈ w, x.1 < D.entries.length ∧ D.entries[x.1]!.long = L.long ∧ x.2.1 + x.2.2 ≤ D.entries[x.1]!.count
/-- D' keeps the code, the preparers, and the owner, lanes, modulus, time and residues of each entry of D. -/
def Extends (D D' : Dealing) : Prop := D'.code = D.code ∧ D'.preparers = D.preparers ∧ D.entries.length ≤ D'.entries.length ∧
  ∀ i < D.entries.length, D'.entries[i]! = { D.entries[i]! with side := D'.entries[i]!.side, bits := D'.entries[i]!.bits }
/-- What new lines list: the groups of each pool in turn, and each new entry whole in a word. Under leaders, a pool that
names its turn has one run, whose words belong to the leaders in turn and to their set. -/
structure Listed (D D' : Dealing) (L : Lines) (long : Bool) (pools : List Pool) (late : Late) : Prop where
  spans : L.long = long ∧ L.groups = (pools.map (upto ·.lines D.code.lines)).sum ∧ L.pools = (List.range pools.length).map fun k =>
    (((pools.take k).map (upto ·.lines D.code.lines)).sum, upto pools[k]!.lines D.code.lines)
  whole : ∀ w < D.code.words, ∀ x ∈ L.words[w]!, D.entries.length ≤ x.1 ∧ x.2 = (0, D'.entries[x.1]!.count) ∧
    (D'.entries[x.1]!.late ↔ late = .All ∨ late = .First ∧ w = D.code.leadersOf) ∧ (D'.entries[x.1]!.source = none ↔ late = .All)
  all : ∀ i < D'.entries.length, D.entries.length ≤ i → ∃ w < D.code.words, ∃ x ∈ L.words[w]!, x.1 = i
  led : ∀ f, D.code = .leaders f → (∀ p ∈ pools, 0 < p.lines ∧ p.turn ≠ none) → ∀ w ≤ f, L.words[w]!.length = pools.length ∧
    ∀ k < pools.length, let e := D'.entries[(L.words[w]!)[k]!.1]!
      let leaders := inTurn D.preparers (pools[k]!.turn.getD 0) f
      e.count = pools[k]!.lines ∧ if w < f then ∃ b a, e.owner = .dealer leaders[w]! b a else e.owner = .outside (setOf leaders)
  size : D'.entries.length ≤ D.entries.length + (pools.map (·.lines / 16 + 150)).sum ∧
    D'.load ≤ D.load + (pools.map fun p => 4 * (p.lines + 25)).sum

/-- **These facts last** as the net and the dealing grow, and lanes in another order are still covered. -/
def DealLasts : Prop := (∀ D n n', n.Within n' → n.calls ≤ n'.calls → (Dealt D n → Dealt D n') ∧ ∀ late r, Opened D n late r → Opened D n' late r) ∧
  (∀ D D' L, Extends D D' → Covers D L → Covers D' L) ∧ (∀ D D' D'', Extends D D' → Extends D' D'' → Extends D D'') ∧
  ∀ D L runs, Covers D L → (∀ x ∈ runs, x.1 + x.2 ≤ L.count) → (runs.map (·.2)).sum = L.count →
    (∀ w ∈ L.words, runs.length * w.length < lanes) → Covers D (L.reorder runs)

/-- **Under the laws, the steps that build return.** On true replies a digit of a word holds the entered bits of its runs. -/
def DealBuilt : Prop := ∀ [Engine] E V, Builds E → ∀ u : Built, let R := reading E V
  (∀ k, k.Known → u.Sound → u.net.terms.n.val ≤ 31 → Dealt (.new k u.state.preparers) u.net) ∧ ∀ D, Dealt D u.net →
    (∀ s long pools late, Shut D false → Shut D true → s < u.net.terms.slots.val →
      (∀ p ∈ pools, p.slot < u.net.terms.slots.val ∧ ∀ t ∈ p.turn, t < lanes) →
      D.load + (pools.map fun p => 4 * (p.lines + 25)).sum < lanes →
      R.Gives (pools.map fun p => 128 * (p.lines / 16 + 150) + 4 * (p.lines + 25)).sum u (D.lines s long pools late) fun a u' =>
        Dealt a.2 u'.net ∧ Shut a.2 false ∧ Shut a.2 true ∧ D.entries <+: a.2.entries ∧ Extends D a.2 ∧ Covers a.2 a.1 ∧
          Listed D a.2 a.1 long pools late) ∧
    (∀ late r, Shut D late → 1 ≤ r → r ≤ u.net.last + 8 → r ≤ u.net.last + 1 ∨ D.code.leadersOf = 0 →
      R.Gives (D.entries.map fun e => if e.late = late then 2305 + 25 * e.count else 0).sum u (D.open late r) fun D' u' =>
        Dealt D' u'.net ∧ Opened D' u'.net late r ∧ Extends D D' ∧ D'.entries.length = D.entries.length ∧ (Shut D (!late) → Shut D' (!late)) ∧
          (∀ r', Opened D u.net (!late) r' → Opened D' u'.net (!late) r') ∧ Bound D' u'.net late ∧
          (Bound D u.net (!late) → Bound D' u'.net (!late))) ∧
    ∀ L, Covers D L → (∀ w ∈ L.words, ∀ x ∈ w, ∃ r, Opened D u.net D.entries[x.1]!.late r) →
      R.Gives (2 ^ 13) u (D.words L) fun words u' => R.Words u' D.code L.count (width L.long) words ∧
        ∀ w < words.length, ∀ d < width L.long, R.Each u' L.count fun l =>
          R.row words[w]! l d = joined V.bit (L.words[w]!.filterMap (D.part d)) l

/-- **Under the laws, the steps on a run return**, for a party that has joined. -/
def DealPlayed : Prop := ∀ [Engine] E, Serves E → ∀ D x, Dealt D x.net → x.stage ≠ .joined →
  (∀ L r, E.Runs r x → Covers D L → (∀ w < D.code.words, ∀ values,
      Reads (D.word L w values) r fun l => l.length = L.count ∧ ∀ a ∈ l, a < modulusOf L.long) ∧
    Reads (D.mixed L) r fun l => l.length = L.count ∧ ∀ a ∈ l, a < modulusOf L.long) ∧
  (∀ late k all, Opened D x.net late k → x.Until (k - 1) →
    (∀ i < D.entries.length, D.entries[i]!.late → late → D.entries[i]!.Knows x.me → i < all.length ∧ all[i]!.length = D.entries[i]!.count) →
    E.Plays x (D.enter x.me late all) fun _ r => E.Runs r x) ∧
  ∀ L k by' all, Covers D L → L.long → Opened D x.net true k → x.Until (k - 1) → by'.length = L.count → (∀ a ∈ by', a < q) →
    all.length = D.entries.length → (∀ y ∈ L.words[D.code.leadersOf]!, D.entries[y.1]!.late ∧ y.2.2 = D.entries[y.1]!.count) →
    E.Plays x (D.absorb x.me L by' all) fun all' r => E.Runs r x ∧ all'.length = all.length ∧ ∀ i < all.length,
      if i ∈ L.words[D.code.leadersOf]!.map (·.1) ∧ D.entries[i]!.source ≠ none ∧ D.entries[i]!.Knows x.me
      then all'[i]!.length = D.entries[i]!.count else all'[i]! = all[i]!

end Refine.Yedoma.Deal
