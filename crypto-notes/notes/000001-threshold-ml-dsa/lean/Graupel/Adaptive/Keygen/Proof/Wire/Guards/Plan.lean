import Graupel.Adaptive.Keygen.Proof.Wire.Plan
import Graupel.Keygen.Links.Proof.Sim.Tools
import Graupel.Keygen.Links.Proof.Rates
/-! # From the game over three parts to the game over the tables: the relation and the steps

The parties, the stores and the states of signing are equal in the two games. The tables are equal but on cells that hold a
hidden value. -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Wire.Guard
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Names Stream Point View follows honest)
open Graupel.Keygen.Links (Tools Seat Order Steps Vow Part Echoed Lines Coins Peer Hosting)
open Graupel.Release (Entry)
open MoulinUnaided (Bits shareBits)
open scoped ENNReal
variable {Λ : Tools} (T N : ℕ) (h : Party) (loads : Table → Prop) {E : Evaluator} (F : Primitives E) (e : Spare) (P : Stand) (a b : Coins)
  (whole : Bool)

/-! ## The hosts -/
abbrev Hashes := Spot → Option Vow
variable (Λ) in
abbrev Streams := Tab (Tools.Secret.Ans Λ (S := Λ.Name) (D := Λ.Hist))
variable (Λ) in
/-- The tables of the three parts: the oracles, G with the commitment of h, and the streams with the classes that are used. -/
abbrev Lower := Answers × Keygen.Links.Vows.State Digest Party Digest Digest Bits × Streams Λ × (Class → Prop)
variable (Λ) in
abbrev Tables := Answers × Notes Λ
def pieces : Hosting (Piece.Ans Λ) (Lower Λ) := Keygen.Links.both (ro dist)
  (Keygen.Links.both (Keygen.Links.Vows.host false) (Keygen.Links.Plant.planted (values T N h e P a b)))
abbrev Asked (Λ : Tools) := Two (Two Oracle.Ans Stream.Ans) (Keygen.Links.Prim.Ans Λ)
/-- The two key stores, while the parties of C have fallen. -/
def storeL (C B : Finset Party) : Hosting (Asked Λ) (Store Λ × Lower Λ) := under (pieces T N h e P a b) (laying N h C B)
def storeR (C : Finset Party) : Hosting (Asked Λ) (Vault Λ × Tables Λ) := under tables (guarded N h call C e P)
def left : Hosting (Tamper.Named (Call.Ans Λ T N F) Names) (Laid Λ T N F × Lower Λ) :=
  under (pieces T N h e P a b) (laid Λ T N h loads F whole)
def right : Hosting (Tamper.Named (Call.Ans Λ T N F) Names) (Mid Λ T N F × Tables Λ) :=
  under tables (middle Λ T N h loads F whole e P)

/-! ## The order of a run -/
/-- The history l leads to the view in which a party sends in round ι. -/
inductive Views (o : Answers) : List (Λ.Past ⊕ Part) → ℕ → View → Prop
  | start (past : List Λ.Past) : Views o (past.map .inl) 23 .start
  | next {l ι w p w'} : Views o l ι w → Keygen.Whole.Order.Takes (part o) w ι (p.reply 0 0 0 0 0) w' → Views o (.inr p :: l) (ι + 1) w'
variable (k : Desk Λ)
def names (i j : Party) : Λ.KeyName := k.vault.store.1.names i j
/-- Party i runs and has not passed round n. -/
def Upto (n : ℕ) (i : Party) : Prop := 21 ≤ (k.seats i).round ∧ (k.seats i).round ≤ n
/-- What holds once j has sent in round ι on the history d and the view w. -/
structure Sent (o : Answers) (j : Party) (ι : ℕ) (d : Λ.Hist) (w : View) : Prop where
  range : 23 ≤ ι ∧ ι ≤ 32 ∧ ((k.seats j).round = 0 ∨ ι ≤ (k.seats j).round)
  name : d.1 = (k.seats j).hist.1
  view : Views o d.2 ι w
  back : 23 < ι → (k.said j (ι - 1)).isSome
  dealt : 24 ≤ ι → (k.seats j).dealt = (d.1, d.2.drop (ι - 24))
  vows : ι = 31 → d.2.head? = some (.inr (.vows (k.seats j).vows))
structure Orderly (B : Option (Finset Party)) (o : Answers) : Prop where
  safe : h ∉ k.fallen
  me : ∀ j, (k.seats j).me = j
  range : ∀ j, (k.seats j).round = 0 ∨ 21 ≤ (k.seats j).round ∧ (k.seats j).round ≤ 32
  blank : ∀ j, Upto k 22 j → (k.seats j).view = .start
  out : ∀ j, k.vault.store.2 j ⊆ k.fallen
  sent : ∀ j ι d w, k.said j ι = some (d, w) → Sent k o j ι d w
  now : ∀ j, 23 ≤ (k.seats j).round → k.said j (k.seats j).round = some ((k.seats j).hist, (k.seats j).view)
  dealt : k.dealt ↔ (k.said h 24).isSome
  base : B.isSome ↔ k.handle.isSome
  within : ∀ B' ∈ B, B' ⊆ k.fallen
  early : ∀ B' ∈ B, ∀ j, k.vault.store.2 j ⊆ B'
  idle : B = none → ∀ j, (k.seats j).round ≠ 32
  pact : ∀ j i, (k.said j 31).isSome → i ∈ honest N (B.getD k.fallen) → i ≠ j → (k.said i 30).isSome ∧ names k i j = names k j i

/-! ## Tags -/
/-- What a tag of j on the history d says. -/
def Made (j : Party) (d : Λ.Hist) : Echoed → Prop
  | .weights => ∃ w, k.said j 28 = some (d, w)
  | .vow c => (∃ w, k.said j 30 = some (d, w)) ∧ c = (k.seats j).vow
  | .opening r => (∃ w, k.said j 31 = some (d, w)) ∧ r = (k.seats j).opening
  | .stored _ => (k.said j 32).isSome
/-- A cell of a tag from j to i that is read was made by j, or i has tested it and has left this history. -/
def Tags (t : Streams Λ) : Prop := ∀ n i j x d, i ∉ k.fallen → j ∉ k.fallen → t (.inl ((n, min i j, max i j), j, i, .tag x d)) ≠ none →
  n = names k j i ∧ Made k j d x ∨ (k.seats i).round = 0 ∨ 23 ≤ (k.seats i).round ∧ d.2.length < (k.seats i).hist.2.length

/-! ## Commitments -/
structure Prints (B : Option (Finset Party)) (G : Hashes) (u : Party → Option (Digest × Vow × Option Bits × Option Digest)) : Prop where
  apart : ∀ s j r r' y y', j ≠ h → G (s, j, r) = some y → G (s, j, r') = some y' → y.1 = y'.1 → r = r'
  bound : (k.said h 31).isSome → ∀ j r y, Peer N h j → G (Λ.sid (k.seats h).hist.1, j, r) = some y → y.1 = ((k.seats h).vows j).1 →
    (partialInv shareBits (((k.seats h).vows j).2 - y.2)).getD 0 = k.commits j
  unvowed : Upto k 29 h → u h = none
  vowed : (k.seats h).round = 30 → u h = some (Λ.sid (k.seats h).hist.1, (k.seats h).vow,
    some (shareBits ((k.seats h).view.check (k.seats h).held + k.vault.pad)), none)
  stored : ∀ B' ∈ B, ∃ d w r, (∀ j ∈ honest N B', k.said j 31 = some (d, w)) ∧
    k.handle = some (Λ.group (Λ.digest (d.1, .inr (.openings r) :: d.2), w.table.toPublished)) ∧ (∀ j : Party, N ≤ j.val → r j = 0) ∧
    r h = (k.seats h).opening ∧ ∀ j, Peer N h j → ∃ y, G (Λ.sid d.1, j, r j) = some y ∧ y.1 = ((k.seats h).vows j).1

/-! ## The secret streams -/
/-- The cell of the stored key of a party that was honest at the first store. -/
def Keyed (B : Option (Finset Party)) (z : Λ.Paired Λ.Name Λ.Hist) : Prop := ∃ B' ∈ B, ∃ i ∈ honest N B', ∃ j, Peer N i j ∧
  z = k.vault.cell i j (k.seats i).hist.1
/-- A cell of a point or a sealed point from h to j. -/
def Dealing (j : Party) : Λ.Paired Λ.Name Λ.Hist → Prop
  | (n, i, i', .point ..) | (n, i, i', .encrypt ..) => i = h ∧ i' = j ∧ n.2 = (min h j, max h j)
  | _ => False
/-- A cell of a stored key of two parties that have not fallen. -/
def Sealed : Λ.Paired Λ.Name Λ.Hist → Prop
  | (n, i, j, .stored _) => n.2 = (i, j) ∧ ¬ j < i ∧ i ∉ k.fallen ∧ j ∉ k.fallen
  | _ => False
/-- The cells on which the tables may differ. -/
def Apart (B : Option (Finset Party)) : Secret Λ → Prop
  | .inl z => (∃ j ∉ k.fallen, Dealing h j z) ∨ Sealed k z ∨ Keyed N k B z
  | .inr (.coinKey i ..) => i ∉ k.fallen
  | .inr (.masks _ i) | .inr (.errors _ i _) | .inr (.opening _ i ..) => i = h
/-- The cell and the value that h read when it dealt to j. -/
def dealCell (j : Party) : Λ.Paired Λ.Name Λ.Hist := let d := (k.seats h).dealt
  ((names k h j, min h j, max h j), h, j, if j ∈ follows T N h then .point d.1 d else .encrypt d.1 d)
def dealValue (j : Party) : Lines :=
  ((e.dealt j).1, if j ∈ follows T N h then k.vault.given j else e.sealed j - k.vault.given j, (e.dealt j).2.2)
def keyValue (B : Finset Party) (p : Party × Party) : Lines := (kind B p).2 (values T N h e P a b (kind B p).1)
def secretsOf (g : Config (scheme F T N)) (i : Party) : Secrets := (g.state i : State E × List (State E)).1.secrets
/-- The table t of the parts with the used classes U, and the table t' of the layer. While pending holds, some cells of stored keys
with fallen parties are not yet filled. -/
structure Cells (B : Option (Finset Party)) (pending : Prop) (g : Config (scheme F T N)) (t : Streams Λ) (U : Class → Prop)
    (t' : Notes Λ) : Prop where
  same : ∀ z, ¬ Apart N h k B z → t z = t' (.inr z)
  blind : ∀ z, Apart N h k B z → ¬ Shown k.fallen z → t' (.inr z) = none
  masks : Upto k 22 h → ¬ U .masks ∧ ∀ s, t (.inr (.masks s h)) = none
  errors : Upto k 23 h → ¬ U .errors ∧ ∀ s d, t (.inr (.errors s h d)) = none
  coins : ∀ i ∉ k.fallen, ((k.seats i).round ≠ 32 → ¬ U (.coin i)) ∧ ∀ d y, t (.inr (.coinKey i d y)) =
    if (k.seats i).round = 32 ∧ d = (k.seats i).hist ∧ y = Λ.record ((secretsOf T N F g i).share, update (secretsOf T N F g i).keys i 0)
    then some (values T N h e P a b (.coin i)) else none
  deals : ∀ j ∉ k.fallen, (¬ k.dealt → ¬ U (.dealt j)) ∧ ∀ z, Dealing h j z → t (.inl z) =
    if k.dealt ∧ Peer N h j ∧ z = dealCell T N h k j then some (dealValue T N h e k j) else none
  keys : ∀ B' ∈ B, ∀ z, Keyed N k B z → (t (.inl z) = none → ¬ U (kind B' (z.2.1, z.2.2.1)).1 ∧ (Shown k.fallen (.inl z) →
      t' (.inr (.inl z)) = some (keyValue T N h e P a b B' (z.2.1, z.2.2.1)) ∨ pending ∧ t' (.inr (.inl z)) = none)) ∧
    ∀ y, t (.inl z) = some y → if Shown k.fallen (.inl z) then t' (.inr (.inl z)) = some y else y = keyValue T N h e P a b B' (z.2.1, z.2.2.1)
  blank : ∀ z, Sealed k z → ¬ Keyed N k B z → t (.inl z) = none
  fresh : B = none → ∀ p, ¬ U (.hidden p) ∧ ¬ U (.named p)
  secrets : ∀ i ∉ k.fallen, (k.seats i).round = 32 → (secretsOf T N F g i).keys i = P.keys (i, i) ∧
    ∀ j ∈ honest N k.fallen, j ≠ i → (secretsOf T N F g i).keys j = P.keys (min i j, max i j)

/-! ## The relation -/
/-- All parts, for the tables x of the parts and y of the layer. At most n points of G are set. -/
structure Core (B : Option (Finset Party)) (g : Config (scheme F T N)) (n : ℕ) (x : Lower Λ) (y : Tables Λ) : Prop where
  answers : y.1 = x.1
  hashes : ∀ z, y.2 (.inl z) = x.2.1.1 z
  size : {z | x.2.1.1 z ≠ none}.encard ≤ n
  order : Orderly N h k B x.1
  tags : Tags k x.2.2.1
  prints : Prints N h k B x.2.1.1 x.2.1.2
  cells : Cells T N h F e P a b k B False g x.2.2.1 x.2.2.2 y.2
omit k in
def Tie (n : ℕ) (x : Laid Λ T N F × Lower Λ) (y : Mid Λ T N F × Tables Λ) : Prop :=
  x.1.2 = (y.1.1.named, y.1.1.seats, y.1.1.vault.store, y.1.2) ∧ y.1.1.fallen = fallen T N F y.1.2.1 ∧
    Core T N h F e P a b y.1.1 x.1.1 y.1.2.1 n x.2 y.2
/-- The parties that the naming moves wait for it. -/
def Waits : Prop := k.named = false → ∀ j, whole ∨ j = h → (k.seats j).round = 21
omit k in
/-- The call z keeps the relation but for an error. It sets at most m points of G, and it tests at most m' tags. -/
def Keeps (m m' : ℕ) (z : Call Λ T N F ⊕ Names) : Prop := ∀ n x y, Tie T N h F e P a b n x y → Waits h whole y.1.1 →
  Coupled (fun r r' => r.1 = r'.1 ∧ Tie T N h F e P a b (n + m) r.2 r'.2) 1 (m * ((n + m : ℕ) / 2 ^ 512) + m' / 2 ^ 256)
    (left T N h loads F e P a b whole z x) (right T N h loads F e P whole z y)
/-- One statement for all settings. -/
def All (p : ∀ (_ : Tools) (_ _ : ℕ) (_ : Party) (_ : Table → Prop) (E : Evaluator) (_ : Primitives E) (_ : Spare) (_ : Stand)
    (_ _ : Coins), Prop) : Prop :=
  ∀ Λ T N h loads E F e P a b, Plays.Fit T N h → P.keep → P.point = none → p Λ T N h loads E F e P a b

/-! ## The tests on a reply -/
/-- What the passed tests of party i on the common part p give, where V is the store after them and G the table of G. -/
structure Heard (i : Party) (p : Part) (V : Vault Λ) (G : Hashes) : Prop where
  echo : (k.seats i).round = 28 ∨ 30 ≤ (k.seats i).round → ∀ j ∈ honest N k.fallen, j ≠ i →
    k.said j (k.seats i).round = some ((k.seats i).hist, (k.seats i).view) ∧ names k j i = names k i j ∧
      (∀ x, p = .vows x → x j = (k.seats j).vow) ∧ ∀ r, p = .openings r → r j = (k.seats j).opening
  own : ∀ r, p = .openings r → r i = (k.seats i).opening
  opened : ∀ r, p = .openings r → ∀ j : Party, j.val < N →
    G (Λ.sid (k.seats i).hist.1, j, r j) = some (V.opened j) ∧ (V.opened j).1 = ((k.seats i).vows j).1
/-- The state in which party i has stopped. It allows each tag that i has tested. -/
def stopped (i : Party) (V : Vault Λ) : Desk Λ := { k with seats := update k.seats i { k.seats i with round := 0 }, vault := V }
/-- A cell of a tag that i tests on its present history. -/
def Tested (i : Party) : Secret Λ → Prop
  | .inl (_, _, j, .tag _ d) => j = i ∧ d = (k.seats i).hist
  | _ => False
/-- From x and y to x' and y', the tables of streams gain equal values at cells of S alone, the answers of the oracles grow, and the
classes and the commitment of h stay. -/
structure Gains (S : Secret Λ → Prop) (x x' : Lower Λ) (y y' : Tables Λ) : Prop where
  answers : y'.1 = x'.1 ∧ ∀ z u, x.1 z = some u → x'.1 z = some u
  cells : ∀ z, x'.2.2.1 z = x.2.2.1 z ∧ y'.2 (.inr z) = y.2 (.inr z) ∨ S z ∧ x.2.2.1 z = none ∧ y.2 (.inr z) = none ∧ y'.2 (.inr z) = x'.2.2.1 z
  used : x'.2.2.2 = x.2.2.2
  vowed : x'.2.1.2 = x.2.1.2
omit k in
/-- The tests are alike in both games, and tests that pass give Heard, but for an error. -/
def Hears : Prop := All fun Λ T N h _ _ F e P a b => ∀ (k : Desk Λ) B g n x y i p tags, Core T N h F e P a b k B g n x y →
  i ∈ honest N k.fallen → ((k.seats i).view.take (k.seats i).round ((Part.cut N p).reply 0 0 0 0 0)).isSome →
  Coupled (fun r r' => r.1 = r'.1 ∧ r.2.1 = k.vault.store ∧ r'.2.1 = { k.vault with opened := r'.2.1.opened } ∧
      Gains (Tested k i) x r.2.2 y r'.2.2 ∧ (∀ z, r'.2.2.2 (.inl z) = r.2.2.2.1.1 z) ∧ (∀ z u, x.2.1.1 z = some u → r.2.2.2.1.1 z = some u) ∧
      {z | r.2.2.2.1.1 z ≠ none}.encard ≤ (n + 128 : ℕ) ∧ Prints N h k B r.2.2.2.1.1 r.2.2.2.1.2 ∧
      (r.1 → Heard N k i (p.cut N) r'.2.1 r.2.2.2.1.1))
    1 (128 * ((n + 128 : ℕ) / 2 ^ 512) + 128 / 2 ^ 256)
    (lawWith (storeL T N h e P a b k.fallen (B.getD k.fallen)) ((k.seats i).hear N tags (p.cut N)) (k.vault.store, x))
    (lawWith (storeR N h e P k.fallen) ((k.seats i).hear N tags (p.cut N)) (k.vault, y))

/-! ## The steps -/
omit k in
/-- An order to a party in one of the rounds of S keeps the relation. -/
def Orders (S : ℕ → Prop) : Prop := All fun Λ T N h loads _ F e P a b => ∀ whole i (o : Order Λ) n x y, Tie T N h F e P a b n x y →
  S (y.1.1.seats i).round → Coupled (fun r r' => r.1 = r'.1 ∧ Tie T N h F e P a b (n + 256) r.2 r'.2) 1
    (256 * ((n + 256 : ℕ) / 2 ^ 512) + 128 / 2 ^ 256)
    (left T N h loads F e P a b whole (.inl (.order i o)) x) (right T N h loads F e P whole (.inl (.order i o)) y)
omit k in
/-- The other calls keep the relation. -/
def Others : Prop := All fun Λ T N h loads _ F e P a b => ∀ whole,
  (∀ x, Keeps (Λ := Λ) T N h loads F e P a b whole 0 0 (.inl (.move x))) ∧
  (∀ z, Keeps (Λ := Λ) T N h loads F e P a b whole 0 0 (.inl (.stream z))) ∧ (∀ x, Keeps (Λ := Λ) T N h loads F e P a b whole 1 0 (.inl (.hash x))) ∧
  (∀ i, Keeps (Λ := Λ) T N h loads F e P a b whole 0 0 (.inl (.fall i))) ∧ (∀ z : Secret Λ, Keeps T N h loads F e P a b whole 0 0 (.inl (.look z))) ∧
  (∀ j x, Keeps (Λ := Λ) T N h loads F e P a b whole 0 0 (.inl (.seat j x))) ∧ ∀ σ, Keeps (Λ := Λ) T N h loads F e P a b whole 0 0 (.inr σ)
end Graupel.Adaptive.Keygen.Wire.Guard
