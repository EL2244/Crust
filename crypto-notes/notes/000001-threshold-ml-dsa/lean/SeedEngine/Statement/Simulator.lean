import SeedEngine.Statement.Ideal

/-! # The engine on seeds: the simulator and the theorem

The simulator makes the messages of honest parties from the known streams and the calls of `Adv`. It gets the calls of the
environment without private values, entries and stored wires (`Bare`), and it sees no result. It hands calls of the hash on,
sets no value of it and does not rewind. `Realizes` is the bound of Theorem 1 of `proofs/seed-engine.md` under (P1) to (P4). With
slots and bundles it is also the part of Theorem 2 of `proofs/seed-engine-packed.md` that restates Theorem 1 (section 2 there).
What all that pass hold is in `Statement.Promise` and `Statement.Agree`, and what is hidden is in `Statement.Secrecy` and
`Statement.Hidden`.

**Departures from `proofs/seed-engine.md`.** One key and one set-up. A ring that folds opens `X` in each slot. The simulator spoils only when a preparer
leaves the main view or a place of the program is false on it, and it draws the places of link and check uniformly also after a spoil. Each
call of the hash counts with the largest number of fields in a request. Names count the inputs on which any honest target starts,
read on all answers that a program can get, also those that no world gives. That file counts the names that an honest preparer
has joined, which is never more.

**Departures from `proofs/seed-engine-packed.md`.** The number `M` of preparers and the anchors are asked of each program with a bundle, where
that file fixes them in the profile of the key. `κ` counts all slots of the setting. A lasting wire has one slot, so a value in
several slots is several wires, and nothing ties their values. Residues may stand in any slot. A bundle joins its places by any
additive ways (`Kind.Pack`), where that file takes a basis, and it need not be full. Left out of Theorem 2 are the terms for
covers (`Keyed` has them), Propositions 3 to 5, Lemma 2 on cores, and step 8 by points, of which `Statement.Slots` and
`Statement.Spare` hold the algebra alone. Also left out are packed wires on dealt values (sections 3 and 4 there) and the count
`M ≥ 4f + 2` for products that are all shared at one point.

**The specification.** These forms of `specs/seed-engine.md` are instances: positions that depend on the program, in known streams
(`Call.fix`) and in answers of the hash (`Program.coins`, `Program.expand`), loose places after round `r₀` (`Program.tail`), rings
with nothing to test that a program leaves out (`Program.rings`), the order of the tree (`Program.order`), groups of rows
(`Program.pair`), fill (`Program.layout`), dots of a batch, whose products join in the check (`Program.joins`, within the limits of `Statement.Dots`), dealers that run the sums of some moduli only (`Program.under`), and ties in parts,
where each lane is a tie with its side in its own slot (`Program.side`). `Statement.OwnLists` covers own lists that are not sent back, and `Statement.Pages`
covers pages for the first coin, also beside such lists. Hidden streams have one form for all programs here, and `Keyed` reads them by program at the price
of a further clash term. `Keyed.Statement.Layouts` joins keys with pages and own lists, without long streams and the set-up. The
folder `Specified` joins all these steps in one claim, `Specified.Whole`, and its head lists what is still no instance.

**Departures from the specification in this file.** The stream in an answer of the hash is finite. If it runs out of strings that fit, a party
takes the tuple, where the specification reads on, and no claim counts this chance. Streams of seeds never come from pages of the
hash. Salts are uniform, where the specification takes them from the hash. A private reply is a call of its own, so the environment splits the string of a round. The environment forms the whole input
of a name, with the addresses of carried wires. The time that a sampler takes does not show. With the modulus 1021 the specification reads the weights of its ties under a
second key, which the answer for the first coin gives. Here the pages of a first coin lie under one digest (`Statement.Pages`).
`Specified` closes these, but streams keep a fixed length there, the environment still forms the input of a name, and time shows
refused strings only.

**The work of the simulator** is not counted, apart from its calls of the hash (`Statement.Straight`) and the calls, draws and reads in
`Specified.Statement.Work`. The parts `piece`, `rest` and
`gap` of a matching are free functions. The simulator calls `gap` at Verdict in each batch with a tie, sealed ones too, and after a
spoil it draws from a conditional distribution that reads `rest`. So a proof that runs the simulator inside a reduction must check
their cost on its programs. `Statement.Sampler` writes the draw out for plain programs, where `gap` and the tools `reset` and
`base` stay free. Programs with lifted bits are not plain, so those that are not sealed keep the conditional draw.

**Not covered.** PRF terms, long streams, spare strings and a second hidden seed (in `Keyed`), the set-up (in `Setup`), packed wires on dealt
values, coins of the check that are opened, the link in one round, the count 2 for 14 with no fold, the programs of the signers
with their rules on the use of carried wires and their steps after a pass, adaptive corruption, quantum calls and copied memory. -/
noncomputable section
namespace SeedEngine
open Finset Function Classical Common
open scoped ENNReal

namespace Setting
variable (G : Setting) [G.Chosen]

/-- What the simulator keeps of a run. -/
structure Copy where
  req : G.Request
  view : G.View
  sent : G.Msg
  got : (p : G.Place) → Option (G.kind (G.sort p)).V

/-- The state of a run in the simulator. -/
inductive Mirror
  | unused
  | joining (L : G.Copy)
  | live (L : G.Copy)
  | over

/-- What the simulator keeps of a name: the points of `C⁺` on carried wires with the values that a member knows, the MACs, the
main view, whether an honest preparer has left it or it is false, the named rounds, the record, and the values of the program
after a spoil. -/
structure Track where
  car : G.H → G.Cars
  vals : G.Vals
  macs : G.H → Option (G.H → G.Mac)
  main : G.View
  doomed : Prop
  stage : ℕ
  named : G.Replies
  record : (x : G.Spot) → Option (Spot.V G x)
  spoil : Option (G.Hand × (G.H → G.Priv))

/-- The state of the simulator. Messages are kept by round, digest and sender. -/
structure Sim where
  known : Option (G.Program → G.Table)
  runs : G.H → ℕ → G.Mirror
  tracks : G.Dg → Option G.Track
  sent : ℕ → G.Dg → G.H → Option G.Msg
  told : G.Dg → G.H → Option (G.H → G.Ver)
  /-- By last digest, the points of `C⁺` on outputs and the values that a member knows. -/
  made : G.Dg → (s : G.S) → G.Out s → (G.H → (G.kind s).P) × Option (G.kind s).P

/-- The calls that the simulator gets. -/
inductive Bare
  | fix (known : G.Program → G.Table)
  | started (i : G.H) (n : ℕ) (x : G.Name) (rid : G.Dg)
  | join (i : G.H) (n : ℕ) (y : G.Mac)
  | reply (i : G.H) (n : ℕ) (e : G.Str)
  | aside (i : G.H) (n : ℕ) (p : G.Place) (y : (G.kind (G.sort p)).V)
  | verdict (i : G.H) (n : ℕ) (y : G.Ver)

/-- The answers. -/
@[reducible] def Bare.Ans : G.Bare → Type
  | .fix _ | .aside .. | .verdict .. => Unit
  | .started .. => G.H → G.Mac
  | .join .. | .reply .. => G.Sent

/-- Programs on the side of the adversary. -/
abbrev Acts := Prog G.Adv (Adv.Ans G)

variable {G}

/-- The known streams, as the program reads them. -/
def Sim.table (s : G.Sim) (P : G.Program) : G.Table := s.known.getD (Classical.arbitrary _) P

/-- The state with a new track. -/
def Sim.note (s : G.Sim) (rid : G.Dg) (T : G.Track) : G.Sim := { s with tracks := update s.tracks rid (some T) }

/-- The world of a member `l` of `C⁺`, from known values, with the points `las` on lasting wires. -/
def Track.world (T : G.Track) (t : G.Table) (rid : G.Dg) (las : G.Lass) (l : G.H) : G.World :=
  ⟨⟨t.src rid, T.vals, T.car l, las⟩, t.side rid⟩

namespace Program
variable (P : G.Program)

/-- The place is loose. -/
def IsLoose (y : G.Spot) : Prop := ∃ p, y = .prog p ∧ P.Loose p
/-- The place is a sum place. -/
def IsSum (y : G.Spot) : Prop := ∃ p S a w c b, y = .prog p ∧ P.role p = .sum S a w c b
/-- The functionality gives this list: a note, or an input in `C⁺`. -/
def Given (y : G.Spot) : Prop := ∃ p, y = .prog p ∧ ((∃ j a, P.role p = .note j a) ∨ ∃ j a, P.role p = .input j a ∧ j ∈ G.plus.1)
/-- The record takes this place: a place with pads that is no sum, a packed place, or a list of a party outside `C⁺` that is not
given. -/
def Recorded (y : G.Spot) : Prop :=
  P.when y ≠ 0 ∧ ¬ P.IsSum y ∧ ¬ P.Given y ∧ (∀ j, P.owner y = some j → j ∉ G.plus.1) ∧ ¬ y.IsBundle
/-- The place is packed: it is kept or open and lies in a bundle. -/
def Bundled (y : G.Spot) : Prop := ∃ p, y = .prog p ∧ P.Checked p ∧ (P.bundle p).isSome
/-- The honest preparers that have an entry. -/
def earlier {β : Type} (s : G.H → Option β) : Finset G.H := {l ∈ P.preparers \ G.corrupt | (s l).isSome}
/-- The simulator takes the value of the place from the functionality. -/
def Asks (doomed : Prop) (p : G.Place) : Prop := P.Opens p .fixed ∨ (¬ doomed ∧ (P.Loose p ∨ ∃ how, P.Opens p how))

/-- The known offset of a place: the honest messages sum to the true reply plus this value. -/
def offset (T : G.Track) (t : G.Table) (las : G.H → G.Lass) (v : G.View) : G.Msg := fun y =>
  ∑ j ∈ P.senders y \ G.corrupt, padding P t v j (· ∈ G.corrupt) y -
    ∑ l ∈ P.senders y ∩ G.corrupt, P.term (some l) (T.world t v.rid (las l) l) v.seen y

/-- The messages of `j` at bundles, given the honest messages `s` under its digest and the values `τ` of packed places. The first
`n_h - κ` are the uniform values `u`. A later one is the Lagrange sum over the slots, the points of `C` with their covers, which
are known, and the earlier messages. -/
def packed (T : G.Track) (t : G.Table) (las : G.H → G.Lass) (v : G.View) (s : G.H → Option G.Msg) (τ : G.Replies) (j : G.H)
    (u : G.Msg) : G.Msg
  | .bundle b =>
    let c := G.carrier b
    if #(P.earlier s) + Fintype.card G.σ < #(P.preparers \ G.corrupt) then u (.bundle b) else
      lagrange (Sum.elim c.slots.a c.pts.x) (univ.disjSum (P.preparers ∩ G.corrupt ∪ P.earlier s))
        (Sum.elim (P.joined b fun p => (G.kind _).up (τ p)) fun l => if l ∈ G.corrupt then
          P.term (some l) (T.world t v.rid (las l) l) v.seen (.bundle b) + covering P t v l (.bundle b)
        else ((s l).map (· (.bundle b))).getD 0) (c.pts.x j)
  | _ => 0

/-- The like offset of Verdict toward `w`. -/
def offsetTo (T : G.Track) (t : G.Table) (las : G.H → G.Lass) (v : G.View) (w : G.H) : G.Ver := fun c =>
  ∑ j ∈ insert w P.preparers \ G.corrupt, ∑ l ∈ P.ends w j ∩ G.corrupt, signed j l (t.verdict v.now w s(j, l) c) -
    ∑ l ∈ P.preparers ∩ G.corrupt, P.blinded c (some l) (T.world t v.rid (las l) l) v.seen fun U => t.blind v.rid U w c
end Program

namespace Track
variable (T : G.Track) (M : G.Matching) (P : G.Program) (t : G.Table)

/-- The value in the record. -/
def value (y : G.Spot) : Spot.V G y := (T.record y).getD 0

/-- The value of a row, from the record and known values. -/
def rowValue (v : G.View) (c : G.Rg) : G.Line → (G.ring c).Λ
  | .place p => if P.Checked p then ((P.into (G.sort p) c).map fun ι =>
      ι.factor * ι.emb ((G.kind _).up (T.value (.prog p) - P.replies v.seen p))).getD 0 else 0
  | .coin b => match c with
    | .two => if P.Linked then T.value (.coin b) - P.reply v.seen (.coin b) else 0
    | _ => 0
  | l =>
    let j : Option G.H := match l with
      | .claim n => (P.claim n).map Prod.fst
      | .layer j _ | .leaves j => some j
      | _ => none
    (j.map fun j => if j ∈ G.plus.1 then
      (P.row c none (P.inside j (T.world t v.rid 0 j)) v.seen l).value else 0).getD 0

/-- The true value less the reply at node `m` of level `i`. -/
def slip (v : G.View) (c : G.Rg) (i m : ℕ) : (G.ring c).Λ :=
  if h : i < G.top ∧ m - 1 < 14 then
    T.value (.level c ⟨i, h.1⟩ ⟨m - 1, h.2⟩) - P.reply v.seen (.level c ⟨i, h.1⟩ ⟨m - 1, h.2⟩) else 0

/-- The error `D` after `i` levels. -/
def error (v : G.View) (c : G.Rg) : ℕ → (G.ring c).Λ
  | 0 => (P.lines.map fun l => P.omega c v.seen l * T.rowValue P t v c l).sum
  | i + 1 =>
    let b := (P.blocks c).getD i 0
    let L (m : ℕ) := lag (G.ring c).node (2 * b - 1) m ((v.seen.step (P.depth + i + 1)).coins c).2
    L 0 * (error v c i - ∑ m ∈ Ico 1 b, T.slip P v c i m) + ∑ m ∈ Ico 1 (2 * b - 1), L m * T.slip P v c i m

/-- The gaps: from values after a spoil, and else by rule (W3), where `sums` holds the sums of the honest messages less their
offsets. -/
def gaps (v : G.View) (sums : G.Replies) : G.PerTie :=
  match T.spoil with
  | some W => P.gap W.1 (P.replies v.seen)
  | none => M.gap (known (t.src v.rid)) (P.open' T.vals) (P.replies v.seen) fun p =>
    match P.role p with
    | .kept .. | .opened .. => T.value (.prog p)
    | .sum _ _ _ cut _ => if cut = id then sums p else 0
    | _ => 0

/-- `Δ_t`. -/
def delta (v : G.View) (sums : G.Replies) (k : G.Sums) : G.Res k.1 :=
  ∑ ι, P.lam v.seen k ι * T.gaps M P t v sums ⟨k.1, ι⟩ + ∑ j ∈ P.dealing k.1 ∩ G.plus.1,
    (Program.nu j k none (T.world t v.rid 0 j) + P.reply v.seen (.note j k) - P.total j (T.world t v.rid 0 j) v.seen k)

/-- Values that generate the ideal of the tested wires (Lemma 3). -/
def generators (v : G.View) (sums : G.Replies) (c : G.Rg) : G.Tested → (G.ring c).Λ
  | none => match c with
    | .odd m => if P.Linked then ∑ k, G.θ m k * G.embQ m (T.delta M P t v sums ⟨m, k⟩) else 0
    | _ => 0
  | some none => T.error P t v c (P.blocks c).length
  | some (some s) => if P.Folds c then T.value (.opened c s) - P.reply v.seen (.opened c s) else 0

/-- The view is true, as the simulator sees it. -/
def Sound (v : G.View) (sums : G.Replies) : Prop :=
  ¬ T.doomed ∧ (∀ y, P.Recorded y → ¬ P.IsLoose y → T.value y = P.reply v.seen y) ∧ (∀ c l, T.rowValue P t v c l = 0) ∧
  (P.Linked → T.gaps M P t v sums = 0 ∧ T.delta M P t v sums = 0)
end Track

/-- All honest members of `S` but `j` have an entry. -/
def Others {β : Type} (S : Finset G.H) (j : G.H) (s : G.H → Option β) : Prop := ∀ l ∈ (S \ G.corrupt).erase j, (s l).isSome

/-- The message of `j` completes the place, given the honest messages `s` under its digest. It is the last one, or for a packed
place the one after the first `n_h - κ`. -/
def Program.Ends (P : G.Program) (y : G.Spot) (j : G.H) (s : G.H → Option G.Msg) : Prop :=
  (j ∈ P.senders y ∧ Others (P.senders y) j s) ∨
    (P.Bundled y ∧ #(P.earlier s) + Fintype.card G.σ = #(P.preparers \ G.corrupt))

/-- The sums of the honest messages on a whole view, less their offsets. -/
def Sim.sums (s : G.Sim) (P : G.Program) (T : G.Track) (v : G.View) : G.Replies := fun p =>
  let u := v.upto (P.round p - 1)
  ∑ j ∈ P.senders (.prog p) \ G.corrupt, ((s.sent (P.round p) u.now j).map (· (.prog p))).getD 0 -
    P.offset T (s.table P) 0 u (.prog p)

/-- The sum of the honest messages of Verdict toward `w`, without that of `j`. -/
def Sim.toward (s : G.Sim) (P : G.Program) (v : G.View) (w j : G.H) : G.Ver :=
  ∑ l ∈ (P.preparers \ G.corrupt).erase j, ((s.told v.now l).map (· w)).getD 0

/-- At the doom of a program that is not sealed, the simulator spoils the batch. It draws the hidden stream of the program among
those with the shown rest that make the record true on the main view, loose places aside. -/
def spoils (M : G.Matching) (P : G.Program) (t : G.Table) (rid : G.Dg) (T : G.Track) : G.Acts G.Track :=
  if T.doomed ∧ ¬ P.Sealed ∧ T.spoil = none then do
    match ← call (Adv.spoil rid) with
    | none => pure T
    | some (rest, car, priv) =>
      if h : ∃ j x, priv j = some x then
        let x (j : G.H) := (priv j).getD h.choose_spec.choose
        let W (a : G.Stream) : G.Hand := ⟨pick a (t.src rid), fun s c => (P.reads s c).map fun _ => car s c, car, 0⟩
        (fun a => { T with spoil := some (W a, x) }) <$> sample (given (unif G.Stream) fun a => M.rest (W a).t = rest ∧
          ∀ p b, T.record (.prog p) = some b → ¬ P.Loose p → P.truth (W a) x (P.replies T.main.seen) p = b)
      else pure T
  else pure T

/-- An honest preparer has taken a reply and holds the view `v`. The simulator follows the main view and names the round. In a
program that is not sealed it fills the record at the places of the program before the doom, and compares. -/
def follows (P : G.Program) (v : G.View) (T : G.Track) : G.Acts G.Track := do
  let r := v.len
  let ahead : Prop := ¬ T.doomed ∧ T.main = v.upto (r - 1) ∧ r = T.main.len + 1
  let T₁ : G.Track ← if ahead ∧ ¬ P.Sealed then do
      let new (p : G.Place) : Prop := P.round p = r ∧ P.Formed p ∧ T.record (.prog p) = none
      let a : G.Replies ← call (Adv.show v.rid {p | new p ∧ P.Asks False p})
      let u ← sample (unif G.Replies)
      let record : (y : G.Spot) → Option (Spot.V G y)
        | .prog p => if new p then some (if P.Asks False p then a p else u p) else T.record (.prog p)
        | y => T.record y
      pure { T with
        main := v, record := record
        doomed := ∃ p, P.round p = r ∧ P.Formed p ∧ record (.prog p) ≠ some (P.replies v.seen p) }
    else pure (if ahead then { T with main := v } else { T with doomed := T.doomed ∨ v ≠ T.main.upto r })
  if T.stage < r ∧ r ≤ P.span then do
    let _ ← call (Adv.name v.rid (P.replies v.seen))
    pure { T₁ with
      stage := T.stage + 1
      named := fun p => if P.round p = T.stage + 1 ∧ P.target p = none then P.replies v.seen p else T.named p }
  else pure T₁

/-- A message with the parts of a dealer put in. -/
def Msg.fill (m : G.Msg) (j : G.H) (part : ℕ → G.K.Λ × G.K.Λ) (n : ℕ) : G.Msg
  | .part l i => if l = j ∧ i.val < n then part i else m (.part l i)
  | y => m y

/-- The message of preparer `j` for the round after its view. At a place with pads a message that does not complete the place is uniform, before the cut of a sum place. A new value
of the record comes from the functionality, from values after a spoil, or from a uniform draw. Bundles read the record. -/
def sendsRound (s : G.Sim) (j : G.H) (n : ℕ) (L : G.Copy) (T : G.Track) : G.Acts (G.Msg × G.Track) := do
  let P := L.req.prog
  let v := L.view
  let r := v.len + 1
  let las : G.H → G.Lass ← call Adv.points
  let ends (y : G.Spot) : Prop := P.when y = r ∧ P.Ends y j (s.sent r v.now)
  let a : G.Replies ← call (Adv.show v.rid
    {p | ends (.prog p) ∧ T.spoil = none ∧ T.record (.prog p) = none ∧ P.Asks T.doomed p})
  let u ← sample (unif G.Msg)
  let u' ← sample (unif G.Msg)
  let κ := P.offset T (s.table P) las v
  let b : G.Replies ← call (Adv.enter j n (P.replies v.seen) fun p => if ends (.prog p) then
      κ (.prog p) + ((T.spoil.map fun W => P.summed W.1 (P.replies v.seen) p -
        P.summed W.1 (P.run W.1 W.2 T.named T.stage) p).getD 0)
    else u' (.prog p))
  let τ : G.Msg := fun y =>
    match y, T.spoil with
    | .prog p, some W => if P.Loose p then u (.prog p) else P.truth W.1 W.2 (P.replies v.seen) p
    | .prog p, none => (T.record (.prog p)).getD (if P.Asks T.doomed p then a p else u (.prog p))
    | y, _ => u y
  let mine (z : ℕ → G.K.Λ) : G.Msg := fun y =>
    if h : Nonempty G.Priv then P.listed (T.world (s.table P) v.rid 0 j) h.some v.seen 0 z y else 0
  let m : G.Msg := fun y =>
    if P.when y = r ∧ (P.owner y = some j ∨ j ∈ P.senders y) then
      if P.IsSum y ∨ P.Given y then (match y with | .prog p => b p | _ => 0)
      else if P.owner y = some j then (if j ∈ G.plus.1 then mine 0 y else τ y)
      else if y.IsBundle then P.packed T (s.table P) las v (s.sent r v.now)
        (fun p => if P.Recorded (.prog p) ∧ ends (.prog p) then τ (.prog p) else T.value (.prog p)) j u' y
      else if ends y then τ y + κ y - ∑ l ∈ (P.senders y \ G.corrupt).erase j, ((s.sent r v.now l).map (· y)).getD 0
      else u' y
    else 0
  let deals : Prop := r = P.tied + 4 ∧ j ∈ P.dealers
  let g ← grow (fun c => call (Adv.hash c)) v.now j
    (fun i z => if j ∈ G.plus.1 then pure ((mine z).part j i) else sample (unif (G.K.Λ × G.K.Λ)))
    (if deals then parts (P.layers j) else 0)
  let m' := if deals then m.fill j g.2.2 (parts (P.layers j)) else m
  let record : (y : G.Spot) → Option (Spot.V G y) := fun y =>
    if P.Recorded y ∧ ends y then some (τ y) else if P.Recorded y ∧ P.when y = r ∧ P.owner y = some j then some (m' y)
    else T.record y
  pure (m', { T with record := record })

/-- The messages of Verdict, for the points `las` of `C` on lasting wires. Toward a corrupt target the completing message makes
the sum a uniform point of the ideal. -/
def sendsVerdict (X : G.Profile) (M : G.Matching) (s : G.Sim) (j : G.H) (L : G.Copy) (T : G.Track) (las : G.H → G.Lass) :
    PMF (G.H → G.Ver) :=
  let P := L.req.prog
  (unif ((G.H → G.Ver) × (G.H → (c : G.Rg) → G.Tested → (G.ring c).Λ))).map fun u w c =>
    if j ∈ P.preparers ∧ w ∈ P.targets ∧ w ≠ j ∧ c ∈ X.rings P then
      if w ∈ G.corrupt ∧ Others P.preparers j (s.told L.view.now) then
        ∑ i, u.2 w c i * T.generators M P (s.table P) L.view (s.sums P T L.view) c i +
          P.offsetTo T (s.table P) las L.view w c - s.toward P L.view w j c
      else u.1 w c
    else 0

/-- What party `j` sends on its view. A preparer enters the rounds up to `r₀` at the functionality, and then once more to
take the last public values. -/
def sends (X : G.Profile) (M : G.Matching) (s : G.Sim) (j : G.H) (n : ℕ) (L : G.Copy) (T : G.Track) : G.Acts (G.Sent × G.Sim) :=
  let P := L.req.prog
  if L.view.len < P.last then
    if j ∈ P.preparers then do
      let o ← sendsRound s j n L T
      pure (.round o.1, { s.note L.view.rid o.2 with
        runs := put s.runs j n (.live { L with sent := o.1 })
        sent := update s.sent (L.view.len + 1) (update (s.sent (L.view.len + 1)) L.view.now
          (update (s.sent (L.view.len + 1) L.view.now) j (some o.1))) })
    else pure (.round 0, { s.note L.view.rid T with runs := put s.runs j n (.live { L with sent := 0 }) })
  else do
    let _ ← call (Adv.enter j n (P.replies L.view.seen) 0)
    let las : G.H → G.Lass ← call Adv.points
    let m ← sample (sendsVerdict X M s j L T las)
    pure (.verdict m, { s.note L.view.rid T with
      runs := put s.runs j n (.live L)
      told := if j ∈ P.preparers then update s.told L.view.now (update (s.told L.view.now) j (some m)) else s.told })

/-- The run ends with *fail*. -/
def fails (s : G.Sim) (i : G.H) (n : ℕ) : G.Acts G.Sim :=
  (fun _ => { s with runs := put s.runs i n .over }) <$> call (Adv.judge i n none)

/-- The simulator. -/
def simulator (X : G.Profile) (M : G.Program → G.Matching) : (c : G.Bare) → G.Sim → G.Acts (Bare.Ans G c × G.Sim)
  | .fix k, s => (fun _ => ((), { s with known := some (s.known.getD k) })) <$> call (Adv.fix fun P => (k P).src)
  | .started i n x rid, s =>
    match X.parse x with
    | none => pure (0, s)
    | some y => do
      let u ← sample (unif (G.H → G.Mac))
      let m (v : G.H) := if v ∈ y.prog.targets ∧ v ≠ i then (if v ∈ G.corrupt then (s.table y.prog).join rid i v else u v) else 0
      let made (k : G.S) (c : G.Car k) := (y.prog.reads k c).map fun _ => s.made (y.source k c).1 k (y.source k c).2
      let T : G.Track := (s.tracks rid).getD ⟨fun l k c => ((made k c).map (·.1 l)).getD 0, fun k c => (made k c).bind (·.2),
        fun _ => none, ⟨rid, []⟩, False, 0, 0, fun _ => none, none⟩
      pure (m, { s.note rid { T with macs := update T.macs i (some m) } with
        runs := put s.runs i n (.joining ⟨y, ⟨rid, []⟩, 0, fun _ => none⟩) })
  | .join i n y, s =>
    match s.runs i n with
    | .joining L =>
      match s.tracks L.view.rid with
      | some T =>
        if Others L.req.prog.targets i T.macs ∧ y = ∑ j ∈ L.req.prog.targets.erase i,
            if j ∈ G.corrupt then (s.table L.req.prog).join L.view.rid j i else ((T.macs j).map (· i)).getD 0 then do
          let _ ← call (Adv.go i n)
          sends X (M L.req.prog) s i n L T
        else (.stop, ·) <$> fails s i n
      | none => pure (.stop, s)
    | _ => pure (.stop, s)
  | .reply i n e, s =>
    match s.runs i n with
    | .live L =>
      match s.tracks L.view.rid with
      | some T =>
        if L.view.len < L.req.prog.last then do
          match ← advance (fun c => call (Adv.hash c)) X L.req.prog i L.view L.sent e with
          | none => (.stop, ·) <$> fails s i n
          | some v =>
            let T ← if i ∈ L.req.prog.preparers then
                follows L.req.prog v T >>= spoils (M L.req.prog) L.req.prog (s.table L.req.prog) v.rid
              else pure T
            sends X (M L.req.prog) s i n { L with view := v } T
        else (.stop, ·) <$> fails s i n
      | none => pure (.stop, s)
    | _ => pure (.stop, s)
  | .aside i n p y, s =>
    match s.runs i n with
    | .live L =>
      if L.req.prog.target p = some i ∧ L.got p = none then
        pure ((), { s with runs := put s.runs i n (.live { L with got := update L.got p (some y) }) })
      else ((), ·) <$> fails s i n
    | _ => pure ((), s)
  | .verdict i n y, s =>
    match s.runs i n with
    | .live L =>
      match s.tracks L.view.rid with
      | some T => do
        let P := L.req.prog
        let v := L.view
        let las : G.H → G.Lass ← call Adv.points
        if v.len = P.last ∧ (∀ p, P.target p = some i → (L.got p).isSome) ∧ Others P.preparers i (s.told v.now) ∧
            T.Sound (M P) P (s.table P) v (s.sums P T v) ∧
            ∀ c ∈ X.rings P, y c + P.offsetTo T (s.table P) las v i c - s.toward P v i i c = 0 then do
          let e := P.replies v.seen
          let pts : G.Outs := fun k o l =>
            ((P.out k o).map fun u => P.wire u.wire (some l) (T.world (s.table P) v.rid 0 l).toHand e).getD 0
          let _ ← call (Adv.judge i n (some (v.now, e, L.got, pts)))
          pure ((), { s with
            runs := put s.runs i n .over
            made := update s.made v.now fun k o => (pts k o, (P.out k o).bind fun u =>
              if h : ∃ l ∈ G.plus.1, l ∈ u.knows then
                some (P.wire u.wire none (P.mine h.choose (T.world (s.table P) v.rid 0 h.choose).toHand) e) else none) })
        else ((), ·) <$> fails s i n
      | none => pure ((), s)
    | _ => pure ((), s)

/-- The simulator, on the side of the adversary only. -/
def acts {α : Type} (p : G.Acts α) : Prog G.Both (Both.Ans G) α := p.via fun c => call (Sum.inr c)

/-- The ideal world's answer to a call. Private values, entries and stored wires go to the functionality, and results come from
it. -/
def front (X : G.Profile) (M : G.Program → G.Matching) : (c : G.Call) → G.Sim → Prog G.Both (Both.Ans G) (Call.Ans G c × G.Sim)
  | .hash z, s => (·, s) <$> call (Sum.inr (Adv.hash z))
  | .fix k, s => acts (simulator X M (.fix k) s)
  | .store k l v y, s => (·, s) <$> call (Sum.inl (User.store k l v y))
  | .draw i, s => (·, s) <$> call (Sum.inl (User.draw i))
  | .start i x priv, s => do
    let a : Option (G.Dg × ℕ) ← call (Sum.inl (User.start i x priv))
    match a with
    | none => pure (none, s)
    | some (rid, n) => (fun o => (some (rid, o.1), o.2)) <$> acts (simulator X M (.started i n x rid) s)
  | .join i n y entry, s => do
    let _ ← call (Sum.inl (User.give i n entry))
    acts (simulator X M (.join i n y) s)
  | .reply i n e entry, s => do
    let _ ← call (Sum.inl (User.give i n fun _ => entry))
    acts (simulator X M (.reply i n e) s)
  | .aside i n p y, s => acts (simulator X M (.aside i n p y) s)
  | .verdict i n y, s => acts (simulator X M (.verdict i n y) s)
  | .result i n, s => (·, s) <$> call (Sum.inl (User.result i n))
  | .peek i n late, s => (·, s) <$> call (Sum.inl (User.peek i n late))

/-- The ideal world: the simulator over the functionality. -/
def ideal (X : G.Profile) (M : G.Program → G.Matching) : Env G.Call (Call.Ans G) :=
  (func X M).served (front X M) ⟨none, fun _ _ => .unused, fun _ => none, fun _ _ _ => none, fun _ _ => none, fun _ _ _ => (0, none)⟩

/-! ## The bound -/

/-- The counts of an environment: calls of the hash, steps of honest parties that may call it, salts, tests and names. -/
structure Counts where
  (hashes steps salts tests names : ℕ)

/-- On each path the values in `S` and those that `f` reads from calls and their answers number at most `m`. -/
def Few {Q α β : Type} {R : Q → Type} (f : (c : Q) → R c → Option β) (m : ℕ) : Prog Q R α → Finset β → Prop
  | .ret _, S => #S ≤ m
  | .draw _ k, S => ∀ b, Few f m (k b) S
  | .ask c k, S => ∀ r, Few f m (k r) (S ∪ (f c r).toFinset)

/-- The input of a start that the party takes. -/
def Call.taken : (c : G.Call) → Call.Ans G c → Option G.Name
  | .start _ x _, some _ => some x
  | _, _ => none

/-- The program keeps to the counts. The starts that parties take have at most `names` distinct inputs, on all answers. -/
def Counts.Bound (N : Counts) {α : Type} (A : Prog G.Call (Call.Ans G) α) : Prop :=
  A.Calls (fun | .hash _ => true | _ => false) N.hashes ∧
  A.Calls (fun | .start .. | .join .. | .reply .. => true | _ => false) N.steps ∧
  A.Calls (fun | .draw _ => true | _ => false) N.salts ∧
  A.Calls (fun | .join .. | .verdict .. => true | _ => false) N.tests ∧
  Few Call.taken N.names A ∅

/-- A bound on all calls of the hash. A step of an honest party makes at most two, and at most one for each part of each tree and of its own. -/
def Counts.calls (N : Counts) (G : Setting) : ℕ := N.hashes + (2 + (Fintype.card G.H + 1) * parts G.deep) * N.steps

/-- `Q_h`: the calls, the fields in them, and the salts. -/
def Counts.all (N : Counts) (X : G.Profile) : ℕ := (1 + X.width) * N.calls G + N.salts

/-- `ε_call`. -/
def Profile.perCall (X : G.Profile) : ℝ := 14 * ∑ c ∈ X.rowed, 1 / (residues (G.ring c).Λ : ℝ)

variable (G) in
/-- `ε_link`: the sum of `p^(-n_ρ)` over the moduli, and the largest bound on a slack over `n_*`. -/
def perLink : ℝ :=
  ∑ m, 1 / ((G.modulus m).p : ℝ) ^ (G.modulus m).sums + (univ.sup fun m => (G.modulus m).bound : ℕ) / G.star

/-- `ε_run`, for a number `k` that no residue field of a ring that Verdict may test falls below. The number `link` is a factor of the term for the link. -/
def bound (X : G.Profile) (N : Counts) (k link : ℕ) : ℝ :=
  3 * (N.all X : ℝ) ^ 2 / Fintype.card G.Dg + N.tests * (1 / Fintype.card G.Mac + 1 / k) + N.calls G * X.perCall +
    link * N.names * G.perLink

end Setting
open Setting

/-- **Theorem 1, also on slots.** If all programs of a profile meet the rules for `C⁺`, the engine and the simulator over the functionality lie
within `ε_run` for every environment with counted calls. If no program has a dealer, there is no tie and the term for the link drops. -/
def Realizes : Prop := ∀ (G : Setting) [G.Chosen], G.Ok → ∀ (X : G.Profile) (M : G.Program → G.Matching), X.Ok M →
  ∀ (k link : ℕ), 1 ≤ k → (∀ c ∈ X.used, k ≤ residues (G.ring c).Λ) →
  (link = 1 ∨ ∀ x y, X.parse x = some y → ¬ y.prog.Linked) →
  ∀ (α : Type) (A : Prog G.Call (Call.Ans G) α) (N : Counts), N.Bound A →
    statDist ((real X).law A) ((ideal X M).law A) ≤ bound X N k link

end SeedEngine
