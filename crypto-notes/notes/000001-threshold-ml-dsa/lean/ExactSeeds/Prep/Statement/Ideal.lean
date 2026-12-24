import ExactSeeds.Prep.Statement.Forward
import SeedEngine.Statement.Simulator
/-! # The preparation with points, against the functionality of the engine

The engine's functionality runs a program on values and hands points to honest parties. The *preparation* has the same side for
honest parties, and runs no program. It draws the values of a batch as `trueValues` does, and hands out points of them. The
claim is that the first, on programs that compute a batch, is the second with a simulator, exactly.

A program *prepares* if its open places, sums, ties and outputs take the values of `Statement.Batch`. Within a request, new parts
have the batch index 0 and carried parts have other indices. The preparation is relative to a `Reading`, a `Link` and a `Dealing`,
which are free here. It is that of the design only under those of `Statement.Program` and `Statement.Dealers`.

**Short parts.** The adversary names the parts and attempts that give output, and it may name none. The wires of the others are 0
and keep their addresses, and a run on such a part would release `c s₁` there. The rule that guards them is honest code outside
the engine. A party that passes reads from its public values what gave no output, and in the same act it closes these attempts
and drops these new parts (`Joined.Setup.unused`). No claim of this folder models the rule.

**What the preparation is not.** It is not the ideal batch of `Statement.Protocol` or of `Shares`, and no claim here steps to the
games of the signer. That step is the matter of `Joined`. The adversary names the last digest, any one not in use, and on each output the points of all members
of `C⁺`, honest ones too. Parties that
pass may get different public values, if these name the same parts, so the agreement that the engine gives is dropped. There is no
cap, lock, count of attempts or closing, and the preparers and the online set of a request are not read. A spoil also shows
private values. `Statement.Hidden` says what stays hidden while no result is read and no batch is spoiled.
All programs of the profile are batches under one matrix that is fixed before the oracle. So the game is for one key, and key
generation and runs have no place in it.

**Cost.** No claim counts work. The simulator draws forward (`opens`). At each draw the preparation samples the coins of the rule,
which `Dealing.rule` states as a conditional draw on an event of very small chance. `CoinsWritten` gives them as a program for the
openings of pages (`Pages`), but no claim puts this program into this game. Both sides call the free functions named above. -/
noncomputable section
namespace ExactSeeds.Prep
open Classical Finset Function Common Batch
open SeedEngine (Setting)
open SeedEngine.Setting (put known User Adv Both Hash user adversary func)
open scoped BigOperators

variable {G : Setting} [G.Chosen] {N : ℕ} {B : Batch.Program N}

/-! ## The preparation -/

/-- The wires of a batch: residues of new parts, high bits, slots and gates. -/
structure Handed where
  (kept : ℕ → Vec 3 Fq) (fresh : ℕ → Vec 2 Fq) (w1 : ℕ → Tops) (slot : ℕ → PerSlot Slot) (gate : ℕ → Vec 6 Fq)
/-- The wires of parts and attempts that give output and of all new gates, and zeros elsewhere. -/
def Handed.cut (y : Handed) (B : Batch.Program N) (r : BatchReq N) (gives : Part → ℕ → Prop) : Handed where
  kept i := if gives .kept i then y.kept i else 0
  fresh i := if gives .fresh i then y.fresh i else 0
  w1 a := if gives .low a then y.w1 a else 0
  slot i P j := if gives P i ∧ j < (B.lay P).slots then y.slot i P j else ⟨0, 0, 0, 0, 0, 0⟩
  gate g := if g < r.gates then y.gate g else 0
/-- The wires that the functionality of `Statement.Wires` holds for batch 0. -/
def held {ρ : Rule} (A : Mat) (h : Held ρ) : Handed := ⟨fun i => modq (h.kept (0, i)), fun i => modq (h.fresh (0, i)),
  fun a => tops (A.app (modq (h.nonce (0, a)))), fun i => h.slot (0, i), fun g => modq (h.gate (0, g))⟩
/-- The wires that the circuits give. -/
def computed (x : Run B) : Handed := ⟨fun i t => x.part x.wire .kept i t, fun i t => x.part x.wire .fresh i t, x.w1,
  fun i P j => x.slot P i j, x.gate⟩
/-- How the profile reads a program as a batch: its request, its carried parts, the value of each output, and the parts and
attempts that give output by the public values. -/
structure Reading (G : Setting) (N : ℕ) where
  req : G.Program → BatchReq N
  kept : G.Program → G.Cars → Name → Vec 3 ℤ
  fresh : G.Program → G.Cars → Name → Vec 2 ℤ
  wire : G.Program → Handed → (s : G.S) → G.Out s → (G.kind s).P
  gives : G.Program → G.Replies → Part → ℕ → Prop
def Reading.start (L : Reading G N) (ρ : Rule) (P : G.Program) (car : G.Cars) : Held ρ :=
  { Held.empty ρ with kept := L.kept P car, fresh := L.fresh P car }

/-- Calls of the adversary. `draw` lets a batch go on, with the adversary's values, its summands of the gates, and the parts and
attempts that give output. -/
inductive Ask (G : Setting) (ρ : Rule)
  | hash (z : G.Hash)
  | fix (known : G.Program → G.Dg → G.Sets → G.Stream)
  | points
  | go (i : G.H) (n : ℕ)
  | look
  | take (i : G.H) (n : ℕ)
  | draw (rid : G.Dg) (z : ρ.Z) (named : ℕ → Vec 6 ℤ) (gives : Part → ℕ → Prop)
  | spoil (rid : G.Dg)
  | judge (i : G.H) (n : ℕ) (o : Option (G.Dg × G.Replies × G.Outs))
@[reducible] def Ask.Ans {ρ : Rule} : Ask G ρ → Type
  | .hash z => Hash.Ans G z
  | .points => G.H → G.Lass
  | .look => G.Func
  | .spoil _ => Option (ρ.Spoils × G.Cars × (G.H → Option G.Priv))
  | _ => Unit
/-- A value that says only that there is one. -/
def blank {α : Type} (x : Option α) : Option α := x.map fun a => Classical.choice ⟨a⟩
/-- The state without hidden streams, salts, stored wires, entries, private values, carried values and results. -/
def bare (s : G.Func) : G.Func :=
  { s with
    hid := fun _ => Classical.arbitrary _, store := fun _ _ => none, stood := fun _ _ _ => none, count := 0
    salt := fun _ => none
    stand := fun i n => match s.stand i n with | .passed _ => .over | y => y
    entry := fun i n => blank (s.entry i n)
    records := fun rid => (s.records rid).map fun R => { R with car := 0, las := 0, priv := fun j => blank (R.priv j) }
    made := fun g => (s.made g).map fun _ _ _ => none }
section Prepare
variable (X : G.Profile) (M : G.Program → G.Matching) (L : Reading G N) (B : Batch.Program N) (A : Mat) (ρ : Rule)
/-- The state of the engine's functionality, of which honest parties use their side, and the values of each batch. -/
abbrev State (G : Setting) (ρ : Rule) := G.Func × (G.Dg → Option (Held ρ × (Part → ℕ → Prop)))
/-- The side of the adversary. A batch goes on once, after all honest targets have joined. A spoil needs that nobody has passed,
and a pass needs that the batch has gone on and is not spoiled. All that pass take one digest, which the adversary names. Their
public values may differ, but they name the parts and attempts that the draw named. -/
def preparing : (c : Ask G ρ) → State G ρ → Prog G.Hash (Hash.Ans G) (c.Ans × State G ρ)
  | .hash z, s => (·, s) <$> call z
  | .fix k, (s, v) => (fun a => (a.1, a.2, v)) <$> adversary M (.fix k) s
  | .points, (s, v) => (fun a => (a.1, a.2, v)) <$> adversary M .points s
  | .go i n, (s, v) => (fun a => (a.1, a.2, v)) <$> adversary M (.go i n) s
  | .look, (s, v) => pure (bare s, s, v)
  | .take i n, (s, v) => pure ((), match s.stand i n with
    | .going rid r => { s with stand := put s.stand i n (.going rid (r + 1)), entry := put s.entry i n none }
    | _ => s, v)
  | .draw rid z named gives, (s, v) => match s.records rid with
    | some R => if R.Joined ∧ v rid = none ∧ ∀ g k, 0 ≤ named g k ∧ named g k ≤ G.f * 1023 then
        (fun h => ((), s, update v rid (some (h, gives)))) <$>
          (trueValues N ρ B.slots A 0).go 0 (L.req R.req.prog) z named (L.start ρ R.req.prog R.car)
      else pure ((), s, v)
    | none => pure ((), s, v)
  | .spoil rid, (s, v) => pure (match s.records rid, v rid with
    | some R, some (h, _) => if R.first = none then
        ((h.spoils 0).map (·, R.car, R.priv), s.note rid { R with spoiled := True }, v) else (none, s, v)
    | _, _ => (none, s, v))
  | .judge i n o, (s, v) => pure ((),
    let fail := { s with stand := put s.stand i n .over }
    match s.stand i n, o with
    | .going rid _, some (g, shown, y) =>
      match s.records rid, v rid with
      | some R, some (h, gives) =>
        if ¬ R.spoiled ∧ gives = L.gives R.req.prog shown ∧ (R.first.elim (s.made g = none) fun a => a.1 = g) then
          let P := R.req.prog
          let y := (R.first.map (·.2)).getD y
          let value := L.wire P ((held A h).cut B (L.req P) gives)
          let address {k} (u : G.Output k) := u.tag.map fun a => (⟨rid, a, u.wire.slot, u.knows⟩ : G.Address)
          { s.note rid { R with first := some (g, y) } with
            stand := put s.stand i n (.passed ⟨g, shown, fun k o => (P.out k o).map fun u => ⟨address u,
              (G.kind k).pts.fill ((G.kind k).slot u.wire.slot) G.plus.1 (value k o) (y k o) i, none⟩⟩)
            made := update s.made g (some fun k o => (P.out k o).map fun u => (address u, value k o))
            holds := fun j g' => s.holds j g' ∨ (j = i ∧ g' = g) }
        else fail
      | _, _ => fail
    | .going .., none | .joined _, _ => fail
    | _, _ => s, v)
/-- The preparation over the random oracle. -/
def preparation : Env (G.User ⊕ Ask G ρ) (Two (User.Ans G) Ask.Ans) where
  σ := State G ρ × G.oracle.σ
  start := G.oracle.start.map fun T => ((⟨fun _ => Classical.arbitrary _, none, fun _ _ => none, 0, fun _ => none,
    fun _ _ => .idle, fun _ _ => none, fun _ _ => none, fun _ => none, fun _ => none, fun _ _ => False,
    fun _ _ _ => none⟩, fun _ => none), T)
  answer := under G.oracle.answer fun
    | .inl c => fun (s, v) => (fun a => (a.1, a.2, v)) <$> user X c s
    | .inr c => preparing M L B A ρ c
end Prepare

/-! ## Programs that prepare -/

/-- How the streams and replies of a program give pieces, residues and numbers: the pieces, the hidden stream from residues and a
rest, the round in which each family is entered, the numbers of dealers in `C⁺`, the values of open places and of the honest
terms of sums, and the test that the replies to sums are true. The pieces come from known streams and from *spare* hidden
values, such as the summands of a gate's leaders outside `C⁺` beyond the first, which a simulator draws itself. -/
structure Link (G : Setting) (Δ : Dealing B) where
  Spare : Type
  spare : G.Program → PMF Spare
  pieces : G.Program → (G.Sets → Option G.Stream) → Spare → Δ.Pieces
  build : G.Program → (G.Sets → Option G.Stream) → Spare → Residues → Δ.Rest → G.Stream
  enters : G.Program → Family → ℕ
  named : G.Program → (G.Sets → Option G.Stream) → G.Replies → Family → Δ.Named
  read : G.Program → Δ.Pieces → Opened → G.Replies
  Exact : G.Program → Δ.Pieces → Opened → G.Replies → Prop
variable {Δ : Dealing B} (K : Link G Δ) (L : Reading G N) (A : Mat)
/-- The note of a batch after `r` named rounds, with the openings `o`. -/
def Link.note (P : G.Program) (t : G.Sets → Option G.Stream) (ε : K.Spare) (e : G.Replies) (r : ℕ) (o : Opened) : Note Δ :=
  ⟨A, 0, L.req P, K.pieces P t ε, fun F => if K.enters P F ≤ r then some (K.named P t e F) else none,
    o.upTo (K.enters P · ≤ r)⟩
/-- The numbers that are entered meet their ties. -/
def Ties (z : Note Δ) : Prop :=
  ∀ F y, z.named F = some y → Δ.Tie z.r z.pieces F y (if F = .round then z.seen.diff else 0)
/-- A run with true ties on these residues opens `o`. -/
def Gives (s : Start B) (ξ : Residues) (o : Opened) : Prop := ∃ T, let x : Run B := ⟨s, ξ, T⟩; (∀ F, x.True F) ∧ x.opened = o
/-- The program has inputs, kept, open and sum places only, and no claim or test. Its code reads no private value or entry, the terms of sums read no public
value, some open or sum place is bare, no
party knows a carried value or an output, and other steps read nothing of its streams. -/
structure Plain (P : G.Program) : Prop where
  roles : ∀ p, match P.role p with
    | .note .. | .loose .. => False
    | .input _ value => ∀ o x e, value { o with priv := x } e = value o e
    | .sum _ term .. => ∀ j o x e e' y y', term j { o with priv := x } e y = term j o e' y'
    | _ => True
  claims : ∀ c, P.claim c = none
  tests : ∀ r e, P.test r e
  carried : ∀ s c, P.knows s c = ∅
  outputs : ∀ s o u, P.out s o = some u → u.knows = ∅
  reads : ∀ j t t', P.early j t = P.early j t' ∧ P.late j t = P.late j t'
  bare : ¬ P.Sealed
/-- **The program computes a batch.** -/
structure Prepares (P : G.Program) : Prop where
  plain : Plain P
  streams : ∀ t, unif G.Stream = do pure (K.build P t (← K.spare P) (← draw B (L.req P)) (← Δ.rest (L.req P)))
  rounds : (∀ F, 1 ≤ K.enters P F ∧ K.enters P F ≤ P.depth) ∧ K.enters P .nonce < K.enters P .round
  early : ∀ t e e' F, (∀ p, P.round p ≤ K.enters P F → e p = e' p) → K.named P t e F = K.named P t e' F
  values : ∀ (h : G.Hand) x e r ε ξ κ o, P.Values h → h.t G.plus = K.build P (known h.t) ε ξ κ →
    let z := K.note L A P (known h.t) ε e r o
    let old := heldParts (L.start Δ.rule P h.car) z.r
    let run := P.run h x e r
    Gives (z.start old) ξ o →
      (Ties z → ∀ p how, P.Opens p how → P.round p ≤ r + 1 → P.truth h x run p = K.read P z.pieces z.seen p) ∧
      (∀ p S term ws cut fixed y, P.role p = .sum S term ws cut fixed →
        ∑ j ∈ S \ G.corrupt, P.privately j (P.own j h (x j)) run y p + P.summed h run p = K.read P z.pieces z.seen p) ∧
      (P.depth ≤ r → ((P.Linked → P.gap h run = 0) ↔ Ties z ∧ K.Exact P z.pieces z.seen e) ∧
        (Ties z → K.Exact P z.pieces z.seen e → L.gives P (P.pub run) = z.Gives ∧ ∀ s o u, P.out s o = some u →
          P.wire u.wire none h run = L.wire P ((computed (z.run old ξ κ)).cut B z.r z.Gives) s o))

/-! ## The simulator -/

/-- What the simulator keeps of a name: all openings, the spare values, a hidden stream and a record of its own, whether the batch has gone on, and
whether stream and record are the true ones. -/
structure Page (K : Link G Δ) where (o : Opened) (ε : K.Spare) (a : G.Stream) (R : G.Record) (drawn mended : Bool)
section Simulator
variable (M : G.Program → G.Matching)
abbrev Acts (Δ : Dealing B) := Prog (Ask G Δ.rule) Ask.Ans
/-- The state that the simulator plays the engine's functionality on. -/
def mix {K : Link G Δ} (s : G.Func) (book : G.Dg → Option (Page K)) : G.Func :=
  { s with hid := fun rid => (book rid).elim (s.hid rid) (·.a), records := fun rid => (book rid).elim (s.records rid) (some ·.R) }
def Page.note (y : Page K) (s : G.Func) (rid : G.Dg) : Note Δ :=
  K.note L A y.R.req.prog (known (s.streams y.R.req.prog rid)) y.ε y.R.named y.R.stage y.o
/-- At the first call on a name that all have joined, it draws spare values, residues and a rest. These give a stream of its own,
and the openings of a run on this stream. The simulator calls it on a record whose carried values are 0. -/
def opens (s : G.Func) (rid : G.Dg) (R : G.Record) : PMF (Page K) := do
  let P := R.req.prog; let t := known (s.streams P rid); let r := L.req P
  let ε ← K.spare P; let ξ ← draw B r; let κ ← Δ.rest r
  let start := (K.note L A P t ε R.named R.stage .blank).start (heldParts (L.start Δ.rule P R.car) r)
  pure ⟨opensOn start ξ, ε, K.build P t ε ξ κ, R, false, false⟩
/-- The batch goes on at the preparation. -/
def draws (s : G.Func) (rid : G.Dg) (y : Page K) : Acts (G := G) Δ Unit :=
  let z := y.note K L A s rid
  call (R := Ask.Ans) (.draw rid (z, y.o) (Δ.known z.pieces).named z.Gives)
/-- It spoils the batch, and puts the true stream, carried values, private values and private terms in place. -/
def mends (s : G.Func) (rid : G.Dg) (y : Page K) : Acts (G := G) Δ (Page K) := do
  draws K L A s rid y
  match ← call (R := Ask.Ans) (.spoil rid) with
  | none => pure y
  | some ((_, ζ, _, _, ξ, κ), car, priv) =>
    let P := y.R.req.prog
    let a := K.build P (known (s.streams P rid)) y.ε { ξ with mask := ζ } κ
    let R := { y.R with car := car, priv := priv }
    let t := SeedEngine.Setting.pick a (s.streams P rid)
    let terms (p : G.Place) (j : G.H) := (R.terms p j).bind fun d => (priv j).bind fun x =>
      if h : Nonempty G.Entry then some (P.privately j (P.own j (R.hand t) x) 0 h.some p, d.2) else none
    pure { y with a := a, drawn := true, mended := true, R := { R with terms := terms } }
/-- The name that a call is about. -/
def about (s : G.Func) : G.Adv → Option G.Dg
  | .name rid _ | .show rid _ | .spoil rid => some rid
  | .enter i n .. | .judge i n _ => match s.stand i n with | .going rid _ => some rid | _ => none
  | _ => none
/-- The simulator plays the engine's functionality on its own streams. It spoils at the first false tie or when it is asked to, and
it hands each round taken and each verdict on. -/
def simulator : (c : G.Adv) → (G.Dg → Option (Page K)) → Acts (G := G) Δ (Adv.Ans G c × (G.Dg → Option (Page K)))
  | .hash z, book => (·, book) <$> call (R := Ask.Ans) (.hash z)
  | .fix k, book => (·, book) <$> call (R := Ask.Ans) (.fix k)
  | .points, book => (·, book) <$> call (R := Ask.Ans) .points
  | .go i n, book => (·, book) <$> call (R := Ask.Ans) (.go i n)
  | c, book => do
    let s : G.Func ← call (R := Ask.Ans) .look
    let play (book : G.Dg → Option (Page K)) := (adversary M c (mix s book)).via fun z => call (R := Ask.Ans) (.hash z)
    let verdict (s' : G.Func) (first : Acts (G := G) Δ Unit) : Acts (G := G) Δ Unit := match c with
      | .enter i n .. => if s'.stand i n = s.stand i n then pure () else call (R := Ask.Ans) (.take i n)
      | .judge i n o => match s'.stand i n, o with
        | .passed out, some (g, _, _, y) => do first; call (R := Ask.Ans) (.judge i n (some (g, out.shown, y)))
        | _, _ => call (R := Ask.Ans) (.judge i n none)
      | _ => pure ()
    match (about s c).bind fun rid => (s.records rid).bind fun R => if R.Joined then some (rid, R) else none with
    | none => do let (a, s') ← play book; verdict s' (pure ()); pure (a, book)
    | some (rid, R) => do
      let y ← (book rid).elim (sample (opens K L A s rid R)) pure
      let y ← if c = .spoil rid ∧ y.R.first = none ∧ !y.mended then mends K L A s rid y else pure y
      let (a, s') ← play (update book rid (some y))
      let y := { y with R := (s'.records rid).getD y.R }
      verdict s' (if y.drawn then pure () else draws K L A s rid y)
      let y := { y with drawn := y.drawn || y.R.first.isSome }
      let y ← if ¬ Ties (y.note K L A s rid) ∧ !y.mended then mends K L A s rid y else pure y
      pure (a, update book rid (some y))
/-- The preparation with the simulator, on the calls of the engine's functionality. -/
def simulated (X : G.Profile) : Env G.Both (Both.Ans G) :=
  (preparation X M L B A Δ.rule).served (σ := G.Dg → Option (Page K)) (fun
    | .inl c, book => (·, book) <$> call (R := Two (User.Ans G) Ask.Ans) (.inl c)
    | .inr c, book => (simulator K L A M c book).via fun y => call (R := Two (User.Ans G) Ask.Ans) (.inr y)) fun _ => none
end Simulator

/-! ## The claims -/

/-- **The functionality of the engine realizes the preparation exactly,** if the setting, the profile and all its programs meet the rules and the programs
compute batches with sound circuits and `f` leaders for each gate under the given reading, link and dealing. -/
def Realizes : Prop := ∀ (G : Setting) [G.Chosen] (X : G.Profile) (M : G.Program → G.Matching) (N : ℕ) (B : Batch.Program N)
    (Δ : Dealing B) (K : Link G Δ) (L : Reading G N) (A : Mat), G.Ok → X.Ok M → B.Sound → B.f = G.f →
  (∀ x y, X.parse x = some y → Prepares K L A y.prog) →
  ∀ (α : Type) (E : Prog G.Both (Both.Ans G) α), (func X M).law E = (simulated K L A M X).law E
/-- **The openings of a new page** have the distribution `openings`. The simulator keeps them and hands them to the draw. -/
def Pages : Prop := ∀ (G : Setting) [G.Chosen] (N : ℕ) (B : Batch.Program N) (Δ : Dealing B) (K : Link G Δ) (L : Reading G N)
  (A : Mat) s rid R, B.Sound → (opens K L A s rid R).map (·.o) = openings B (L.req R.req.prog)
end ExactSeeds.Prep
