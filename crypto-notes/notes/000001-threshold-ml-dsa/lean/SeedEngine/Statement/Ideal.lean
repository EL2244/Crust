import SeedEngine.Statement.Rules

/-! # The engine on seeds: the functionality

The functionality `F_run` has two sides. Honest parties store lasting wires, draw salts, join with their private values, hand in
entries, and read results (`User`). The adversary makes the calls of `Adv`. It sees no result, and entries only through the terms at sum places and the notes
that read them. It sees private values
through open places, which show what they read, and through notes, inputs of honest members of `C⁺`, the sum of the terms at a
sum place, and a spoil. A spoil also shows each carried value of its batch. A start does not lock or erase an output, so one
output may be carried into many batches, and each of them that is not sealed may show it. The signers' rules of use guard this.

**How it runs a program.** It draws the stream of `C⁺` under each name, and the adversary names all other streams. Masks are
among them. It runs the program on values with true replies at kept and open places and at inputs of parties outside `C⁺`, so
masks cancel (`Program.Cancels`), and it shows none of the masked replies. At a loose place it shows `τ = φ - μ`, which is
uniform (`PaperForm` in `Statement.Secrecy`). A spoil shows the *rest* of the hidden stream, which the matching names, so a proof that uses the functionality
fixes the matching: in `proofs/seed-engine.md` the rest is the sources, and the square of a lifted bit. After a spoil it does not show the sums of private terms
that the proof there allows, so it shows less. Forming
the name from salts is honest code, and stands here as in the protocol. -/
noncomputable section
namespace SeedEngine
open Finset Function Classical Common

namespace Setting
variable (G : Setting) [G.Chosen]

/-- Calls of honest parties. -/
inductive User
  | store (s : G.S) (l : G.Las s) (v : (G.kind s).P) (y : G.H → (G.kind s).P)
  | draw (i : G.H)
  | start (i : G.H) (x : G.Name) (priv : G.Priv)
  /-- The entry for the next act, as a function of the early reads of the party. -/
  | give (i : G.H) (n : ℕ) (entry : G.Read → G.Entry)
  | result (i : G.H) (n : ℕ)
  | peek (i : G.H) (n : ℕ) (late : Bool)

/-- The answers. A start gives the name and the number of the run. -/
@[reducible] def User.Ans : G.User → Type
  | .store .. | .give .. => Unit
  | .draw _ => Option G.Dg
  | .start .. => Option (G.Dg × ℕ)
  | .result .. => Option G.Result
  | .peek .. => Option G.Read

/-- The points of each holder on each output. -/
abbrev Outs := (s : G.S) → G.Out s → G.H → (G.kind s).P

/-- Calls of the adversary. -/
inductive Adv
  | hash (z : G.Hash)
  /-- Names the streams of all sets but `C⁺`, as each program reads them. -/
  | fix (known : G.Program → G.Dg → G.Sets → G.Stream)
  /-- Asks for the points of `C` on lasting wires. -/
  | points
  /-- Lets a party that has joined go on. -/
  | go (i : G.H) (n : ℕ)
  /-- Names the inputs of `C⁺`, the notes, and the replies of sum places and of loose places toward all, for the next round. -/
  | name (rid : G.Dg) (e : G.Replies)
  /-- Asks for the values of some open and loose places. -/
  | show (rid : G.Dg) (places : Finset G.Place)
  /-- Gives a preparer the public values of one more round, and names offsets. The preparer enters with the entry that it was
  given for this act. -/
  | enter (i : G.H) (n : ℕ) (e : G.Replies) (offset : G.Replies)
  | spoil (rid : G.Dg)
  /-- *Pass* with a digest, the public values and private replies of the target and the points of `C⁺`, or *fail*. -/
  | judge (i : G.H) (n : ℕ)
      (o : Option (G.Dg × G.Replies × ((p : G.Place) → Option (G.kind (G.sort p)).V) × G.Outs))

/-- The answers. -/
@[reducible] def Adv.Ans : G.Adv → Type
  | .hash z => Hash.Ans G z
  | .fix _ | .go .. | .name .. | .judge .. => Unit
  | .points => G.H → G.Lass
  | .show .. | .enter .. => G.Replies
  | .spoil _ => Option (G.Rest × G.Cars × (G.H → Option G.Priv))

/-- Both sides. -/
abbrev Both := G.User ⊕ G.Adv
/-- The answers of both sides. -/
abbrev Both.Ans : G.Both → Type := Two (User.Ans G) (Adv.Ans G)

/-- The record of a name. -/
structure Record where
  x : G.Name
  req : G.Request
  car : G.Cars
  las : G.Lass
  priv : G.H → Option G.Priv
  /-- The named values, and the number of rounds that are named. -/
  named : G.Replies
  stage : ℕ
  /-- The public values that a preparer was given for a round. -/
  given : G.H → ℕ → Option G.Replies
  /-- The private term and the padded term, before its cut, of a sender at a sum place. -/
  terms : (p : G.Place) → G.H → Option ((G.kind (G.sort p)).V × (G.kind (G.sort p)).V)
  /-- The notes of honest parties, and the inputs of honest parties in `C⁺`, as their code gives them. -/
  own : (p : G.Place) → Option (G.kind (G.sort p)).V
  spoiled : Prop
  first : Option (G.Dg × G.Outs)

/-- The state of a party on a name. A party that goes on enters round `r` next. -/
inductive Stand
  | idle
  | joined (rid : G.Dg)
  | going (rid : G.Dg) (r : ℕ)
  | over
  | passed (out : G.Result)

/-- The state of the functionality. -/
structure Func where
  hid : G.Dg → G.Stream
  known : Option (G.Program → G.Dg → G.Sets → G.Stream)
  store : G.Store
  count : G.H → ℕ
  salt : G.H → Option G.Dg
  stand : G.H → ℕ → G.Stand
  entry : G.H → ℕ → Option (G.Read → G.Entry)
  went : G.H → ℕ → Option (G.Program × G.Dg)
  records : G.Dg → Option G.Record
  /-- The outputs of batches that have passed, by digest, with address and value, and the parties that hold them. -/
  made : G.Dg → Option ((s : G.S) → G.Out s → Option (Option G.Address × (G.kind s).P))
  holds : G.H → G.Dg → Prop
  /-- The store as it stood when the party drew its newest salt. -/
  stood : G.H → G.Store := fun _ _ _ => none

variable {G}

/-- The streams under a name, for the program of its batch. -/
def Func.streams (s : G.Func) (P : G.Program) (rid : G.Dg) : G.Sets → G.Stream :=
  pick (s.hid rid) (s.known.getD (fun _ n _ => s.hid n) P rid)

/-- The state with a new record. -/
def Func.note (s : G.Func) (rid : G.Dg) (B : G.Record) : G.Func := { s with records := update s.records rid (some B) }

namespace Record
variable (B : G.Record) (t : G.Sets → G.Stream)

/-- The values of the batch. -/
def hand : G.Hand := ⟨t, fun s c => (B.req.prog.reads s c).map fun _ => B.car s c, B.car, B.las⟩

/-- All honest targets have joined. -/
def Joined : Prop := ∀ j ∈ B.req.prog.targets, j ∉ G.corrupt → (B.priv j).isSome

/-- The private values, with `x` at parties that have none. -/
def privs (x : G.Priv) : G.H → G.Priv := fun j => (B.priv j).getD x

/-- The run through the rounds that are named. -/
def run (x : G.Priv) : G.Replies := B.req.prog.run (B.hand t) (B.privs x) B.named B.stage

/-- The padded terms of `i`, before their cuts, at the sum places of round `r`, with the private terms `a` and uniform values `u`. The last honest
sender makes the terms sum to the private terms, the value of the wire and the offset. -/
def shownTerms (x : G.Priv) (i : G.H) (r : ℕ) (a offset u : G.Replies) : G.Replies := fun p =>
  let P := B.req.prog
  let others := (P.senders (.prog p) \ G.corrupt).erase i
  if P.round p = r ∧ i ∈ P.senders (.prog p) then
    if ∀ l ∈ others, (B.terms p l).isSome then
      a p + P.summed (B.hand t) (B.run t x) p + offset p + ∑ l ∈ others, ((B.terms p l).map fun y => y.1 - y.2).getD 0
    else u p
  else 0

/-- Party `i` enters round `r` on the public values `e` with the entry `y`. The answer holds its cut terms, its notes, and its
inputs if it is in `C⁺`. -/
def enter (x : G.Priv) (i : G.H) (r : ℕ) (e : G.Replies) (y : G.Entry) (offset u : G.Replies) : G.Replies × G.Record :=
  let P := B.req.prog
  let o := P.own i (B.hand t) x
  let a := P.privately i o e y
  let d : G.Replies := fun p => match P.role p with | .sum .. => B.shownTerms t x i r a offset u p | _ => 0
  let lists : (p : G.Place) → Option (G.kind (G.sort p)).V := fun p =>
    if P.round p = r then
      match P.role p with
      | .input j _ => if j = i ∧ i ∈ G.plus.1 then some (P.truth (B.hand t) (fun _ => x) e p) else none
      | .note j value => if j = i then some (value o (P.pub (P.before r e)) d) else none
      | _ => none
    else none
  (fun p => match P.role p with
    | .sum S _ _ cut _ => if P.round p = r ∧ i ∈ S then cut (d p) else 0
    | _ => (lists p).getD 0,
  { B with
    given := put B.given i r (some e)
    own := fun p => (lists p).or (B.own p)
    terms := fun p => match P.role p with
      | .sum S .. => if P.round p = r ∧ i ∈ S then update (B.terms p) i (some (a p, d p)) else B.terms p
      | _ => B.terms p })

/-- The values that `i` holds as it enters round `r`: those of `e` at round `r - 1`, and those that it was given before. -/
def extend (i : G.H) (r : ℕ) (e : G.Replies) : G.Replies := fun p =>
  if B.req.prog.round p + 1 = r then e p else (B.given i (r - 1)).getD 0 p

/-- *Pass* is allowed for a target that was given the public values `e`. -/
def Allows (x : G.Priv) (e : G.Replies) : Prop :=
  let P := B.req.prog
  let run := B.run t x
  ¬ B.spoiled ∧ P.span ≤ B.stage ∧ P.pub e = P.pub run ∧
  (∀ j ∈ P.preparers, j ∉ G.corrupt → ∀ r, 1 ≤ r → r ≤ P.depth + 1 →
    ∃ e', B.given j r = some e' ∧ P.pub (P.before r e') = P.pub (P.before r run)) ∧
  (∀ p v, B.own p = some v → run p = v) ∧ (∀ c, P.Holds (B.hand t) run c) ∧ (P.Linked → P.gap (B.hand t) run = 0) ∧
  ∀ r, 1 ≤ r → r ≤ P.depth → P.test r (P.pub (P.before (r + 1) run))

/-- The outputs with their addresses and values. -/
def outputs (x : G.Priv) (rid : G.Dg) : (s : G.S) → G.Out s → Option (Option G.Address × (G.kind s).P) := fun s o =>
  (B.req.prog.out s o).map fun u =>
    (u.tag.map fun a => ⟨rid, a, u.wire.slot, u.knows⟩, B.req.prog.wire u.wire none (B.hand t) (B.run t x))

/-- What a target gets at a pass: the points that the values and the points `y` of `C⁺` fix. -/
def result (x : G.Priv) (rid : G.Dg) (i : G.H) (g : G.Dg) (got : (p : G.Place) → Option (G.kind (G.sort p)).V) (y : G.Outs) :
    G.Result :=
  let P := B.req.prog
  ⟨g, P.showing i (B.run t x) got, fun s o => (P.out s o).map fun u =>
    let v := P.wire u.wire none (B.hand t) (B.run t x)
    ⟨u.tag.map fun a => ⟨rid, a, u.wire.slot, u.knows⟩, (G.kind s).pts.fill ((G.kind s).slot u.wire.slot) G.plus.1 v (y s o) i,
      if i ∈ u.knows then some v else none⟩⟩
end Record

/-- The side of honest parties. A party joins a name once, and a name has one request. -/
def user (X : G.Profile) : (c : G.User) → G.Func → Prog G.Hash (Hash.Ans G) (User.Ans G c × G.Func)
  | .store k l v y, s => pure ((), { s with store := s.store.put k l v y })
  | .draw i, s =>
    if i ∉ G.corrupt ∧ s.known.isSome then
      (fun a => (some a, { s with
        count := update s.count i (s.count i + 1), salt := update s.salt i (some a), stood := update s.stood i s.store })) <$>
        sample (unif G.Dg)
    else pure (none, s)
  | .start i x priv, s =>
    match X.parse x with
    | none => pure (none, s)
    | some y =>
      if y.Fits i (s.salt i) priv (fun g k o => if s.holds i g then ((s.made g).bind (· k o)).bind (·.1) else none) (s.stood i) then do
        let rid : G.Dg ← call (Hash.name x)
        let B : G.Record := (s.records rid).getD ⟨x, y,
          fun k c => ((y.prog.reads k c).bind fun _ => ((s.made (y.source k c).1).bind (· k (y.source k c).2)).map (·.2)).getD 0,
          s.store.at none, fun _ => none, 0, 0, fun _ _ => none, fun _ _ => none, fun _ => none, False, none⟩
        let s' := { s with salt := update s.salt i none }
        pure (if B.x = x ∧ B.priv i = none then
          (some (rid, s.count i), { s'.note rid { B with priv := update B.priv i (some priv) } with
            stand := put s.stand i (s.count i) (.joined rid) })
        else (none, s'))
      else pure (none, s)
  | .give i n y, s => pure ((), { s with entry := put s.entry i n (some y) })
  | .result i n, s => pure (match s.stand i n with | .passed out => some out | _ => none, s)
  | .peek i n late, s => pure ((s.went i n).bind fun y =>
      let t := Program.held i (s.streams y.1 y.2)
      if late then (if ∃ B, s.records y.2 = some B ∧ B.first.isSome then some (y.1.late i t) else none)
      else some (y.1.early i t), s)

/-- The side of the adversary. -/
def adversary (M : G.Program → G.Matching) : (c : G.Adv) → G.Func → Prog G.Hash (Hash.Ans G) (Adv.Ans G c × G.Func)
  | .hash z, s => (·, s) <$> call z
  | .fix k, s => pure ((), { s with known := some (s.known.getD k) })
  | .points, s => pure (fun j => if j ∈ G.corrupt then s.store.at (some j) else 0, s)
  | .go i n, s => pure ((),
    match s.stand i n with
    | .joined rid =>
      match s.records rid with
      | some B => if B.Joined then { s with stand := put s.stand i n (.going rid 1), went := put s.went i n (some (B.req.prog, rid)) }
        else s
      | none => s
    | _ => s)
  | .name rid e, s => pure ((),
    match s.records rid with
    | some B => if B.Joined ∧ B.stage < B.req.prog.span then s.note rid { B with
        named := fun p => if B.req.prog.round p = B.stage + 1 ∧ B.req.prog.target p = none then e p else B.named p
        stage := B.stage + 1 } else s
    | none => s)
  | .show rid places, s => pure (fun p =>
    match s.records rid with
    | some B =>
      if h : B.Joined ∧ p ∈ places ∧ B.req.prog.round p ≤ B.stage + 1 ∧ (B.req.prog.Loose p ∨ ∃ how, B.req.prog.Opens p how) ∧
          ∃ j x, B.priv j = some x then
        let x := h.2.2.2.2.choose_spec.choose
        B.req.prog.truth (B.hand (s.streams B.req.prog rid)) (B.privs x) (B.run (s.streams B.req.prog rid) x) p
      else 0
    | none => 0, s)
  | .enter i n e offset, s =>
    match s.stand i n, s.entry i n with
    | .going rid r, some y =>
      match s.records rid with
      | some B =>
        match B.priv i with
        | some x =>
          if i ∈ B.req.prog.preparers ∧ r ≤ B.req.prog.depth + 1 ∧ r ≤ B.stage + 1 then
            (fun u =>
              let o := B.enter (s.streams B.req.prog rid) x i r (B.extend i r e)
                (y (B.req.prog.early i (Program.held i (s.streams B.req.prog rid)))) offset u
              (o.1, { s.note rid o.2 with stand := put s.stand i n (.going rid (r + 1)), entry := put s.entry i n none })) <$>
                sample (unif G.Replies)
          else pure (0, s)
        | none => pure (0, s)
      | none => pure (0, s)
    | _, _ => pure (0, s)
  | .spoil rid, s => pure (
    match s.records rid with
    | some B => if ¬ B.req.prog.Sealed ∧ B.Joined ∧ B.first = none then
        (some ((M B.req.prog).rest (s.streams B.req.prog rid), B.car, B.priv), s.note rid { B with spoiled := True })
      else (none, s)
    | none => (none, s))
  | .judge i n o, s => pure ((),
    let fail := { s with stand := put s.stand i n .over }
    match s.stand i n, o with
    | .going rid _, some (g, e, got, y) =>
      match s.records rid with
      | some B =>
        match B.priv i with
        | some x =>
          if B.Allows (s.streams B.req.prog rid) x e ∧ (B.first.elim (s.made g = none) fun a => a.1 = g) then
            let y := (B.first.map (·.2)).getD y
            { s.note rid { B with first := some (g, y) } with
              stand := put s.stand i n (.passed (B.result (s.streams B.req.prog rid) x rid i g got y))
              made := update s.made g (some (B.outputs (s.streams B.req.prog rid) x rid))
              holds := fun j g' => s.holds j g' ∨ (j = i ∧ g' = g) }
          else fail
        | none => fail
      | none => fail
    | .going .., none | .joined _, _ => fail
    | _, _ => s)

/-- The functionality over the random oracle, with uniform streams of `C⁺`. -/
def func (X : G.Profile) (M : G.Program → G.Matching) : Env G.Both (Both.Ans G) where
  σ := G.Func × G.oracle.σ
  start := (unif (G.Dg → G.Stream)).bind fun t => G.oracle.start.map fun T =>
    (⟨t, none, fun _ _ => none, 0, fun _ => none, fun _ _ => .idle, fun _ _ => none, fun _ _ => none, fun _ => none,
      fun _ => none, fun _ _ => False, fun _ _ _ => none⟩, T)
  answer := under G.oracle.answer fun | .inl c => user X c | .inr c => adversary M c

end Setting
end SeedEngine
