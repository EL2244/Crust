import ExactSeeds.Joined.Statement.Parties
import SeedEngine.Statement.Sampler
/-! # From batches on the engine to ideal batches

The reduction runs the forger once. It answers the oracle of batches from a table of its own, and it runs the simulator of the
engine over the simulator of the preparation. Where these let a batch go on, spoil it or pass it, the reduction asks the game of
`Shares`, in which batches are ideal. That game draws the last digest of a batch itself, for values that are named before. So at each new
call of the oracle that ends a view of a batch, the reduction walks back along digests to the name, reads the values that a pass on
this view would fix, offers them, and answers with the digest that it gets. All asks on runs and items pass on under other
numbers, and calls of the oracle of runs pass on unchanged. The reduction knows no key.

Its cost is that of the forger, of both simulators with their draws at each name and at each spoil, of the walk along
the table, and of the public rules and programs of the set-up. These may be any functions of the matrix, and known streams and
points are whole tables. So a reading of the reduction as cheap is for set-ups that are computed from the matrix, and for forgers
that compute their tables from keys. The walk and the test of offers are written as a relation and an
equation, which are cheap with an index by digest and with offers that are formed once for a name. The later reductions
also run the sampler of `rule`. The draws at a name are uniform, and the draw at a spoil is a written sampler. The sampler of
`rule` is a conditional draw here, and `Joined.Statement.Written` puts a written program in its place. No claim counts these costs. -/
noncomputable section
namespace ExactSeeds.Joined
open Classical Finset Function Common
open Shares (Engine)
open Batch (Note Opened)
open SeedEngine.Setting (Call User Hash user known frontBy sampler)
open Prep (preparing)

namespace Setup
variable {Γ : Profile} {G : Engine Γ} (J : Setup Γ G) (h : J.D.Sound)
/-- The rule of the preparation, the link from streams to its values, and the matching of each program. -/
abbrev ρ : Rule := (Prep.Design.dealing h).rule
abbrev link := J.π.link h
abbrev matching : J.E.Program → J.E.Matching := J.π.matching

/-! ## The walk along digests -/

abbrev Table := (z : J.E.Hash) → Option (Hash.Ans J.E z)
/-- In the table `T`, the replies `ms` to the first rounds of `P` lead from the name `rid` to the digest `g`. -/
inductive Leads (T : J.Table) (P : J.E.Program) (rid : J.E.Dg) : List J.E.Msg → J.E.Dg → Prop
  | name : Leads T P rid [] rid
  | step {ms g e m y} : Leads T P rid ms g → J.X.read P (ms.length + 1) e = some m → T (.chain (ms.length + 1) g e) = some y →
      Leads T P rid (ms ++ [P.keep (ms.length + 1) m]) y.1
/-- The name of a batch, with the values and the summands of gates that the adversary names for it. -/
structure Offer where (rid : J.E.Dg) (z : (J.ρ h).Z) (named : ℕ → Vec 6 ℤ)
/-- What the simulator of the preparation keeps, by name. -/
abbrev Pages := J.E.Dg → Option (Prep.Page (J.link h))
variable {J h}
/-- The call on the round `r`, the digest `g` and the string `e` ends a view of a batch for which the simulator of the
preparation has drawn its openings, and a pass on this view lets the batch go on with `y`. -/
def Ends (s : J.E.Func) (pages : J.Pages h) (T : J.Table) (r : ℕ) (g : J.E.Dg) (e : J.E.Str) (y : J.Offer h) : Prop :=
  ∃ page ∈ pages y.rid, ∃ ms m,
    let P := page.R.req.prog
    let z := (J.link h).note J.π.reading J.D.A P (known (s.streams P y.rid)) page.ε
      (P.replies ((ms ++ [P.keep r m]).map (⟨·, 0, 0, 0⟩))) P.span page.o
    J.Leads T P y.rid ms g ∧ r = ms.length + 1 ∧ r = P.last ∧ J.X.read P r e = some m ∧
      y.z = (z, page.o) ∧ y.named = z.pieces.gates.named

/-! ## The engine from the two simulators -/

variable (J h) in
/-- What stands behind the values of batches: a new digest for an offer, the values of a batch that goes on under a digest, and
what a spoil shows of them, with the carried values. -/
structure Back (Q : Type) (R : Q → Type) where
  offer : J.Offer h → Prog Q R J.E.Dg
  go : J.E.Dg → J.Offer h → J.E.Record → Prog Q R (Held (J.ρ h))
  spoil : J.E.Dg → J.E.Record → Held (J.ρ h) → Prog Q R (Held (J.ρ h) × J.E.Cars)
variable (J h) in
/-- The state of the preparation, the table of the oracle, the offers by digest, and the digest under which a batch went on. -/
structure Desk where
  (state : Prep.State J.E (J.ρ h)) (table : J.Table) (offers : J.E.Dg → Option (J.Offer h)) (went : J.E.Dg → Option J.E.Dg)
variable (J h) in
structure Inner where (sim : J.E.Sim) (pages : J.Pages h) (desk : J.Desk h)
def Inner.start : J.Inner h :=
  ⟨⟨none, fun _ _ => .unused, fun _ => none, fun _ _ _ => none, fun _ _ => none, fun _ _ _ => (0, none)⟩, fun _ => none,
    ⟨(⟨fun _ => Classical.arbitrary _, none, fun _ _ => none, 0, fun _ => none, fun _ _ => .idle, fun _ _ => none, fun _ _ => none,
      fun _ => none, fun _ => none, fun _ _ => False, fun _ _ _ => none⟩, fun _ => none), fun _ => none, fun _ => none, fun _ => none⟩⟩

section Simulate
variable {Q : Type} {R : Q → Type} (back : J.Back h Q R)
/-- The value at a new input of the oracle of batches. A call that ends a view takes its digest from an offer. -/
def fresh (ends : ℕ → J.E.Dg → J.E.Str → J.Offer h → Prop) (offers : J.E.Dg → Option (J.Offer h)) :
    (z : J.E.Hash) → Prog Q R (Hash.Ans J.E z × (J.E.Dg → Option (J.Offer h)))
  | .chain r g e => if k : ∃ y, ends r g e y then do
      let g' ← back.offer k.choose
      pure ((g', ← sample (unif (J.E.Coins × J.E.Tail))), update offers g' (some k.choose))
    else (·, offers) <$> sample (Hash.law J.E (.chain r g e))
  | z => (·, offers) <$> sample (Hash.law J.E z)
/-- The oracle of batches. -/
def answers (ends : J.Table → ℕ → J.E.Dg → J.E.Str → J.Offer h → Prop) (z : J.E.Hash)
    (d : J.Table × (J.E.Dg → Option (J.Offer h))) : Prog Q R (Hash.Ans J.E z × J.Table × (J.E.Dg → Option (J.Offer h))) :=
  match d.1 z with
  | some v => pure (v, d)
  | none => (fun y => (y.1, update d.1 z (some y.1), y.2)) <$> fresh back (ends d.1) d.2 z
/-- The preparation, with the values from `back`. A batch goes on under the digest `want` if this holds the right offer, and else under
a new one. -/
def base (ends : J.Table → ℕ → J.E.Dg → J.E.Str → J.Offer h → Prop) (want : Option J.E.Dg) :
    (c : J.E.User ⊕ Prep.Ask J.E (J.ρ h)) → J.Desk h → Prog Q R (Two (User.Ans J.E) Prep.Ask.Ans c × J.Desk h) := fun c d =>
  let (s, v) := d.state
  let run {α : Type} (p : Prog J.E.Hash (Hash.Ans J.E) (α × Prep.State J.E (J.ρ h))) : Prog Q R (α × J.Desk h) :=
    (fun y => (y.1.1, { d with state := y.1.2, table := y.2.1, offers := y.2.2 })) <$> p.serve (answers back ends) (d.table, d.offers)
  let prep := preparing J.matching J.π.reading J.D.batch J.D.A (J.ρ h)
  match c with
  | .inl c => run ((fun a => (a.1, a.2, v)) <$> user J.X c s)
  | .inr (.draw rid z named gives) =>
    match s.records rid with
    | some B => if B.Joined ∧ v rid = none ∧ ∀ g k, 0 ≤ named g k ∧ named g k ≤ J.E.f * 1023 then do
        let y : J.Offer h := ⟨rid, z, named⟩
        let g ← (want.filter (d.offers · = some y)).elim (back.offer y) pure
        let held ← back.go g y B
        pure ((), ⟨(s, update v rid (some (held, gives))), d.table, update d.offers g (some y), update d.went rid (some g)⟩)
      else pure ((), d)
    | none => pure ((), d)
  | .inr (.spoil rid) =>
    match s.records rid, v rid with
    | some B, some (held, gives) => if B.first = none ∧ ¬ B.spoiled then do
        let (held, car) ← back.spoil rid B held
        run (prep (.spoil rid) (s.note rid { B with car := car }, update v rid (some (held, gives))))
      else run (prep (.spoil rid) d.state)
    | _, _ => run (prep (.spoil rid) d.state)
  | .inr c => run (prep c d.state)
/-- At Verdict the digest that is wanted is the newest one of the party. -/
def wanted (sim : J.E.Sim) : J.E.Call → Option J.E.Dg
  | .verdict i n _ => (match sim.runs i n with | .live L => some L.view.now | _ => none)
  | _ => none
variable (J) in
/-- The written draw of the hidden stream after a spoil. Pieces of masks stand at the positions of their places, so its two tools only
write and read. -/
def sampled : J.E.Draw := sampler fun P =>
  { reset a m := (a.1, fun p => if P.Masked p then m p else a.2 p)
    base ρ := (ρ.1.1, fun p => if P.Masked p then ρ.2 p else ρ.1.2 p) }
/-- The simulator of the engine, with this draw, over the simulator of the preparation. -/
def layers (c : J.E.Call) (w : J.Inner h) :
    Prog (J.E.User ⊕ Prep.Ask J.E (J.ρ h)) (Two (User.Ans J.E) Prep.Ask.Ans) ((Call.Ans J.E c × J.E.Sim) × J.Pages h) :=
  let up := call (R := Two (User.Ans J.E) (Prep.Ask.Ans (ρ := J.ρ h)))
  (frontBy J.X J.matching J.sampled c w.sim).serve (fun
    | .inl c, pages => (·, pages) <$> up (.inl c)
    | .inr c, pages => (Prep.simulator (J.link h) J.π.reading J.D.A J.matching c pages).via fun y => up (.inr y)) w.pages
/-- The answer to a call of the engine. -/
def simulate (c : J.E.Call) (w : J.Inner h) : Prog Q R (Call.Ans J.E c × J.Inner h) :=
  (fun y => (y.1.1.1, ⟨y.1.1.2, y.1.2, y.2⟩)) <$>
    (layers c w).serve (base back (Ends w.desk.state.1 w.pages) (wanted w.sim c)) w.desk
end Simulate
end Setup

/-! ## The reduction -/

section Reduction
open Setup
variable {Γ : Profile} {G : Engine Γ} (J : Mat → Setup Γ G) (h : ∀ A, (J A).D.Sound)
/-- The preparation reads carried coefficients as residues in `[0, q)`. -/
def residues {N : ℕ} (r : BatchReq N) (m : Made) : Made :=
  { m with nonces := fun a t =>
      let p := r.attempts.getD a default
      if (if t.val < 768 then p.1.1 else p.2.1) = 0 then m.nonces a t else ((m.nonces a t : Fq).val : ℤ) }
/-- One rule for all matrices: the adversary's values name the matrix and the request. -/
def rule : Rule where
  Z := (A : Mat) × ((J A).ρ (h A)).Z × BatchReq Γ.N
  Coins := (A : Mat) × ((J A).ρ (h A)).Coins
  coins z m := (⟨z.1, ·⟩) <$> ((J z.1).ρ (h z.1)).coins z.2.1 (residues z.2.2 m)
  place ω := ((J ω.1).ρ (h ω.1)).place ω.2
  number ω := ((J ω.1).ρ (h ω.1)).number ω.2
variable (W : World) (A : Mat)
/-- The simulated engine, the known streams of runs, the inputs in the order in which the ideal game got their batches, and for
each party the number of salts, its batches with no true points, and those on which it waits. -/
structure Clerk where
  (inner : (J A).Inner (h A)) (known : Option G.Streams) (names : List (J A).E.Name)
  (salts : G.H → ℕ) (books : G.H → List (J A).Book) (waits : G.H → ℕ → Bool)
/-- The answers of the game with ideal batches. -/
abbrev Told : (W.Q ⊕ G.Hash) ⊕ G.Ask (rule J h) → Type := Two (Two W.R Engine.Hash.Ans) fun _ => G.Answer (rule J h)
def ask (x : G.Ask (rule J h)) : G.Caller (rule J h) W (G.Answer (rule J h)) := call (R := Told J h W) (.inr x)
variable {J h A} (w : Clerk J h A)
/-- The number in the ideal game of batch `n` of party `i`. -/
def Clerk.number (i : G.H) (n : ℕ) : ℕ := (w.books i)[n]?.elim 0 (w.names.idxOf ·.x)
/-- The values of batches come from the ideal game. An offer holds the known masks and blinds under the name of its batch. -/
def Clerk.back : (J A).Back (h A) _ (Told J h W) :=
  let number (rid : (J A).E.Dg) : ℕ := (w.inner.desk.state.1.records rid).elim 0 (w.names.idxOf ·.x)
  let request (rid : (J A).E.Dg) : BatchReq Γ.N :=
    (w.inner.desk.state.1.records rid).elim ⟨∅, none, 0, 0, 0, []⟩ ((J A).π.reading.req ·.req.prog)
  let t := w.known.getD (Classical.arbitrary _)
  { offer y := do
      let label := (J A).digest y.rid
      match ← ask J h W (.offer ⟨number y.rid, ⟨A, y.z, request y.rid⟩, y.named, fun i => t.mask (label, i),
          fun i => t.blind (label, i)⟩) with
      | .digest g => pure ((J A).digest.symm g)
      | _ => sample (unif _)
    go g _ _ := (fun _ => Held.empty _) <$> ask J h W (.go ((J A).digest g))
    spoil rid B held := do
      match ← ask J h W (.plain (.spoil (number rid))) with
      | .plain (.spoils (some (m, ζ, ω))) =>
        let coins := update (β := fun A => Option ((J A).ρ (h A)).Coins) (fun _ => none) ω.1 (some ω.2) A
        pure ({ held with spoils := fun _ => coins.map (residues ((J A).π.reading.req B.req.prog) m, ζ, ·) }, fun
          | .large, c => if (B.req.prog.reads .large c).isSome then (J A).D.toQ (m.nonces c.1 c.2) else 0
          | _, _ => 0)
      | _ => pure (held, B.car) }
/-- A call of the engine. -/
def Clerk.engine (c : (J A).E.Call) : G.Caller (rule J h) W (Call.Ans (J A).E c × Clerk J h A) :=
  (fun y => (y.1, { w with inner := y.2 })) <$> simulate (w.back W) c w.inner
/-- Party `i` ends its batch `n`. At a pass the ideal game gets the points of `C⁺`, and the asks on what gives no output. -/
def Clerk.ends (i : G.H) (n : ℕ) (B : (J A).Book) (out : Option (J A).E.Result) :
    G.Caller (rule J h) W ((J A).Answer × Clerk J h A) := do
  let y : (J A).E.Outs := ((w.inner.desk.state.1.records B.rid).bind (·.first)).elim 0 (·.2)
  let pass := ∃ o ∈ out, w.inner.desk.went B.rid = some o.digest
  let _ ← ask J h W (.verdict i (w.number i n) pass fun l => (J A).spread fun s x => y s x ((J A).holder l))
  let _ ← (out.elim [] fun o => unused i (w.number i n) B.req ((J A).gives B.x o.shown)).foldlM
    (fun _ x => ask J h W (.plain x)) .refused
  pure (if out.isSome then .done else .stopped, { w with
    books := update w.books i ((w.books i).set n { B with out := out }), waits := update w.waits i (update (w.waits i) n false) })
/-- The answers to the forger. A start first runs on the simulated engine, and this step is undone if the party refuses. The ideal
game keeps the request of this batch. -/
def clerk : (x : (J A).Calls) → Clerk J h A → G.Caller (rule J h) W ((J A).Answers x × Clerk J h A)
  | .inl (.inl z), w => w.engine W (.hash z)
  | .inl (.inr z), w => (·, w) <$> call (R := Told J h W) (.inl (.inr z))
  | .inr x, w =>
    let no : G.Caller (rule J h) W ((J A).Answer × Clerk J h A) := pure (.refused, w)
    let pass (x : G.Ask (rule J h)) (w : Clerk J h A) := (fun y => (Answer.of (J A) y, w)) <$> ask J h W x
    let waiting (i : G.H) (n : ℕ) (k : (J A).Book → G.Caller (rule J h) W ((J A).Answer × Clerk J h A)) :=
      if w.waits i n then (w.books i)[n]?.elim no k else no
    let sends (i : G.H) (n : ℕ) (B : (J A).Book) : (J A).E.Sent × Clerk J h A → G.Caller (rule J h) W ((J A).Answer × Clerk J h A)
      | (.stop, w) => w.ends W i n B none
      | (m, w) => pure (.batch m, w)
    let name (i : G.H) (x : Name) : Name := (w.number i x.1, x.2)
    match x with
    | .fix table streams key => if w.known = none then do
        let _ ← ask J h W (.fix streams key)
        (fun y => (.done, { y.2 with known := some streams })) <$> w.engine W (.fix table)
      else no
    | .draw i => do
      match ← w.engine W (.draw ((J A).holder i)) with
      | (some g, w) => pure (.salt g, { w with salts := update w.salts i (w.salts i + 1) })
      | (none, w) => pure (.refused, w)
    | .start i x =>
      let b := w.names.idxOf x
      ((J A).request x b fun rid => w.number i <$> byName (w.books i) rid).elim no fun r => do
        match ← w.engine W (.start ((J A).holder i) x ()) with
        | (some (rid, macs), w') =>
          let names ← if x ∈ w.names then pure w.names else (fun _ => w.names ++ [x]) <$> ask J h W (.plain (.name r))
          match ← ask J h W (.plain (.join i b)) with
          | .plain .done => pure (.named rid macs, { w' with
              names := names, books := update w.books i (w.books i ++ [⟨x, w.salts i, rid, r, none⟩])
              waits := update w.waits i (update (w.waits i) (w.books i).length true) })
          | _ => pure (.refused, { w with names := names })
        | (none, _) => no
    | .join i n y => waiting i n fun B => w.engine W (.join ((J A).holder i) B.run y fun _ => ()) >>= sends i n B
    | .round i n e => waiting i n fun B => w.engine W (.reply ((J A).holder i) B.run e ()) >>= sends i n B
    | .verdict i n y => waiting i n fun B => do
      let (_, w) ← w.engine W (.verdict ((J A).holder i) B.run y)
      let (out, w) ← w.engine W (.result ((J A).holder i) B.run)
      w.ends W i n B out
    | .fail i n => waiting i n fun B => w.ends W i n B none
    | .approve i msg => pass (.plain (.approve i msg)) w
    | .run i r => (own (w.books i) r).elim no fun r =>
      pass (.start i { r with attempts := r.attempts.map (name i), gates := r.gates.map (name i) }) w
    | .approved i n y => pass (.approved i n y) w
    | .reply i n e y => pass (.reply i n e y) w
    | .closeRun i n => pass (.plain (.closeRun i n)) w
    | .closeAttempt i x => (item (w.books i) x).elim no fun x => pass (.plain (.closeAttempt i (name i x))) w
    | .drop i k x => (item (w.books i) x).elim no fun x => pass (.plain (.drop i k (name i x))) w
    | .restart i => pass (.plain (.restart i)) { w with waits := update w.waits i fun _ => false }
variable (J h A)
/-- A program against the parties, as a program against the game with ideal batches. -/
def through {α : Type} (B : (J A).Caller α) : G.Caller (rule J h) W α :=
  Prod.fst <$> B.serve (clerk W) ⟨Inner.start, none, [], 0, fun _ => [], fun _ _ => false⟩
/-- The forger of the game with ideal batches. -/
def toShares (B : Forger J) : G.Forger (rule J h) W := fun pk => through J h W pk.1.2 (B pk)
end Reduction
end ExactSeeds.Joined
