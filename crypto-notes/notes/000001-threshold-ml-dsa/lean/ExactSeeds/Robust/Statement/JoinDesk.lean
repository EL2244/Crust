import ExactSeeds.Robust.Statement.JoinGame
/-! # From batches in rounds to ideal batches: the simulated batches

The reduction answers the oracles of batches from tables of its own, and runs the simulator of `RobustTools/Statement/BatchSimulator` over the
simulator of the preparation. Where these let a batch go on or spoil it, they call `Back`. A *page* is what the simulator of the preparation keeps
of a name, an *offer* names the values of a batch before its last digest, and the *desk* holds the preparation with its table and offers. The game with ideal batches
draws the last digest of a batch itself, for values that are named before. So at each new call of the oracle that ends a view of a
batch, the reduction walks back along digests to the name, reads the values that this view would fix, offers them, and answers with the
digest that it gets. The walk is written as a relation and a choice, and no claim counts it. The draws at a spoil and at an opening, and the sampler of
the rule, are conditional draws. -/
noncomputable section
namespace ExactSeeds.Robust.Join
open Classical Finset Function Common
open RobustTools (Extra)
open SeedEngine.Setting (User user known)
open SlotBatch.Prep (preparing)

namespace Setup
variable {Γ : Profile} {G : Engine Γ} (J : Setup Γ G) (h : J.D.Sound)
/-- The rule of the preparation, the link from streams to its values, and the matching of each program. -/
abbrev ρ : Rule := (SlotBatch.Prep.Design.dealing h).rule
abbrev link := J.π.link h
abbrev matching : J.E.Program → J.E.Matching := J.π.matching

/-! ## The walk along digests -/

abbrev Table := (z : J.E.Hash) → Option (SeedEngine.Setting.Hash.Ans J.E z)
/-- In the table `T`, the replies `ms` to the first rounds of `P` lead from the name `rid` to the digest `g`. -/
inductive Leads (T : J.Table) (P : J.E.Program) (rid : J.E.Dg) : List J.E.Msg → J.E.Dg → Prop
  | name : Leads T P rid [] rid
  | step {ms g e m y} : Leads T P rid ms g → J.X.read P (ms.length + 1) e = some m → T (.chain (ms.length + 1) g e) = some y →
      Leads T P rid (ms ++ [P.keep (ms.length + 1) m]) y.1
/-- The name of a batch, with the values and the summands of gates that the adversary names for it. -/
structure Offer where (rid : J.E.Dg) (z : (J.ρ h).Z) (named : ℕ → Vec 6 ℤ)
/-- What the simulator of the preparation keeps, by name. -/
abbrev Pages := J.E.Dg → Option (SlotBatch.Prep.Page (J.link h))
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
  (state : SlotBatch.Prep.State J.E (J.ρ h)) (table : J.Table) (offers : J.E.Dg → Option (J.Offer h)) (went : J.E.Dg → Option J.E.Dg)
variable (J h) in
/-- The order of acts with the simulator of batches, the pages of the simulator of the preparation, the desk, and the table of the hashes for
tallies and locks. -/
structure Inner' where (sim : J.extra.Mem × J.extra.Sim) (pages : J.Pages h) (desk : J.Desk h) (tape : J.extra.Hash → Option J.E.Dg)
def Inner'.start : J.Inner' h :=
  ⟨(.start, ⟨⟨none, fun _ _ => .unused, fun _ => none, fun _ _ _ => none, fun _ _ => none, fun _ _ _ => (0, none)⟩, none, [], fun _ => none,
      fun _ => none, fun _ _ => none, fun _ => none⟩), fun _ => none,
    ⟨(⟨fun _ => Classical.arbitrary _, none, fun _ _ => none, 0, fun _ => none, fun _ _ => .idle, fun _ _ => none, fun _ _ => none,
      fun _ => none, fun _ => none, fun _ _ => False, fun _ _ _ => none⟩, fun _ => none), fun _ => none, fun _ => none, fun _ => none⟩,
    fun _ => none⟩

section Simulate
variable {Q : Type} {R : Q → Type} (back : J.Back h Q R)
/-- The value at a new input of the oracle of batches. A call that ends a view takes its digest from an offer. -/
def fresh (ends : ℕ → J.E.Dg → J.E.Str → J.Offer h → Prop) (offers : J.E.Dg → Option (J.Offer h)) :
    (z : J.E.Hash) → Prog Q R (SeedEngine.Setting.Hash.Ans J.E z × (J.E.Dg → Option (J.Offer h)))
  | .chain r g e => if k : ∃ y, ends r g e y then do
      let g' ← back.offer k.choose
      pure ((g', ← sample (unif (J.E.Coins × J.E.Tail))), update offers g' (some k.choose))
    else (·, offers) <$> sample (SeedEngine.Setting.Hash.law J.E (.chain r g e))
  | z => (·, offers) <$> sample (SeedEngine.Setting.Hash.law J.E z)
/-- The oracle of batches. -/
def answers (ends : J.Table → ℕ → J.E.Dg → J.E.Str → J.Offer h → Prop) (z : J.E.Hash)
    (d : J.Table × (J.E.Dg → Option (J.Offer h))) : Prog Q R (SeedEngine.Setting.Hash.Ans J.E z × J.Table × (J.E.Dg → Option (J.Offer h))) :=
  match d.1 z with
  | some v => pure (v, d)
  | none => (fun y => (y.1, update d.1 z (some y.1), y.2)) <$> fresh back (ends d.1) d.2 z
/-- The preparation, with the values from `back`. A batch goes on under the digest `want` if this holds the right offer, and else under
a new one. -/
def base (ends : J.Table → ℕ → J.E.Dg → J.E.Str → J.Offer h → Prop) (want : Option J.E.Dg) :
    (c : J.E.User ⊕ SlotBatch.Prep.Ask J.E (J.ρ h)) → J.Desk h → Prog Q R (Two (User.Ans J.E) SlotBatch.Prep.Ask.Ans c × J.Desk h) := fun c d =>
  let (s, v) := d.state
  let run {α : Type} (p : Prog J.E.Hash (SeedEngine.Setting.Hash.Ans J.E) (α × SlotBatch.Prep.State J.E (J.ρ h))) : Prog Q R (α × J.Desk h) :=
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
/-- As a party becomes ready, the digest that is wanted is its newest one. -/
def wanted (sim : J.extra.Sim) : J.extra.Call → Option J.E.Dg
  | .inr (.ready i n _) => (match sim.base.runs i n with | .live L => some L.view.now | _ => none)
  | _ => none
/-- The simulator of batches over the simulator of the preparation, with the hashes for tallies and locks. -/
def layers (c : J.extra.Call) (w : J.Inner' h) : Prog (J.E.User ⊕ SlotBatch.Prep.Ask J.E (J.ρ h)) (Two (User.Ans J.E) SlotBatch.Prep.Ask.Ans)
    ((Extra.Call.Ans J.extra c × J.extra.Mem × J.extra.Sim) × J.Pages h × (J.extra.Hash → Option J.E.Dg)) :=
  let up (c : J.E.Both) := call (R := Two (SeedEngine.Setting.Both.Ans J.E) fun _ : J.extra.Hash => J.E.Dg) (.inl c)
  let down := call (R := Two (User.Ans J.E) (SlotBatch.Prep.Ask.Ans (ρ := J.ρ h)))
  (Extra.front J.X (fun z => up (.inr (.hash z))) (fun z => call (R := Two (SeedEngine.Setting.Both.Ans J.E) fun _ => J.E.Dg) (.inr z))
    (Extra.simulator J.X J.matching up) True c w.sim).serve (fun
    | .inl (.inl c), x => (·, x) <$> down (.inl c)
    | .inl (.inr c), x => (fun y => (y.1, y.2, x.2)) <$>
        (SlotBatch.Prep.simulator (J.link h) J.π.reading J.D.A J.matching c x.1).via fun y => down (.inr y)
    | .inr z, x => (fun y => (y.1, x.1, y.2)) <$> keeps (fun _ => unif J.E.Dg) (.inr z) x.2) (w.pages, w.tape)
/-- The answer to a call of the batches. -/
def simulate (c : J.extra.Call) (w : J.Inner' h) : Prog Q R (Extra.Call.Ans J.extra c × J.Inner' h) :=
  (fun y => (y.1.1.1, ⟨y.1.1.2, y.1.2.1, y.2, y.1.2.2⟩)) <$>
    (layers c w).serve (base back (Ends w.desk.state.1 w.pages) (wanted w.sim.2 c)) w.desk
end Simulate
end Setup
end ExactSeeds.Robust.Join
