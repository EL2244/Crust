import LowerBounds.Resharing.Statement
import LowerBounds.Resharing.Bytes.Statement
/-! # The bound on resharing, with ML-DSA signatures as bytes

This file joins the two statements beside it. Parties, links, board and schedules are those of
`LowerBounds.Resharing.Statement`. A step is now a program that draws coins, calls the hash and other random oracles, and
asks for signatures under `f` keys of ML-DSA-65 that no code reads, the own keys of the late parties. It may compute
anything on these signatures. Other parties keep their own keys in their states. The verifier is the stock one.

The claims are for one schedule, one order and one formatted message that is not 768 bytes long, with drawn nonces, keys drawn apart from the oracles and uniform matrices. The first gives
the attacker all of each `t`, so `t₀` is public, and the second is for unused keys. The attack runs the parties' code,
so it costs what that code costs, and the claims have content only for cheap code. The distinguishers for MLWE run
the set-up too. The number of keys is tied to no set of parties, and any party's code may call their signers, which
only widens the class. The model is restated here, and no
lemma carries the class or the controls of the first statement over. The event `stopped` only marks runs. -/
noncomputable section
namespace LowerBounds.Resharing.Joined
open Common Common.Ladder Bytes
variable {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {f : ℕ}

/-- The types of a model: coins, oracles and tokens now come by calls, and strings for the verifier are signatures. -/
abbrev sorts (N : ℕ) (Old Data State Pub : Type) : Sorts :=
  { N, Old, Text := Common.Bytes, Data, Token := Unit, State, Coin := Unit, SignCoin := Unit, Oracle := Unit,
    Str := Sig, Pub, Key := Unit }
variable {N : ℕ} {Old Data State Pub : Type}

/-- A program with calls to the oracles and to the late parties' signers. -/
abbrev Code (V : Z → Type) (f : ℕ) := Prog (Ask Z f) (Reply V f)
/-- Every party's step, as a program. -/
abbrev Steps (V : Z → Type) (f : ℕ) (T : Sorts) := T.P → T.State → Input T → Code V f (T.State × Output T)

variable (R : Steps V f (sorts N Old Data State Pub)) (pub : Pub)
/-- One event: the acting party's program runs, and its result is applied to the state. -/
def event (c : Cfg (sorts N Old Data State Pub)) :
    Ev (sorts N Old Data State Pub) → Code V f (Cfg (sorts N Old Data State Pub))
  | .tick => pure { c with clock := c.clock + 1 }
  | .act p pick oks => do
    let r ← R p (c.host p) ⟨pub, (), c.clock, c.board, (c.queue p).filter (fun m => pick m.src m.sent), [], oks, ()⟩
    pure (c.apply (fun _ _ _ => r) pub (fun _ _ _ _ => ([], ())) ((), ()) (.act p pick oks))
/-- A list of events, and the string put out at the end. -/
def events : List (Ev (sorts N Old Data State Pub)) → Cfg (sorts N Old Data State Pub) → Code V f (Option Sig)
  | [], c => pure c.out
  | e :: es, c => do events es (← event R pub c e)
/-- The first `d` events of a schedule. -/
def scheduled (sch : Schedule (sorts N Old Data State Pub)) :
    ℕ → Cfg (sorts N Old Data State Pub) → Code V f (Cfg (sorts N Old Data State Pub))
  | 0, c => pure c
  | d + 1, c => do scheduled sch d (← event R pub c (sch.at c))

/-- A system: the steps, a set-up that reads the late parties' public vectors and returns the committee's public key,
public data and the start of the run, the fixed state of a party that holds nothing yet, and the event that the
parties who leave have stopped. -/
structure System (V : Z → Type) (f N : ℕ) (Old Data State Pub : Type) where
  steps : Steps V f (sorts N Old Data State Pub)
  setup : Shown f → Code V f (PK × Pub × Cfg (sorts N Old Data State Pub))
  init : Party N Old → State
  stopped : Cfg (sorts N Old Data State Pub) → Prop

variable (X : System V f N Old Data State Pub) (sch : Schedule (sorts N Old Data State Pub))
  (ord : List (Ev (sorts N Old Data State Pub)))
/-- Everything up to step `D`. -/
def System.untilD (k : Shown f) : Code V f (PK × Pub × Cfg (sorts N Old Data State Pub)) := do
  let (pk, pub, c) ← X.setup k
  let c' ← scheduled X.steps pub sch sch.D c
  pure (pk, pub, { c' with out := none })
/-- No string counts as a signature that no verifier accepts. -/
def orNone (s : Option Sig) : Sig := s.getD ⟨[], 0, fun _ => false⟩

/-- The honest run. It tells whether the old parties had stopped at step `D`, and whether the events `ord` then gave
a signature on `m` under a key that is no late party's own key. -/
def System.honest (κ : PMF (OwnKeys f)) (L : ℕ) (m : Common.Bytes) : (World.romWith ν).Prog (Prop × Prop) := do
  let k ← sample κ
  let x ← (X.untilD sch (shown k)).via (signer ν L k)
  let s ← (events X.steps x.2.1 ord x.2.2).via (signer ν L k)
  pure (X.stopped x.2.2, (← accepts (World.romWith ν).hash 55 x.1 m (orNone s)) ∧
    ∀ i, x.1.encode ≠ (PK.of (shown k i).1 (shown k i).2).encode)

/-- What the attacker holds at step `D`: public data, clock, board, the states and waiting messages of `S`, and the
messages from `S` that wait for others. Those for late parties were sent during the run, by (P3b). -/
structure Held (T : Sorts) (S : Finset (Fin T.N)) where
  pub : T.Pub
  clock : ℕ
  board : T.Board
  host : S → T.State
  queue : S → List (Msg T)
  sent : T.P → List (Msg T)
def held (S : Finset (Fin N)) (x : Pub × Cfg (sorts N Old Data State Pub)) : Held (sorts N Old Data State Pub) S :=
  ⟨x.1, x.2.clock, x.2.board, fun i => x.2.host (.new i), fun i => x.2.queue (.new i),
    fun q => (x.2.queue q).filter (From S)⟩

/-- The attacker's copy of the system: the parties of `S` as they are, and every other party in the state `init`. -/
def System.copy {S : Finset (Fin N)} (v : Held (sorts N Old Data State Pub) S) : Cfg (sorts N Old Data State Pub) where
  host q := match q with
    | .new i => if h : i ∈ S then v.host ⟨i, h⟩ else X.init q
    | .old _ => X.init q
  queue q := match q with
    | .new i => if h : i ∈ S then v.queue ⟨i, h⟩ else v.sent q
    | .old _ => []
  minted _ := []
  board := v.board
  orc := ()
  clock := v.clock
  out := none

/-- The attack as a run in two parts: the true run up to step `D`, of which the attacker keeps what `S` holds, and
then the parties' code on the copy. `Bytes.attack` serves the second part with simulated signatures. -/
def System.played (S : Finset (Fin N)) : Run V f (Held (sorts N Old Data State Pub) S) where
  before k := (fun x => (x.1, held S x.2)) <$> X.untilD sch k
  after _ x := orNone <$> events X.steps x.2.pub ord (X.copy x.2)

/-- The premises (P1) to (P3), when the late parties' keys are drawn from `κ`. The parties outside `F` sign but for
`1 - p` (P1), on a schedule that keeps `Lt` late with the old parties stopped but for `δ` (P2). On any public vectors, answers and draws, the order delivers to
late parties only waiting messages from the coalition (P3a), and they start in the fixed state with nothing waiting
(P3b). -/
def System.Premises (Lt F : Finset (Fin N)) (κ : PMF (OwnKeys f)) (L : ℕ) (m : Common.Bytes) (p δ : ℝ) : Prop :=
  ActsOutside F ord ∧ (World.romWith ν).env.Pr ((fun r => r.1 ∧ ¬ r.2) <$> X.honest ν sch ord κ L m) ≤ 1 - p ∧
  KeepsLate Lt sch ∧ 1 - δ ≤ (World.romWith ν).env.Pr (Prod.fst <$> X.honest ν sch ord κ L m) ∧
  (∀ k, Leaves (fun x => ∀ i ∈ Lt, ∀ y ∈ x.2.2.queue (.new i), Delivers ord (.new i) y → From (Lt ∪ F)ᶜ y)
    (X.untilD sch k)) ∧
  ∀ k, Leaves (fun x => ∀ i ∈ Lt, x.2.2.host (.new i) = X.init (.new i) ∧ x.2.2.queue (.new i) = []) (X.setup k)

/-- **The bound with signatures as bytes and `t₀` public.** The network and the new parties outside `Lt` and `F` forge
with chance at least `p - δ`, less the loss of the simulation. The forgery is fresh if the schedule delivers no
approval of `m`, which the bound does not need. -/
def Claim : Prop := ∀ (Z : Type) (V : Z → Type) (ν : (z : Z) → PMF (V z)) (f N : ℕ) (Old Data State Pub : Type)
  (X : System V f N Old Data State Pub) (sch : Schedule (sorts N Old Data State Pub))
  (ord : List (Ev (sorts N Old Data State Pub))) (Lt F : Finset (Fin N)) (κ : PMF (OwnKeys f))
  (L qh₀ qs₀ qh qs : ℕ) (m : Common.Bytes) (p δ : ℝ),
  (∀ k ∈ κ.support, ∀ i, size (k i).2.1 ≤ 4 ∧ size (k i).2.2 ≤ 4) → (∀ i, κ.map (fun k => (k i).1.2) = unif Mat) →
  m.length ≠ 768 → (X.played sch ord (Lt ∪ F)ᶜ).Counts qh₀ qs₀ qh qs → X.Premises ν sch ord Lt F κ L m p δ →
  p - δ - loss f L qh₀ qs₀ qh qs ≤ (World.romWith ν).env.Pr (attack ν κ L (X.played sch ord (Lt ∪ F)ᶜ) m)

/-- **The bound for unused stock keys.** The set-up reads only the high part of each `t`, and no late party's key
signs before step `D`. Then the attack needs no `t₀`, at two terms of MLWE for each key. -/
def ClaimUnused : Prop := ∀ (Z : Type) (V : Z → Type) (ν : (z : Z) → PMF (V z)) (f N : ℕ) (Old Data State Pub : Type)
  (X : System V f N Old Data State Pub) (sch : Schedule (sorts N Old Data State Pub))
  (ord : List (Ev (sorts N Old Data State Pub))) (Lt F : Finset (Fin N)) (L qh₀ qh qs : ℕ) (m : Common.Bytes) (p δ : ℝ),
  let R := X.played sch ord (Lt ∪ F)ᶜ
  m.length ≠ 768 → R.HighOnly → R.Counts qh₀ 0 qh qs → X.Premises ν sch ord Lt F (each f fun _ => stockKey) L m p δ →
  p - δ - loss f L qh₀ 0 qh qs -
      ∑ j, ((World.romWith ν).mlwe65 (embed ν L R m j) - (World.romWith ν).mlwe65 (embedDrawn ν L R m j)) ≤
    (World.romWith ν).env.Pr (attackHidden ν L R m)

end LowerBounds.Resharing.Joined
