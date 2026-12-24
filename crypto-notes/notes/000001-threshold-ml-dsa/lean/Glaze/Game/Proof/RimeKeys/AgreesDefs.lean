import Glaze.Game.Proof.RimeKeys.Plan
import Glaze.Game.Proof.Generated.PlantAgreesDefs
/-! # Calls in order: the machine with a flag, and the invariant

The machine `plain` runs the parties' code, with their samples, and makes the notes of level 1. It stops where the two repeated reads of level 1 would draw. The host
`watch` runs it and raises a flag when the tables are no longer `Sound`. While the flag is down, `Good` holds between moves. -/
noncomputable section
namespace Glaze.Game.RimeKeys.Plant.Order
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
open Generated.Plant (Hash₃ OnHash)
variable {Γ : Setting} {R : ℕ}
variable (test : Pair → Prop) (C : Finset (Party Γ.ρ)) (j : Party Γ.ρ) (n : Numbers) (Qr : ℕ) (runs : Party Γ.ρ → ℕ) (X : Fin R → Made Γ.ρ)

/-! ## The machine with samples -/
/-- The samples of each run, and those in the boxes. -/
structure Extra (Γ : Setting) where
  (drawn : Party Γ.ρ × ℕ → Samples := 0) (sealed : Party Γ.ρ × Data Γ.ρ → Option Samples := fun _ => none)
abbrev St (Γ : Setting) (R : ℕ) := Mach Γ R × Extra Γ
/-- The table holds salt and matrix of the coins that were fixed for the view. -/
def Found (m : Mach Γ R) (v : Entries Γ.ρ) (y : Dig × Rho × Mat) : Prop :=
  m.table (.salt v (m.coins v)) = some (y.1, y.2.1) ∧ m.table (.matrix y.2.1) = some y.2.2
def seeded (m : Mach Γ R) (v : Entries Γ.ρ) (salt : Dig) (A : Mat) : Mach Γ R :=
  if h : ∃ rho, Found m v (salt, rho, A) then { m with seed := update m.seed v (salt, h.choose, A) } else m.halt True
/-- The pair keys of party `i` at a salt. -/
def keysAt (i : Party Γ.ρ) (salt : Dig) (m : Mach Γ R) : OnHash Γ ((Party Γ.ρ → B32) × Mach Γ R) :=
  (each (M := Prog (Party Γ.ρ) fun _ => B32) _ call).serve (fun l m => m.ask C (some i) (.key salt l)) m
def reply : (y : Inner Γ) → St Γ R → OnHash Γ (y.Ans × St Γ R)
  | .act i run .toss, (m, e) => do
    let c ← sample (Common.unif B32)
    (fun r => (r.1, r.2, { e with drawn := update e.drawn (i, run) 0 })) <$>
      { m with coin := update m.coin (i, run) c, op := update m.op (i, run) 0 }.read (.coin i c)
  | .act i run (.hide t salt A), (m, e) => do
    let m := seeded m (t.step 1) salt A; let d ← sample samples
    (piece test d).elim (pure (none, m, e)) fun p => do
      let op ← sample (Common.unif B32)
      (fun r => (some (r.1.1, image A p + r.1.2), r.2, { e with drawn := update e.drawn (i, run) d })) <$>
        { m with piece := update m.piece (i, run) p, op := update m.op (i, run) op }.read (.pad t i op)
  | .act i run (.keep x), (m, e) => pure (if x.load test i (e.drawn (i, run)) = none then (False, m, e) else
      (True, { m with boxes := update m.boxes (i, x) (some (m.piece (i, run))) }, { e with sealed := update e.sealed (i, x) (some (e.drawn (i, run))) }))
  | .act i run (.load x), (m, e) => ((e.sealed (i, x)).bind (x.load test i)).elim (pure (False, m, e)) fun p =>
      (fun r => (True, { r.2 with states := update r.2.states (i, x, process run) ((r.2.states (i, x, process run)).or (some (x.start i p r.1))) }, e)) <$>
        keysAt C i x.salt m
  | y, (m, e) => (fun r => (r.1, r.2, e)) <$> answer test C j 1 X y m
def plain (y : Inner Γ) (u : St Γ R) : OnHash Γ (y.Ans × St Γ R) :=
  (fun r => (r.1, r.2.1.after y r.1, r.2.2)) <$> reply test C j X y ((u.1.halt (¬ u.1.Allows C j n Qr runs y)).before j y, u.2)
/-- The call comes in order, and the two reads before a padded image are repeats. -/
def Fits (m : Mach Γ R) (y : Inner Γ) : Prop := m.Allows C j n Qr runs y ∧
  ∀ i run t salt A, y = .act i run (.hide t salt A) → ∃ rho, Found m (t.step 1) (salt, rho, A)

/-- The digest that the table holds at a point. -/
def digestAt (T : (z : Ora₇ Γ.ρ) → Option z.Ans) : Ora₇ Γ.ρ → Option Dig
  | .coin l c => T (.coin l c) | .pad t l op => (T (.pad t l op)).map (·.1) | _ => none
/-- No two digests meet, no listed digest got a preimage late, and no party sent one digest of a coin in two runs. -/
structure Sound (m : Mach Γ R) : Prop where
  apart : ∀ z z' d, digestAt m.table z = some d → digestAt m.table z' = some d → z = z'
  coins : ∀ v l c, m.number v ≠ none → l ≠ j → m.table (.coin l c) = some (v l).digest → c = m.coins v l
  pads : ∀ v e l op pad, m.echo v = some e → l ≠ j → m.table (.pad (e.1.take 2) l op) = some pad → pad.1 = (Trail.step e.1 3 l).digest →
    (Trail.step e.1 3 l).hidden - pad.2 = e.2 l
  runs : ∀ i run run' d, m.sent (i, run) = some d → m.sent (i, run') = some d → run = run'
def watch (y : Inner Γ) (u : St Γ R × Prop) : OnHash Γ (y.Ans × St Γ R × Prop) :=
  (fun r => (r.1, r.2, u.2 ∨ ¬ (r.2.1.stop ∨ Sound j r.2.1))) <$> plain test C j n Qr runs X y u.1

/-! ## What a call in order does -/
/-- The table has grown, and signatures and notes are as before. -/
def Frame (m m' : Mach Γ R) : Prop := (∀ z a, m.table z = some a → m'.table z = some a) ∧
  ∃ T b c s, b.signed = m.board.signed ∧ m' = { m with table := T, board := b, coin := c, states := s }
/-- The same with the table as before. -/
def Still (m m' : Mach Γ R) : Prop := Frame m m' ∧ m'.table = m.table
def signing (m : Mach Γ R) (i : Party Γ.ρ) (x : Item Γ.ρ) : Mach Γ R :=
  { m with board := { m.board with signed := update m.board.signed i (insert x (m.board.signed i)) } }
/-- `numbering` at level 1. -/
def numberAt (v : Entries Γ.ρ) (c : B32) (m : Mach Γ R) : Mach Γ R :=
  if h : m.count < R then
    { m with count := m.count + 1, number := update m.number v (some ⟨m.count, h⟩), coins := update m.coins v (coinsOf j m.table v c) }
  else m
def Effect : (y : Inner Γ) → Mach Γ R → y.Ans → Mach Γ R → Prop
  | .ora z, m, a, m' => Frame m m' ∧ m'.table z = some a
  | .act _ _ (.ora z), m, a, m' => Frame m m' ∧ m'.table z = some a
  | .ask (some i) (.sign x), m, _, m' => m' = signing m i x
  | .act i _ (.sign x), m, _, m' => m' = signing m i x
  | .act _ _ (.check l x), m, a, m' => m' = m ∧ (a ↔ x ∈ m.board.signed l)
  | .act i run .toss, m, d, m' => ∃ m₁, Frame { m with op := update m.op (i, run) 0 } m₁ ∧ m' = m₁.after (.act i run .toss) d
  | .act i run (.coin v), m, c, m' => m' = (if i = j then numberAt j v c m else m).after (.act i run (.coin v)) c
  | .act i run (.hide t salt A), m, a, m' => ∃ rho, Found m (t.step 1) (salt, rho, A) ∧
      let m₀ := { m with seed := update m.seed (t.step 1) (salt, rho, A) }
      (a = none ∧ m' = m₀.after (.act i run (.hide t salt A)) a ∨ ∃ p op pad m₁, a = some (pad.1, image A p + pad.2) ∧
        Frame { m₀ with piece := update m.piece (i, run) p, op := update m.op (i, run) op } m₁ ∧ m₁.table (.pad t i op) = some pad ∧
        m' = m₁.after (.act i run (.hide t salt A)) a)
  | .act i run (.open t), m, a, m' => a = m.op (i, run) ∧ m' = (m.before j (.act i run (.open t))).after (.act i run (.open t)) a
  | .act i run (.keep x), m, a, m' => ¬ a ∧ m' = m ∨ m' = { m with boxes := update m.boxes (i, x) (some (m.piece (i, run))) }
  | .act i run (.load x), m, a, m' => ∃ m₁, Still m m₁ ∧ m' = m₁.after (.act i run (.load x)) a
  | .act i run (.session x y), m, o, m' => ∃ m₁, Still m m₁ ∧ m' = m₁.after (.act i run (.session x y)) o
  | _, m, _, m' => Still m m'

/-! ## The invariant -/
abbrev Logs (Γ : Setting) (test : Pair → Prop) := Log (scheme₇ Γ fun _ => test)
abbrev Views (Γ : Setting) := Party Γ.ρ → ℕ → Option (Run Γ.ρ)
/-- The party has a run on the view, which has ended or holds the entries of `k` rounds. -/
def Reached (owner : Entries Γ.ρ × Party Γ.ρ → Option ℕ) (st : Views Γ) (v : Entries Γ.ρ) (l : Party Γ.ρ) (k : ℕ) : Prop :=
  ∃ run, owner (v, l) = some run ∧ ∀ r ∈ st l run, k ≤ r.trail.length
def Seeded (m : Mach Γ R) (v : Entries Γ.ρ) : Prop := m.number v ≠ none ∧ Found m v (m.seed v)
def isMessage : Event (scheme₃ Γ) → Bool | .step _ _ (.inr _) _ _ => true | _ => false
variable {test} in
def isStart (i : Party Γ.ρ) : Event (scheme₇ Γ fun _ => test) → Bool | .step l _ (.inl (.keygen ..)) _ _ => l = i | _ => false
/-- What holds of a run that is still open. -/
structure Live (m : Mach Γ R) (i : Party Γ.ρ) (run : ℕ) (r : Run Γ.ρ) : Prop where
  first : r.trail = [] → m.sent (i, run) = some r.own.digest
  owned : r.trail ≠ [] → m.owner (r.trail.step 1, i) = some run
  two : r.trail.length = 2 → m.made (r.trail.step 1, i) = some (r.trail, some (r.own.digest, r.own.hidden))
  three : r.trail.length = 3 → (r.trail.step 1, i) ∈ m.shown ∧ r.own.bytes = m.op (i, run) ∧
    m.made (r.trail.step 1, i) = some (r.trail.take 2, some ((r.trail.step 3 i).digest, (r.trail.step 3 i).hidden)) ∧
    (i = j → ∃ e, m.echo (r.trail.step 1) = some (r.trail, e))
variable {test} in
structure Base (w : Logs Γ test) (st : Views Γ) (m : Mach Γ R) : Prop where
  corrupt : ∀ i, w.Corrupt i ↔ i ∈ C
  tosses : ∀ i, m.tosses i ≤ w.events.countP (isStart i)
  cap : m.tosses j ≤ runs j
  few : ∀ S : Finset ℕ, (∀ run ∈ S, m.sent (j, run) ≠ none) → #S ≤ m.tosses j
  count : ∃ S : Finset ℕ, m.count ≤ #S ∧ ∀ run ∈ S, ∃ v, m.owner (v, j) = some run
  started : ∀ i run, m.sent (i, run) ≠ none → ∃ t, w.Started i run t
  owner : ∀ v l run, m.owner (v, l) = some run → m.sent (l, run) = some (v l).digest ∧ ∀ r ∈ st l run, r.trail ≠ [] ∧ r.trail.step 1 = v
  said : ∀ v b, .inl (v, b) ∈ m.board.signed j → m.number v ≠ none ∧ b.bytes = m.coins v j
  ids : ∀ l ∉ C, ∀ x, .inr x ∈ m.board.signed l → m.boxes (l, x) ≠ none
  made : ∀ v l t o, m.made (v, l) = some (t, o) → Reached m.owner st v l 2 ∧ Seeded m v ∧ (∀ l', (t.step 2 l').bytes = m.coins v l') ∧
    ∀ h ∈ o, ∀ run, m.owner (v, l) = some run → ∃ pad, m.table (.pad t l (m.op (l, run))) = some pad ∧
      h = (pad.1, image (m.seed v).2.2 (m.piece (l, run)) + pad.2)
  shown : ∀ v l, (v, l) ∈ m.shown → Reached m.owner st v l 3
  boxes : ∀ l x, m.boxes (l, x) ≠ none → Reached m.owner st x.first l 4
  number : ∀ v, m.number v ≠ none → m.owner (v, j) ≠ none
  logs : ∀ x, (under x w).events = (m.logs x).filter isMessage
  approved : ∀ x i run t, (m.log x).Started i run t → ∃ q, t = .sign (plainRequest q) ∧ q.aux = x ∧ w.Started i run (.sign q)
variable {test} in
structure Good (w : Logs Γ test) (st : Views Γ) (m : Mach Γ R) : Prop extends Base C j runs w st m where
  live : ∀ i run, ∀ r ∈ st i run, Live j m i run r
/-- No call came out of order, and the tables are sound. -/
def Ok (m : Mach Γ R) : Prop := ¬ m.stop ∧ Sound j m
variable {test} in
def Kept (g : Top Γ fun _ => test) (m : Mach Γ R) : Prop := Ok j m ∧ Good C j runs g.1 g.2 m
/-- Unless the flag goes up, result and machine meet `Post`. -/
def Runs {α : Type} (p : Prog (Inner Γ) Inner.Ans α) (m : Mach Γ R) (Post : α → Mach Γ R → Prop) : Prop :=
  ∀ e, Leaves (fun r => r.2.2 ∨ Post r.1 r.2.1.1) (p.serve (watch test C j n Qr runs X) ((m, e), False))

/-! ## The parts of the proof -/
/-- The caller with its last state. -/
def whole (A : Adversary (scheme₇ Γ fun _ => test) (Result Γ)) : Prog (Inner Γ) Inner.Ans (Result Γ × Top Γ fun _ => test) :=
  (A ((), fun i => if i ∈ C then some (fun _ => (none, {}), fun _ => none, fun _ => none) else none)).serve (ruling C n Qr (fun _ => test) runs)
    (⟨(), C.toList.map .corrupt⟩, fun _ _ => none)
variable {test} in
/-- The verdict of the game, but for the signature. -/
def Wins (f : Result Γ) (g : Top Γ fun _ => test) (m : Mach Γ R) : Prop := m.board.Certified f.1 ∧
  ∀ i run r, g.1.Started i run (.sign r) → r.aux = f.1 → (plainRequest r).share = holding f.1.k → r.msg ≠ f.2.1
abbrev valid (f : Result Γ) : OnHash Γ Prop := accepts (world₃ Γ).hash 55 f.1.k.pk f.2.1 f.2.2
/-- A call in order has its effect, and any other call stops the machine. -/
def Effects : Prop := ∀ (y : Inner Γ) (m : Mach Γ R) e,
  (¬ m.stop → Fits C j n Qr runs m y → Leaves (fun r => ¬ r.2.1.stop ∧ Effect j y m r.1 r.2.1) (plain test C j n Qr runs X y (m, e))) ∧
  (m.stop ∨ ¬ Fits C j n Qr runs m y → Leaves (fun r => r.2.1.stop) (plain test C j n Qr runs X y (m, e)))
/-- The game is the caller over the machine. -/
def Rewritten : Prop := ∀ A, (aside Ora₇.law ((model₇ Γ (fun _ => test) True runs n.Qa n.Qs Qr).game C forged A)).Same do
  let r ← (whole test C n Qr runs A).serve (plain test C j n Qr runs X) ({}, {})
  pure ((← valid r.1.1) ∧ Wins r.1.1 r.1.2 r.2.1)
/-- The flag is seldom up. -/
def Seldom : Prop := ∀ {α σ : Type} (D : Prog (Inner Γ) Inner.Ans α) (Q : ℕ) (h : (z : Hash₃ Γ) → σ → PMF (Hashes₃ Γ z × σ)) (s : σ),
  Hybrid.Paid cost D Q → mean (lawWith h (D.serve (watch test C j n Qr runs X) (({}, {}), False)) s) (fun r => ind r.1.2.2) ≤
    Q * ((∑ i, runs i : ℕ) / 2 ^ 256 + 2 * Q / 2 ^ 512)
/-- Each move keeps the invariant. -/
def Keeps : Prop := ∀ x (g : Top Γ fun _ => test) (m : Mach Γ R), Kept C j runs g m →
  Runs test C j n Qr runs X (ruling C n Qr (fun _ => test) runs x g) m fun r m' => Kept C j runs r.2 m'
/-- Until it stops, the machine with samples is level 1. -/
def Below : Prop := ∀ {α σ : Type} (h : (z : Hash₃ Γ) → σ → PMF (Hashes₃ Γ z × σ)) (φ : (α × Mach Γ R) × σ → ℝ≥0∞), (∀ r, r.1.2.stop → φ r = 0) →
  ∀ (D : Prog (Inner Γ) Inner.Ans α) (s : σ), mean (lawWith h (D.serve (plain test C j n Qr runs X) ({}, {})) s) (fun r => φ ((r.1.1, r.1.2.1), r.2)) ≤
    mean (lawWith h (D.serve (machine test C j n Qr runs 1 X) {}) s) φ

end Glaze.Game.RimeKeys.Plant.Order
