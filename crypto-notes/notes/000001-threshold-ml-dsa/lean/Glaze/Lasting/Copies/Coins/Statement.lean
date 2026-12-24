import Glaze.Lasting.Copies.Statement

/-!
# Copies that share a log: all honest parties, ideal coins and the win

This file carries the views and the parts of `OrderClaim` to all honest parties and to chances. Each honest party has its own
intact log, core and table of coins, and one adversary moves the processes of all of them. In game L the cells of the tables
are independent draws, one for each party, value `h'` and place. In the plain game each process reads a tape of its own, with
one independent draw for each party, count and number of the step, so no plain process reads the bytes `r` that the adversary
chooses (`TapeClaim`). The adversary sees the same on equal tables (`ManyClaim`). Each event on its views has one chance in
both games (`CoinsClaim`). A forgery on a message that no start and no taken request holds has no more chance than a forgery in the plain
game on a message that no delivered part holds (`WinClaim`).

What the model takes and leaves.
* Model and premises are those of `Copies.Statement`. So is the plain game, which shows marks, pauses, and takes counts from
  the adversary. Corruption and the set `E` are static. The parties of `C ∪ E` lie inside the adversary, and the bound on their
  number enters with the plain bound alone.
* Independent cells stand for the hashes of rules L1 and L3 of proofs/glaze-lasting-copies.md under a root key that no query holds. The term `ε_L` of Theorem 1
  there prices this step, tags of logs and collisions, and it
  is in no claim. The claims need the party, the count and the place in a cell. They are no evidence for the
  requests in L3 or for `r` in L1, since cells by party, count and place alone give the same chances.
* All calls draw from one finite set of coins under any one distribution, and a call may read a part of its draw. The plain
  bound asks for uniform draws. On a point mass the claims hold and two starts repeat a nonce in both games.
* Cores with their keys and oracles, dealt stores and the adversary with its coins are fixed, and a forgery is any test on the
  views. So both sides of the win may be 1 at a fixed setting. The plain bound applies to the mean over settings that are
  independent of the tables, which is the premise that the coins are unseen.
* The win is the weak one, at approval. In game L a message counts as approved once a start or a request that holds it has passed
  its write, and a caller that approves more only makes a win rarer. In the plain game the callers approve just the delivered parts.
* A plain process may answer where no process of game L ever sends. So caps on sent replies do not carry over. Caps on starts
  and taken requests do: a test on the views can state them, and `Within` bounds the plain steps by them.
* Not in Lean: the plain bound, `ε_L`, the mean over settings, the counts `Q_h`, `Q_a`, `Q_s` and `Q_run` as numbers, counts of
  sent replies, wins on unanswered messages, running time, adaptive corruption and quantum queries. One chain, the marks and
  the equal names, files, marks and counts of set-ups are stated for one party alone.
-/

noncomputable section

namespace Glaze.Lasting.Copies.Coins

open MeasureTheory

/-- One move of game L at one party, as in `Setting.logged`. -/
def real {Mem File Coins : Type} (σ : Shape) (off : Test → Bool) (κ : Code Mem File Coins) (coins : Hist → ℕ → Coins)
    (s : State Mem File) (m : Move) : State Mem File × View :=
  let y := move σ off (κ.local coins) s m
  (y.1, y.1.outside, y.2)

/-- One move of the reduction on the plain game at one party, as in `Setting.reduced`. -/
def ideal {Mem File Coins : Type} (σ : Shape) (off : Test → Bool) (κ : Code Mem File Coins) (coins : Hist → ℕ → Coins)
    (w : State Unit Unit × Plain Mem File) (m : Move) : (State Unit Unit × Plain Mem File) × View :=
  let π := (asks σ off w.1 w.2.shown m).foldl (Plain.move σ κ coins) w.2
  let y := move σ off (repeats π.shown) w.1 m
  ((y.1, π), y)

/-- The states of all parties after `t` moves, and the views, newest first. Each move names a party. -/
def plays {P S : Type} [DecidableEq P] (f : P → S → Move → S × View) (A : List (P × View) → P × Move) (s₀ : P → S) :
    ℕ → (P → S) × List (P × View)
  | 0 => (s₀, [])
  | t + 1 =>
    let r := plays f A s₀ t
    let a := A r.2
    let y := f a.1 (r.1 a.1) a.2
    (Function.update r.1 a.1 y.1, (a.1, y.2) :: r.2)

/-- The cores of the honest parties, their dealt stores or none, and an adversary. -/
structure Parties (P Mem File Coins : Type) where
  σ : P → Shape
  κ : P → Code Mem File Coins
  dealt : P → Option File
  A : List (P × View) → P × Move

section
variable {P Mem File Coins : Type} [DecidableEq P] (G : Parties P Mem File Coins) (off : Test → Bool)
  (coins : P → Hist → ℕ → Coins) (t : ℕ)

/-- Game L after `t` moves. -/
def Parties.logged : (P → State Mem File) × List (P × View) :=
  plays (fun i => real (G.σ i) off (G.κ i) (coins i)) G.A (fun i => .first (G.dealt i)) t

/-- The plain game under the reduction after `t` moves. -/
def Parties.reduced : (P → State Unit Unit × Plain Mem File) × List (P × View) :=
  plays (fun i => ideal (G.σ i) off (G.κ i) (coins i)) G.A
    (fun i => (.first ((G.dealt i).map fun _ => ()), ⟨(G.dealt i).map fun f => (0, f), ∅, 0, fun _ => none⟩)) t

end

/-- All that the reduction asks of the plain parties in `t` moves. The asks of the newest move stand first, and the claims read
membership alone. -/
def Parties.delivered {P Mem File Coins : Type} [DecidableEq P] (G : Parties P Mem File Coins) (off : Test → Bool)
    (coins : P → Hist → ℕ → Coins) : ℕ → List (P × Ask)
  | 0 => []
  | t + 1 =>
    let r := G.reduced off coins t
    let a := G.A r.2
    (asks (G.σ a.1) off (r.1 a.1).1 (r.1 a.1).2.shown a.2).map (fun x => (a.1, x)) ++ G.delivered off coins t

/-- Each plain process has the count and the task of an entry that a view of its party shows, and it took parts of the requests
of this entry, in their order. -/
def Within {P Mem File : Type} (r : (P → State Unit Unit × Plain Mem File) × List (P × View)) : Prop :=
  ∀ i c ρ, (r.1 i).2.runs c = some ρ → ∃ v, (i, v) ∈ r.2 ∧ ∃ h ∈ v.1.log.entries,
    h.count = c ∧ h.task = ρ.task ∧ ρ.parts <+: h.calls.map Prod.fst

/-- The chance of an event on independent draws from `ν`, one for each cell. -/
def chance {Cell Coins : Type} [MeasurableSpace Coins] (ν : Measure Coins) (E : (Cell → Coins) → Prop) : ENNReal :=
  Measure.infinitePi (fun _ : Cell => ν) {T | E T}

/-- The coins of game L: one cell for each party, value `h'` and place. -/
def table {P Coins : Type} (T : P × Hist × ℕ → Coins) : P → Hist → ℕ → Coins := fun i h n => T (i, h, n)

/-- The coins of the plain game: one tape for each party and count. -/
def tapes {P Coins : Type} (T : P × ℕ × ℕ → Coins) : P → Hist → ℕ → Coins := fun i h n => T (i, h.count, n)

/-- The moves above are those of the games at one party, and `plays` at one party is `play`. -/
def SameClaim : Prop :=
  (∀ (Mem File Coins : Type) (G : Setting Mem File Coins) (off : Test → Bool) (t : ℕ),
    G.logged off t = play (real G.σ off G.κ G.coins) G.A (.first G.dealt) t ∧
    G.reduced off t = play (ideal G.σ off G.κ G.coins) G.A
      (.first (G.dealt.map fun _ => ()), ⟨G.dealt.map fun f => (0, f), ∅, 0, fun _ => none⟩) t) ∧
  ∀ (S : Type) (f : S → Move → S × View) (A : List View → Move) (s₀ : S) (t : ℕ),
    let r := plays (fun _ : Unit => f) (fun vs => ((), A (vs.map Prod.snd))) (fun _ => s₀) t
    (r.1 (), r.2.map Prod.snd) = play f A s₀ t

/-- On tapes a plain step reads of the value `h` only the count. -/
def TapeClaim : Prop :=
  ∀ (P Mem File Coins : Type) (σ : Shape) (κ : Code Mem File Coins) (T : P × ℕ × ℕ → Coins) (i : P) (π : Plain Mem File)
    (x : ℕ) (h h' : Hist), h.count = h'.count → π.move σ κ (tapes T i) (.step (x, h)) = π.move σ κ (tapes T i) (.step (x, h'))

/-- **All parties.** On equal tables the views are equal, plain processes stay within the entries that have shown, and each
delivered part is a call of such an entry, which names the task of the process that gets the part. -/
def ManyClaim : Prop :=
  ∀ (P Mem File Coins : Type) [DecidableEq P] (G : Parties P Mem File Coins) (coins : P → Hist → ℕ → Coins) (t : ℕ),
    let r := G.reduced (fun _ => false) coins t
    (G.logged (fun _ => false) coins t).2 = r.2 ∧ Within r ∧
    ∀ i y, (i, .step y) ∈ G.delivered (fun _ => false) coins t →
      (∃ v, (i, v) ∈ r.2 ∧ ∃ h ∈ v.1.log.entries, y ∈ h.calls) ∧ ∀ ρ, (r.1 i).2.runs y.2.count = some ρ → ρ.task = y.2.task

/-- **Ideal coins.** Each event on the views has one chance in game L on tables and in the plain game on tapes. -/
def CoinsAt (off : Test → Bool) : Prop :=
  ∀ (P Mem File Coins : Type) [DecidableEq P] [Fintype Coins] [MeasurableSpace Coins] [DiscreteMeasurableSpace Coins]
    (ν : Measure Coins) [IsProbabilityMeasure ν] (G : Parties P Mem File Coins) (t : ℕ) (E : List (P × View) → Prop),
    chance ν (fun T => E (G.logged off (table T) t).2) = chance ν fun T => E (G.reduced off (tapes T) t).2

/-- **The win.** The views give a forgery on the message `μ` (`forged`), and a part under a task may hold a message (`holds`). In
game L no entry that ever stood has a part that holds `μ`. In the plain game no such part was delivered, and all processes stay
within the entries that have shown. A start is delivered with its first part, which names the task. -/
def WinAt (off : Test → Bool) : Prop :=
  ∀ (P Mem File Coins : Type) [DecidableEq P] [Fintype Coins] [MeasurableSpace Coins] [DiscreteMeasurableSpace Coins]
    (ν : Measure Coins) [IsProbabilityMeasure ν] (G : Parties P Mem File Coins) (t : ℕ)
    (forged : List (P × View) → ℕ → Prop) (holds : Task → ℕ → ℕ → Prop),
    chance ν (fun T => let vs := (G.logged off (table T) t).2
      ∃ μ, forged vs μ ∧ ∀ v ∈ vs, ∀ h ∈ v.2.1.log.entries, ∀ y ∈ h.calls, ¬ holds h.task y.1 μ) ≤
    chance ν fun T => let r := G.reduced off (tapes T) t
      Within r ∧ ∃ μ, forged r.2 μ ∧ ∀ i y, (i, .step y) ∈ G.delivered off (tapes T) t → ¬ holds y.2.task y.1 μ

/-- Ideal coins, under all rules. -/
def CoinsClaim : Prop := CoinsAt fun _ => false

/-- The win, under all rules. -/
def WinClaim : Prop := WinAt fun _ => false

end Glaze.Lasting.Copies.Coins

end
