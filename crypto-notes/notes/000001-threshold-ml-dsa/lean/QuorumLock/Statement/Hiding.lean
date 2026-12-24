import QuorumLock.Statement.Span
import Common.Oracle
/-! # The quorum lock: hiding

The lock of party `i` on a message `g` with payload `p`, in a slot `s` (one vote of one view), is made as follows. All hashes
also take the slot.

* `α ← H_mult(g)`, `Φ ← Φ₀ + ∑ αₖ Φₖ` and `keyᵢ ← Φ(0, xᵢ)`.
* `saltᵢ ← H_salt(seedᵢ, i, g, p)`, for a secret seed of the party.
* The vote holds the salt, the row `Φ(xᵢ, ·)`, the check `H(g, saltᵢ, i, check, keyᵢ)`, the ciphertext
  `p + H(g, saltᵢ, i, pad, keyᵢ)`, and for each party `j` the tag `H(g, saltᵢ, i, j, Φ(xⱼ, xᵢ))`.

The adversary controls `g ≤ f` of `N ≥ 3f + 1` parties. It knows their rows and columns, calls the hashes, and asks honest
parties to lock messages and payloads of its choice, in any order and in any number of slots. The claim is a simulation.
A simulator makes the votes without the payloads. It learns the payloads for a message only when `D = N - f - g` honest
parties have voted for that message in the slot, which with the `g` corrupt rows is a quorum of `N - f`.

What the model leaves out.
* The polynomials are ideal: uniform given the rows and columns of the corrupt parties. No protocol deals them.
* Corruption is static, for one committee. No state of an honest party leaks, at any time. The columns of `f + 1` parties
  open every lock (`ColumnsOpen` in `Statement.Dealt`).
* The game refuses a second lock by one party in one slot. A party that loses its record of votes is outside the model.
* The hashes are classical random oracles, and the multipliers are exactly uniform. Tags and checks have the length of a
  payload, where the design cuts them short.
* Hiding does not need the salt, which may even be constant here. Salts serve the tags, in the opening.
* Running time is not counted, for the adversary or for the simulator.
* The payloads are arbitrary values. Nothing here says what a signature share under the lock gives once it opens. -/
open Finset
open scoped BigOperators
namespace QuorumLock
open Common

/-- The parameters: the field of the lock, the slots, the parties with their points, the corrupt set, the messages, salts,
seeds and payloads, the number `K` of multipliers and the bound `f` on corrupt parties. -/
structure Params where
  F : Type
  [fieldF : Field F]
  [finF : Fintype F]
  [decF : DecidableEq F]
  Slot : Type
  [finSlot : Fintype Slot]
  [decSlot : DecidableEq Slot]
  Party : Type
  [finParty : Fintype Party]
  [decParty : DecidableEq Party]
  x : Party → F
  x_inj : Function.Injective x
  x_ne : ∀ i, x i ≠ 0
  Corrupt : Finset Party
  Msg : Type
  [finMsg : Fintype Msg]
  [decMsg : DecidableEq Msg]
  Salt : Type
  [finSalt : Fintype Salt]
  [decSalt : DecidableEq Salt]
  [someSalt : Inhabited Salt]
  Seed : Type
  [finSeed : Fintype Seed]
  [decSeed : DecidableEq Seed]
  [someSeed : Inhabited Seed]
  Payload : Type
  [groupPayload : AddCommGroup Payload]
  [finPayload : Fintype Payload]
  [decPayload : DecidableEq Payload]
  K : ℕ
  f : ℕ

attribute [instance] Params.fieldF Params.finF Params.decF Params.finSlot Params.decSlot Params.finParty
  Params.decParty Params.finMsg Params.decMsg Params.finSalt Params.decSalt Params.someSalt Params.finSeed
  Params.decSeed Params.someSeed Params.groupPayload Params.finPayload Params.decPayload

namespace Params
variable (P : Params)
instance : Nonempty P.Payload := ⟨0⟩
/-- The number of parties. -/
def N : ℕ := Fintype.card P.Party
/-- The number of corrupt parties. -/
def g : ℕ := P.Corrupt.card
/-- The number of honest votes that complete a quorum, and of free coefficients in the first variable. -/
def D : ℕ := P.N - P.f - P.g
/-- The number of free coefficients in the second variable. -/
def E : ℕ := P.f - P.g + 1
/-- The sizes that the claims need. -/
def Valid : Prop := 3 * P.f + 1 ≤ P.N ∧ P.g ≤ P.f ∧ 3 ≤ Fintype.card P.F
/-- The honest parties. -/
abbrev Honest := {i : P.Party // i ∉ P.Corrupt}
/-- The polynomial that vanishes at the points of the corrupt parties. -/
def Z (y : P.F) : P.F := ∏ c ∈ P.Corrupt, (y - P.x c)
/-- The free part `φ` of a slot's polynomials: `K + 1` arrays of `D × E` coefficients. -/
abbrev Free := Fin (P.K + 1) → Fin P.D → Fin P.E → P.F
/-- The part `Ψ` of a slot's polynomials that the adversary gives: any `K + 1` functions of two variables. -/
abbrev Known := Fin (P.K + 1) → P.F → P.F → P.F
/-- `Φₖ(a, b) = Ψₖ(a, b) + Z(a) Z(b) φₖ(a, b)`. It agrees with `Ψₖ` on the rows and columns of the corrupt parties. -/
def Phi (ψ : P.Known) (φ : P.Free) (k : Fin (P.K + 1)) (a b : P.F) : P.F :=
  ψ k a b + P.Z a * P.Z b * ∑ l, ∑ τ, φ k l τ * a ^ (l : ℕ) * b ^ (τ : ℕ)
/-- `Φ = Φ₀ + ∑ αₖ Φₖ` for a message with the hash `h = (α₁, …, α_K)`. -/
def combined (ψ : P.Known) (φ : P.Free) (h : Fin P.K → P.F) (a b : P.F) : P.F := ∑ k, mult h k * P.Phi ψ φ k a b
/-- An input of the hash for salts: slot, seed, party, message and payload. -/
abbrev SaltInput := P.Slot × P.Seed × P.Party × P.Msg × P.Payload
/-- The hashed values of a vote: the tag for party `j` (`inl j`), the check (`inr (inl ())`) and the pad (`inr (inr ())`). -/
abbrev Kind := P.Party ⊕ Unit ⊕ Unit
/-- An input of the hash for tags, checks and pads: slot, message, salt, voter, kind and field element. -/
abbrev LockInput := P.Slot × P.Msg × P.Salt × P.Party × P.Kind × P.F
instance decKind : DecidableEq P.Kind := inferInstanceAs (DecidableEq (P.Party ⊕ Unit ⊕ Unit))
instance finKind : Fintype P.Kind := inferInstanceAs (Fintype (P.Party ⊕ Unit ⊕ Unit))
instance decSaltInput : DecidableEq P.SaltInput :=
  inferInstanceAs (DecidableEq (P.Slot × P.Seed × P.Party × P.Msg × P.Payload))
instance finSaltInput : Fintype P.SaltInput :=
  inferInstanceAs (Fintype (P.Slot × P.Seed × P.Party × P.Msg × P.Payload))
instance decLockInput : DecidableEq P.LockInput :=
  inferInstanceAs (DecidableEq (P.Slot × P.Msg × P.Salt × P.Party × P.Kind × P.F))
instance finLockInput : Fintype P.LockInput :=
  inferInstanceAs (Fintype (P.Slot × P.Msg × P.Salt × P.Party × P.Kind × P.F))
/-- One table serves both hashes, on disjoint inputs. A salt is the first part of an entry, and other values the second. -/
abbrev Input := P.SaltInput ⊕ P.LockInput
instance finInput : Fintype P.Input := inferInstanceAs (Fintype (P.SaltInput ⊕ P.LockInput))
instance decInput : DecidableEq P.Input := inferInstanceAs (DecidableEq (P.SaltInput ⊕ P.LockInput))
/-- The field element that party `i` hashes: `Φ(xⱼ, xᵢ)` in the tag for `j`, and its key `Φ(0, xᵢ)` in the check and the pad. -/
def val (ψ : P.Known) (φ : P.Free) (h : Fin P.K → P.F) (i : P.Party) : P.Kind → P.F
  | .inl j => P.combined ψ φ h (P.x j) (P.x i)
  | .inr _ => P.combined ψ φ h 0 (P.x i)
/-- The places where the simulator may draw a value: the salt (`none`) or a hashed value of a party's vote in a slot. -/
abbrev Label := P.Slot × P.Honest × Option P.Kind
instance finLabel : Fintype P.Label := inferInstanceAs (Fintype (P.Slot × P.Honest × Option P.Kind))
instance decLabel : DecidableEq P.Label := inferInstanceAs (DecidableEq (P.Slot × P.Honest × Option P.Kind))
end Params

variable {P : Params}

/-- A vote. Its tags are given on request, at any time after the vote. -/
structure Vote (P : Params) where
  salt : P.Salt
  row : P.F → P.F
  check : P.Payload
  ct : P.Payload

/-- The adversary's queries: the three hashes, the known part of a slot's polynomials, a lock and a tag. -/
inductive Query (P : Params)
  | saltHash (c : P.SaltInput)
  | lockHash (c : P.LockInput)
  | multHash (s : P.Slot) (g : P.Msg)
  | deal (s : P.Slot) (ψ : P.Known)
  | lock (s : P.Slot) (i : P.Honest) (g : P.Msg) (p : P.Payload)
  | tag (s : P.Slot) (i : P.Honest) (j : P.Party)

/-- An answer. Each query fills its own field, and a refused query gets the empty answer. -/
structure Answer (P : Params) where
  salt : P.Salt := default
  out : P.Payload := 0
  mults : Fin P.K → P.F := 0
  vote : Option (Vote P) := none

/-- The calls of the hashes for salts, tags, checks and pads. -/
def Query.isHash : Query P → Bool
  | .saltHash _ | .lockHash _ => true
  | _ => false
/-- The calls of the hash for multipliers: the adversary's own, and one for each lock that it asks for. -/
def Query.isMult : Query P → Bool
  | .multHash .. | .lock .. => true
  | _ => false

/-- The environment that draws hidden values `w` from `μ` at the start, and then answers by the rule `step w` from the state `s₀`. -/
noncomputable def drawThen {W σ I O : Type} (μ : PMF W) (s₀ : σ) (step : W → σ → I → O × σ) : Env I fun _ => O where
  σ := W × σ
  start := μ.map (·, s₀)
  answer x s := .pure ((step s.1 s.2 x).1, s.1, (step s.1 s.2 x).2)

/-! ## The real game -/

/-- The hidden values of the real game: the free parts, the multipliers, the table and the seeds of honest parties. -/
structure World (P : Params) where
  φ : P.Slot → P.Free
  H : P.Slot × P.Msg → Fin P.K → P.F
  T : P.Input → P.Salt × P.Payload
  seed : P.Honest → P.Seed

/-- The state of the real game: the known part of each slot that was dealt, and each lock with its message and payload. -/
structure State (P : Params) where
  ψ : P.Slot → Option P.Known := fun _ => none
  voted : P.Slot → P.Honest → Option (P.Msg × P.Payload) := fun _ _ => none

namespace World
variable (w : World P)
/-- The salt of a vote. -/
def salt (s : P.Slot) (i : P.Honest) (g : P.Msg) (p : P.Payload) : P.Salt := (w.T (.inl (s, w.seed i, i.1, g, p))).1
/-- The tag, check or pad of a vote. -/
def hashed (ψ : P.Known) (s : P.Slot) (i : P.Honest) (g : P.Msg) (p : P.Payload) (k : P.Kind) : P.Payload :=
  (w.T (.inr (s, g, w.salt s i g p, i.1, k, P.val ψ (w.φ s) (w.H (s, g)) i.1 k))).2

/-- One step of the real game. A slot is dealt once, and an honest party locks once in a slot that was dealt. -/
def step (st : State P) : Query P → Answer P × State P
  | .saltHash c => ({ salt := (w.T (.inl c)).1 }, st)
  | .lockHash c => ({ out := (w.T (.inr c)).2 }, st)
  | .multHash s g => ({ mults := w.H (s, g) }, st)
  | .deal s ψ => if st.ψ s = none then ({}, { st with ψ := Function.update st.ψ s (some ψ) }) else ({}, st)
  | .lock s i g p =>
    match st.ψ s, st.voted s i with
    | some ψ, none =>
      ({ vote := some ⟨w.salt s i g p, fun b => P.combined ψ (w.φ s) (w.H (s, g)) (P.x i.1) b,
          w.hashed ψ s i g p (.inr (.inl ())), p + w.hashed ψ s i g p (.inr (.inr ()))⟩ },
        { st with voted := Function.update st.voted s (Function.update (st.voted s) i (some (g, p))) })
    | _, _ => ({}, st)
  | .tag s i j =>
    match st.ψ s, st.voted s i with
    | some ψ, some (g, p) => ({ out := w.hashed ψ s i g p (.inl j) }, st)
    | _, _ => ({}, st)

/-- All hidden values are uniform. -/
noncomputable def draw (P : Params) : PMF (World P) := do
  pure ⟨← unif _, ← unif _, ← unif _, ← unif _⟩
end World

/-- **The real game.** -/
noncomputable def real (P : Params) : Env (Query P) fun _ => Answer P := drawThen (World.draw P) {} World.step

/-! ## The simulator -/

/-- The simulator's coins: free parts and multipliers as in the real game, a table for the inputs that it does not
program, and one value for each label. It has no seeds. -/
structure Coins (P : Params) where
  φ : P.Slot → P.Free
  H : P.Slot × P.Msg → Fin P.K → P.F
  T : P.Input → P.Salt × P.Payload
  e : P.Label → P.Salt × P.Payload

/-- The simulator's inputs. A lock comes with the payloads that leak, in place of its own payload. -/
inductive SimQuery (P : Params)
  | saltHash (c : P.SaltInput)
  | lockHash (c : P.LockInput)
  | multHash (s : P.Slot) (g : P.Msg)
  | deal (s : P.Slot) (ψ : P.Known)
  | lock (s : P.Slot) (i : P.Honest) (g : P.Msg) (leak : P.Honest → Option P.Payload)
  | tag (s : P.Slot) (i : P.Honest) (j : P.Party)

/-- The simulator's state: the known parts; for each vote its message, its salt and the kinds whose values were drawn;
and the payloads that have leaked. -/
structure SimState (P : Params) where
  ψ : P.Slot → Option P.Known := fun _ => none
  voted : P.Slot → P.Honest → Option (P.Msg × P.Salt × (P.Kind → Bool)) := fun _ _ => none
  leaked : P.Slot → P.Honest → Option P.Payload := fun _ _ => none

namespace SimState
variable (st : SimState P)
/-- The messages voted for in a slot. -/
def votes (s : P.Slot) : P.Honest → Option P.Msg := fun i => (st.voted s i).map (·.1)
/-- A lock of party `i` in slot `s` is accepted. -/
def Accepts (s : P.Slot) (i : P.Honest) : Prop := st.ψ s ≠ none ∧ st.voted s i = none
end SimState

section Functionals
variable {F : Type} [Field F] {ι Msg : Type}
/-- The functional that reads the row at `y` for the message `g`. -/
def rowAt {K D : ℕ} (H : Msg → Fin K → F) (g : Msg) (y : F) : Fin (K + 1) → Fin D → F := tensor (mult (H g)) y
/-- The functional `a` lies in the span of those that the votes show. -/
def InSpan {K D : ℕ} (x : ι → F) (vote : ι → Option Msg) (H : Msg → Fin K → F) (a : Fin (K + 1) → Fin D → F) : Prop :=
  a ∈ Submodule.span F {v | ∃ i g, vote i = some g ∧ v = rowAt H g (x i)}
end Functionals

/-- The functional behind a hashed value: the row at `xⱼ` for the tag for `j`, and the row at 0 for the key. -/
def behind (h : Fin P.K → P.F) : P.Kind → Fin (P.K + 1) → Fin P.D → P.F
  | .inl j => tensor (mult h) (P.x j)
  | .inr _ => tensor (mult h) 0

/-- The adversary's view fixes the field element behind a hashed value: it is a tag for a corrupt party, or its functional
lies in the span of the rows shown in the slot. -/
def Determined (H : P.Slot × P.Msg → Fin P.K → P.F) (votes : P.Honest → Option P.Msg) (s : P.Slot) (g : P.Msg)
    (k : P.Kind) : Prop :=
  (∃ j ∈ P.Corrupt, k = .inl j) ∨
    InSpan (fun i : P.Honest => P.x i.1) votes (fun g' => H (s, g')) (behind (P := P) (H (s, g)) k)

namespace Coins
variable (c : Coins P)

open Classical in
/-- **The simulator.** It sends true rows and drawn salts. A value that the view determines at the time of the vote is
hashed as in the real game, and every other value is drawn. Once a drawn value becomes determined, a call at its true
input gets the value that was sent, less the leaked payload for a pad. -/
noncomputable def step (st : SimState P) : SimQuery P → Answer P × SimState P
  | .saltHash q => ({ salt := (c.T (.inl q)).1 }, st)
  | .lockHash q =>
    match q with
    | (s, g, sa, i, k, y) =>
      if h : ∃ (hi : i ∉ P.Corrupt) (ψ : P.Known) (u : P.Kind → Bool), st.ψ s = some ψ ∧
          st.voted s ⟨i, hi⟩ = some (g, sa, u) ∧ u k = true ∧ y = P.val ψ (c.φ s) (c.H (s, g)) i k ∧
          Determined c.H (st.votes s) s g k then
        ({ out := (c.e (s, ⟨i, h.1⟩, some k)).2 -
            (match k with | .inr (.inr ()) => (st.leaked s ⟨i, h.1⟩).getD 0 | _ => 0) }, st)
      else ({ out := (c.T (.inr q)).2 }, st)
  | .multHash s g => ({ mults := c.H (s, g) }, st)
  | .deal s ψ => if st.ψ s = none then ({}, { st with ψ := Function.update st.ψ s (some ψ) }) else ({}, st)
  | .lock s i g leak =>
    match st.ψ s, st.voted s i with
    | some ψ, none =>
      let votes' := Function.update (st.votes s) i (some g)
      let u : P.Kind → Bool := fun k => decide (¬ Determined c.H votes' s g k)
      let sa := (c.e (s, i, none)).1
      let rd : P.Kind → P.Payload := fun k => (c.T (.inr (s, g, sa, i.1, k, P.val ψ (c.φ s) (c.H (s, g)) i.1 k))).2
      ({ vote := some ⟨sa, fun b => P.combined ψ (c.φ s) (c.H (s, g)) (P.x i.1) b,
          if u (.inr (.inl ())) then (c.e (s, i, some (.inr (.inl ())))).2 else rd (.inr (.inl ())),
          if u (.inr (.inr ())) then (c.e (s, i, some (.inr (.inr ())))).2
          else (leak i).getD 0 + rd (.inr (.inr ()))⟩ },
        { st with voted := Function.update st.voted s (Function.update (st.voted s) i (some (g, sa, u))),
                  leaked := Function.update st.leaked s fun j => (leak j).or (st.leaked s j) })
    | _, _ => ({}, st)
  | .tag s i j =>
    match st.ψ s, st.voted s i with
    | some ψ, some (g, sa, u) =>
      ({ out := if u (.inl j) then (c.e (s, i, some (.inl j))).2
          else (c.T (.inr (s, g, sa, i.1, .inl j, P.val ψ (c.φ s) (c.H (s, g)) i.1 (.inl j)))).2 }, st)
    | _, _ => ({}, st)

/-- All coins are uniform. -/
noncomputable def draw (P : Params) : PMF (Coins P) := do
  pure ⟨← unif _, ← unif _, ← unif _, ← unif _⟩
end Coins

/-! ## The ideal game -/

/-- The message and the payload of each lock so far. The ideal game keeps them, and the simulator does not see them. -/
abbrev Payloads (P : Params) := P.Slot → P.Honest → Option (P.Msg × P.Payload)

/-- At least `D` honest parties have voted for `g` among the locks `pv` of a slot. -/
def Full (pv : P.Honest → Option (P.Msg × P.Payload)) (g : P.Msg) : Prop :=
  P.D ≤ (univ.filter fun j => (pv j).map (·.1) = some g).card

open Classical in
/-- What a lock on `g` leaks, where `pv` holds the locks of the slot with this one: the payloads of the voters for `g` if
they complete a quorum, and nothing before. -/
noncomputable def leakOf (pv : P.Honest → Option (P.Msg × P.Payload)) (g : P.Msg) : P.Honest → Option P.Payload := fun j =>
  match pv j with
  | some (g', p) => if g' = g ∧ Full pv g then some p else none
  | none => none

/-- The simulator's input for a query, with the leak `lk` in place of a payload. -/
def Query.toSim (lk : P.Honest → Option P.Payload) : Query P → SimQuery P
  | .saltHash c => .saltHash c
  | .lockHash c => .lockHash c
  | .multHash s g => .multHash s g
  | .deal s ψ => .deal s ψ
  | .lock s i g _ => .lock s i g lk
  | .tag s i j => .tag s i j

open Classical in
/-- One step of the ideal game. It records the payload of an accepted lock and hands the leak to the simulator. -/
noncomputable def idealStep (c : Coins P) (st : Payloads P × SimState P) :
    Query P → Answer P × (Payloads P × SimState P)
  | .lock s i g p =>
    if st.2.Accepts s i then
      let pv := Function.update (st.1 s) i (some (g, p))
      ((c.step st.2 (.lock s i g (leakOf pv g))).1,
        (Function.update st.1 s pv, (c.step st.2 (.lock s i g (leakOf pv g))).2))
    else ({}, st)
  | q => ((c.step st.2 (q.toSim fun _ => none)).1, (st.1, (c.step st.2 (q.toSim fun _ => none)).2))

/-- **The ideal game.** -/
noncomputable def ideal (P : Params) : Env (Query P) fun _ => Answer P :=
  drawThen (Coins.draw P) (fun _ _ => none, {}) idealStep

/-! ## Claims -/

/-- The loss for `Qh` calls of the hashes and `Qm` calls for multipliers: a guess of a field element, a guess of a seed, and
a relation among the messages called. It has no factor for slots or parties. -/
noncomputable def loss (P : Params) (Qh Qm : ℕ) : ℝ :=
  Qh / Fintype.card P.F + Qh / Fintype.card P.Seed + spanSum (Fintype.card P.F) P.K P.N P.f P.g Qm

/-- **Hiding.** No adversary tells the real game from the ideal one, up to the loss. -/
def Hiding : Prop :=
  ∀ (P : Params) (A : Prog (Query P) (fun _ => Answer P) Prop) (Qh Qm : ℕ), P.Valid →
    A.Calls Query.isHash Qh → A.Calls Query.isMult Qm → |(real P).Pr A - (ideal P).Pr A| ≤ loss P Qh Qm

/-- **Hiding with one count.** For seeds of 32 bytes and one bound `Q < |F|` on all hash calls and lock requests together, the
gap is at most `Q / (|F| - Q) + Q / 2^255` plus the sum for relations. This form is weaker than `Hiding`. -/
def HidingOneCount : Prop :=
  ∀ (P : Params) (A : Prog (Query P) (fun _ => Answer P) Prop) (Q : ℕ), P.Valid → Fintype.card P.Seed = 2 ^ 256 →
    Q < Fintype.card P.F → A.Calls (fun x => x.isHash || x.isMult) Q →
    |(real P).Pr A - (ideal P).Pr A| ≤
      Q / (Fintype.card P.F - Q) + Q / 2 ^ 255 + spanSum (Fintype.card P.F) P.K P.N P.f P.g Q

/-- **The loss at the design's sizes.** With five multipliers, a field of `q^9` elements, seeds of 32 bytes and at most 200
parties, the loss for `Q ≤ 2^192` calls of each kind is at most `Q / 2^206`. -/
def LossAtField : Prop :=
  ∀ (P : Params) (Q : ℕ), P.Valid → Fintype.card P.F = q ^ 9 → P.K = 5 → Fintype.card P.Seed = 2 ^ 256 → P.N ≤ 200 →
    Q ≤ 2 ^ 192 → loss P Q Q ≤ Q / 2 ^ 206

/-- The requests to lock the message `g` in the slot `s`. -/
def Query.isLock (s : P.Slot) (g : P.Msg) : Query P → Bool
  | .lock s' _ g' _ => s' = s ∧ g' = g
  | _ => false
/-- The query with the payload of a lock replaced by the rule `π`. -/
def Query.swap (π : P.Slot → P.Honest → P.Msg → P.Payload → P.Payload) : Query P → Query P
  | .lock s i g p => .lock s i g (π s i g p)
  | x => x
/-- The real game in which honest parties lock the payloads that `π` gives, in place of those that the adversary asked for. -/
noncomputable def swapped (P : Params) (π : P.Slot → P.Honest → P.Msg → P.Payload → P.Payload) :
    Env (Query P) fun _ => Answer P :=
  drawThen (World.draw P) {} fun w st x => w.step st (x.swap π)

open Classical in
/-- One step of the guarded game. Honest parties lock the payloads that `π` gives if `b` is true, and those that were asked
for if not. The game logs the requests, and refuses a lock that would complete a quorum for a message on which `π`
changes a logged payload, since a change must show once its message opens. -/
noncomputable def guardedStep (π : P.Slot → P.Honest → P.Msg → P.Payload → P.Payload) (b : Bool) (w : World P)
    (st : Payloads P × State P) : Query P → Answer P × (Payloads P × State P)
  | .lock s i g p =>
    let pv := Function.update (st.1 s) i (some (g, p))
    if Full pv g ∧ ∃ j p', pv j = some (g, p') ∧ π s j g p' ≠ p' then ({}, st) else
      let r := w.step st.2 (.lock s i g (if b then π s i g p else p))
      (r.1, if r.1.vote.isSome then Function.update st.1 s pv else st.1, r.2)
  | x => ((w.step st.2 x).1, st.1, (w.step st.2 x).2)
/-- The guarded game. -/
noncomputable def guarded (P : Params) (π : P.Slot → P.Honest → P.Msg → P.Payload → P.Payload) (b : Bool) :
    Env (Query P) fun _ => Answer P :=
  drawThen (World.draw P) (fun _ _ => none, {}) (guardedStep π b)

/-- **Payloads below a quorum stay hidden.** This form names no simulator. The adversary splits the votes as it likes, reads
them, and may then complete a quorum for any message whose payloads were not changed. It does not notice whether the
other payloads were changed, up to twice the loss. The rule `π` is fixed before the game, and `Hiding` covers a change that
is chosen during the run. -/
def PayloadsHidden : Prop :=
  ∀ (P : Params) (A : Prog (Query P) (fun _ => Answer P) Prop)
    (π : P.Slot → P.Honest → P.Msg → P.Payload → P.Payload) (Qh Qm : ℕ), P.Valid →
    A.Calls Query.isHash Qh → A.Calls Query.isMult Qm →
    |(guarded P π false).Pr A - (guarded P π true).Pr A| ≤ 2 * loss P Qh Qm

/-- **The same with no guard**, for an adversary that needs none: on every path, each message on which `π` changes a payload
gets fewer than `D` lock requests in its slot. -/
def PayloadsHiddenByCount : Prop :=
  ∀ (P : Params) (A : Prog (Query P) (fun _ => Answer P) Prop)
    (π : P.Slot → P.Honest → P.Msg → P.Payload → P.Payload) (Qh Qm : ℕ), P.Valid →
    A.Calls Query.isHash Qh → A.Calls Query.isMult Qm →
    (∀ s g, (∀ i p, π s i g p = p) ∨ A.Calls (Query.isLock s g) (P.D - 1)) →
    |(real P).Pr A - (swapped P π).Pr A| ≤ 2 * loss P Qh Qm

end QuorumLock
