import Adaptive.Statement.Views

/-!
# Zero-sum masks show a sum and nothing else

Each label `ℓ` names a set `S ℓ` of parties. A party of the set may send one value under the
label, hidden by the sum of its masks with the other parties of the set. A corruption shows all
masks of the party. The simulator below sees a value only through the sum over the honest parties
when the label closes, and when its sender is corrupted.

The claims ask that each set keeps an honest party. This holds when each set has more parties
than can be corrupted, and a label with an empty set must be left out of the type of labels. All
labels use one group.
-/

namespace Adaptive.ZeroSum

open Finset

variable {N : ℕ} {L Γ : Type} [DecidableEq L] [AddCommGroup Γ]

/-- Party `i` sends the value `v` under the label `ℓ`, or party `i` is corrupted. -/
inductive Act (N : ℕ) (L Γ : Type)
  | send (i : Fin N) (ℓ : L) (v : Γ)
  | corrupt (i : Fin N)

/-- A refused act shows nothing, a send shows a masked value, a corruption shows masks. -/
inductive Out (N : ℕ) (L Γ : Type)
  | nothing
  | message (m : Γ)
  | masks (e : L → Fin N → Γ × Γ)

/-- One uniform mask for each label and ordered pair of parties. -/
abbrev Tape (N : ℕ) (L Γ : Type) := L → Fin N → Fin N → Γ

/-- The pad of party `i` under `ℓ`. The pads of the parties of `S ℓ` sum to zero. -/
def pad (S : L → Finset (Fin N)) (t : Tape N L Γ) (ℓ : L) (i : Fin N) : Γ :=
  ∑ j ∈ S ℓ, (t ℓ i j - t ℓ j i)

/-- All masks that party `i` holds. -/
def masksOf (t : Tape N L Γ) (i : Fin N) : L → Fin N → Γ × Γ :=
  fun ℓ j => (t ℓ i j, t ℓ j i)

/-- Who is corrupt, and who has sent what. -/
structure Book (N : ℕ) (L Γ : Type) where
  corrupt : Finset (Fin N)
  sent : L → Fin N → Option Γ

/-- A send is allowed to an honest party of the set, once for each label. -/
def Book.MaySend (S : L → Finset (Fin N)) (b : Book N L Γ) (i : Fin N) (ℓ : L) : Prop :=
  i ∉ b.corrupt ∧ i ∈ S ℓ ∧ (b.sent ℓ i).isSome = false

instance (S : L → Finset (Fin N)) (b : Book N L Γ) (i : Fin N) (ℓ : L) :
    Decidable (b.MaySend S i ℓ) := by unfold Book.MaySend; infer_instance

/-- The book after one more act. -/
def Book.step (S : L → Finset (Fin N)) (b : Book N L Γ) : Act N L Γ → Book N L Γ
  | .send i ℓ v =>
    if b.MaySend S i ℓ then
      ⟨b.corrupt, fun ℓ' j => if ℓ' = ℓ ∧ j = i then some v else b.sent ℓ' j⟩
    else b
  | .corrupt i => ⟨insert i b.corrupt, b.sent⟩

/-- The book after a list of acts. -/
def book (S : L → Finset (Fin N)) : List (Act N L Γ) → Book N L Γ
  | [] => ⟨∅, fun _ _ => none⟩
  | a :: as => (book S as).step S a

/-- The label is closed: each honest party of its set has sent. -/
def Book.Closed (S : L → Finset (Fin N)) (b : Book N L Γ) (ℓ : L) : Prop :=
  ∀ j ∈ S ℓ \ b.corrupt, (b.sent ℓ j).isSome = true

instance (S : L → Finset (Fin N)) (b : Book N L Γ) (ℓ : L) : Decidable (b.Closed S ℓ) := by
  unfold Book.Closed; infer_instance

/-- The sum of the recorded values over the honest parties of the set. -/
def Book.total (S : L → Finset (Fin N)) (b : Book N L Γ) (ℓ : L) : Γ :=
  ∑ j ∈ S ℓ \ b.corrupt, (b.sent ℓ j).getD 0

/-- The real system. Party `i` adds the offset `extra ℓ i` to its value; in the protocol itself all
offsets are zero. -/
def real (S : L → Finset (Fin N)) (extra : L → Fin N → Γ) :
    System (Act N L Γ) (Out N L Γ) (Tape N L Γ)
  | as, .send i ℓ v, t =>
    if (book S as).MaySend S i ℓ then .message (v + extra ℓ i + pad S t ℓ i) else .nothing
  | as, .corrupt i, t => if i ∈ (book S as).corrupt then .nothing else .masks (masksOf t i)

/-- What the simulator is told: who acts, the sum of a label that closes now, and the values of
a party that is corrupted. -/
inductive Leak (N : ℕ) (L Γ : Type)
  | nothing
  | send (i : Fin N) (ℓ : L) (sum : Option Γ)
  | corrupt (i : Fin N) (sums : L → Option Γ) (values : L → Option Γ)

/-- The ideal functionality. It adds `δ ℓ` to the sum that it reports when `ℓ` closes, and takes
no party as an argument. A label closes by the last send, or by the corruption of the last
honest party that has not sent. -/
def leak (S : L → Finset (Fin N)) (δ : L → Γ) (as : List (Act N L Γ)) :
    Act N L Γ → Leak N L Γ
  | .send i ℓ v =>
    let b := book S as
    let b' := b.step S (.send i ℓ v)
    if b.MaySend S i ℓ then
      .send i ℓ (if b'.Closed S ℓ then some (b'.total S ℓ + δ ℓ) else none)
    else .nothing
  | .corrupt i =>
    let b := book S as
    let b' := b.step S (.corrupt i)
    if i ∈ b.corrupt then .nothing
    else .corrupt i
      (fun ℓ => if b.MaySend S i ℓ ∧ b'.Closed S ℓ then some (b'.total S ℓ + δ ℓ) else none)
      (fun ℓ => b.sent ℓ i)

/-- All leaks of a list of acts. -/
def leaks (S : L → Finset (Fin N)) (δ : L → Γ) : List (Act N L Γ) → List (Leak N L Γ)
  | [] => []
  | a :: as => leak S δ as a :: leaks S δ as

/-- The simulator's state: a book of the values that explain its messages for now, and the
changes that it has made to masks that were not yet shown. -/
structure Sim (N : ℕ) (L Γ : Type) where
  book : Book N L Γ
  moved : Tape N L Γ

/-- The amount that a corruption moves to another party under one label. -/
def Sim.amount (S : L → Finset (Fin N)) (s : Sim N L Γ) (i : Fin N) (ℓ : L) :
    Option Γ → Option Γ → Γ
  | _, some v => (s.book.sent ℓ i).getD 0 - v
  | some σ, none => σ - s.book.total S ℓ
  | none, none => 0

/-- One step of the simulator. A send that does not close its label is explained by zero, and the
closing send by what is missing to the sum. At a corruption the difference to the true value, or
to the sum, is moved along one mask to the least honest party of the set. -/
def Sim.step (S : L → Finset (Fin N)) (s : Sim N L Γ) : Leak N L Γ → Sim N L Γ
  | .nothing => s
  | .send i ℓ sum =>
    let x := match sum with
      | some σ => σ - s.book.total S ℓ
      | none => 0
    ⟨⟨s.book.corrupt, fun ℓ' j => if ℓ' = ℓ ∧ j = i then some x else s.book.sent ℓ' j⟩, s.moved⟩
  | .corrupt i sums values =>
    let next : L → WithTop (Fin N) := fun ℓ => (S ℓ \ insert i s.book.corrupt).min
    let a : L → Γ := fun ℓ => s.amount S i ℓ (sums ℓ) (values ℓ)
    ⟨⟨insert i s.book.corrupt, fun ℓ j =>
        if j = i then values ℓ
        else if next ℓ = j then (s.book.sent ℓ j).map (· + a ℓ) else s.book.sent ℓ j⟩,
      fun ℓ j k => s.moved ℓ j k + if j = i ∧ next ℓ = k then a ℓ else 0⟩

/-- The simulator's state after a list of leaks. -/
def simState (S : L → Finset (Fin N)) : List (Leak N L Γ) → Sim N L Γ
  | [] => ⟨⟨∅, fun _ _ => none⟩, 0⟩
  | l :: ls => (simState S ls).step S l

/-- The simulator: a system whose acts are leaks. -/
def simulator (S : L → Finset (Fin N)) : System (Leak N L Γ) (Out N L Γ) (Tape N L Γ)
  | _, .nothing, _ => .nothing
  | ls, .send i ℓ sum, t =>
    let s := (simState S ls).step S (.send i ℓ sum)
    .message ((s.book.sent ℓ i).getD 0 + pad S (t + s.moved) ℓ i)
  | ls, .corrupt i sums values, t =>
    .masks (masksOf (t + ((simState S ls).step S (.corrupt i sums values)).moved) i)

/-- The ideal system: the simulator behind the functionality. -/
def ideal (S : L → Finset (Fin N)) (δ : L → Γ) : System (Act N L Γ) (Out N L Γ) (Tape N L Γ) :=
  fun as a t => simulator S (leaks S δ as) (leak S δ as a) t

/-- The corrupt set at the end of a view. -/
def corruptIn (S : L → Finset (Fin N)) (v : List (Act N L Γ × Out N L Γ)) : Finset (Fin N) :=
  (book S (v.map Prod.fst)).corrupt

/-- **Zero sums.** An event that leaves an honest party in each set has the same chance in the
real system and with the simulator, for each environment. -/
def Claim : Prop :=
  ∀ (N : ℕ) (L Γ : Type) [Fintype L] [DecidableEq L] [AddCommGroup Γ] [Fintype Γ]
    (S : L → Finset (Fin N)) (env : Env (Act N L Γ) (Out N L Γ)) (n : ℕ)
    (W : List (Act N L Γ × Out N L Γ) → Prop),
    (∀ v, W v → ∀ ℓ, ∃ j ∈ S ℓ, j ∉ corruptIn S v) →
    chance (real S 0) env n W = chance (ideal S 0) env n W

/-- **The offset may sit anywhere.** Let `h` lie in the set of each label whose offset is not zero. On events in which `h` stays honest, the system in which `h`
adds `δ ℓ` to its value equals the ideal system that adds `δ ℓ` to the reported sum, which does
not depend on `h`. Here the offsets are fixed before the run. -/
def OffsetClaim : Prop :=
  ∀ (N : ℕ) (L Γ : Type) [Fintype L] [DecidableEq L] [AddCommGroup Γ] [Fintype Γ]
    (S : L → Finset (Fin N)) (δ : L → Γ) (h : Fin N)
    (env : Env (Act N L Γ) (Out N L Γ)) (n : ℕ) (W : List (Act N L Γ × Out N L Γ) → Prop),
    (∀ ℓ, δ ℓ ≠ 0 → h ∈ S ℓ) →
    (∀ v, W v → h ∉ corruptIn S v ∧ ∀ ℓ, ∃ j ∈ S ℓ, j ∉ corruptIn S v) →
    chance (real S fun ℓ i => if i = h then δ ℓ else 0) env n W = chance (ideal S δ) env n W

/-- An act together with the offsets that the environment proposes at this time. -/
abbrev Late (N : ℕ) (L Γ : Type) := Act N L Γ × (L → Γ)

/-- The real system in which `h` adds the offset that is proposed when it sends. -/
def realLate (S : L → Finset (Fin N)) (h : Fin N) :
    System (Late N L Γ) (Out N L Γ) (Tape N L Γ) :=
  fun as a t => real S (fun ℓ i => if i = h then a.2 ℓ else 0) (as.map Prod.fst) a.1 t

/-- The leaks when the functionality adds the offset that is proposed when a label closes. -/
def leaksLate (S : L → Finset (Fin N)) : List (Late N L Γ) → List (Leak N L Γ)
  | [] => []
  | a :: as => leak S a.2 (as.map Prod.fst) a.1 :: leaksLate S as

/-- The ideal system with offsets that are chosen during the run. -/
def idealLate (S : L → Finset (Fin N)) : System (Late N L Γ) (Out N L Γ) (Tape N L Γ) :=
  fun as a t => simulator S (leaksLate S as) (leak S a.2 (as.map Prod.fst) a.1) t

/-- From the first send under a label on, the offset proposed for it is `δ ℓ`. -/
def Settled (S : L → Finset (Fin N)) (δ : L → Γ) : List (Late N L Γ) → Prop
  | [] => True
  | a :: as =>
    (∀ ℓ i, ((book S (a.1 :: as.map Prod.fst)).sent ℓ i).isSome = true → a.2 ℓ = δ ℓ) ∧
      Settled S δ as

/-- **Offsets that depend on the run.** The environment chooses the offset of a label after all
that it has seen, and keeps it from the first send under that label on. On events in which `h`
stays honest and lies in the set of each label whose offset is not zero, the two systems still agree. -/
def LateOffsetClaim : Prop :=
  ∀ (N : ℕ) (L Γ : Type) [Fintype L] [DecidableEq L] [AddCommGroup Γ] [Fintype Γ]
    (S : L → Finset (Fin N)) (h : Fin N) (env : Env (Late N L Γ) (Out N L Γ)) (n : ℕ)
    (W : List (Late N L Γ × Out N L Γ) → Prop),
    (∀ v, W v →
      (∃ δ : L → Γ, (∀ ℓ, δ ℓ ≠ 0 → h ∈ S ℓ) ∧ Settled S δ (v.map Prod.fst)) ∧
      h ∉ (book S ((v.map Prod.fst).map Prod.fst)).corrupt ∧
      ∀ ℓ, ∃ j ∈ S ℓ, j ∉ (book S ((v.map Prod.fst).map Prod.fst)).corrupt) →
    chance (realLate S h) env n W = chance (idealLate S) env n W

end Adaptive.ZeroSum
