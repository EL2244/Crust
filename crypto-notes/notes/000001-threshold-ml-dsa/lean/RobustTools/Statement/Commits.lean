import RobustTools.Statement.Keys
import Common.Tools.Law
/-! # Tools for robust signers on seeds: commit and reveal

In a *tally* each sender has an *entry*, with an element for each ring in use. It commits to its entry under a salt, takes a *root*
over all commitments, reveals, takes the list of all entries, and passes if the list gives the root and sums to zero. This file holds
these steps over a random oracle, and part (a) of Lemma T for entries that are drawn as part (b) describes them. `Statement.Tallies`
joins the steps to entries from seeds.

A *key* here is no secret. It stands for the name of a tally with its digest. A root call holds the commitments by sender. In proofs/exact-robust.md it lists them in order,
and the name fixes the senders. Calls and lists are typed, so no message is malformed. Two further acts serve batches that fail:
`free` stands for the first opening of a batch, and `give` for the claim of a word by a party that has left the tally.

**Departures from that file.** A party takes its root and reveals in one act, so the root may be chosen as late as the reveal, and *may
pass* reads this time. After an opening *may pass* still asks that all honest senders had committed, which the proof of Lemma B uses.
Salts are uniform, where that file takes them from a PRF under a key of the party. The coordinator has no act. Its test is that of an
honest sender on the same list (`SameVerdict`), so a caller may take a list for an honest sender in its place, as in an audit. -/
noncomputable section
namespace RobustTools
open Finset Function Classical Common
open scoped ENNReal

/-- Keys, labels of blinds, rings with their groups of values, salts and digests. Each group has `least` or more elements. -/
structure Committing (H : Type) where
  (Key Blind Rg Salt Dg : Type)
  V : Rg → Type
  [keys : Fintype Key] [rings : Fintype Rg] [group : ∀ c, AddCommGroup (V c)] [fin : ∀ c, Fintype (V c)]
  [salt : Fintype Salt] [salt' : Nonempty Salt] [dg : Fintype Dg] [dg' : Nonempty Dg]
  corrupt : Finset H
  least : ℕ
  large : ∀ c, least ≤ Fintype.card (V c)

attribute [instance] Committing.keys Committing.rings Committing.group Committing.fin Committing.salt Committing.salt'
  Committing.dg Committing.dg'

/-- A uniform `u` gives a uniform element of the subgroup `I`: `u` less the chosen member of its class. -/
def pick {V : Type} [AddCommGroup V] (I : AddSubgroup V) (u : V) : V := u - (QuotientAddGroup.mk u : V ⧸ I).out

namespace Committing
variable {H : Type} [Fintype H] (S : Committing H)
/-- An element for each ring. -/
abbrev Entry := (c : S.Rg) → S.V c
/-- The calls of the hash. -/
inductive Hash | commit (κ : S.Key) (j : H) (m : S.Entry) (s : S.Salt) | root (κ : S.Key) (h : H → Option S.Dg)
/-- A program that calls the hash. -/
abbrev Code := Prog S.Hash fun _ => S.Dg
/-- The senders, the rings in use and the label of the blinds. -/
structure Frame where (P : Finset H) (rings : Finset S.Rg) (blind : S.Blind)
/-- The memory of one sender: its frame, entry and salt, the root that it took, whether it has taken a list or left, and, for the
game only, whether all honest senders had committed when it took its root. -/
structure Seat where (frame : S.Frame) (m : S.Entry) (salt : S.Salt) (root : Option S.Dg) (listed gone full : Prop)
/-- All seats, the keys whose honest sum the last commit fixed in each ring in use, and the labels that are open. -/
structure State where (seat : S.Key → H → Option S.Seat) (tight : S.Key → Prop) (freed : S.Blind → Prop)
def State.start : S.State := ⟨fun _ _ => none, fun _ => False, fun _ => False⟩
variable {S}

namespace State
variable (s : S.State) (κ : S.Key)
def put (j : H) (x : S.Seat) : S.State := { s with seat := update s.seat κ (update (s.seat κ) j (some x)) }
/-- All honest members of `P` but `j` have committed. -/
def Others (P : Finset H) (j : H) : Prop := ∀ l ∈ (P \ S.corrupt).erase j, s.seat κ l ≠ none
/-- The sum of the entries of the honest members of `P` but `j`. -/
def total (P : Finset H) (j : H) : S.Entry := ∑ l ∈ (P \ S.corrupt).erase j, ((s.seat κ l).map (·.m)).getD 0
/-- `j` is an honest sender that has not committed, and some ring is in use. -/
def Open (j : H) (a : S.Frame) : Prop := j ∈ a.P \ S.corrupt ∧ s.seat κ j = none ∧ a.rings.Nonempty
/-- A seat under this key has another frame. -/
def Split (a : S.Frame) : Prop := ∃ l x, s.seat κ l = some x ∧ x.frame ≠ a
/-- *May pass:* all honest senders had committed when the party took its root, and, before an opening, the honest sum is fixed and all
honest senders have revealed. -/
def May (x : S.Seat) : Prop := x.full ∧ (s.freed x.frame.blind ∨
  (s.tight κ ∧ ∀ l ∈ x.frame.P \ S.corrupt, ∃ y, s.seat κ l = some y ∧ y.root ≠ none))

/-- *Commit* to the entry `m`, under a fresh salt. -/
def commitTo (j : H) (a : S.Frame) (m : S.Entry) : S.Code (Option S.Dg × S.State) := do
  let salt ← sample (unif S.Salt)
  let h : S.Dg ← call (Hash.commit κ j m salt)
  pure (some h, s.put κ j ⟨a, m, salt, none, False, False, False⟩)
/-- *Reveal,* in the act of taking the one root. -/
def reveal (j : H) (ρ : S.Dg) : Option (S.Entry × S.Salt) × S.State :=
  match s.seat κ j with
  | some x => if x.root = none ∧ ¬ x.gone then
      (some (x.m, x.salt), s.put κ j { x with root := some ρ, full := s.Others κ x.frame.P j }) else (none, s)
  | none => (none, s)
end State
/-- The commitments of the entries `E` of the listed senders. -/
def leaves (κ : S.Key) (E : H → S.Entry × S.Salt) : List H → S.Code (H → Option S.Dg)
  | [] => pure fun _ => none
  | l :: ls => do
    let h : S.Dg ← call (Hash.commit κ l (E l).1 (E l).2)
    pure (update (← leaves κ E ls) l (some h))
/-- The list gives the root `ρ`, and its sum is zero in each ring in use. -/
def fits (κ : S.Key) (a : S.Frame) (ρ : S.Dg) (E : H → S.Entry × S.Salt) : S.Code Prop := do
  let ρ' : S.Dg ← call (Hash.root κ (← leaves κ E a.P.toList))
  pure (ρ' = ρ ∧ ∀ c ∈ a.rings, ∑ l ∈ a.P, (E l).1 c = 0)
namespace State
variable (s : S.State) (κ : S.Key)
/-- The test of the one list, with the own entry in place. If `strict` holds, a party that may not pass fails. -/
def test (strict : Prop) (j : H) (E : H → S.Entry × S.Salt) : S.Code (Option Prop × S.State) :=
  match s.seat κ j with
  | some x => match x.root with
    | some ρ => if ¬ x.listed ∧ ¬ x.gone then
        (fun ok => (some (ok ∧ (strict → s.May κ x)), s.put κ j { x with listed := True })) <$>
          fits κ x.frame ρ (update E j (x.m, x.salt))
      else pure (none, s)
    | none => pure (none, s)
  | none => pure (none, s)
/-- After an opening a sender leaves the tally and shows its entry, without the salt. -/
def give (j : H) : Option S.Entry × S.State :=
  match s.seat κ j with
  | some x => if s.freed x.frame.blind then (some x.m, s.put κ j { x with gone := True }) else (none, s)
  | none => (none, s)
/-- The honest sum under a key with the label `b`, once all honest senders have committed. -/
def sum (b : S.Blind) : Option S.Entry :=
  if ∃ j x, s.seat κ j = some x ∧ x.frame.blind = b ∧ s.Others κ x.frame.P j then some (∑ l, ((s.seat κ l).map (·.m)).getD 0) else none
end State

/-! ## Drawn entries -/

variable (S) in
/-- What the last honest commit makes of the honest sum in a ring: nothing, or a value `t` plus a uniform element of a subgroup. -/
abbrev Goal := (c : S.Rg) → Option (S.V c × AddSubgroup (S.V c))
/-- Each subgroup is zero or large. -/
def Goal.Ok (y : S.Goal) : Prop := ∀ c t I, y c = some (t, I) → I = ⊥ ∨ S.least ≤ Nat.card I
/-- The sum is fixed in each ring in use. -/
def Goal.Tight (y : S.Goal) (rings : Finset S.Rg) : Prop := ∀ c ∈ rings, ∃ t, y c = some (t, ⊥)
/-- The entry from uniform values `u`, for a sender that may be the last one and the sum `m` of the other honest entries. -/
def Goal.entry (y : S.Goal) (rings : Finset S.Rg) (last : Prop) (m u : S.Entry) : S.Entry := fun c =>
  if c ∈ rings then (if last then (y c).elim (u c) fun z => z.1 - m c + pick z.2 (u c) else u c) else 0
/-- A commit to a drawn entry. -/
def State.draw (s : S.State) (κ : S.Key) (j : H) (a : S.Frame) (y : S.Goal) : S.Code (Option S.Dg × S.State) := do
  let u ← sample (unif S.Entry)
  State.commitTo { s with tight := update s.tight κ (s.Others κ a.P j ∧ y.Tight a.rings) } κ j a
    (y.entry a.rings (s.Others κ a.P j) (s.total κ a.P j) u)

variable (S) in
/-- The acts of a caller, where a commit holds data of the type `D`. -/
inductive Act (D : Type)
  | hash (z : S.Hash)
  | commit (κ : S.Key) (j : H) (a : S.Frame) (d : D)
  | root (κ : S.Key) (j : H) (ρ : S.Dg)
  | list (κ : S.Key) (j : H) (E : H → S.Entry × S.Salt)
  | free (b : S.Blind)
  | give (κ : S.Key) (j : H)
/-- The answers, where an opening shows a value of the type `O`. Nothing stands for a refusal. -/
@[reducible] def Act.Ans {D : Type} (O : Type) : S.Act D → Type
  | .hash _ => S.Dg
  | .commit .. => Option S.Dg
  | .root .. => Option (S.Entry × S.Salt)
  | .list .. => Option Prop
  | .free _ => O
  | .give .. => Option S.Entry
/-- The steps on drawn entries. A commit under another frame than the earlier ones is refused. An opening shows the honest sums. -/
def steps (strict : Prop) : (x : S.Act S.Goal) → S.State → S.Code (x.Ans (S.Key → Option S.Entry) × S.State)
  | .hash z, s => (·, s) <$> call z
  | .commit κ j a y, s => if s.Open κ j a ∧ ¬ s.Split κ a ∧ y.Ok then s.draw κ j a y else pure (none, s)
  | .root κ j ρ, s => pure (s.reveal κ j ρ)
  | .list κ j E, s => s.test κ strict j E
  | .free b, s => pure (fun κ => s.sum κ b, { s with freed := update s.freed b True })
  | .give κ j, s => pure (s.give κ j)
variable (S) in
/-- The hash as a random oracle. -/
def oracle : Env S.Hash fun _ => S.Dg := Env.random fun _ => unif S.Dg

/-- The caller's own calls of the hash on commitments and on roots, and its commits, roots and lists. -/
structure Counts where (leaves tops commits roots lists : ℕ)
/-- The caller keeps to the counts. -/
def Counts.Bound (n : Counts) {D O α : Type} (A : Prog (S.Act D) (Act.Ans O) α) : Prop :=
  A.Calls (fun | .hash (.commit ..) => true | _ => false) n.leaves ∧ A.Calls (fun | .hash (.root ..) => true | _ => false) n.tops ∧
  A.Calls (fun | .commit .. => true | _ => false) n.commits ∧ A.Calls (fun | .root .. => true | _ => false) n.roots ∧
  A.Calls (fun | .list .. => true | _ => false) n.lists
variable (S)
/-- The calls that may hold the salt of another party. -/
def tries (_ : Committing H) (n : Counts) : ℕ := n.leaves + Fintype.card H * n.lists
/-- `Q_h` for these calls: all calls, the digests in calls on roots, and the roots that are taken. -/
def all (n : Counts) : ℕ := S.tries n + n.commits + (Fintype.card H + 1) * (n.tops + n.lists) + n.roots
/-- `1/k` for each root, one over the number of salts for each call, and collisions or digests that are named before they are given. -/
def bound (n : Counts) : ℝ≥0∞ := n.roots / S.least + S.tries n / Fintype.card S.Salt + S.all n ^ 2 / Fintype.card S.Dg
end Committing

/-- **Commit and reveal** (Lemma T (a), on drawn entries). For each caller with counted calls, the steps and the steps in which a party
that may not pass fails lie within `bound`. -/
def Commits : Prop := ∀ (H : Type) [Fintype H] (S : Committing H) (α : Type)
    (A : Prog (S.Act S.Goal) (Committing.Act.Ans (S.Key → Option S.Entry)) α) (n : Committing.Counts), n.Bound A →
  ∀ F : α → ℝ≥0∞, (∀ a, F a ≤ 1) →
    mean (S.oracle.law (A.serve (Committing.steps False) (.start S))) (fun r => F r.1) ≤
      mean (S.oracle.law (A.serve (Committing.steps True) (.start S))) (fun r => F r.1) + S.bound n

/-- **True lists pass** (Lemma T (c), for each function in place of the hash). Let the root be formed from the commitments of the entries
`E`, and let these sum to zero in each ring in use. Then the list `E` fits. -/
def TrueLists : Prop := ∀ (H : Type) [Fintype H] (S : Committing H) (h : S.Hash → S.Dg) (κ : S.Key) (a : S.Frame)
    (E : H → S.Entry × S.Salt), (∀ c ∈ a.rings, ∑ l ∈ a.P, (E l).1 c = 0) →
  fixed h (Committing.fits κ a (h (.root κ fun l => if l ∈ a.P then some (h (.commit κ l (E l).1 (E l).2)) else none)) E) = .pure True

/-- **Party and coordinator read one verdict.** On a list that holds its own entry, the test of a party is the test of the list. -/
def SameVerdict : Prop := ∀ (H : Type) [Fintype H] (S : Committing H) (s : S.State) (κ : S.Key) (j : H) (x : S.Seat) (ρ : S.Dg)
    (E : H → S.Entry × S.Salt), s.seat κ j = some x → x.root = some ρ → ¬ x.listed → ¬ x.gone → E j = (x.m, x.salt) →
  (·.1 = some True) <$> s.test κ False j E = Committing.fits κ x.frame ρ E

/-- **An honest reveal opens its commitment,** for each function in place of the hash. -/
def RevealOpens : Prop := ∀ (H : Type) [Fintype H] (S : Committing H) (h : S.Hash → S.Dg) (s : S.State) (κ : S.Key) (j : H) (a : S.Frame)
    (m : S.Entry) (ρ : S.Dg), ∀ r ∈ (fixed h (s.commitTo κ j a m)).support,
  ∃ salt, (r.2.reveal κ j ρ).1 = some (m, salt) ∧ r.1 = some (h (.commit κ j m salt))

/-- **The draw from a subgroup** is uniform on it. -/
def Picks : Prop := ∀ (V : Type) [AddCommGroup V] [Fintype V] (I : AddSubgroup V),
  (unif V).map (pick I) = given (unif V) (· ∈ I) ∧ ∀ u : V, pick ⊥ u = 0

end RobustTools
