import Glaze.Joined.Statement.Protocol
import Glaze.Counted.Statement.Ledger
/-! # Glaze, joined and counted: marks, ledger and lanes

The rules (C1) to (C3) and Lemmas B1 and B2 (a) of proofs/glaze-counted.md, as a layer over the steps of `Joined/Statement/Protocol`, on ML-DSA-65, over the
ideal check of scores and under static corruption. The claims
hold on each path of this game, for all draws and all answers of the oracles.

**What the check gives for free.** It takes no proof in the name of another party (Lemma P (d) of proofs/glaze.md, which `ε_P` prices). It holds one set, one
order and one list for each pool, and tosses only after all members have entered
(Lemma A6 of proofs/glaze-joined.md), so no false list occurs. Join stands for the request and for steps 1 to 5, so the early mark falls there, in one act with
its test. No claim carries the counts to the layers below the check.
**Lanes.** The proof of Lemma B1 (c) in proofs/glaze-counted.md reads the seeds. Here the oracles may collide, so seeds bind nothing, and the claim rests on the
proofs of all `T - 1` other members. The step by seeds is outside.
**Further.** The key is that of the joined form, which no rule reads. Marks never roll back, and birth, name, trace and lock are outside. The end of a process and a failed write count as drops. `Ledger` is the public state of
the joined form, and the ledger of (C2) is `Tally.sums`. -/
noncomputable section
namespace Glaze.Game.Joined.Counted
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} {α β : Type}

/-- The form, the numbers `n_P`, `A`, `n_o` and `U`, and three switches for controls: the test on the count of marks, the test of the ledger and the drop on a lane. -/
structure Count where (early : Bool) (pools most lanes bound : ℕ) (limits tests drops : Bool := true)
/-- The set has a mark left. -/
def Count.Room (κ : Count) (marks : ℕ) : Prop := κ.limits → marks < κ.pools
/-- What a party keeps beside the state of the joined form: the marks, the pools with a flag and the ledgers. It also notes the label and the challenge of each response that it sends. No step reads these notes. -/
structure Tally (Γ : Setting) where
  (marks : Finset (Party Γ.ρ) → ℕ := 0) (flags : Finset Sid := ∅) (sums : Sid → Fin 128 → ℤ := 0) (answered : Sid → ℕ → Option (Dig × Chal) := fun _ _ => none)
/-- **Mark.** -/
def Tally.mark (t : Tally Γ) (id : Sid) (S : Finset (Party Γ.ρ)) : Tally Γ := { t with marks := update t.marks S (t.marks S + 1), flags := insert id t.flags }
/-- Bound, and neither answered nor dropped. -/
def Pending : Stage Γ → Prop | .bound _ | .scored .. | .proved .. => True | _ => False
/-- Uses up the blocks of a pool that meet `P`. -/
def spend (l : Ledger Γ) (id : Sid) (P : ℕ → Stage Γ → Prop) : Ledger Γ :=
  { l with pools := update l.pools id ((l.pools id).map fun p => { p with stage b := if P b (p.stage b) then .used else p.stage b }) }
/-- A step of the joined form, or a drop by the caller. -/
inductive In (Γ : Setting) | step (x : Joined.In Γ) | drop (id : Sid) (b : ℕ)
abbrev State (Γ : Setting) := (Public × Ledger Γ × Vault Γ) × Tally Γ
/-- The label and the challenge of a response, and a step of the joined form with those of its own. -/
def noted : Op Γ → Option (Dig × Chal) | .respond _ _ _ _ label pick .. => some (label, pick.2) | _ => none
def below (i : Party Γ.ρ) (run : ℕ) (x : Command (types Γ) ⊕ Joined.In Γ) (s : State Γ) : Calls Γ ((Said Γ × Ledger Γ) × Vault Γ × Option (Dig × Chal)) :=
  (control s.1.1 i run x s.1.2.1).serve (fun y v => (fun r => (r.1, r.2, (noted y).or v.2)) <$> operate s.1.1 i y v.1) (s.1.2.2, none)
/-- The steps with the three rules. -/
def step (κ : Count) (i : Party Γ.ρ) (run : ℕ) (x : Command (types Γ) ⊕ In Γ) (s : State Γ) : Calls Γ (Said Γ × State Γ) :=
  let k := s.1.1; let l := s.1.2.1; let v := s.1.2.2; let t := s.2
  let go (y) (after : Said Γ → Ledger Γ → Ledger Γ) (tally : Said Γ → Option (Dig × Chal) → Tally Γ) : Calls Γ (Said Γ × State Γ) :=
    (fun r => (r.1.1, (k, after r.1.1 r.1.2, r.2.1), tally r.1.1 r.2.2)) <$> below i run y s
  match x with
  | .inl c => go (.inl c) (fun _ l => l) fun _ _ => t
  | .inr (.drop id b) => pure (.done, (k, spend l id fun b' _ => b' = b, v), t)
  | .inr (.step (.join id S B)) => if #S = Γ.ρ.T ∧ 1 ≤ B.blocks ∧ B.size ≤ κ.most ∧ κ.Room (t.marks S) then
      go (.inr (.join id S B)) (fun _ l => l) fun y _ => if κ.early ∧ y = .done then t.mark id S else t
    else pure (.refused, s)
  | .inr (.step (.reveal id b e)) => match l.pools id with
    | some p => if l.approved run ≠ none ∧ p.stage b = .committed then
        if id ∈ t.flags ∨ ¬ κ.early ∧ κ.Room (t.marks p.set) then
          go (.inr (.reveal id b e)) (fun _ l => spend l id fun b' x => κ.drops ∧ b' ≠ b ∧ b' % κ.lanes = b % κ.lanes ∧ Pending x) fun _ _ => if id ∈ t.flags then t else t.mark id p.set
        else pure (.refused, (k, if κ.early then l else spend l id fun _ _ => True, v), t)
      else pure (.refused, s)
    | none => pure (.refused, s)
  | .inr (.step (.answer id b ls)) => match ((l.pools id).map (·.stage b) : Option (Stage Γ)) with
    | some (.proved _ _ pick ..) =>
      let t := { t with sums := update t.sums id (t.sums id + charge pick.2) }
      if κ.tests → ∀ z, t.sums id z ≤ (2 ^ 16 * κ.bound : ℤ) then
        go (.inr (.answer id b ls)) (fun _ l => l) fun _ y => { t with answered := update t.answered id (update (t.answered id) b y) }
      else pure (.refused, (k, spend l id fun b' _ => b' = b, v), t)
    | _ => pure (.refused, s)
  | .inr (.step y) => go (.inr y) (fun _ l => l) fun _ _ => t
/-- **The joined form with counts**, over the ideal check. Marks are born at zero. -/
abbrev counted (Γ : Setting) (κ : Count) : Scheme (types Γ) (Bytes ⊕ Ora Γ) (Hashes Γ) :=
  { scheme Γ with
    In := In Γ
    State := State Γ
    setup := (fun r => (r.1, fun i => (r.2 i, {}), fun _ => none)) <$> dealing
    step i run x _ s := (fun r => ((r.1, []), r.2)) <$> step κ i run x s }
/-- Static corruption, with no cap on attempts or answers. -/
abbrev model (Γ : Setting) (κ : Count) : Model (counted Γ κ) := .static fun c => c.T - 1

/-! ## The words of Lemma B1 -/
variable {κ : Count} (g : Config (counted Γ κ)) (id : Sid) (b : ℕ)
/-- `H`, the honest members of the pool. -/
def crew : Finset (Party Γ.ρ) := (g.shared id).elim ∅ fun p => {i ∈ p.set | ¬ g.log.Corrupt i}
/-- Party `i` has opened its seed for the block. It has answered the block under a label, on a challenge. It has used the block up with no answer. -/
def Bound (i : Party Γ.ρ) : Prop := ∃ run e sd, .step i run (.inr (.step (.reveal id b e))) (.seed sd) [] ∈ g.log.events
def answer (i : Party Γ.ρ) : Option (Dig × Chal) := (g.state i).2.answered id b
def Dropped (i : Party Γ.ρ) : Prop := answer g id b i = none ∧ ∃ p ∈ (g.state i).1.2.1.pools id, p.stage b = .used
/-- All of `H` have bound the block. Section 5 of proofs/glaze-joined.md asks more of a *complete* block (one content, with its preimages in the log), so each complete block counts here. -/
def Complete : Prop := (crew g id).Nonempty ∧ ∀ i ∈ crew g id, Bound g id b i
/-- The least member of `H` has bound the block, whoever binds later. -/
def Led : Prop := ∃ i : Party Γ.ρ, (crew g id).min = i ∧ Bound g id b i
def Released (label : Dig) : Prop := (crew g id).Nonempty ∧ ∀ i ∈ crew g id, ∃ c, answer g id b i = some (label, c)
def Waits : Prop := Complete g id b ∧ (∀ y, ¬ Released g id b y) ∧ (∃ y, ∀ i ∈ crew g id, ∀ x ∈ answer g id b i, x.1 = y) ∧ ∀ i ∈ crew g id, ¬ Dropped g id b i
/-- The pools of the set `S`, and the attempts of a block. -/
def OfSet (S : Finset (Party Γ.ρ)) : Prop := ∃ p ∈ g.shared id, p.set = S
def length : ℕ := (g.shared id).elim 0 (·.order.K)
/-- The toss of the pool is out, which a ready pool needs. -/
def TossShown : Prop := (crew g id).Nonempty ∧ ∃ p ∈ g.shared id, p.tossed ≠ none

/-! ## The claims -/
/-- The last state meets `P` on each path, for each setting and each adversary with fewer than `T` corrupt parties. It may stop at any time. -/
def Always (P : ∀ {Γ : Setting} (κ : Count), Config (counted Γ κ) → Prop) : Prop :=
  ∀ (Γ : Setting) κ C (α : Type) (A : Adversary (counted Γ κ) α), #C < Γ.ρ.T → Leaves (fun r => P κ r.2) ((model Γ κ).play C A)
/-- **Lemma B1 (a).** A set has at most `n_P` pools with a complete block, each of at most `A` attempts, and an honest party binds blocks in at most `n_P` pools
of a set. In the early form at most `n_P` pools of a set are tossed. -/
def Marks : Prop := Always fun {Γ} κ g => κ.limits → (∀ S, {id | OfSet g id S ∧ ∃ b, Complete g id b}.encard ≤ κ.pools) ∧
  (∀ id b, Complete g id b → ∃ p ∈ g.shared id, #p.set = Γ.ρ.T ∧ b < p.order.blocks ∧ p.order.size ≤ κ.most) ∧
  (∀ i S, ¬ g.log.Corrupt i → {id | OfSet g id S ∧ ∃ b, Bound g id b i}.encard ≤ κ.pools) ∧ (κ.early → ∀ S, {id | OfSet g id S ∧ TossShown g id}.encard ≤ κ.pools)
/-- **Lemma B1 (b)**, for all answers of one honest party in one pool, among which are the releases. Their challenges are admissible. -/
def Ledgers : Prop := Always fun κ g => κ.tests → ∀ i, ¬ g.log.Corrupt i → ∀ id (F : Finset ℕ) (c : ℕ → Chal), (∀ b ∈ F, ∃ y, answer g id b i = some (y, c b)) →
  (∀ b ∈ F, Fit (c b)) ∧ (∀ j, ∑ b ∈ F, power (c b) j ≤ κ.bound) ∧ #F ≤ κ.bound / 49
/-- **Lemma B1 (c).** -/
def Lanes : Prop := Always fun κ g => κ.drops → ∀ id b b', Waits g id b → Waits g id b' → b % κ.lanes = b' % κ.lanes → b = b'
/-- **Lemma B1 (d).** If a complete block does not wait after a first part of the run, each release at the end had come by then. -/
def Closes : Prop := ∀ (Γ : Setting) κ C (α β : Type) (A : Adversary (counted Γ κ) α) (A' : α → Prog (Move (counted Γ κ)) Move.Reply β), #C < Γ.ρ.T →
  Leaves (fun r : Config _ × Config _ => ∀ id b y, Complete r.1 id b → ¬ Waits r.1 id b → Released r.2 id b y → Released r.1 id b y) do
    let (a, g) ← (model Γ κ).play C A; let (_, g') ← (A' a).serve (model Γ κ).answer g; pure (g, g')
/-- `Q_e` and `Q_r` for `T` of `N` and challenges of weight `τ`. -/
def Count.Qe (κ : Count) (T N : ℕ) : ℕ := κ.most * κ.pools * N.choose T
def Count.Qr (κ : Count) (T N τ : ℕ) : ℕ := κ.pools * N.choose T * (κ.bound / τ)
/-- **Lemma B2 (a).** There are at most `Q_r` releases. There are at most `Q_e` attempts in complete blocks, and also in the blocks that the least honest member
has bound, which Lemma B3 counts. In the early form all
tossed pools have at most `Q_e` attempts, which part (b) reads. -/
def Counts : Prop := Always fun {Γ} κ g => κ.limits → (κ.tests → ∀ F : Finset (Sid × ℕ), (∀ x ∈ F, ∃ y, Released g x.1 x.2 y) → #F ≤ κ.Qr Γ.ρ.T Γ.ρ.N 49) ∧
  (∀ F : Finset (Sid × ℕ), (∀ x ∈ F, Complete g x.1 x.2 ∨ Led g x.1 x.2) → ∑ x ∈ F, length g x.1 ≤ κ.Qe Γ.ρ.T Γ.ρ.N) ∧
  (κ.early → ∀ F : Finset Sid, (∀ id ∈ F, TossShown g id) → ∑ id ∈ F, (g.shared id).elim 0 (·.order.size) ≤ κ.Qe Γ.ρ.T Γ.ρ.N)

end Glaze.Game.Joined.Counted
