import Refine.MoulinHelped.Statement.Findings
import Rust.MoulinHelped.Funs
import MoulinHelped.Proof.Selection.Pick
open Common MoulinMajority MoulinHelped
/-! # The decoder and the selector

The code's verdict on points that do not fit and its choice of parties are those of the game, and the game's bounds on named
parties and failed sets hold for the code on fair findings, which no claim here shows of the code. A pick may stop at its bound on work, but only on a hard
graph of disputes, which three cheaters can make at 34 of 100 with f = 33. -/
noncomputable section
namespace Refine.Helped.Plan
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Finset Polynomial moulin_core moulin_majority
variable {G : Setup} (ρ : ℕ) (σ : ℕ → Party G)

/-! ## The decoder -/
/-- On points that differ, decode gives the one polynomial of degree at most degree that misses at most errors points. It
gives none where the lengths differ, where the points are too few, and where no such polynomial exists. A word of the code
is a value if good holds, and val reads it. -/
def Decodes {F K : Type} [_root_.Field K] (I : field.Scalar F) (good : F → Prop) (val : F → K) : Prop :=
  ∀ (xs ys : Slice F) (degree errors : Usize), (∀ a ∈ xs.val, good a) → (∀ a ∈ ys.val, good a) → (xs.val.map val).Nodup →
  degree.val + 2 * errors.val + 2 ≤ Usize.max →
  let misses (B : K[X]) := (((xs.val.map val).zip (ys.val.map val)).filter fun p => B.eval p.1 ≠ p.2).length
  decode.decode I xs ys degree errors ⦃ r => match r with
    | some a => let A := ∑ k ∈ range a.val.length, C ((a.val.map val).getD k 0) * X ^ k
        (∀ x ∈ a.val, good x) ∧ a.val.length = degree.val + 1 ∧ ys.val.length = xs.val.length ∧
        degree.val + 1 + 2 * errors.val ≤ xs.val.length ∧ misses A ≤ errors.val ∧
        ∀ B : K[X], B.natDegree ≤ degree.val → misses B ≤ errors.val → B = A
    | none => ys.val.length ≠ xs.val.length ∨ xs.val.length < degree.val + 1 + 2 * errors.val ∨
        ∀ B : K[X], B.natDegree ≤ degree.val → errors.val < misses B ⦄
def DecodeMeets : Prop :=
  Decodes field.Fp.Insts.Moulin_coreFieldScalar (·.val < Moulin.P) (fun a => (a.val : Moulin.Fp)) ∧
  Decodes field.Fq.Insts.Moulin_coreFieldScalar (·.val < q) (fun a => (a.val : Fq))
/-- The verdict r is the game's, for the state p, the parties S, the points x and the names so far. The game's decoding has a bound of one step more than S has
parties, which it never uses up, since each step names a new party of S. -/
structure Judged (n : ℕ) (p : Selector G) (S : List (Party G)) (x : Party G → Vals) (named : List U8) (narrow : Bool)
    (r : decode.Verdict) : Prop where
  names : partiesOf σ (named ++ r.names.val) = (blameByDecoding ρ p S x (S.length + 1) (partiesOf σ named)).1
  misfits : r.misfits = (blameByDecoding ρ p S x (S.length + 1) (partiesOf σ named)).2.isSome
  suspects : partiesOf σ r.suspects.val = if narrow = true ∧ r.names.val = [] then
    ((blameByDecoding ρ p S x (S.length + 1) (partiesOf σ named)).2.bind fun v => (decode ρ v S).map (off ρ v · S)).getD [] else []
  indexed : Indexed n r.names.val ∧ Indexed n r.suspects.val
/-- judge gives the game's verdict on each misfit that the coordinator forms. -/
def JudgeMeets : Prop := ∀ (G : Setup) ρ n t (σ : ℕ → Party G) (m : decode.Misfit) x (named : Slice U8) (pairs : Slice (U8 × U8))
  (narrow : Bool) (p : Selector G), Committee G ρ n t σ → Formed n (G.f ρ) m → Reads ρ σ m x → Indexed n named.val → named.val.Nodup →
  Plain n pairs.val → pairs.val.Nodup → p.matched = pairsOf σ pairs.val →
  decode.judge m named pairs narrow ⦃ r => Judged ρ σ n p (partiesOf σ m.parties.val) x named.val narrow r ⦄
/-- A misfit whose parties do not rise from 1, or with a column of another length, gives the empty verdict. -/
def JudgeRefuses : Prop := ∀ (m : decode.Misfit) named pairs narrow,
  (¬ Rising m.parties.val ∨ ∃ c ∈ m.values.val, decode.Column.len c ≠ ok (alloc.vec.Vec.len m.parties)) →
  decode.judge m named pairs narrow ⦃ r => r.names.val = [] ∧ r.misfits = false ∧ r.suspects.val = [] ⦄

/-! ## The selector -/
/-- The game's state that P stands for. The code keeps no list of allowed parties, which its pick gives, so a names them. -/
def planner (P : select.Selector) (a : List (Party G) := []) : Selector G where
  blamed := partiesOf σ P.named.val
  queue := partiesOf σ P.queue.val
  suspects := partiesOf σ P.suspects.val
  disputes := pairsOf σ P.pairs.val
  matched := pairsOf σ P.matched.val
  wide := P.wide
  stuck := P.stuck
  failed := P.failed
  allowed := a
/-- What each call keeps of a selector for n parties, sets of t or more parties of which f may be corrupt, and batches of the
given count of attempts. t is the least size of a batch's set, max(T, 2f + 1). -/
structure Sound (n t f attempts : ℕ) (P : select.Selector) : Prop where
  sizes : P.n.val = n ∧ P.t.val = t ∧ P.f.val = f ∧ P.attempts.val = attempts ∧ P.work.val = 2 ^ 22 ∧ 1 ≤ t ∧ t ≤ n ∧ n ≤ 128 ∧ 2 * f + 1 ≤ t
  named : Indexed n P.named.val ∧ P.named.val.Nodup
  queue : Indexed n P.queue.val ∧ P.queue.val.Nodup
  suspects : Indexed n P.suspects.val ∧ P.suspects.val.Nodup
  pairs : Plain n P.pairs.val ∧ P.pairs.val.Nodup
  matched : Plain n P.matched.val ∧ P.matched.val.Nodup
  few : ∀ s : U8, s ∉ P.named.val → P.pairs.val.countP (fun p => p.1 = s ∨ p.2 = s) ≤ f
/-- A set that a pick gives: parties of the committee, none a suspect, with the count of attempts and the width. The allowed
parties rise and are t or more, and the set holds them all or the first t. -/
structure Given (n attempts : ℕ) (P : select.Selector) (k : select.Pick) : Prop where
  indexed : Indexed n k.parties.val
  clear : ∀ s ∈ k.parties.val, s ∉ P.suspects.val
  attempts : k.attempts.val = if P.failed = true then 4 else attempts
  wide : k.wide = P.wide
  allowed : Indexed n k.allowed.val ∧ Rising k.allowed.val ∧ P.t.val ≤ k.allowed.val.length ∧
    k.parties.val = if P.wide = true then k.allowed.val else k.allowed.val.take P.t.val
/-- pick in the game's steps, where the caller reaches the parties T. It picks and widens, and while the wider set holds
parties outside T it notes them as silent, adds them to T and picks again. The mark says that a search stopped at its bound. -/
inductive Picks : Finset (Party G) → Selector G → Option (List (Party G)) → Bool → Selector G → Prop
  | stop {T p} : Picks T p none true (p.prep ρ)
  | none {T p} (z) : (p.pick ρ z).2 = none → Picks T p none false (p.pick ρ z).1
  | some {T p S} (z) : (p.pick ρ z).2 = some S → (∀ i ∈ ((p.pick ρ z).1.widen ρ S).1, i ∈ T) → Picks T p (some S) false (p.pick ρ z).1
  | again {T p W S o b p'} (z) : (p.pick ρ z).2 = some W → S = ((p.pick ρ z).1.widen ρ W).1 → (∃ i ∈ S, i ∉ T) →
      Picks (T ∪ S.toFinset) (Selector.note ρ (p.pick ρ z).1 W { silent := S.filter (· ∉ T) }) o b p' → Picks T p o b p'
/-- The ends of a pair, the pairs with no end in out, and the parties in more than two pairs. -/
def edge (p : U8 × U8) : Finset ℕ := {p.1.val, p.2.val}
def edges (l : List (U8 × U8)) : List (Finset ℕ) := l.map edge
def amongL (l : List (U8 × U8)) (out : Finset ℕ) : List (U8 × U8) := l.filter fun p => Disjoint (edge p) out
def busy (l : List (U8 × U8)) : Finset ℕ := (Icc 1 128).filter fun s => 2 < l.countP (s ∈ edge ·)
/-- The committee has more than 12 parties beyond t, and more than 12 parties each lie in more than two disputes of unnamed
parties. -/
def Hard (n t : ℕ) (P : select.Selector) : Prop := 12 < n - t ∧ 12 < #(busy (amongL P.pairs.val (nums P.named.val).toFinset))
/-- Each call returns, keeps Sound and takes the game's step. -/
structure PlanMeets : Prop where
  new : ∀ (G : Setup) (σ : ℕ → Party G) (n t f attempts : Usize), 1 ≤ t.val → t.val ≤ n.val → n.val ≤ 128 → 2 * f.val + 1 ≤ t.val →
    select.Selector.with n t f attempts ⦃ P => Sound n.val t.val f.val attempts.val P ∧ planner σ P = {} ∧ P.bounded = false ⦄
  signed : ∀ (G : Setup) (σ : ℕ → Party G) n t f attempts P a, Sound n t f attempts P →
    select.Selector.signed P ⦃ P' => Sound n t f attempts P' ∧ planner σ P' a = { planner σ P a with failed := false } ∧ P'.bounded = P.bounded ⦄
  note : ∀ (G : Setup) ρ n t (σ : ℕ → Party G) attempts P a S y Y, Committee G ρ n t σ → Sound n t (G.f ρ) attempts P → Indexed n S →
    (∀ s ∈ S, s ∉ P.suspects.val) → Stands ρ σ n S y Y → select.Selector.note P y ⦃ P' => Sound n t (G.f ρ) attempts P' ∧
      planner σ P' a = (planner σ P a).note ρ (partiesOf σ S) Y ∧ P'.bounded = P.bounded ⦄
  pick : ∀ (G : Setup) ρ n t (σ : ℕ → Party G) attempts P a (linked : Slice U8), Committee G ρ n t σ → Sound n t (G.f ρ) attempts P →
    Indexed n linked.val → select.Selector.pick P linked ⦃ o P' => Sound n t (G.f ρ) attempts P' ∧ (∀ k ∈ o, Given n attempts P' k) ∧
      (∃ a', (∀ k ∈ o, a' = partiesOf σ k.allowed.val) ∧
        Picks ρ (partiesOf σ linked.val).toFinset (planner σ P a) (o.map (partiesOf σ ·.parties.val)) P'.bounded (planner σ P' a')) ∧
      (P'.bounded = true → Hard n t P') ⦄
/-- widen gives the game's set, packing count and count of holders for a pick. -/
def Widens : Prop := ∀ (G : Setup) ρ n t (σ : ℕ → Party G) attempts P k, Committee G ρ n t σ → Sound n t (G.f ρ) attempts P → Given n attempts P k →
  select.Selector.widen P k ⦃ r => let y := (planner σ P (partiesOf σ k.allowed.val)).widen ρ (partiesOf σ k.parties.val)
    partiesOf σ r.1.val = y.1 ∧ k.parties.val <+: r.1.val ∧ r.1.val <+: k.allowed.val ∧ y.2 = (r.2.1.val, r.2.2.val) ⦄
/-- with returns only if 1 ≤ t ≤ n ≤ 128. It does not test 2f + 1 ≤ t, which the claims take. -/
def NewRefuses : Prop := ∀ (n t f attempts : Usize) P, select.Selector.with n t f attempts = ok P → 1 ≤ t.val ∧ t.val ≤ n.val ∧ n.val ≤ 128
/-- The calls that read a selector give its fields. -/
def ReadsMeet : Prop := ∀ P : select.Selector, select.Selector.impl.named P = ok P.named.deref ∧
  select.Selector.impl.pairs P = ok P.pairs.deref ∧ select.Selector.impl.queue P = ok P.queue.deref ∧
  select.Selector.impl.suspects P = ok P.suspects.deref ∧ select.Selector.impl.wide P = ok P.wide ∧
  select.Selector.impl.failed P = ok P.failed ∧ select.Selector.impl.bounded P = ok P.bounded
/-- cover gives a least cover within the budget, rising, with disjoint pairs whose ends hold it. It gives none only where each
cover is larger, or where the budget and the count of busy parties both pass 21. -/
def Covering : Prop := ∀ (l : Slice (U8 × U8)) (budget : Usize), Plain 128 l.val → budget.val ≤ 128 →
  select.cover l budget ⦃ r => match r with
    | some (U, m) => IsLeastCover (edges l.val).toFinset (nums U.val).toFinset ∧ U.val.length ≤ budget.val ∧
        (nums U.val).Pairwise (· < ·) ∧ m.val ⊆ l.val ∧ (edges m.val).Pairwise Disjoint ∧ ∀ s ∈ nums U.val, ∃ e ∈ edges m.val, s ∈ e
    | none => (∀ W, IsCover (edges l.val).toFinset W → budget.val < #W) ∨ 21 < budget.val ∧ 21 < #(busy l.val) ⦄

/-! ## The bounds -/
/-- The parties that the caller reaches are parties of the committee, and each other party is in K. -/
def Linked (n : ℕ) (K : Finset (Party G)) (linked : Slice U8) : Prop :=
  Indexed n linked.val ∧ ∀ s ∈ Icc 1 n, s ∉ nums linked.val → σ s ∈ K
/-- The selector after m failed sets, each with a fair finding. The parties S of a failure run from the pick's set up to its
allowed parties. The count leaves out the sets that a pick drops for want of a link. -/
inductive Lived (n t f : Usize) (L K : Finset (Party G)) : ℕ → select.Selector → Prop
  | start {attempts P} : select.Selector.with n t f attempts = ok P → Lived n t f L K 0 P
  | picks {m P linked o P'} : Lived n t f L K m P → Linked σ n.val K linked → select.Selector.pick P linked = ok (o, P') → Lived n t f L K m P'
  | signs {m P P'} : Lived n t f L K m P → select.Selector.signed P = ok P' → Lived n t f L K m P'
  | chance {m P linked k P' Q y P''} : Lived n t f L K m P → Linked σ n.val K linked → select.Selector.pick P linked = ok (some k, P') →
      (Q = P' ∨ select.Selector.signed P' = ok Q) → Stands ρ σ n.val k.parties.val y {} → select.Selector.note Q y = ok P'' →
      Lived n t f L K m P''
  | fails {m P linked k P' Q S y Y P''} : Lived n t f L K m P → Linked σ n.val K linked → select.Selector.pick P linked = ok (some k, P') →
      (Q = P' ∨ select.Selector.signed P' = ok Q) → Stands ρ σ n.val k.parties.val y Y → k.parties.val <+: S → S <+: k.allowed.val →
      Y.FairOn ρ L K (partiesOf σ k.parties.val) (partiesOf σ S) → select.Selector.note Q y = ok P'' → Lived n t f L K (m + 1) P''
/-- Such a run is a run of the game's selector with as many failed sets or more. The pairs kept for the decoder may differ,
since a pick that stops leaves them as they were, but not with at most 12 parties beyond t. -/
def Lives : Prop := ∀ (G : Setup) ρ (σ : ℕ → Party G) (n t f : Usize) L K m P, Committee G ρ n.val t.val σ → f.val = G.f ρ →
  Lived ρ σ n t f L K m P → (∃ attempts, Sound n.val t.val f.val attempts P) ∧ ∃ m' p, m ≤ m' ∧ History ρ L K m' p ∧
    planner σ P p.allowed = { p with matched := (planner σ P).matched } ∧ (n.val - t.val ≤ 12 → planner σ P p.allowed = p)
/-- If at most n - t parties K ever cheat or stay silent, and the cheaters L among them are at most f, then only cheaters are named, failed sets
are bounded, and a pick gives a set or stops on a hard graph. Here t is max(T, 2f + 1), so at n = t no cheater and no silent
party is covered, and SureOnCode alone speaks. A spoiled four-round phase gives no finding and is not counted. -/
def BoundedOnCode : Prop := ∀ (G : Setup) ρ (σ : ℕ → Party G) (n t f : Usize) (L K : Finset (Party G)) m P, Committee G ρ n.val t.val σ →
  f.val = G.f ρ → L ⊆ K → K ⊆ G.members ρ → #L ≤ G.f ρ → #K + t.val ≤ n.val → Lived ρ σ n t f L K m P →
  (∀ s ∈ P.named.val, σ s.val ∈ L) ∧ m ≤ maxFailures (G.f ρ) (n.val - t.val) #K ∧ ∀ linked, Linked σ n.val K linked →
    select.Selector.pick P linked ⦃ o P' => o.isSome ∨ P'.bounded = true ∧ Hard n.val t.val P' ⦄
/-- With at most f cheaters in the committee and no premise on silence, only cheaters are named, and each dispute holds one. -/
def SureOnCode : Prop := ∀ (G : Setup) ρ (σ : ℕ → Party G) (n t f : Usize) (L : Finset (Party G)) m P, Committee G ρ n.val t.val σ →
  f.val = G.f ρ → #(L ∩ G.members ρ) ≤ G.f ρ → Lived ρ σ n t f L univ m P →
  (∀ s ∈ P.named.val, σ s.val ∈ L) ∧ ∀ e ∈ P.pairs.val, σ e.1.val ∈ L ∨ σ e.2.val ∈ L
/-- A committee with the indices 1 to n has its map of parties. -/
def CommitteesMap : Prop := ∀ (G : Setup) ρ n, G.Ok → 1 ≤ n → (G.members ρ).image G.point = Icc 1 n → ∃ σ, Committee G ρ n (G.minBatch ρ) σ

/-- pick_signers gives k of the picked parties, or all of them if they are fewer, in their order. -/
def SignersMeet : Prop := ∀ n t f attempts P (picked : Slice U8) (k : Usize), Sound n t f attempts P → Rising picked.val →
  moulin_helped.committee.pick_signers P picked k ⦃ r => r.val.Sublist picked.val ∧ r.val.length = min k.val picked.val.length ⦄

structure SelectorClaim : Prop where
  judge : JudgeMeets ∧ JudgeRefuses
  decode : DecodeMeets
  calls : PlanMeets ∧ Widens ∧ NewRefuses ∧ ReadsMeet ∧ Covering
  bounds : Lives ∧ BoundedOnCode ∧ SureOnCode
  committees : CommitteesMap
  signers : SignersMeet
end Refine.Helped.Plan
