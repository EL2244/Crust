import Refine.MoulinMajorityFull.Proof.IdentifySpec
import MoulinMajority.Proof.Selection.Pick
/-! # How the translated Plan stands for the game's selector, and the claims on it

The claims say that each call of Plan takes the step of the game's Selector, a pick for some search among those that
the game allows, and that the game's two claims on the selection hold of the code on sound findings. Two differences
matter. A pick gives no set if a search for a least cover reaches its bound on work, which the game's searches do not
have. The claims confine this to hard plans and do not count the work. And a pick drops a set that holds a party with
no link, one that the caller does not list as reachable, which the game reads as a failure with silent parties. -/
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Plan
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Finset moulin_majority_full
variable {G : Setup} (ρ : ℕ) (σ : ℕ → Party G)

/-- The game's selector that the plan P stands for. The code returns the allowed parties with each pick and does not keep
them, so a gives them. -/
def selector (P : plan.Plan) (a : List (Party G) := []) : Selector G where
  blamed := partiesOf σ P.identified.val
  queue := partiesOf σ P.queue.val
  suspects := partiesOf σ P.suspects.val
  disputes := pairsOf σ P.pairs.val
  matched := pairsOf σ P.matched.val
  wide := P.wide
  stuck := P.stuck
  failed := P.failed
  allowed := a
/-- What each call keeps of a plan for n parties, threshold t and the given number of attempts a batch, with 1 ≤ t ≤ n ≤
128 and a bound of 2^22 on work. Its lists hold parties or pairs of the committee with no repeat, and a party that is
not blamed lies in at most f = ⌊(t - 1) / 2⌋ dispute pairs. -/
structure Sound (n t attempts : ℕ) (P : plan.Plan) : Prop where
  sizes : P.n.val = n ∧ P.t.val = t ∧ P.f.val = (t - 1) / 2 ∧ P.attempts.val = attempts ∧ P.work.val = 2 ^ 22 ∧ 1 ≤ t ∧ t ≤ n ∧ n ≤ 128
  named : Indexed n P.identified.val ∧ P.identified.val.Nodup
  queue : Indexed n P.queue.val ∧ P.queue.val.Nodup
  suspects : Indexed n P.suspects.val ∧ P.suspects.val.Nodup
  pairs : Plain n P.pairs.val ∧ P.pairs.val.Nodup
  matched : Plain n P.matched.val ∧ P.matched.val.Nodup
  few : ∀ s : U8, s ∉ P.identified.val → P.pairs.val.countP (fun p => p.1 = s ∨ p.2 = s) ≤ (t - 1) / 2
/-- The finding y of a batch whose signers are S stands for the game's finding Y. It names parties of the committee, the
ends of each pair differ, and no silent party repeats. Both have a misfit or neither has, and the code's lies on S, is
formed and stands for the game's shares. -/
structure Stands (n : ℕ) (S : List U8) (y : plan.Finding) (Y : Finding G) : Prop where
  names : Y.blamed = partiesOf σ y.cheaters.val ∧ Indexed n y.cheaters.val
  pairs : Y.disputes = pairsOf σ y.pairs.val ∧ ∀ p ∈ y.pairs.val, p.1.val ∈ Icc 1 n ∧ p.2.val ∈ Icc 1 n ∧ p.1 ≠ p.2
  silent : Y.silent = partiesOf σ y.silent.val ∧ Indexed n y.silent.val ∧ y.silent.val.Nodup
  misfit : match y.misfit, Y.misfit with
    | none, none => True
    | some m, some x => m.parties.val = S ∧ Formed n (G.f ρ) m ∧ Reads ρ σ m x
    | _, _ => False
/-- What holds of a pick k of the plan P. Its set holds parties of the committee and no suspect, and takes 4 attempts
after a failure and else the plan's number of attempts. The allowed parties rise and number t or more, and the set is
all of them if the plan is wide, and else the first t. -/
structure Given (n attempts : ℕ) (P : plan.Plan) (k : plan.Pick) : Prop where
  indexed : Indexed n k.parties.val
  clear : ∀ s ∈ k.parties.val, s ∉ P.suspects.val
  attempts : k.attempts.val = if P.failed = true then 4 else attempts
  wide : k.wide = P.wide
  allowed : Indexed n k.allowed.val ∧ Rising k.allowed.val ∧ P.t.val ≤ k.allowed.val.length ∧
    k.parties.val = if P.wide = true then k.allowed.val else k.allowed.val.take P.t.val
/-- Plan::pick in the game's steps, where the parties T have links. Each step may use any search that the game allows. It
picks and widens, and while the wider set holds parties outside T it notes them as silent, adds them to T and picks
again. So the last set may still hold a party with no link. It gives a set or none, a mark that a search stopped at
its bound on work, and the new selector. -/
inductive Picks : Finset (Party G) → Selector G → Option (List (Party G)) → Bool → Selector G → Prop
  /-- The pick may stop at any selector. It then gives no set, sets the mark, and has taken only the first steps of a
  pick, on suspects and on width. -/
  | stop {T p} : Picks T p none true (p.prep ρ)
  | none {T p} (z) : (p.pick ρ z).2 = none → Picks T p none false (p.pick ρ z).1
  | some {T p S} (z) : (p.pick ρ z).2 = some S → (∀ i ∈ ((p.pick ρ z).1.widen ρ S).1, i ∈ T) → Picks T p (some S) false (p.pick ρ z).1
  | again {T p W S o b p'} (z) : (p.pick ρ z).2 = some W → S = ((p.pick ρ z).1.widen ρ W).1 → (∃ i ∈ S, i ∉ T) →
      Picks (T ∪ S.toFinset) (Selector.note ρ (p.pick ρ z).1 W { silent := S.filter (· ∉ T) }) o b p' → Picks T p o b p'

/-- The committee has more than 12 parties beyond t, and more than 12 parties each lie in more than two of the dispute
pairs that meet no blamed party. -/
def Hard (n t : ℕ) (P : plan.Plan) : Prop := 12 < n - t ∧ 12 < #(busy (amongL P.pairs.val (nums P.identified.val).toFinset))
/-- Each of new, signed, note and pick returns, keeps Sound and takes the game's step. new needs 3 ≤ t ≤ n ≤ 128, note a
finding that stands for the game's on a set with no suspect, and pick linked parties of the committee. A pick stops
only at a hard plan, and the claim does not say which picks at a hard plan stop. -/
structure PlanMeets : Prop where
  new : ∀ (G : Setup) (σ : ℕ → Party G) (n t attempts : Usize), 3 ≤ t.val → t.val ≤ n.val → n.val ≤ 128 →
    plan.Plan.new n t attempts ⦃ o => ∃ P, o = some P ∧ Sound n.val t.val attempts.val P ∧ selector σ P = {} ∧ P.bounded = false ⦄
  signed : ∀ (G : Setup) (σ : ℕ → Party G) n t attempts P a, Sound n t attempts P →
    plan.Plan.signed P ⦃ P' => Sound n t attempts P' ∧ selector σ P' a = { selector σ P a with failed := false } ∧ P'.bounded = P.bounded ⦄
  note : ∀ (G : Setup) ρ n t (σ : ℕ → Party G) attempts P a S y Y, Committee G ρ n t σ → Sound n t attempts P → Indexed n S →
    (∀ s ∈ S, s ∉ P.suspects.val) → Stands ρ σ n S y Y → plan.Plan.note P y ⦃ P' => Sound n t attempts P' ∧
      selector σ P' a = (selector σ P a).note ρ (partiesOf σ S) Y ∧ P'.bounded = P.bounded ⦄
  pick : ∀ (G : Setup) ρ n t (σ : ℕ → Party G) attempts P a (linked : Slice U8), Committee G ρ n t σ → Sound n t attempts P →
    Indexed n linked.val → plan.Plan.pick P linked ⦃ o P' => Sound n t attempts P' ∧ (∀ k ∈ o, Given n attempts P' k) ∧
      (∃ a', (∀ k ∈ o, a' = partiesOf σ k.allowed.val) ∧
        Picks ρ (partiesOf σ linked.val).toFinset (selector σ P a) (o.map (partiesOf σ ·.parties.val)) P'.bounded (selector σ P' a')) ∧
      (P'.bounded = true → Hard n t P') ⦄
/-- For a pick that meets Given on the plan, Plan::widen returns the game's parties, which begin with the pick's set and
are the first of its allowed parties, and the game's counts k of slots and w of signers. For a plain batch the game
has k = w = 0, and the code has k = 1. The code's w is the size of the pick's set in each case. -/
def Widens : Prop := ∀ (G : Setup) ρ n t (σ : ℕ → Party G) attempts P k, Committee G ρ n t σ → Sound n t attempts P → Given n attempts P k →
  plan.Plan.widen P k ⦃ r => let y := (selector σ P (partiesOf σ k.allowed.val)).widen ρ (partiesOf σ k.parties.val)
    partiesOf σ r.1.val = y.1 ∧ k.parties.val <+: r.1.val ∧ r.1.val <+: k.allowed.val ∧ r.2.2.val = k.parties.val.length ∧
      if r.2.1.val = 1 then y.2 = (0, 0) else y.2 = (r.2.1.val, r.2.2.val) ⦄

/-- The parties that have links at a pick belong to the committee, and each other party of it lies in K. -/
def Linked (n : ℕ) (K : Finset (Party G)) (linked : Slice U8) : Prop :=
  Indexed n linked.val ∧ ∀ s ∈ Icc 1 n, s ∉ nums linked.val → σ s ∈ K
/-- The translated plan after m failed sets, in the steps of the game's History. At each pick every party with no link is
among the faulty parties K. A finding is noted right after the pick that gave its set, or after a signature in
between, and is empty or fair (sound and not empty) for the cheaters L and K. The parties of a failure begin with the
pick's set and lie within its allowed parties. m leaves out the sets that a pick drops for want of a link, which
History counts. -/
inductive Reached (n t : Usize) (L K : Finset (Party G)) : ℕ → plan.Plan → Prop
  | start {attempts P} : plan.Plan.new n t attempts = ok (some P) → Reached n t L K 0 P
  | picks {m P linked o P'} : Reached n t L K m P → Linked σ n.val K linked → plan.Plan.pick P linked = ok (o, P') → Reached n t L K m P'
  | signs {m P P'} : Reached n t L K m P → plan.Plan.signed P = ok P' → Reached n t L K m P'
  | chance {m P linked k P' Q y P''} : Reached n t L K m P → Linked σ n.val K linked → plan.Plan.pick P linked = ok (some k, P') →
      (Q = P' ∨ plan.Plan.signed P' = ok Q) → Stands ρ σ n.val k.parties.val y {} → plan.Plan.note Q y = ok P'' → Reached n t L K m P''
  | fails {m P linked k P' Q S y Y P''} : Reached n t L K m P → Linked σ n.val K linked → plan.Plan.pick P linked = ok (some k, P') →
      (Q = P' ∨ plan.Plan.signed P' = ok Q) → Stands ρ σ n.val k.parties.val y Y → k.parties.val <+: S → S <+: k.allowed.val →
      Y.FairOn ρ L K (partiesOf σ k.parties.val) (partiesOf σ S) → plan.Plan.note Q y = ok P'' → Reached n t L K (m + 1) P''
/-- A plan that meets Reached is sound and stands for a selector that History reaches, with as many failed sets or more.
The pairs kept for decoding may differ, since a pick that stops leaves them as they were, but they agree if n - t ≤
12. -/
def FollowsHistory : Prop := ∀ (G : Setup) ρ (σ : ℕ → Party G) (n t : Usize) L K m P, Committee G ρ n.val t.val σ → Reached ρ σ n t L K m P →
  (∃ attempts, Sound n.val t.val attempts P) ∧ ∃ m' p, m ≤ m' ∧ History ρ L K m' p ∧
    selector σ P p.allowed = { p with matched := (selector σ P).matched } ∧ (n.val - t.val ≤ 12 → selector σ P p.allowed = p)
/-- The game's SelectionBound for a plan that meets Reached, so one whose noted findings are each empty or sound. With at
most f cheaters among at most n - t faulty parties, it blames cheaters alone and at most maxFailures noted sets fail.
Each pick at which only faulty parties lack links returns, and gives a set or stops at a hard plan. -/
def SelectionBoundOnCode : Prop := ∀ (G : Setup) ρ (σ : ℕ → Party G) (n t : Usize) (L K : Finset (Party G)) m P, Committee G ρ n.val t.val σ →
  L ⊆ K → K ⊆ G.members ρ → #L ≤ G.f ρ → #K + t.val ≤ n.val → Reached ρ σ n t L K m P →
  (∀ s ∈ P.identified.val, σ s.val ∈ L) ∧ m ≤ maxFailures (G.f ρ) (n.val - t.val) #K ∧ ∀ linked, Linked σ n.val K linked →
    plan.Plan.pick P linked ⦃ o P' => o.isSome ∨ P'.bounded = true ∧ Hard n.val t.val P' ⦄
/-- The game's SelectionSound for a plan that meets Reached, where any party may be late or lack a link. With at most f
cheaters in the committee and sound findings, it blames cheaters alone, and each dispute pair holds one. -/
def SelectionSoundOnCode : Prop := ∀ (G : Setup) ρ (σ : ℕ → Party G) (n t : Usize) (L : Finset (Party G)) m P, Committee G ρ n.val t.val σ →
  #(L ∩ G.members ρ) ≤ G.f ρ → Reached ρ σ n t L univ m P →
  (∀ s ∈ P.identified.val, σ s.val ∈ L) ∧ ∀ e ∈ P.pairs.val, σ e.1.val ∈ L ∨ σ e.2.val ∈ L
end Refine.MoulinMajorityFull.Plan
