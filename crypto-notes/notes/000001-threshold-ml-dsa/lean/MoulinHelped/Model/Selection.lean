import MoulinMajority.Model.Covers
import MoulinHelped.Model.MacField
import MoulinHelped.Model.Task
/-! # Blame by decoding, the selection rule and the bound on failed sets

After a failure the coordinator holds a finding. It keeps blamed parties, dispute pairs, a queue of silent parties and
suspects, and picks the next set of holders from them. Decoding is stated by what it finds and not by an algorithm. Each
pick may take any least cover and any matching that holds it. -/
open MoulinMajority MoulinMajority.Check
noncomputable section
namespace MoulinHelped
open Classical Finset
variable {G : Setup}

/-- What a failed batch or session leaves: blamed parties, dispute pairs (each holds a cheater), silent parties, and
points that do not fit degree f. -/
structure Finding (G : Setup) where
  (blamed : List (Party G) := []) (disputes : List (Finset (Party G)) := []) (silent : List (Party G) := []) (misfit : Option (Party G → Vals) := none)
/-- The coordinator's memory between batches. -/
structure Selector (G : Setup) where
  (blamed queue suspects : List (Party G) := []) (disputes matched : List (Finset (Party G)) := []) (wide stuck failed : Bool := false)
  (allowed : List (Party G) := [])
variable (ρ : ℕ) (p : Selector G)

/-- The parties of s whose value is off the polynomial c. -/
def off (v : Party G → Twin) (c : ℕ → Twin) (s : List (Party G)) : List (Party G) := s.filter fun i => curve (G.f ρ) c (G.point i) ≠ v i
/-- The polynomial of degree at most f that misses at most (count - f - 1) / 2 of the values at s. -/
def decode (v : Party G → Twin) (s : List (Party G)) : Option (ℕ → Twin) :=
  if h : G.f ρ < s.length ∧ ∃ c, (off ρ v c s).length ≤ (s.length - G.f ρ - 1) / 2 then some h.2.choose else none
/-- The first value at which the points of the parties s do not fit. -/
def misfitValue (x : Party G → Vals) (s : List (Party G)) : Option (Party G → Twin) :=
  if h : ∃ k, fit G.point s.toFinset (G.f ρ) (x · k) = none then some (x · (Nat.find h)) else none
/-- Blames parties whose points are off a decoded polynomial, as long as enough agreeing points make the decoding certain.
It gives the blamed parties and a value that stays undecided. -/
def blameByDecoding (S : List (Party G)) (x : Party G → Vals) : ℕ → List (Party G) → List (Party G) × Option (Party G → Twin)
  | 0, named => (named, none)
  | n + 1, named => let s := S.filter (· ∉ named)
    (misfitValue ρ x s).elim (named, none) fun v =>
      let X := p.matched.filter (Disjoint · named.toFinset); let Y := s.filter fun i => ∀ e ∈ X, i ∉ e
      match decode ρ v Y with
      | some c => if (Y.length - (off ρ v c Y).length : ℤ) < 2 * G.f ρ + 1 - named.length - X.length then (named, some v)
          else blameByDecoding S x n (named ++ off ρ v c s)
      | none => (named, some v)

/-- The update after a failure of a batch whose holders are S. -/
def Selector.note (S : List (Party G)) (y : Finding G) : Selector G :=
  let pairs := y.disputes.foldl (fun l e => if e ∈ l then l else l ++ [e]) p.disputes
  let many := ((G.members ρ).sort (· ≤ ·)).filter fun i => G.f ρ < pairs.countP (i ∈ ·)
  let named := p.blamed ++ ((y.blamed ++ many).toFinset \ p.blamed.toFinset).sort (· ≤ ·)
  let (named, value) := y.misfit.elim (named, none) fun x => blameByDecoding ρ p S x (S.length + 1) named
  let p' := { p with failed := true, disputes := pairs, blamed := named, queue := p.queue.filter (· ∉ y.silent) ++ y.silent }
  match value with
  | none => p'
  | some v => if p.blamed.length < named.length then p' else
    match if p.wide then none else decode ρ v S with
    | some c => { p' with suspects := p.suspects ++ off ρ v c S }
    | none => if p.wide then { p' with stuck := p'.queue = [], queue := p'.queue.tail } else { p' with wide := true, suspects := [] }
/-- The pairs that avoid the set out. -/
def among (l : List (Finset (Party G))) (out : Finset (Party G)) : List (Finset (Party G)) := l.filter (Disjoint · out)
/-- A greedy list of disjoint pairs. -/
def apart (l : List (Finset (Party G))) : List (Finset (Party G)) := l.foldl (fun o e => if ∀ x ∈ o, Disjoint e x then o ++ [e] else o) []
/-- Any search for a least cover within a size, and for disjoint pairs whose ends hold a least cover. -/
structure Search (G : Setup) where
  (cover : List (Finset (Party G)) → ℤ → Option (Finset (Party G))) (pairs : Finset (Party G) → List (Finset (Party G)) → List (Finset (Party G)))
  least : ∀ l n, (∀ U ∈ cover l n, IsLeastCover l.toFinset U ∧ #U ≤ n) ∧ (cover l n = none → ∀ U, IsCover l.toFinset U → n < #U)
  holds : ∀ l U, (∀ e ∈ l, #e = 2) → IsLeastCover l.toFinset U →
    pairs U l ⊆ l ∧ (pairs U l).Pairwise Disjoint ∧ ∀ i ∈ U, ∃ e ∈ pairs U l, i ∈ e
variable (z : Search G)
/-- The parties left out: those of out, with as many as possible from the end of the queue. -/
def leave (e : ℤ) : List (Party G) → Finset (Party G) → Finset (Party G)
  | [], out => out
  | i :: l, out => if (z.cover (among p.disputes (insert i out)) (e - #(insert i out))).isSome then leave e l (insert i out) else out
/-- Picks the next set of holders. -/
def Selector.pick : Selector G × Option (List (Party G)) :=
  let e : ℤ := #(G.members ρ) - G.minBatch ρ; let marked := (p.blamed ++ p.queue ++ p.suspects).toFinset
  let p := if p.suspects ≠ [] ∧ min (G.f ρ : ℤ) e / 2 < #marked + (apart (among p.disputes marked)).length then
    { p with wide := true, suspects := [] } else p
  let p := { p with wide := p.wide ∧ 2 * p.blamed.length < G.f ρ }
  let out := leave p z e p.queue.reverse (p.blamed ++ p.suspects).toFinset; let pairs := among p.disputes out
  let y := (List.range ((apart pairs).length + 1)).reverse.findSome? fun j =>
    let whole := (apart pairs).take j; let ends := whole.foldr (· ∪ ·) ∅; let rest := among pairs ends
    (z.cover rest (e - #out - 2 * j)).map fun U => (whole ++ z.pairs U rest, (G.members ρ \ (out ∪ U ∪ ends)).sort (· ≤ ·))
  (y.filter fun _ => ¬ p.stuck).elim (p, none) fun y => ({ p with matched := y.1, allowed := y.2 }, some (if p.wide then y.2 else y.2.take (G.minBatch ρ)))
/-- Adds further parties to the set W of holders if packing is possible. It gives the parties, the number of slots and the number of
holders, with both numbers 0 for a plain batch. -/
def Selector.widen (W : List (Party G)) : List (Party G) × ℕ × ℕ := let f := G.f ρ; let most := (p.allowed.length + 1 - 2 * f) / 2
  if f < 3 ∨ most < 2 then (W, 0, 0) else let k := ceilDiv 256 (ceilDiv 256 most); (p.allowed.take (max W.length (2 * (f + k) - 1)), k, W.length)

/-- The points of the signers: T named parties of W, or else the T least. -/
def chosenSigners (W : List (Party G)) (T : Finset (Party G)) : Finset ℕ :=
  (if T ⊆ W.toFinset ∧ #T = G.threshold ρ then T else (W.take (G.threshold ρ)).toFinset).image G.point

/-- The finding is sound for cheaters L and faulty parties K: blamed parties cheat, each pair holds a cheater, silent
parties are faulty, and at a misfit the points of all but the cheaters fit. -/
def Finding.Sound (L K : Finset (Party G)) (S : List (Party G)) (y : Finding G) : Prop :=
  (∀ i ∈ y.blamed, i ∈ S ∧ i ∈ L) ∧ (∀ e ∈ y.disputes, #e = 2 ∧ e ⊆ S.toFinset ∧ ¬ Disjoint e L) ∧ (y.silent.Nodup ∧ ∀ i ∈ y.silent, i ∈ S ∧ i ∈ K) ∧
  (∀ x ∈ y.misfit, (fit G.point (S.toFinset \ L) (G.f ρ) x).isSome ∧ fit G.point S.toFinset (G.f ρ) x = none)
/-- The finding is not empty. -/
def Finding.Nonempty (y : Finding G) : Prop := y.blamed ≠ [] ∨ y.disputes ≠ [] ∨ y.silent ≠ [] ∨ y.misfit.isSome
/-- The finding is sound and not empty. -/
def Finding.Fair (L K : Finset (Party G)) (S : List (Party G)) (y : Finding G) : Prop := y.Sound ρ L K S ∧ y.Nonempty
/-- A sound, nonempty finding for a set with holders W among the parties S, where a misfit lies on W. -/
def Finding.FairOn (L K : Finset (Party G)) (W S : List (Party G)) (y : Finding G) : Prop :=
  ({ y with misfit := none } : Finding G).Sound ρ L K S ∧ ({ misfit := y.misfit } : Finding G).Sound ρ L K W ∧ y.Nonempty
/-- The selector's state after n failed sets, each with a sound finding. A set may also sign and fail later, or end by
chance with no finding. -/
inductive History (L K : Finset (Party G)) : ℕ → Selector G → Prop
  | start : History L K 0 {}
  | picks {n p} (z) : History L K n p → History L K n (p.pick ρ z).1
  | signs {n p} : History L K n p → History L K n { p with failed := false }
  | chance {n p S} (z) : History L K n p → (p.pick ρ z).2 = some S → History L K n (Selector.note ρ (p.pick ρ z).1 S {})
  | fails {n p W S y} (z) (b : Bool) : History L K n p → (p.pick ρ z).2 = some W → W <+: S → S <+: (p.pick ρ z).1.allowed →
      y.FairOn ρ L K W S → History L K (n + 1) (Selector.note ρ { (p.pick ρ z).1 with failed := b } W y)
/-- The bound on failed sets for k faulty parties and e = N - max(T, 2 f + 1) spare parties: with κ = ⌊min(f, e) / 2⌋ it
is k if k ≤ κ, then κ + 1 + k if 2 k ≤ e, and else κ + e - k + C(2 k - e + 2, 2). -/
def maxFailures (f e k : ℕ) : ℕ := let κ := min f e / 2
  if k ≤ κ then k else κ + 1 + if 2 * k ≤ e then k else e - k + (2 * k - e + 2).choose 2 - 1
/-- If at most N - max(T, 2 f + 1) parties ever cheat or miss a deadline, at most f of them cheat and findings are sound, the rule blames cheaters alone, always gives a
set, and at most maxFailures sets fail. -/
def SelectionBound : Prop := ∀ (G : Setup) ρ (L K : Finset (Party G)) n p, G.Ok → (G.members ρ).Nonempty → L ⊆ K → K ⊆ G.members ρ → #L ≤ G.f ρ →
  #K + G.minBatch ρ ≤ #(G.members ρ) → History ρ L K n p → (∀ i ∈ p.blamed, i ∈ L) ∧ (∀ z, (p.pick ρ z).2.isSome) ∧ n ≤ maxFailures (G.f ρ) (#(G.members ρ) - G.minBatch ρ) #K
/-- With at most f cheaters in the committee, sound findings and no premise on deadlines, the rule blames cheaters alone and each pair holds one. -/
def SelectionSound : Prop := ∀ (G : Setup) ρ (L : Finset (Party G)) n p, G.Ok → #(L ∩ G.members ρ) ≤ G.f ρ → History ρ L univ n p →
  (∀ i ∈ p.blamed, i ∈ L) ∧ ∀ e ∈ p.disputes, ¬ Disjoint e L
end MoulinHelped
