import MoulinHelped.Model.Selection
/-! # Witnesses and controls for blame by decoding and the selection rule

The witnesses show that the premises of the bound can hold, that one case meets it exactly, and that maxFailures is 2,
49 and 967 at (f, e, k) = (1, 2, 1), (8, 8, 8) and (42, 42, 42). Each control drops one test or premise and gives a
history in which an honest party is blamed or no set is left. -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Ablation.Judge
open Classical Finset
variable {G : Setup}

/-- The premises of the bound on failed sets for committee ρ, with the cheaters L and the parties K that ever cheat or
miss a deadline. -/
def Premises (G : Setup) (ρ : ℕ) (L K : Finset (Party G)) : Prop :=
  G.Ok ∧ (G.members ρ).Nonempty ∧ L ⊆ K ∧ K ⊆ G.members ρ ∧ #L ≤ G.f ρ ∧ #K + G.minBatch ρ ≤ #(G.members ρ)
/-- A finding that is a misfit alone. -/
def misfitOnly (x : Party G → Vals) : Finding G := { misfit := some x }
/-- One step under these premises: a reachable state p of the planner gives the set S, and y is a sound finding on S. -/
def Step (G : Setup) (ρ : ℕ) (L K : Finset (Party G)) (p : Selector G) (z : Search G) (S : List (Party G)) (y : Finding G) :
    Prop :=
  Premises G ρ L K ∧ (∃ n, History ρ L K n p) ∧ (p.pick ρ z).2 = some S ∧ y.Fair ρ L K S

/-- The bound is met: on four parties with threshold 3 and one cheater it is 3, and three sets can fail. -/
def Exact : Prop := ∃ (G : Setup) (ρ : ℕ) (L K : Finset (Party G)) (p : Selector G), Premises G ρ L K ∧ #(G.members ρ) = 4 ∧ G.minBatch ρ = 3 ∧ #L = 1 ∧
  #K = 1 ∧ maxFailures (G.f ρ) (#(G.members ρ) - G.minBatch ρ) #K = 3 ∧ History ρ L K (maxFailures (G.f ρ) (#(G.members ρ) - G.minBatch ρ) #K) p
/-- A set fails with a misfit alone, the decoder names one cheater of it, and the planner notes that name. -/
def Named : Prop := ∃ (G : Setup) (ρ : ℕ) (L K : Finset (Party G)) (p : Selector G) (z : Search G) (S : List (Party G))
    (x : Party G → Vals) (i : Party G), Step G ρ L K p z S (misfitOnly x) ∧ i ∈ L ∧
  blameByDecoding ρ (p.pick ρ z).1 S x (S.length + 1) p.blamed = (p.blamed ++ [i], none) ∧
  (Selector.note ρ (p.pick ρ z).1 S (misfitOnly x)).blamed = p.blamed ++ [i]
/-- A set fails with a misfit alone, the decoder names nobody, and the planner makes a cheater a suspect. -/
def Suspects : Prop := ∃ (G : Setup) (ρ : ℕ) (L K : Finset (Party G)) (p : Selector G) (z : Search G) (S : List (Party G))
    (x : Party G → Vals), Step G ρ L K p z S (misfitOnly x) ∧
  (blameByDecoding ρ (p.pick ρ z).1 S x (S.length + 1) p.blamed).1 = p.blamed ∧
  (Selector.note ρ (p.pick ρ z).1 S (misfitOnly x)).suspects ≠ [] ∧
  (∀ i ∈ (Selector.note ρ (p.pick ρ z).1 S (misfitOnly x)).suspects, i ∈ L) ∧
  (Selector.note ρ (p.pick ρ z).1 S (misfitOnly x)).wide = false
/-- A set of t parties fails with a misfit alone, and the planner turns to larger sets. -/
def Wide : Prop := ∃ (G : Setup) (ρ : ℕ) (L K : Finset (Party G)) (p : Selector G) (z : Search G) (S : List (Party G))
    (x : Party G → Vals), Step G ρ L K p z S (misfitOnly x) ∧
  S.length = G.minBatch ρ ∧ (p.pick ρ z).1.wide = false ∧ (Selector.note ρ (p.pick ρ z).1 S (misfitOnly x)).wide = true
def High : Prop := ∃ (G : Setup) (ρ : ℕ) (L K : Finset (Party G)) (p : Selector G) (z : Search G) (S : List (Party G))
    (x : Party G → Vals), Step G ρ L K p z S (misfitOnly x) ∧ #(G.members ρ) = 7 ∧ G.threshold ρ = 3 ∧ G.f ρ = 2 ∧
  S.length = G.minBatch ρ ∧ (blameByDecoding ρ (p.pick ρ z).1 S x (S.length + 1) p.blamed).1 = p.blamed ∧
  (Selector.note ρ (p.pick ρ z).1 S (misfitOnly x)).suspects ≠ [] ∧
  (∀ i ∈ (Selector.note ρ (p.pick ρ z).1 S (misfitOnly x)).suspects, i ∈ L) ∧
  (Selector.note ρ (p.pick ρ z).1 S (misfitOnly x)).wide = false
/-- Three values of the bound. -/
def Most : Prop := maxFailures 1 2 1 = 2 ∧ maxFailures 8 8 8 = 49 ∧ maxFailures 42 42 42 = 967

/-- A copy of the decoder with two flags. With keep cleared it also decodes on the points of named parties. With test
cleared it names parties without the test on their count. -/
def judgeC (keep test : Bool) (ρ : ℕ) (p : Selector G) (S : List (Party G)) (x : Party G → Vals) :
    ℕ → List (Party G) → List (Party G) × Option (Party G → Twin)
  | 0, named => (named, none)
  | n + 1, named => let s := S.filter (· ∉ named)
    (misfitValue ρ x s).elim (named, none) fun v =>
      let X := p.matched.filter (Disjoint · named.toFinset)
      let Y := (if keep then s else S).filter fun i => ∀ e ∈ X, i ∉ e
      match decode ρ v Y with
      | some c => if test ∧ (Y.length - (off ρ v c Y).length : ℤ) < 2 * G.f ρ + 1 - named.length - X.length then
            (named, some v)
          else judgeC keep test ρ p S x n (named ++ off ρ v c s)
      | none => (named, some v)
/-- A copy of the planner's note. With above cleared it names a party at f dispute pairs, and not above f. -/
def noteC (keep test above : Bool) (ρ : ℕ) (p : Selector G) (S : List (Party G)) (y : Finding G) : Selector G :=
  let pairs := y.disputes.foldl (fun l e => if e ∈ l then l else l ++ [e]) p.disputes
  let many := ((G.members ρ).sort (· ≤ ·)).filter fun i => if above then G.f ρ < pairs.countP (i ∈ ·) else G.f ρ ≤ pairs.countP (i ∈ ·)
  let named := p.blamed ++ ((y.blamed ++ many).toFinset \ p.blamed.toFinset).sort (· ≤ ·)
  let (named, value) := y.misfit.elim (named, none) fun x => judgeC keep test ρ p S x (S.length + 1) named
  let p' := { p with failed := true, disputes := pairs, blamed := named, queue := p.queue.filter (· ∉ y.silent) ++ y.silent }
  match value with
  | none => p'
  | some v => if p.blamed.length < named.length then p' else
    match if p.wide then none else decode ρ v S with
    | some c => { p' with suspects := p.suspects ++ off ρ v c S }
    | none => if p.wide then { p' with stuck := p'.queue = [], queue := p'.queue.tail } else { p' with wide := true, suspects := [] }
/-- The reachable states of the planner, with the note nt. -/
inductive LifeC (nt : Selector G → List (Party G) → Finding G → Selector G) (ρ : ℕ) (L K : Finset (Party G)) :
    ℕ → Selector G → Prop
  | start : LifeC nt ρ L K 0 {}
  | picks {n p} (z : Search G) : LifeC nt ρ L K n p → LifeC nt ρ L K n (p.pick ρ z).1
  | signs {n p} : LifeC nt ρ L K n p → LifeC nt ρ L K n { p with failed := false }
  | chance {n p S} (z : Search G) : LifeC nt ρ L K n p → (p.pick ρ z).2 = some S → LifeC nt ρ L K n (nt (p.pick ρ z).1 S {})
  | fails {n p W S y} (z : Search G) (b : Bool) : LifeC nt ρ L K n p → (p.pick ρ z).2 = some W → W <+: S →
      S <+: (p.pick ρ z).1.allowed → y.FairOn ρ L K W S →
      LifeC nt ρ L K (n + 1) (nt { (p.pick ρ z).1 with failed := b } W y)
/-- Soundness of names and pairs for the copy, with at most f + extra cheaters in the committee. -/
def SureC (keep test above : Bool) (extra : ℕ) : Prop := ∀ (G : Setup) ρ (L : Finset (Party G)) n p, G.Ok →
  #(L ∩ G.members ρ) ≤ G.f ρ + extra → LifeC (noteC keep test above ρ) ρ L univ n p →
  (∀ i ∈ p.blamed, i ∈ L) ∧ ∀ e ∈ p.disputes, ¬ Disjoint e L
/-- The bound on failed sets, with at most n - t + extra faulty parties. -/
def BoundedC (extra : ℕ) : Prop := ∀ (G : Setup) ρ (L K : Finset (Party G)) n p, G.Ok → (G.members ρ).Nonempty → L ⊆ K →
  K ⊆ G.members ρ → #L ≤ G.f ρ → #K + G.minBatch ρ ≤ #(G.members ρ) + extra → History ρ L K n p →
  (∀ i ∈ p.blamed, i ∈ L) ∧ (∀ z, (p.pick ρ z).2.isSome) ∧ n ≤ maxFailures (G.f ρ) (#(G.members ρ) - G.minBatch ρ) #K
/-- With the flags set and no extra party, each copy is the definition of the statement. -/
def Same : Prop :=
  (∀ (G : Setup) ρ (p : Selector G) S x n named, judgeC true true ρ p S x n named = blameByDecoding ρ p S x n named) ∧
  (∀ (G : Setup) ρ (p : Selector G) S y, noteC true true true ρ p S y = Selector.note ρ p S y) ∧
  (∀ (G : Setup) ρ (L K : Finset (Party G)) n p, LifeC (Selector.note ρ) ρ L K n p ↔ History ρ L K n p) ∧
  (SureC true true true 0 ↔ SelectionSound) ∧ (BoundedC 0 ↔ SelectionBound)

/-- With at most f + extra cheaters, the note nt comes to name an honest party. -/
def HonestNamed (nt : ∀ G : Setup, ℕ → Selector G → List (Party G) → Finding G → Selector G) (extra : ℕ) : Prop :=
  ∃ (G : Setup) (ρ : ℕ) (L : Finset (Party G)) (n : ℕ) (p : Selector G), G.Ok ∧ #(L ∩ G.members ρ) ≤ G.f ρ + extra ∧ LifeC (nt G ρ) ρ L univ n p ∧
    ∃ i ∈ p.blamed, i ∉ L
/-- Control: decoding on the points of named parties names an honest party. -/
def CountNamed : Prop := HonestNamed (fun _ ρ => noteC false true true ρ) 0
/-- Control: naming without the test on the count names an honest party. -/
def NoTest : Prop := HonestNamed (fun _ ρ => noteC true false true ρ) 0
/-- Control: naming at f dispute pairs names an honest party. -/
def AtF : Prop := HonestNamed (fun _ ρ => noteC true true false ρ) 0
/-- Control: one more cheater gets an honest party named. -/
def MoreCheaters : Prop := HonestNamed (fun _ ρ => Selector.note ρ) 1
/-- Control: with n - t + 1 faulty parties the planner can run out of sets. -/
def MoreSilent : Prop := ∃ (G : Setup) (ρ : ℕ) (L K : Finset (Party G)) (n : ℕ) (p : Selector G) (z : Search G), G.Ok ∧ (G.members ρ).Nonempty ∧ L ⊆ K ∧ K ⊆ G.members ρ ∧
  #L ≤ G.f ρ ∧ #K + G.minBatch ρ = #(G.members ρ) + 1 ∧ History ρ L K n p ∧ (p.pick ρ z).2 = none

/-- Each copy with one flag cleared is false, and so are the claims with one more cheater or faulty party. -/
def Breaks : Prop := ¬ SureC false true true 0 ∧ ¬ SureC true false true 0 ∧ ¬ SureC true true false 0 ∧
  ¬ SureC true true true 1 ∧ ¬ BoundedC 1

/-- All witnesses and controls of the selection. -/
def All : Prop := Exact ∧ Named ∧ Suspects ∧ Wide ∧ Most ∧ Same ∧ CountNamed ∧ NoTest ∧ AtF ∧ MoreCheaters ∧ MoreSilent ∧
  Breaks ∧ High
end MoulinHelped.Ablation.Judge
