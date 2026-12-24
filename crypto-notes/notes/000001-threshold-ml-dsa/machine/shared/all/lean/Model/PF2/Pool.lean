import Model.Skel.Multi
import Model.Skel.First
/-! A pool of hidden keys, each with points of the oracle. -/
namespace Skel
open Classical Dist Prog

inductive PQ (I K : Type) | encResp (i : I) | opn (i : I) | test (i : I) (x : K)
inductive PA (K Y : Type) | vals (l : List Y) | key (k : K) (l : List Y) | bit (b : Bool)
/-- Indices, the law of a key, and the len i points of the key k at index i. -/
structure Pool (I K X : Type) where
  ix : List I
  law : Dist K
  k0 : K
  len : I → Nat
  pts : I → K → List X
def PQ.at {I K : Type} : PQ I K → I | .encResp i => i | .opn i => i | .test i _ => i
def isOracle {X I K : Type} : X ⊕ PQ I K → Nat | .inl _ => 1 | _ => 0
def isTest {X I K : Type} : X ⊕ PQ I K → Nat | .inr (.test ..) => 1 | _ => 0
def askList {X Y : Type} : List X → Prog X Y (List Y)
  | [] => .ret []
  | x :: l => .ask x fun y => (askList l).map (y :: ·)

namespace Pool
variable {I K X Y : Type} [DecidableEq I] [DecidableEq K] [DecidableEq X] (P : Pool I K X) (uY : List Y)
/-- The true pool: keys are drawn at the start, and values are read from the oracle. -/
noncomputable def real (κ : I → K) : X ⊕ PQ I K → Prog X Y ((Y ⊕ PA K Y) × (I → K))
  | .inl x => .ask x fun y => .ret (.inl y, κ)
  | .inr q => if q.at ∉ P.ix then Prog.fail else match q with
    | .encResp i => (askList (P.pts i (κ i))).map fun l => (.inr (.vals l), κ)
    | .opn i => (askList (P.pts i (κ i))).map fun l => (.inr (.key (κ i) l), κ)
    | .test i x => .ret (.inr (.bit (decide (x = κ i))), κ)
noncomputable def keys : Dist (I → K) := prodF (fun _ => P.law) (fun _ => P.k0) P.ix
noncomputable def realGame {α : Type} (T : Prog (X ⊕ PQ I K) (Y ⊕ PA K Y) α) : Prog X Y α :=
  .coin P.keys fun κ => (T.via P.real κ).map Prod.fst
/-- Written points, values by index, and opened keys. -/
structure St (I K X Y : Type) where
  ov : Table X Y := []
  vals : Table I (List Y) := []
  opened : Table I K := []
noncomputable def valsAt (s : St I K X Y) (i : I) : Dist (List Y × St I K X Y) :=
  match look s.vals i with
  | some l => .pure (l, s)
  | none => (iid (unif uY) (P.len i)).map fun l => (l, { s with vals := (i, l) :: s.vals })
/-- The ideal pool: values are coins, a key is drawn when it opens and its points are written, a closed key passes no test. -/
noncomputable def ideal (s : St I K X Y) : X ⊕ PQ I K → Prog X Y ((Y ⊕ PA K Y) × St I K X Y)
  | .inl x => match look s.ov x with | some y => .ret (.inl y, s) | none => .ask x fun y => .ret (.inl y, s)
  | .inr q => if q.at ∉ P.ix then Prog.fail else match q with
    | .encResp i => .coin (P.valsAt uY s i) fun r => .ret (.inr (.vals r.1), r.2)
    | .opn i => .coin (P.valsAt uY s i) fun r => match look s.opened i with
      | some k => .ret (.inr (.key k r.1), r.2)
      | none => .coin P.law fun k => .ret (.inr (.key k r.1),
          { r.2 with ov := (P.pts i k).zip r.1 ++ r.2.ov, opened := (i, k) :: r.2.opened })
    | .test i x => .ret (.inr (.bit (decide (look s.opened i = some x))), s)
noncomputable def idealGame {α : Type} (T : Prog (X ⊕ PQ I K) (Y ⊕ PA K Y) α) : Prog X Y α :=
  (T.via (P.ideal uY) {}).map Prod.fst
/-- e bounds the chance that a point belongs to some key, e' that of one key, and m that points of two indices meet. -/
structure Good (e e' m : Rat) : Prop where
  nodup : P.ix.Nodup
  mass : P.law.mass = 1
  pts : ∀ i k, (P.pts i k).length = P.len i ∧ (P.pts i k).Nodup
  hit : ∀ x, lsum P.ix (fun i => P.law.Pr fun k => decide (x ∈ P.pts i k)) ≤ e
  one : ∀ x, P.law.Pr (fun k => decide (x = k)) ≤ e'
  meet : P.keys.Pr (fun κ => decide (∃ i ∈ P.ix, ∃ j ∈ P.ix, i ≠ j ∧ ∃ x ∈ P.pts i (κ i), x ∈ P.pts j (κ j))) ≤ m
end Pool
def StmtPool : Prop := ∀ (I K X Y α : Type) [DecidableEq I] [DecidableEq K] [DecidableEq X] (P : Pool I K X) (uY : List Y) (e e' m : Rat), uY.Nodup → (∀ y, y ∈ uY) → Nonempty X → Nonempty Y → P.Good e e' m →
  ∀ (T : Prog (X ⊕ PQ I K) (Y ⊕ PA K Y) α) (a t : Nat), Budget isOracle T a → Budget isTest T t → ∀ (τ : Table X Y) (g : α → Rat), Test g →
    ((P.realGame T).run (lazy uY) τ).E (fun r => g r.1) ≤
      ((P.idealGame uY T).run (lazy uY) τ).E (fun r => g r.1) + ((a + τ.length : Nat) * e + t * e' + m)

end Skel
