import Model.PF2.Pool
import Model.PF2.Gen
/-! A pool of keys that never open, whose points depend on tables that are drawn on the way and shown. -/
namespace Skel
open Classical Dist Prog

inductive TQ (J S K : Type) | read (j : J) | encResp (j : J) (s : S) | test (j : J) (s : S) (x : K)
inductive TA (C Y : Type) | tab (c : C) | vals (l : List Y) | bit (b : Bool)
/-- A table for each j, a key for each (j, s), and the len points of the key k at s under the table c. -/
structure TPool (J S C K X : Type) where
  ix : List J
  sx : List S
  tl : Dist C
  c0 : C
  law : Dist K
  k0 : K
  len : Nat
  pts : C → S → K → List X
def isAsk {X J S K : Type} : X ⊕ TQ J S K → Nat | .inl _ => 1 | _ => 0
def isTry {X J S K : Type} : X ⊕ TQ J S K → Nat | .inr (.test ..) => 1 | _ => 0

namespace TPool
variable {J S C K X Y : Type} [DecidableEq J] [DecidableEq S] [DecidableEq K] [DecidableEq X] (P : TPool J S C K X) (uY : List Y)
def fix (c : J → C) : Pool (J × S) K X := ⟨P.ix.flatMap fun j => P.sx.map (j, ·), P.law, P.k0, fun _ => P.len, fun i k => P.pts (c i.1) i.2 k⟩
noncomputable def keys : Dist (J × S → K) := (P.fix fun _ => P.c0).keys
/-- A table is read once, and values come from the oracle. -/
noncomputable def real (κ : J × S → K) (m : Table J C) : X ⊕ TQ J S K → Prog X Y ((Y ⊕ TA C Y) × Table J C)
  | .inl x => .ask x fun y => .ret (.inl y, m)
  | .inr (.read j) => if j ∉ P.ix ∨ look m j ≠ none then Prog.fail else .coin P.tl fun c => .ret (.inr (.tab c), (j, c) :: m)
  | .inr (.encResp j s) => match look m j with
    | some c => if s ∉ P.sx then Prog.fail else (askList (P.pts c s (κ (j, s)))).map fun l => (.inr (.vals l), m)
    | none => Prog.fail
  | .inr (.test j s x) => if look m j = none ∨ s ∉ P.sx then Prog.fail else .ret (.inr (.bit (decide (x = κ (j, s)))), m)
noncomputable def realGame {α : Type} (T : Prog (X ⊕ TQ J S K) (Y ⊕ TA C Y) α) : Prog X Y α :=
  .coin P.keys fun κ => (T.via (P.real κ) []).map Prod.fst
/-- Values are coins, and no test passes. -/
noncomputable def ideal (m : Table (J × S) (List Y)) : X ⊕ TQ J S K → Prog X Y ((Y ⊕ TA C Y) × Table (J × S) (List Y))
  | .inl x => .ask x fun y => .ret (.inl y, m)
  | .inr (.read _) => .coin P.tl fun c => .ret (.inr (.tab c), m)
  | .inr (.encResp j s) => match look m (j, s) with
    | some l => .ret (.inr (.vals l), m)
    | none => .coin (iid (unif uY) P.len) fun l => .ret (.inr (.vals l), ((j, s), l) :: m)
  | .inr (.test ..) => .ret (.inr (.bit false), m)
noncomputable def idealGame {α : Type} (T : Prog (X ⊕ TQ J S K) (Y ⊕ TA C Y) α) : Prog X Y α := (T.via (P.ideal uY) []).map Prod.fst
def Good (e e' m : Rat) : Prop := P.ix.Nodup ∧ P.tl.mass = 1 ∧ ∀ c, (P.fix c).Good e e' m
end TPool
def StmtPoolT : Prop := ∀ (J S C K X Y α : Type) [DecidableEq J] [DecidableEq S] [DecidableEq K] [DecidableEq X] (P : TPool J S C K X)
    (uY : List Y) (e e' m : Rat), uY.Nodup → (∀ y, y ∈ uY) → Nonempty X → Nonempty Y → P.Good e e' m →
  ∀ (T : Prog (X ⊕ TQ J S K) (Y ⊕ TA C Y) α) (a t : Nat), Budget isAsk T a → Budget isTry T t → ∀ g : α → Rat, Test g →
    ((P.realGame T).run (lazy uY) []).E (fun r => g r.1) ≤ ((P.idealGame uY T).run (lazy uY) []).E (fun r => g r.1) + (a * e + t * e' + m)

end Skel
