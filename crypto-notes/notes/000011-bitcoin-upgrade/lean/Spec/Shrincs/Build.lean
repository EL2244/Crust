import Spec.Shrincs.Lemmas
import Spec.ManyKeys
/-! The scheme, and how a key's values are made. -/
namespace Upgrade.Shrincs
open ManyKeys

/-- SHRINCS for messages of at most `n` bytes, with up to `tries` tries for a stateless randomizer. -/
@[reducible] noncomputable def scheme (n tries : ℕ) : Scheme Word where
  Pos := Pos
  Tw := Tw
  Ad := Ad
  Seed := Seed
  KL := KL
  KF := KF
  Msg := Msg n
  Str := Str n
  RL := Word
  RF := Word
  DL := Digest
  DF := Digest
  counters := 2 ^ 16
  tries := tries
  seedV _ := .skSeed
  seedL := .skPrf
  seedF := .skPrf
  ar := Tw.ar
  out := Tw.out
  ins := Tw.ins
  rootL := .xmssNode 4 0 9 0
  rootF := .fxmssNode 255 0
  bind u pk := ⟨fun m => ⟨bound u pk m, length_bound u pk m⟩, fun m m' e => bound_inj u pk m m' (congrArg (·.1) e)⟩
  ends | .inl k => .wotsTwPk k | .inr p => .wotsCPk p
  len _ := 15
  link | .inl k => .wotsTwLink k | .inr p => .wotsCLink p
  step | .inl k => .wotsTwHash k | .inr p => .wotsCHash p
  digit | .inl _, y, c => fin _ (wotsTwIndex y c) | .inr _, y, c => fin _ (base2b y 128 4 c)
  grindL _ := False
  cap _ := 2 ^ 16
  accept _ y := digitSum y = 240
  path | .inl (l, t, k) => xmssPath l t 9 0 k | .inr p => fxmssPath (255 - p.1.1) p.1.1 p.1.2
  top | .inl (l, t, _) => .xmssNode l t 9 0 | .inr _ => .fxmssNode 255 0
  signs k := if k.1 = 0 then .forsRoot k.2.1 k.2.2 else .xmssNode (k.1 - 1) (fin _ (k.2.1 * 512 + k.2.2)) 9 0
  allowed _ := True
  few d := .hash (.forsRoots (fin _ (digestTree d)) (fin _ (digestPair d))) fun j =>
    forsPlan (fin _ (digestTree d)) (fin _ (digestPair d)) (forsIndex d j) 13
  opens d := (List.range 10).flatMap fun j =>
    .forsSk (fin _ (digestTree d)) (fin _ (digestPair d)) (fin _ (forsIndex d j)) :: (List.range 13).map fun z =>
      .forsNode (fin _ (digestTree d)) (fin _ (digestPair d)) (fin _ z) (fin _ (forsIndex d j / 2 ^ z ^^^ 1))
  pad _ := []
  route d := hypertree 5 0 (digestTree d) (digestPair d)
  inner | .forsSk .. | .forsNode .. => True | _ => False

/-- What stands at a position of the stateful tree. -/
inductive Place
  | leaf
  | node
  | const (v : Word)

/-- What stands at a node of a stateless layer. -/
inductive Cut
  | kept
  | prf
  | const (v : Word)

/-- The choices that make a key: the stateful tree, the pruning, the signature limit. -/
structure Build where
  tree : Fin 256 → Fin (2 ^ 64) → Place
  cut : Fin 5 → Tree → Fin 10 → Pair → Cut
  limit : ℕ

/-- How each value is made. A place that cannot hold a leaf or a node holds 0. -/
noncomputable def Build.dfn (B : Build) (n tries : ℕ) : Pos → Def (scheme n tries)
  | .wotsTwLink k c j => j.cases (.prf (.wotsTwPrf k c)) fun j => .hash (.wotsTwHash k c j)
  | .xmssNode l t z i =>
    match B.cut l t z i with
    | .kept => z.cases (.hash (.wotsTwPk (l, t, i))) fun z => .hash (.xmssTree l t z i)
    | .prf => .prf (.pruned l t z i)
    | .const v => .const v
  | .forsSk t k i => .prf (.forsPrf t k i)
  | .forsNode t k z i => z.cases (.hash (.forsLeaf t k i)) fun z => .hash (.forsTree t k z i)
  | .forsRoot t k => .hash (.forsRoots t k)
  | .wotsCLink p c j => j.cases (.prf (.wotsCPrf p c)) fun j => .hash (.wotsCHash p c j)
  | .fxmssNode z i =>
    match B.tree z i with
    | .leaf => if h : z.val < 255 ∧ i.val < 2 ^ (255 - z.val) then .hash (.wotsCPk ⟨(⟨z, h.1⟩, i), h.2⟩) else .const 0
    | .node => z.cases (.const 0) fun z => .hash (.fxmssTree z i)
    | .const v => .const v

def Pos.rank : Pos → ℕ
  | wotsTwLink _ _ j | wotsCLink _ _ j => j
  | xmssNode _ _ z _ => 16 + z
  | forsSk .. => 0
  | forsNode _ _ z _ => 1 + z
  | forsRoot .. => 15
  | fxmssNode z _ => 16 + z

/-- The trees of the specification: balanced (shape 1) or unbalanced (shape 0), of the given depth. -/
def fxmss (shape depth : ℕ) (height : Fin 256) (index : Fin (2 ^ 64)) : Place :=
  if 255 - height.val = depth ∨ (shape = 0 ∧ index = 1) then .leaf else .node

end Upgrade.Shrincs
