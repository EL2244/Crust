import LedgerRules.SortBuiltSlot
import LedgerRules.LeakEquivalence
import LedgerRules.PassiveClassExamples
/-! The classes of the passive theorem on the built slot are met: plays of the refusing core and of the node on the built slot that differ under one leak (tests by evaluation).
    P0 is below the floors (Flo); the last test is at stdFour, 16,384 rows, em = true. -/
namespace LedgerRules.PassiveSlot.PassivePlays
open LedgerRules.ChainCircuits LedgerRules.Criterion LedgerRules.Criterion.PlayExamples LedgerRules.Priv.TallyMatch
theorem quadOk_toy : P0.QuadOk false false 2 2 8 :=
  ⟨by constructor <;> first | (intro _; rfl) | decide, ⟨rfl, by decide, by decide, by decide⟩, by simp only [hQuad]; decide, by decide⟩
def le : Term → Term → Bool := ended Term.lt (zero (symOps Term.lt)) (oneQuad (val (symOps Term.lt)))
theorem le_ok : StrictTotal le ∧ ends le := ended_ok ord
abbrev cV := QuadSorting.designQuadV P0 false 2 2 8 false Term (symOps le)
abbrev cN := QuadSorting.nodeQuad P0 false 2 2 8 false Term (symOps le)
variable (cAny : Core Term)
def re : Move (D Term symOps) → Move cAny
  | .plan a b d e f => .plan a b d e f | .join a b _ d => .join a b [] d | .press a b => .press a b | .prove a b d e f g => .prove a b d e f g
  | .job a b d e f => .job a b d e f | .send a b => .send a b | .agg a b d e => .agg a b d e | .mine a b => .mine a b
  | .credit a b d e => .credit a b d e | _ => .nop
def pairRunsQuad (B : List Ev → Bool) (L : Leak) (C : List Role) (a b : List (Move (D Term symOps))) : Bool :=
  (run (symEnv accts C le) (World.start cAny) (a.map (re cAny))).any fun w => (run (symEnv accts C le) (World.start cAny) (b.map (re cAny))).any fun w' =>
    [w, w'].all (fun u => fair .fresh u && !taped u && B u.ev.reverse && u.packs.all (·.isSome)) && L C w.ev.reverse == L C w'.ev.reverse && w.ev != w'.ev
#guard pairRunsQuad cV cls (leakBaseAnd .ancBlock dc) [.pool] (long 0 4 5 []) (long 1 7 3 [])
#guard pairRunsQuad cV (inPas g0) (leakK g0) [.pool, .prover 0] (long 0 4 5 [.prover 0]) (long 1 7 5 [.prover 0])
#guard pairRunsQuad cV cls (leakBaseAnd .ancBlock dc) [.pool] (retry 9 0) (retry 9 1)   -- the retry reads history rows
#guard pairRunsQuad cN (fun x => cls x && inPool g0 x && UnseenMerges.PoolPartsShown.dark [] x) (leakBaseAnd .ancBlock dc) [] (long 0 4 5 []) (long 1 7 3 [])
#guard pairRunsQuad cN (fun x => cls x && inPool g0 x && UnseenMerges.PoolPartsShown.dark [] x) (leakK g0) [] (retry 9 0) (retry 9 1)
/-- two stamps in one block, its exact twin, an empty sibling; l: who is sent the packs -/
def many (j v u : Nat) (l : List Role) : List (Move (D Term symOps)) := sh 0 j v ++ sh 1 0 u ++ [.send 0 l, .send 1 l, .mine 0 [0, 1], .mine 0 [0, 1], .mine 0 []]
def took (x : List Ev) : Bool := x.all fun | .block _ _ _ _ _ _ ok => ok | _ => true
#guard pairRunsQuad cN (fun x => took x && cls x && inPool g0 x && AllowedLeakage.rounded dc x && UnseenMerges.PoolPartsShown.dark [] x) (leakBaseD dc) [] (many 0 4 5 [.pool]) (many 1 7 3 [.pool])
#guard pairRunsQuad cV (fun x => took x && wide allowAll x && rigid [.pool] x.reverse) shapeM [.pool] (many 0 4 5 [.pool]) (many 1 7 3 [.pool])
#guard pairRunsQuad cV (fun x => took x && inActive g0 accts [.pool] x) (leakK g0) [.pool] ((many 0 4 5 [.pool]).take 11) ((many 1 7 3 [.pool]).take 11)
abbrev gL := dialOf .stdFour false 16384
#guard pairRunsQuad (QuadSorting.nodeQuad .stdFour false 13 8 16384 true Term (symOps le)) (fun x => took x && inPool gL x && UnseenMerges.RefuseUnsorted.uncut true x && UnseenMerges.PoolPartsShown.dark [] x) (leakK gL) [] (many 0 4 5 [.pool]) (many 1 7 3 [.pool])
end LedgerRules.PassiveSlot.PassivePlays
