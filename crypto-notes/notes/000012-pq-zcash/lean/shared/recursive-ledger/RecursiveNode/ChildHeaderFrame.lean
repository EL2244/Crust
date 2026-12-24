import LedgerRules.RecursiveNodeFrame
/-! The recursive design: the frame of a node whose child j has a header of k[j] words (plain leaves 10; the cache's, the pool's, the closers' ids differ), and the wrap. -/
namespace CompiledCircuits.FrameRows
open TowerField RowChecker Leaf
/-- keyed BLAKE3 of k words, 8 < k <= 16 or 128 < k <= 256 -/
def kx {α : Type} (f : Nat → Nat → Nat → D α → D α → D α → D α) (z : α) (k : Nat) (m : Nat → α) (y : D α) : D α :=
  if k ≤ 16 then f 0 (8 * (k - 8)) 26 (f 0 64 17 y (q4 z k m 0) (q4 z k m 4)) (q4 z k m 8) (q4 z k m 12) else kh f z k m y
def ln (k : List Nat) (o : Nat) : Nat := k.getD (o / 1000 - 1) 0
def stmK (g : Cfg) (k : List Nat) : Stm := { stm g with port := (v4 300).l ++ g.ks.flatMap fun o => (v4 (o + 6)).l ++ (kx fT (cs 0) (ln k o) (fun i => v (o + i)) (mapD cs g.ka)).l ++ [v o, v (o + 1)] }
def checkK (g : Cfg) (k : List Nat) (b : ByteArray) (cap : Nat) (p : Prog) (L : Lay) : Bool := let T := tableC b; CompiledCircuits.check T cap (stmK g k) (index T).find p L
/-- root = H_item(child's root, 0) -/
def wrapR : Rel LedgerRules.ChainCircuits.Ck := ⟨fun _ _ => [], fun _ v => v.w 0, fun A v => [A.H LedgerRules.ChainCircuits.DomainTagNumber.it [v.w 1, A.z], v.w 1]⟩
end CompiledCircuits.FrameRows
