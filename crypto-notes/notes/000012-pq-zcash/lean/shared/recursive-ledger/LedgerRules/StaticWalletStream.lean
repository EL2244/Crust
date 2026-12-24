import LedgerRules.HeaderBinding
import LedgerRules.StaticMemo
/-! The stream of a static wallet: for every block all bodies, stamp words and mints, tested on the header's block word. -/
namespace LedgerRules.ChainCircuits.PS
open List HeaderBytes
variable (P : Par) (o : Ops W4)
structure Str where
  bs : List (Body W4)
  st : List W4
  ms : List Mint
instance (b : Body W4) : Decidable (b.wf P) := by unfold Body.wf; infer_instance
def Str.ws (x : Str) := x.bs.map (wtxid o P · .z)
def Str.rest (x : Str) := x.st ++ x.ms.map (mintCm o)
def Str.nl (x : Str) := (x.bs.flatMap (·.leaves)).length + x.ms.length
def Str.ok (x : Str) (r : W4) : Bool := x.bs.all (·.wf P) && x.ms.all (·.1 < 2 ^ 256) && x.nl + x.st.length < 2 ^ 64 && blkRoot o (x.ws P o) (x.rest o) x.nl == r
def Str.calls (x : Str) : List Cl := (DomainTagNumber.wh, [(val o).pk (.ofNat (x.ws P o).length) (.ofNat (x.rest o).length) (.ofNat x.nl) 0, tree o DomainTagNumber.wb (x.ws P o ++ x.rest o)]) ::
  (treeC o DomainTagNumber.wb (x.ws P o ++ x.rest o) ++ (x.bs.flatMap (bodyCl P o .z) ++ x.ms.flatMap (mintCl o)))
/-- the block's own stream has the header's word -/
theorem own_root (s : St W4 X) (l ms) : let x : Str := ⟨txs l, l.map (stampW P o), ms⟩
    blkRoot o (x.ws P o) (x.rest o) x.nl = (header P o s l ms).2 := by
  simp only [header, Str.ws, Str.rest, Str.nl, blkRest, wtxids, txs, Blk.leaves, map_flatMap, map_map, flatMap_assoc, flatMap_map,
    flatten_eq_flatMap, Function.comp_def, id]
variable {P o}
/-- One word, one stream: a server cannot drop, add, repeat or change a body or mint -/
theorem stream_bind (n : NumInj o) (on : ∀ c, P.off c = false) (hC : 0 < P.C) {x y : Str} {r} (a : x.ok P o r = true) (b : y.ok P o r = true) :
    x = y ∨ ∃ c ∈ x.calls P o, ∃ d ∈ y.calls P o, c ≠ d ∧ o.H c.1 c.2 = o.H d.1 d.2 := or_clash fun h => by
  have le : ∀ l : List (Body W4), l.length ≤ (l.flatMap (·.leaves)).length := fun l => by
    induction l with | nil => exact Nat.le_refl _ | cons => simp_all [Body.leaves]; omega
  simp only [Str.ok, Bool.and_eq_true, all_eq_true, decide_eq_true_eq, beq_iff_eq] at a b
  have g := h.hd (a.2.trans b.2.symm); simp only [cons.injEq, and_true] at g
  have := le x.bs; have := le y.bs; have := a.1.2; have := b.1.2
  have l1 := ofNat_inj (by simp [Str.ws, Str.nl] at *; omega) (by simp [Str.ws, Str.nl] at *; omega) (n.pk g.1).1
  have l2 := ofNat_inj (by simp [Str.rest, Str.nl] at *; omega) (by simp [Str.rest, Str.nl] at *; omega) (n.pk g.1).2.1
  have l3 := ofNat_inj (by omega) (by omega) (n.pk g.1).2.2.1
  obtain ⟨e1, e2⟩ := append_inj (h.tl.l.tree (by rw [length_append, length_append, l1, l2]) g.2) l1
  have e1 := map_inj (fun u p v q g => (body_bind n on hC (a.1.1.1 u p) (b.1.1.1 v q)
    (h.tl.r.l.mono (fun _ m => mem_flatMap.2 ⟨_, p, m⟩) fun _ m => mem_flatMap.2 ⟨_, q, m⟩) g).1) e1
  obtain ⟨e2, e3⟩ := append_inj' e2 (by simp only [Str.nl, e1] at l3; simp; omega)
  have e3 := map_inj (fun u p v q => mint_bind n (a.1.1.2 u p) (b.1.1.2 v q)
    (h.tl.r.r.mono (fun _ m => mem_flatMap.2 ⟨_, p, m⟩) fun _ m => mem_flatMap.2 ⟨_, q, m⟩)) e3
  cases x; cases y; simp_all
end LedgerRules.ChainCircuits.PS
#print axioms LedgerRules.ChainCircuits.PS.stream_bind
