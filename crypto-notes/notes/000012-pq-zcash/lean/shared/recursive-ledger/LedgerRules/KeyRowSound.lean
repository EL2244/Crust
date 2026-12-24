import LedgerRules.KeyRowRelation
import LedgerRules.RelationSound
import LedgerRules.AuthorityOrderingSound
/-! ROWS => L (hash part): the checks hold, the item is itemS, and each ak is the tagged BLAKE3 of a salt and of the words in the blocks that the lane reads. The ring equation is owed by the lane. -/
namespace CompiledCircuits
open LedgerRules.ChainCircuits TowerField RowChecker Leaf
theorem ord_nat (P T d alg) : (ordR P T d alg).Natural := relOf_nat P fun h i => ⟨OIn.cks_hom h P d alg i, itemS_hom h i.1, OIn.ports_hom h i⟩
namespace KeyRowHash
variable {σ : Nat → K} {X : Nat → List K → List K}
abbrev dv (σ : Nat → K) (X : Nat → List K → List K) (x : D Tm) : W4 := decW (V4 ⟨σ, realC, X⟩ x)
theorem v_call (t n fl k p q) : dv σ X (call t n fl k p q) = LedgerRules.ChainCircuits.ByteBridge.cmp (.ofNat t) (LedgerRules.ChainCircuits.ByteBridge.lf n fl) (dv σ X k) (dv σ X p) (dv σ X q) :=
  congrArg decW (.trans (by simp only [V4, mapD, call, CompiledCircuits.outs, v_out]; rfl) (LedgerRules.ChainCircuits.ByteBridge.cmp_eq ..).symm)
attribute [local irreducible] LedgerRules.ChainCircuits.ByteBridge.cmp
theorem v_chunk (t) : ∀ n a f k, dv σ X (chunk t f k (ws a (2 * n + 2))) = LedgerRules.ChainCircuits.ByteBridge.chunk (.ofNat t) 2 f (dv σ X k) ((ws a (2 * n + 2)).map (dv σ X))
  | 0, _, _, _ => v_call ..
  | n + 1, a, f, k => (v_chunk t n (a + 2) 0 _).trans (by rw [v_call]; rfl)
theorem hash100 (net chid t) (g : Nat → W4) : let w := fun a n => (List.range' a n).map g; let p := fun r => LedgerRules.ChainCircuits.ByteBridge.cmp 0 (LedgerRules.ChainCircuits.ByteBridge.lf 64 (4 + r)) LedgerRules.ChainCircuits.ByteBridge.IV
    hashT net chid t (w 2 98) = p 8 (p 0 (LedgerRules.ChainCircuits.ByteBridge.chunk 0 2 0 (tagCv net chid t) (w 2 30)) (LedgerRules.ChainCircuits.ByteBridge.chunk (.ofNat 1) 2 1 LedgerRules.ChainCircuits.ByteBridge.IV (w 32 32))) (p 0 (LedgerRules.ChainCircuits.ByteBridge.chunk (.ofNat 2) 2 1 LedgerRules.ChainCircuits.ByteBridge.IV (w 64 32)) (LedgerRules.ChainCircuits.ByteBridge.chunk (.ofNat 3) 2 1 LedgerRules.ChainCircuits.ByteBridge.IV (w 96 4))) := by
  intro w p
  have l : (tagBlock net chid 0 t ++ w 2 98).length = 100 := by simp [tagBlock, w]
  rw [hashT, LedgerRules.ChainCircuits.ByteBridge.hash, l, show Nat.log2 100 = 6 by decide]
  simp only [LedgerRules.ChainCircuits.ByteBridge.tree, l, List.length_take, List.length_drop, Nat.reducePow, Nat.reduceMul, Nat.reduceLeDiff, Nat.reduceSub, ite_true, ite_false, show min 64 100 = 64 from rfl]; rfl
/-- the key row -/
theorem met (net chid) {k z : W4} : (stm (encW (tagCv net chid LedgerRules.ChainCircuits.DomainTagNumber.ak))).Met realC ((encW k).l ++ (encW z).l) σ ↔
    k = hashT net chid LedgerRules.ChainCircuits.DomainTagNumber.ak ((List.range' 2 98).map fun i => decW (d4 σ (4 * i))) ∧ encW k = d4 σ 0 ∧ encW z = d4 σ 4 := by
  have o : dv σ (fun _ _ => []) (out (encW (tagCv net chid LedgerRules.ChainCircuits.DomainTagNumber.ak))) = hashT net chid LedgerRules.ChainCircuits.DomainTagNumber.ak ((List.range' 2 98).map fun i => decW (d4 σ (4 * i))) := by
    rw [out, v_call, v_call, v_call, v_chunk 0 14, v_chunk 1 15, v_chunk 2 15, v_chunk 3 1, hash100]; simp only [ws, List.map_map]; rfl
  rw [← o]; generalize h : out _ = y
  simp only [Stm.Met, stm, h, zip, D.l, List.forall_mem_cons, v_x2, BitVec.ofNat_eq_ofNat, BitVec.xor_eq_zero_iff, List.map_cons, List.cons_append, List.nil_append, List.cons.injEq, List.map_nil]
  constructor
  · rintro ⟨⟨a, b, c, d, -⟩, e, f, g, i, j, l, m, n, -⟩
    exact ⟨congrArg decW (D.ext (e.symm.trans a) (f.symm.trans b) (g.symm.trans c) (i.symm.trans d) : encW k = _), D.ext e.symm f.symm g.symm i.symm, D.ext j.symm l.symm m.symm n.symm⟩
  · rintro ⟨rfl, a, b⟩
    have a := a.symm; have b := b.symm
    exact ⟨⟨congrArg D.a a, congrArg D.b a, congrArg D.c a, congrArg D.d a, nofun⟩, congrArg D.a a, congrArg D.b a, congrArg D.c a, congrArg D.d a, congrArg D.a b, congrArg D.b b, congrArg D.c b, congrArg D.d b, trivial⟩
end KeyRowHash
/-- the 96 words in the message slots of the blocks b -/
def planes (w : Nat → K) (b : List Nat) : List W4 := (List.range 96).map fun i => decW (d4 w (256 * b.getD (i / 2) 0 + 168 + 4 * (i % 2)))
/-- the salt, read off the assignment by the layout of the key row -/
def keySalt (w : Nat → K) (L : Lay) : List W4 := [8, 12].map fun o => decW (d4 (fun i => ev w (L.var i)) o)
theorem mets_at {c cv} : ∀ (l : List (W4 × W4)) n σs, Mets c (.replicate n (KeyRowHash.stm cv)) ((pairs l).flatMap fun y => (encW y).l) σs →
    ∀ (j : Nat) x, l[j]? = some x → ∃ σ, σs[j]? = some σ ∧ (KeyRowHash.stm cv).Met c ((encW x.1).l ++ (encW x.2).l) σ
  | _ :: _, 0, _, h, _, _, _ => nomatch h
  | _ :: _, _ + 1, σ :: _, h, 0, _, rfl => ⟨σ, rfl, h.1⟩
  | _ :: l, n + 1, _ :: σs, h, j + 1, x, e => mets_at l n σs h.2 j x e
/-- row j's ak hashes copy j's salt and the words that copy j of the lane reads -/
theorem ord_rows {Lg : Calls} (hL : ∀ t lf k p q lo hi, Lg t lf k p q lo hi → realC t lf k p q = (lo, hi)) {I : Inst} {net chid P T d ex n p L gs xb} (cv : I.cv LedgerRules.ChainCircuits.DomainTagNumber.ak = encW (tagCv net chid LedgerRules.ChainCircuits.DomainTagNumber.ak)) (k : checkW P T d I.cv ex n p L gs xb = true)
    {w} (one : w 168 = 1#64) (bk : ∀ b < (parse ex).NB, BK Lg (blk w b)) (rows : ∀ r ∈ table (parse ex) n, r.Holds w) :
    let i := Tr.oin.ofVars (OIn.blankL P T d) (wit L decW w); let A := val I.o
    P.ok (OIn.cks A P d 1 i) ∧ itemS A i.1 = decW (d4 w 169) ∧ ∀ (j : Nat) r, i.2.2.tail[j]? = some r → ∃ g b, gs[j]? = some g ∧ xb[j]? = some b ∧ r.key A = hashT net chid LedgerRules.ChainCircuits.DomainTagNumber.ak (keySalt w g.2 ++ planes w b) := by
  simp only [checkW, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at k
  obtain ⟨q, a, b⟩ := relL_sound (ord_nat P T d 1) hL I.real k.1.1.1 one bk rows
  refine ⟨(live_ok P).1 a.1, a.2.1, fun j r m => ?_⟩
  obtain ⟨_, u, z⟩ := mets_at _ _ _ (a.2.2 ▸ b) j _ ((List.getElem?_map ..).trans (congrArg _ m))
  obtain ⟨c, rfl⟩ := List.getElem?_eq_some_iff.1 u
  rw [List.getElem_map, cv] at z; rw [List.length_map] at c
  have x := k.2 (gs[j], xb[j]'(by omega)) (List.mem_iff_getElem.2 ⟨j, by simp; omega, by simp⟩)
  simp only [KeyRowHash.placed, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, List.mem_range] at x
  refine ⟨_, _, List.getElem?_eq_getElem c, List.getElem?_eq_getElem (by omega : j < xb.length), ((KeyRowHash.met net chid).1 z).1.trans (congrArg (hashT _ _ _ <| _ :: _ :: ·) ?_)⟩
  rw [planes, List.range'_eq_map_range, List.map_map]
  refine List.map_congr_left fun i h => congrArg decW ?_
  have h : i < 96 := List.mem_range.1 h
  have e : ∀ t < 4, ev w (gs[j].2.var (4 * (4 + i) + t)) = w (256 * (xb[j]'(by omega)).getD (i / 2) 0 + 168 + 4 * (i % 2) + t) := fun t s => by
    rw [show 4 * (4 + i) + t = 16 + (4 * i + t) by omega, x.2 _ (by omega), ev_vr, show (4 * i + t) / 8 = i / 2 by omega]; congr 1; omega
  exact D.ext (e 0 (by omega)) (e 1 (by omega)) (e 2 (by omega)) (e 3 (by omega))
end CompiledCircuits
#print axioms CompiledCircuits.KeyRowHash.met
#print axioms CompiledCircuits.ord_rows
