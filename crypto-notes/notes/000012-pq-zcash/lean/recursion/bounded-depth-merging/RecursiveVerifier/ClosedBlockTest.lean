import RecursiveVerifier.NodeRelationTests
import RecursiveVerifier.CounterCensus
import RecursiveVerifier.ProductWeightTable
import LedgerRules.SpanNarrowBlocks
import LedgerRules.UpgradeSchedule
import Words.Shake
/-! The capped recursive design: THE closed test of the block data k, the seven compiled circuits b and their key. d and e are advice. -/
namespace CompiledCircuits.Cfg
open LedgerRules.ChainCircuits LedgerRules.BackendDecider List
variable (c : Cfg) (k : ByteArray) (b : ℕ → ByteArray) (d : AdC) (e : ℕ → RecursiveVerifier.CounterCensus.Adv) (key : W4)
/-- SHAKE256 of (2, "td", chaining value of tag 1032) -/
def tau7 (j : ℕ) : TowerField.K := ((Words.shake256 8 ([2, 116, 100] ++ (tagCv c.nt c.chid 1032).bytes)).getD j 0).toBitVec
def ndC : ℕ → RecursiveVerifier.NodeText.Nd := nd7 (Leaf.d4 c.tau7 0) (Leaf.d4 c.tau7 4)
def sh7 (i : ℕ) : RecursiveVerifier.NodeText.Sp × ℕ := if i < 5 then (RecursiveVerifier.NodeText.spZ, 862) else if i < 7 then (RecursiveVerifier.NodeText.spY, 1690) else (RecursiveVerifier.NodeText.spS, 547)
def zb7 (i : ℕ) : ℕ := if i < 7 then 64 else 0
def nb7 (i : ℕ) : ℕ := if 4 < i ∧ i < 7 then 13 else 12
def capPair (i : ℕ) : ℕ := wd (b i) 2 - wd (b i) 1
def reg7 (i : ℕ) : Sp := let N := c.ndC i; let s := (sh7 i).1
  ⟨i, N.lo, N.hi, N.kids.length, 3, #[s.nb, s.R, 1, 2 + s.zk.toNat, s.ns, 1, s.dm * 2 ^ 32 + 2 ^ s.mm * s.H, 2, s.k0, s.d0, s.t0, s.g0, s.kk, s.d1, s.t1, s.g1, s.r + 1, (sh7 i).2, s.mm], b i⟩
/-- the key of the compiled circuits: as BackendDecider.regKey, with the head word 0 -/
def keyTop : Ws := b2 0x6765727170 ((#[0] : Ws) ++ ka ++ (par hsh (wide k)).flatten ++ words (k.extract (8 * (ko k)[6]!) k.size) ++
  (par (fun i => let s := c.reg7 b i; #[s.id, s.r0, s.r1, s.ch, s.ib].map (·.toUInt64) ++ s.dig k) ids7.toArray).flatten)
def one7 (i : ℕ) : Bool := (RecursiveVerifier.ProductDecider.cOk (b i) (zb7 i) (nb7 i) && wd (b i) 2 ≤ 2 ^ nb7 i) && RecursiveVerifier.NodeText.check (c.ndC i) (b i) (capPair b i) (d.f i).1 (d.f i).2 &&
  c.app7 d (b i) (capPair b i) i && RecursiveVerifier.CounterCensus.cenN (c.ndC i) (d.f i).2 (b i) (capPair b i) (e i)
/-- the closed test; child ids are positive and have 3 bits, the children are 1 to 6, and the id 7 has the empty file -/
def capOk : Bool := (c.next c && c.G.port.length = 8 && 2 ^ c.d ≤ c.r) && (RecursiveVerifier.ProductDecider.kOk k && blkEq k && (b 7).size = 0 && c.keyTop k b = ws4 key) && (par (c.one7 b d e) ids7.toArray).all id
variable {c k b d e key}
attribute [local irreducible] next G RecursiveVerifier.ProductDecider.kOk blkEq keyTop RecursiveVerifier.ProductDecider.cOk RecursiveVerifier.NodeText.check app7 RecursiveVerifier.CounterCensus.cenN ndC
theorem capOk_parts (t : c.capOk k b d e key = true) : (c.next c = true ∧ c.G.port.length = 8 ∧ 2 ^ c.d ≤ c.r) ∧ (RecursiveVerifier.ProductDecider.kOk k = true ∧ blkEq k = true ∧ b 7 = .empty ∧ c.keyTop k b = ws4 key) ∧
    ∀ i ∈ ids7, (RecursiveVerifier.ProductDecider.cOk (b i) (zb7 i) (nb7 i) = true ∧ wd (b i) 2 ≤ 2 ^ nb7 i) ∧ RecursiveVerifier.NodeText.check (c.ndC i) (b i) (capPair b i) (d.f i).1 (d.f i).2 = true ∧
      c.app7 d (b i) (capPair b i) i = true ∧ RecursiveVerifier.CounterCensus.cenN (c.ndC i) (d.f i).2 (b i) (capPair b i) (e i) = true := by
  simp only [capOk, par, one7, Bool.and_eq_true, decide_eq_true_eq, Task.spawn, List.map_toArray, List.all_toArray, List.all_map, all_eq_true, Function.comp, id] at t
  exact ⟨⟨t.1.1.1.1, t.1.1.1.2, t.1.1.2⟩, ⟨t.1.2.1.1.1, t.1.2.1.1.2, ByteArray.ext (Array.eq_empty_of_size_eq_zero t.1.2.1.2), t.1.2.2⟩, fun i m => ⟨(t.2 i m).1.1.1, (t.2 i m).1.1.2, (t.2 i m).1.2, (t.2 i m).2⟩⟩
#print axioms capOk_parts
end CompiledCircuits.Cfg
