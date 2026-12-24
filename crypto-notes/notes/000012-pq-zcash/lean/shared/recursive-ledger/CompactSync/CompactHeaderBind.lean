import CompactSync.CompactComplete
import LedgerRules.HeaderBinding
/-! The header fixes bodies, digests and mints of a compact block, or two listed hash calls collide. -/
namespace CompiledCircuits
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.HeaderBytes LedgerRules.Safe LedgerRules.Codec List
variable {o : LedgerRules.Ops W4} {P : Par} {Hs : Hist} {Ln : Lane W4} {L : Lim}
def cmpCl (o : LedgerRules.Ops W4) (P : Par) (y : CBlk) : List Cl := let ws := y.txs.map (wtxid o P · .z); let r := y.ds ++ y.ms.map (mintCm o)
  (DomainTagNumber.wh, [(val o).pk (.ofNat ws.length) (.ofNat r.length) (.ofNat ((y.txs.flatMap (·.leaves)).length + y.ms.length)) 0, tree o DomainTagNumber.wb (ws ++ r)]) ::
    (treeC o DomainTagNumber.wb (ws ++ r) ++ (y.txs.flatMap (bodyCl P o .z) ++ y.ms.flatMap (mintCl o)))
theorem cblk_ok {y} : (cblkC P).ok y ↔ (y.txs.length < 2 ^ 32 ∧ ∀ b ∈ y.txs, b.wf P) ∧ (y.ix.length = y.txs.length ∧ ∀ j ∈ y.ix, j < 2 ^ 16) ∧
    y.ds.length < 2 ^ 16 ∧ y.ms.length < 2 ^ 32 ∧ ∀ m ∈ y.ms, m.1 < 2 ^ 256 :=
  ⟨fun ⟨⟨a, b, c, d⟩, _⟩ => ⟨⟨(list_ok.1 a).1, fun _ m => (bodyC_ok P).1 ((list_ok.1 a).2 _ m)⟩, ⟨b.1, fun j m => le_ok.1 (b.2 j m)⟩, (list_ok.1 c).1, (list_ok.1 d).1, fun m h => le_ok.1 ((list_ok.1 d).2 m h).1⟩,
   fun ⟨a, b, c, d, e⟩ => ⟨⟨list_ok.2 ⟨a.1, fun _ m => (bodyC_ok P).2 (a.2 _ m)⟩, ⟨b.1, fun j m => le_ok.2 (b.2 j m)⟩, list_ok.2 ⟨c, fun _ _ => w4_ok _⟩,
     list_ok.2 ⟨d, fun m h => ⟨le_ok.2 (e m h), w4_ok _, u64_ok _⟩⟩⟩, rfl⟩⟩
/-- One root, one ledger: only the numbers of the proofs are free. With head_same: a compact block under a live block's header has its bodies and mints. -/
theorem headC_bind (n : LedgerRules.ChainCircuits.NumInj o) (hP : P.Ok) {y z} {s t : St W4 X} (a : (cblkC P).ok y) (b : (cblkC P).ok z) (e : (headC o P s y).2 = (headC o P t z).2) :
    (y.txs = z.txs ∧ y.ds = z.ds ∧ y.ms = z.ms) ∨ ∃ c ∈ cmpCl o P y, ∃ d ∈ cmpCl o P z, c ≠ d ∧ o.H c.1 c.2 = o.H d.1 d.2 := or_clash fun h => by
  obtain ⟨a1, -, a3, a4, a5⟩ := cblk_ok.1 a; obtain ⟨b1, -, b3, b4, b5⟩ := cblk_ok.1 b
  have g := h.hd e; simp only [cons.injEq, and_true] at g
  have l1 := ofNat_inj (by simp; omega) (by simp; omega) (n.pk g.1).1; have l2 := ofNat_inj (by simp; omega) (by simp; omega) (n.pk g.1).2.1
  have l3 := congrArg UInt64.toNat (n.pk g.1).2.2.1
  have h := h.tl
  obtain ⟨e1, e2⟩ := append_inj (h.l.tree (by rw [length_append, length_append (as := map _ z.txs), l1, l2]) g.2) l1
  have x : y.txs = z.txs := HeaderBytes.map_inj (fun x p y q g => (body_bind n hP.on hP.C.1 (a1.2 x p) (b1.2 y q)
    (h.r.l.mono (fun _ m => mem_flatMap.2 ⟨_, p, m⟩) fun _ m => mem_flatMap.2 ⟨_, q, m⟩) g).1) e1
  rw [x] at l3; simp only [UInt64.toNat_ofNat'] at l3
  obtain ⟨e2, e3⟩ := append_inj' e2 (by simp only [length_map]; omega)
  exact ⟨x, e2, HeaderBytes.map_inj (fun x p y q => mint_bind n (a5 x p) (b5 y q) (h.r.r.mono (fun _ m => mem_flatMap.2 ⟨_, p, m⟩) fun _ m => mem_flatMap.2 ⟨_, q, m⟩)) e3⟩
end CompiledCircuits
