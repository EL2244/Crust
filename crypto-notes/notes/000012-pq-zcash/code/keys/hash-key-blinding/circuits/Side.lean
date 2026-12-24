import Advice.Leaf
import WordProgramProof.SlotEmbedding
/-! Advice for the authority side: where the link's program, the key proofs' programs and the SHA3 call stand in it. Nothing here is trusted. -/
namespace Side
open TowerProofs KeccakPrograms SlotPrograms

/-- the programs follow one another; n = the number of hints of each, h = the hints of the programs before it -/
def places (U : KeccakPrograms.Prog) (l : List (KeccakPrograms.Prog × ℕ)) : Array Emb := Id.run do
  let mut out := #[]; let mut w := 0; let mut c := 0; let mut a := 0; let mut f := 0; let mut h := 0
  for (P, n) in l do
    let m := P.mp.map fun x => (U.mp.findIdx? (· = x)).getD 0; let h0 := h
    out := out.push ⟨w, c, a, f, fun l => let i := (l / 50 - P.ncall) * 12 + l % 50 / 4 + h0; 50 * (U.ncall + i / 12) + i % 12 * 4 + l % 50 % 4, (m.getD · 0)⟩
    w := w + P.w.size; c := c + P.ncall; a := a + P.az.length; f := f + P.fx.length; h := h + n
  pure out
/-- L, R = the program files of the link and of the key proof; if the link shows v_0, those words are read from lanes -/
def link (U : KeccakPrograms.Prog) (L R : ByteArray) (r : ℕ) (lab : List TowerField.K) : Lk :=
  let p := fun b => ((ByteWires.parse b).P, ByteWires.le b 4 4); let l := p L; let l := (l.1.hole 4 8, l.2); let x := p R
  let e := places U (l :: List.replicate r x ++ [(shaP lab, 0)]); let c := fun n => 50 * (e.getD n ⟨0, 0, 0, 0, id, id⟩).c0
  ⟨l.1, x.1, (e.getD · ⟨0, 0, 0, 0, id, id⟩), fun i => let n := i / 4; 2 * (i % 4) + if n = 0 then c (r + 1) + 16 else if n ≤ r then c n + 24 else c 1 + 32⟩
/-- the op list of the key proof's program, and the advice for its tests -/
def row (P : KeccakPrograms.Prog) (b : ByteArray) : SliceQuantum.AdF × SliceQuantum.AdL ℕ Unit :=
  let f := Advice.Keccak.file P b; let v := Advice.Keccak.views P f.maps
  (⟨[], .empty, f.hh, f.nb, f.hd, f.kv, fun _ _ => 0, id, id, 0, 0⟩,
   ⟨fun _ => let F := Advice.Finder.of P.tb.R; Advice.Keccak.run F.find f.script, v.1, v.2, Advice.addr, #[], fun _ => (), fun _ _ => 0, 0, fun _ => default⟩)
/-- the ground bits and the constants that the batch's verifier absorbs -/
def tags (r : List ReferenceVerifier.Ins) : List ℕ × List ℕ :=
  (r.filterMap fun | .coin g _ _ => some g | _ => none, r.flatMap fun | .lag n => List.range' (if n = 3 then 1 else 2) n | _ => [])
end Side
