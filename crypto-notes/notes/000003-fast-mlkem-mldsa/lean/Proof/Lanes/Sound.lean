import Proof.Lanes.StepSound
import Proof.Lanes.SecondSound
/-! # The two passes combined -/
namespace PQ.Lanes
open Isa

def Claim.given (C : Claim) (nIn : Nat) (lemmas : List Lemma) : Given := ⟨nIn, C.words, C.within, C.small, lemmas⟩

theorem Claim.met {C : Claim} {f : Fn} {lemmas Ls h big} (wf : wfBody f.nIn f.body = true) (hl : ∀ L ∈ lemmas, Lemma.Holds L)
    (one : First (C.given f.nIn lemmas) f.nIn f.body .nil Ls)
    (two : Two.Good ⟨⟨C.q, h, big⟩, C.small, f.nIn, f.outs⟩ ⟨.nil, C.free, C.lines, C.pre, inOrder Ls, C.post⟩) : C.Met f :=
  fun F _ x pre =>
    have := one F _ x ⟨f.nodes_in F x, pre.2.1, pre.2.2.2, hl⟩ (f.nodes_sat F x wf) trivial
    ⟨this.1, second_sound two pre (f.nodes_in F x) this.2⟩

end PQ.Lanes
