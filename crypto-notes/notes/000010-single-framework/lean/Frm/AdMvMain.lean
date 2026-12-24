import Frm.MacSumShift
import Frm.AdMvKey
namespace Frm.Ad.Mv
open Skel Skel.Prog Skel.Dist Comp Classical
variable {Pt Pb L X O A C : Type}
variable (fit : List Pt → Prop) (B : BoxPar Pt X O) (S : Src Pt Pb X A C)
theorem all_iff {c} {b : BSt Pt Pb L X O} {r} : All (mem c) b.log r ↔ AllN c (Mac.Vs.names b) r := by
  simp only [All, AllN, Mac.Vs.mem_names, mem, decide_eq_false_iff_not]
noncomputable def vA : Step (VS S L O) ((VN Pt L X O ⊕ A) ⊕ Unit) ((VD Pt L X O ⊕ C) ⊕ List Pt) := (vboxA fit B S).adv
theorem vA_net (c) (b : BSt Pt Pb L X O) (σ q G) : (vA fit B S (c, (b, σ)) (.inl (.inl q))).E G =
    ((vn B c b q).run S.hon σ).E fun r => G (.inl (.inl r.1.1), (c, (r.1.2, r.2))) := by
  show (((wrap (vn B c) S.hon (b, σ) q).map fun r => ((.inl r.1 : _ ⊕ C), r.2)).map fun r => ((.inl r.1 : _ ⊕ List Pt), (c, r.2))).E G = _
  simp only [E_map, E_wrap]
theorem vA_who (s : VS S L O) (G) : (vA fit B S s (.inr ())).E G = G (.inr s.1, s) := E_pure _ _
theorem vA_log (c) (b : BSt Pt Pb L X O) (σ G) : (vA fit B S (c, (b, σ)) (.inl (.inl .log))).E G =
    G (.inl (.inl (.log (Mac.Vs.names b))), (c, (b, σ))) := by rw [vA_net]; exact E_ret _ _ _ _
theorem vA_src (c) (b : BSt Pt Pb L X O) (σ a G) : (vA fit B S (c, (b, σ)) (.inl (.inr a))).E G =
    (S.adv σ a).E fun r => G (.inl (.inr r.1), (c, (b, r.2))) := by
  show (((S.adv σ a).map fun r => ((.inr r.1 : VD Pt L X O ⊕ C), (b, r.2))).map fun r => ((.inl r.1 : _ ⊕ List Pt), (c, r.2))).E G = _
  simp only [E_map]
theorem E_look {β : Type} (c) (b : BSt Pt Pb L X O) (σ r) (k : Option O → VP Pt L X O A C β) (G) :
    ((look r k).run (vA fit B S) (c, (b, σ))).E G =
      ((k (if AllN c (Mac.Vs.names b) r then some (r.fn (b.c.val B.x0)) else none)).run (vA fit B S) (c, (b, σ))).E G := by
  simp only [look, E_ask, vA_net, vn, vbox, E_ret, ← all_iff]; rfl
theorem vA_allow (c) (b : BSt Pt Pb L X O) (σ j r G) (h : (j, r) ∈ Mac.Vs.names b ∧ AllN c (Mac.Vs.names b) r) :
    (vA fit B S (c, (b, σ)) (.inl (.inl (.allow j r)))).E G =
      G (.inl (.inl (.bit true)), (c, ({ b with allowed := (j, r) :: b.allowed }, σ))) := by
  rw [vA_net]; simp only [vn, vbox]
  rw [if_pos (show b.Asked j r ∧ All (par B c).cor b.log r from ⟨Mac.Vs.mem_names.1 h.1, all_iff.2 h.2⟩)]; exact E_ret _ _ _ _
noncomputable def vH : Step (VS S L O) (BH Pt L X O ⊕ Pt) (BB Pb O ⊕ Unit) := (vboxA fit B S).hon
theorem vH_box (c) (b : BSt Pt Pb L X O) (σ q G) : (vH fit B S (c, (b, σ)) (.inl q)).E G =
    ((bh B c b q).run S.hon σ).E fun r => G (.inl r.1.1, (c, (r.1.2, r.2))) := by
  show ((wrap (bh B c) S.hon (b, σ) q).map fun r => ((.inl r.1 : _ ⊕ Unit), (c, r.2))).E G = _
  simp only [E_map, E_wrap]

end Frm.Ad.Mv
