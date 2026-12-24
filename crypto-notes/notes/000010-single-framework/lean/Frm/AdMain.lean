import Frm.AdLift
import Frm.RunRel
namespace Frm.Ad
open Comp Frm.Run
variable {Pt Pb In Sl X O HX HY A C A' C' : Type} {δ : Rat}
section
variable {Γ : Prg Pt Pb In Sl X O HX HY} {ok : List Pt → Prop} {c : List Pt} {i : Pt}
theorem mem_tail {j : Pt} (h : (pol ok (i :: c)).cor j = false) : (pol ok c).cor j = false := by
  simp only [pol, mem, List.mem_cons, decide_eq_false_iff_not, not_or] at h ⊢; exact h.2
theorem ctx_fall {e : ESt Pt Pb In Sl X O} {j a p W m} (h : Ctx Γ (pol ok c) e j a p W m) : Ctx Γ (pol ok (i :: c)) e j a p W m :=
  { h with }
theorem echoed_fall {l a W m} (h : Echoed Γ (pol ok c) l a W m) : Echoed Γ (pol ok (i :: c)) l a W m :=
  fun o j hj n => h o j hj (mem_tail n)
theorem rel_fall {B : BoxPar Pt X O} {S : Src Pt Pb X A C} {s s'} (h : Rel Γ (pol ok c) (par B c) S s s') :
    Rel Γ (pol ok (i :: c)) (par B (i :: c)) S s s' := by
  refine ⟨h.low, h.ph, h.ap, ⟨fun x m => ?_, fun nm m V e => ?_, h.core.vals, fun j r m => ?_, h.core.one⟩, fun j nm => ?_⟩
  · obtain ⟨p, a, b⟩ := h.core.entry x m; exact ⟨p, ctx_fall a, b⟩
  · obtain ⟨a, p, W, h1, h2, h3, h4, h5⟩ := h.core.bound nm m V e; exact ⟨a, p, W, h1, h2, h3, echoed_fall h4, h5⟩
  · exact ⟨(h.core.allowed j r m).1, fun k hk n => (h.core.allowed j r m).2 k hk (mem_tail n)⟩
  · have k := h.ok j nm
    generalize s'.1.1 j nm = y at k ⊢
    cases y with
    | idle => exact k
    | done => trivial
    | wait p m vs r =>
      obtain ⟨⟨a, h1, h2, h3⟩, h4⟩ := k
      exact ⟨⟨a, h1, ctx_fall h2, h3.imp id fun x => ⟨x.1, echoed_fall x.2.1, x.2.2⟩⟩, h4⟩
end

/-- **Under adaptive corruptions, parties over verified openings realize the ideal execution**, for every program and source, with no error. -/
theorem run_adaptive (Γ : Prg Pt Pb In Sl X O HX HY) (ok fit : List Pt → Prop) (B : BoxPar Pt X O) (hB : BoxPar.Reads B) (uY : List HY)
    (S : Src Pt Pb X A C) :
    Realizes 0 (schemeA Γ ok uY (boxA fit B S)) (simA Γ ok B A C) (idealA Γ ok fit B.x0 uY S) :=
  lift Γ ok fit B uY S (fun c => Rel Γ (pol ok c) (par B c) S)
    (fun _ => ⟨rfl, fun _ => rfl, fun _ => rfl, ⟨fun _ h => (nomatch h), fun _ _ _ h => (nomatch h), fun _ => rfl,
      fun _ _ h => (nomatch h), fun _ _ _ _ _ h => nomatch h⟩, fun _ _ _ _ h => nomatch h⟩)
    (fun c s s' q h f f' k _ => rel_hon (P := pol ok c) (B := par B c) (uY := uY) s s' q h f f' k)
    (fun c s s' q h f f' k n => rel_adv (P := pol ok c) (B := par B c) (uY := uY) rfl hB s s' q h f f' k n)
    (fun _ _ _ _ h => rel_fall h) fun _ _ _ i h => h.ph i

/-- An MPC layer with adaptive corruptions and error δ gives the ideal execution with adaptive corruptions and error δ. -/
theorem engine_adaptive (Γ : Prg Pt Pb In Sl X O HX HY) (ok fit : List Pt → Prop) (B : BoxPar Pt X O) (hB : BoxPar.Reads B)
    (uY : List HY) {S : Src Pt Pb X A C} {R : Res (BH Pt (Lab Sl In) X O ⊕ Pt) (BB Pb O ⊕ Unit) A' C'} {σ}
    (h : Realizes δ R σ (boxA fit B S)) :
    Realizes δ (schemeA Γ ok uY R) (((σ.left HX HY).right _ _).comp (simA Γ ok B A C)) (idealA Γ ok fit B.x0 uY S) := by
  have := (h.parL (oracle uY)).serial (runA Γ ok) (run_adaptive Γ ok fit B hB uY S)
  rwa [Rat.add_zero] at this

end Frm.Ad
