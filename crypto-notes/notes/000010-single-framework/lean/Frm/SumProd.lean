import Frm.GatJoin
import Frm.SumMain
namespace Frm.Sum
open Classical Lean.Grind Frm.Lss
variable {Pt R K L X O : Type} [CommRing K] [Mod K X] [Mod K O] {S : Par Pt R K}
/-- A linear map plus a bilinear map of two records. Both may depend on the request. -/
def Quad (K : Type) [CommRing K] [Mod K X] [Mod K O] (G : List Nat) (f : (Nat → X) → O) : Prop :=
  ∃ (φ : (Nat → X) → O) (β : X → X → O) (g g' : Nat), Lin K G φ ∧ (∀ y, Hom K (β · y)) ∧ (∀ x, Hom K (β x)) ∧ g ∈ G ∧ g' ∈ G ∧
    f = fun v => φ v + β (v g) (v g')
theorem adds_prod {co} {Q' : GReq Pt L X O → Prop} (hM : MultSets S co Q') (hq : ∀ x, Q' x → x.gate = false ∧ Quad K x.r.G x.r.fn) :
    Adds S (locP S co) Q' := by
  intro x q
  obtain ⟨nd, c, hc, mu⟩ := hM x q
  obtain ⟨g0, φ, β, g, g', lin, h1, h2, m, m', e⟩ := hq x q
  refine ⟨g0, nd, ⟨c, hc⟩, fun j u v e' => msum_congr fun k _ => ?_, fun val ρ => ?_⟩
  · simp only [e, e' g m, e' g' m', lin.reads (fun g => u g k) (fun g => v g k) fun a ha => by rw [e' a ha]]
  · let ρ' : Nat → Nat → X := fun g j => ρ g j + Mod.smul (S.κ c j) (val g)
    have step : msum K x.r.W (fun j => locP S co x j fun g => S.share (ρ g) (val g) j) =
        msum K (allRows S x.r.W) fun z => Mod.smul (co x.r.W z) (x.r.fn fun g => S.row c (val g) (ρ' g) z.2) := by
      rw [allRows, msum_flat]
      refine msum_congr fun j m => ?_
      rw [msum_map]
      exact msum_congr fun k hk => by simp only [Par.share, hk, if_true, hc j m, row_ell]; rfl
    refine step.trans ?_
    simp only [e, lin_row lin, Mod.smul_add, msum_add, mu.1.row]
    rw [mu.prod h1 h2]
omit [CommRing K] [Mod K X] [Mod K O] in
theorem gbox_qbox {Pb : Type} (B : BoxPar Pt X O) (hQ : ∀ W, ¬ B.Q W) (Q' : GReq Pt L X O → Prop) :
    gbox (Pb := Pb) B Q' = qbox B.cor B.x0 fun x => Q' x ∧ x.Ok B := by
  unfold qbox gbox
  congr 1
  funext s q
  rcases q with (⟨i, g⟩ | ⟨i, r⟩ | ⟨i, r⟩) | ⟨i, x⟩
  · rfl
  · simp only [box, hQ, false_and, and_false, if_false]
  · rfl
  · simp only [GReq.Ok, implies_true, and_true, and_self]; congr
end Frm.Sum
