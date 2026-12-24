import Model.TR.JnC
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1} [Tb K] {c : Cx} {cur : Option (RProc K)} {s : RWorld K} {x : SB K} {σ : Sh K} {z : RW K} {P Pe : RProc K} {rid : Y}
  {ω ω' : Om} {p p' : Pin} {t t' : RunSt} {u : Msg} {ρ : Rec K}

theorem join_tri (J : JPre c x σ z P rid ω p t) (e : Pe.hd = P.hd ∧ Pe.name = P.name ∧ Pe.i = P.i ∧ Pe.pk = P.pk ∧ Pe.rk = P.rk) :
    Tri c No (.ret ()) (join c.U c.cap σ Pe rid) x z fun _ y σ' v => y = x ∧ JoinEff c x σ z P rid ω p t σ' v := jn_join J e
theorem Inv0.jpre (I : Inv0 c cur s x σ z) (h : Core c s x P u ρ) (A : Anc σ P) (n : look σ.hs (ρ.rid, P.i) = none) :
    ∃ ω p t, JPre c x σ z P ρ.rid ω p t ∧ p.b P.i = false ∧ t.tr P.i = [] ∧ t.dead P.i = false := jn_jpre I h A n
theorem join_seq (I : Inv0 c cur s x σ z) (h : Core c s x P u ρ) (A : Anc σ P)
    (tr : ∀ j ∈ others c.U P, (c.U.par P.hd).C j = false → (ρ.rid, x.1.name (P.pk j)) ∉ σ.alts)
    (e : z.w.2.2.2[σ.num ρ.rid]? = some (some (c.U.par P.hd, ω, p, t))) (ag : Agree P.i ω p t ω' p' t') {known kn : Strm} {k : Vec}
    (f : Fetched x.1 ρ.rid (fcalls (c.U.par P.hd) P.i P.pk P.rk) known) (f' : Fetched x.1 ρ.rid (badCalls c.U P) kn) :
    SEq (c.U.par P.hd) P.i known (view (c.U.par P.hd).C ω' P.i ⟨fun _ => true, kn, k⟩).s := jn_seqS I h A tr e ag f f'

end E2E.TR
