import Sylvanite.Proof.Math.Tokens.Proxy
import Sylvanite.Proof.Math.Final.Strings.Laws
import Sylvanite.Proof.Math.Final.Strings.Refs
/-! `Laws` for the Sylvanite suites. -/
namespace Sylvanite.Tok
open Final Final.Scheme Final.Strings Sylvanite.Comp
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {T : Setting C N} {ι'}

theorem det_read {Bq A Q R} [Nonempty A] (β : Bridge Bq A Q R) (q) : (β.lower q).Det := by
  rcases q with b | q
  · exact .ask _
  · refine Det.map ?_ _
    induction (Finset.univ : Finset (β.I q)).toList with
    | nil => exact .pure _
    | cons i l ih => exact .query _ _ fun _ => ih.map _

variable (g : ClientLaws T.sch T.sim (goodKey T.W T.Good) T.β.lower ι' T.ext)
include g

theorem plain_laws : Laws T.S₁ (2 ^ 31) where
  fn O := ((g.reads O).keyLaws (g.keys O)).fn
  outs O ck t xs l o m resp l' y st' m' :=
    (((g.reads O).keyLaws (g.keys O)).outs _ _ _ _ _ _ m _ _ _ _ m').1.trans ((T.refLaws O).arity _ _ _ _ _ m)
  once O := ((g.reads O).keyLaws (g.keys O)).once
  derive O a b := let ⟨s, h, e⟩ := g.derive O a b; ⟨s, h, ((g.reads O).derive a b).trans e⟩
  validate O := (T.refLaws O).pinned
  stored O sh r l ck h := by
    obtain ⟨o, -, e⟩ := may_map (T.may_lower O (c := T.sch.stored sh r) h)
    exact (of_decide_eq_true (Option.filter_eq_some_iff.1 (Prod.mk.inj e).2).2).symm
  wide O st resp l ys st' h y hy := by
    have h := T.may_lower O (c := T.sch.finalize st resp) h
    rcases st with _ | st
    · cases may_pure h
    · obtain ⟨o, -, e⟩ := may_map h
      obtain ⟨z, -, rfl⟩ := Option.map_eq_some_iff.1 (Prod.mk.inj (Prod.mk.inj e).1).2
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy
      exact encD_len _
  verify sk t x y := Det.subst (det_liftR ((T.det_wPrf ..).map _)) (det_read _)
  cheap := ⟨(T.sch.lower ι').fn, fun _ _ _ _ => (g.costs.fn ..).mono (by norm_num),
    fun O _ _ _ _ => ((g.reads' O).fn ..).trans ((g.reads O).fn ..).symm⟩

end Sylvanite.Tok
