import Model.AR.AfterC
import Model.AR.AfterD
import Model.AR.AfterG
import Model.AR.AfterI
import Model.AR.FiF
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO

theorem stAfter (K : Kem1) : StAfter K := fun c p s x σ z o ms v y R _ can ek co cu fo => by
  obtain ⟨L, rfl, e⟩ : ∃ L, y = setL x L ∧ L.mk' = x.2.L.mk' ∧ L.memo = x.2.L.memo := ⟨_, fo.eq, rfl, rfl⟩
  have I := R.inv.toInv0
  have em : ∀ n, look (purge (c.U.add p) σ x.1 p ms).msgs n = (look ms n).or (look σ.msgs n) := fun n => fi_look_append n ms σ.msgs
  have F : Fl c p s x σ z L (purge (c.U.add p) σ x.1 p ms) { v with x := setL v.x L } :=
    { inv := R.inv, can := can, ek := ek, eqL := e, sound := fo.sound, corrupted := fo.corrupted, old := fo.opn, all := fo.all, recv := fo.recv
      sh := rfl, two := fun _ => purge_two, fin := fun _ => purge_fin
      line := fun _ _ _ => purge_line.trans (and_congr Iff.rfl ⟨fun ⟨r, g, a⟩ => ⟨r.1, r.2, mem_firsts.1 g, a⟩, fun ⟨n, ρ, a⟩ => ⟨(n, ρ), mem_firsts.2 a.1, a.2⟩⟩)
      msgs := fun n => by
        rw [em]; cases q : look ms n with
        | none => exact .inl rfl
        | some _ => exact .inr ((cu.msgs n).1 (by rw [q]; rfl))
      own := fun n ρ a b => by
        rw [em]; cases q : look σ.msgs n with
        | none => rw [Option.or_none]; exact (cu.msgs n).2 ⟨q, ρ, a, b⟩
        | some _ => cases look ms n <;> rfl
      same := ⟨cu.same.tau, congrArg (setL · L) cu.same.rest, cu.same.pend, cu.same.fail, cu.same.gamE, cu.same.early⟩
      logged := fun _ _ _ a n _ _ _ _ l => co.logged I can a n l }
  have C : Carry c p s x L σ z o ms v :=
    ⟨I, can, co, cu, F.core, F.opn, F.opn', Fl.chain, F.bound, F.hot, fun a b d => F.keyHot a b d, fun a b => (F.svU a b).hot⟩
  have I' : Inv0 (c.add p) none s (setL x L) (purge (c.U.add p) σ x.1 p ms) { v with x := setL v.x L } := ⟨F.invS, C.invG, C.invI⟩
  refine ⟨I', R.shadow, fun P a n => F.pinv (R.procs P a fun q => n ((F.cor _).2 (.inl q))) fun q => n ((F.cor _).2 (.inr q)), R.len,
    fun _ _ _ _ => F.msgsIff I'.base, fun r i ids l a => (R.inv.burns r i ids l a).imp_right F.gone, fun n g a => ?_,
    fun _ _ _ _ _ _ _ _ _ => F.away, fun _ _ _ _ _ _ _ => F.apart I'.base⟩
  by_cases m : n ∈ x.1.names
  · cases nf : isFail n
    · exact cu.patched n a (F.owner I'.base m g a nf)
    · exact cu.same.fail_filter nf
  · have h : ∀ d ∈ x.1.pend, d.sk ≠ n := fun d q w => m (w ▸ I.sound.lab.pend d q)
    refine (List.filter_eq_nil_iff.2 fun d q => by simpa using h d q).trans (List.filter_eq_nil_iff.2 fun d q => ?_).symm
    obtain ⟨d', q', w⟩ := List.mem_map.1 (cu.same.pend ▸ List.mem_map_of_mem (f := blankP) q)
    have := h d' q'
    rw [show d'.sk = d.sk from congrArg (·.1.sk) w] at this; simpa using this

end E2E.AR
