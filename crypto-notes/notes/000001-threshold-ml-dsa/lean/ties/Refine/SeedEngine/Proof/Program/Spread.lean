import Refine.SeedEngine.Proof.Program.Spread.Rules
import Refine.SeedEngine.Proof.Program.Calls
import Refine.SeedEngine.Proof.Program.Outside
/-! # The builder on coverings, with parts and with folds on slots: the claims -/
noncomputable section
namespace Refine.SeedEngine.Batch.Spread
open Aeneas Aeneas.Std Result Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Build hiding Built May finish outside check checked closed levelsOf Splits Calls

theorem calls_holds : Calls := ⟨Code.calls_under fun _ _ ⟨n, a, b, d⟩ => ⟨n, a.sound, b, d⟩, fun c => by
  unfold covering.Program.on_covering parts.Program.in_parts onCovering inParts
  constructor <;> simp only [Code.need_eq, bind_tc_ok, firm.Plan.is_firm, Code.need_need, Code.need_plan]
  · rw [Code.need_congr c (q := c.plan.run = false ∧ c.plan.firm = none) (by simp)]
  · rw [Code.need_congr c (q := c.plan.run = false ∧ c.plan.parties.outsiders.val = 0 ∧ c.plan.firm = none)
      (by simp [UScalar.eq_equiv, and_assoc])]⟩
theorem finishes_holds : Finishes := fun W c n h => by
  refine ⟨Code.finish_of W h.sound h.lt h.ready.fine fun ok x w => ?_, Code.outside_of W h.sound⟩
  have hn := h.lt
  have y := h.ready
  obtain ⟨i1, k1, -⟩ := linked_of y.inv hn y.unclosed fun ok => ⟨y.outward.2 ok, y.zoned ok⟩
  have os := Code.outs_checked h
  generalize linked (opening c) = d at *
  have w1 := weighedOf_le i1.1
  have wv : (weigh d).plan.weighed.val = weighedOf d := word_val (by omega)
  have s := checked_spec W (n := n + 2 ^ 20 + 1) ((weigh_inv i1).mono (by omega) (by omega)) (by omega) (by omega)
  have fl := Code.filed_settle s.inv.1 (by rw [s.kept.weighed]; omega) os (by
    rw [s.kept.terms.trans k1.ext.fixed.1, s.kept.parties.trans k1.ext.fixed.2]; exact h.many ok)
  exact fun hw => Code.cutRounds_eq W (c := { settle (checked (weigh d)) with refused := x }) fl w hw
theorem agrees_holds : Agrees := fun W c n h => by
  have b : Built c n := by
    induction h with
    | new t p m a _ l => exact .new t p m a l
    | call x _ a l s ih => exact ih.call x a l s
    | pack on _ ih => exact ih.pack on
  have one {x y : Option Plan} (e : ok (x.elim (core.result.Result.Err Abort.Order) .Ok) = ok (y.elim (.Err .Order) .Ok)) : x = y := by
    cases x <;> cases y <;> simp_all
  exact ⟨b, one ((finishes_holds W c n b).1.symm.trans (Code.finish_eq W h)), one ((finishes_holds W c n b).2.symm.trans (Code.outside_eq W h))⟩
theorem rules_holds : Rules := fun W c n h => ⟨fun _ => finish_rules W h, fun P hP => by
  have y := h.ready
  have u := outside_of (c := fitCovering c) (h.sound.need _) y.unclosed (fun ok =>
    let k := ((need_refused ..).1 ok).1; ⟨(y.inv.2 k).1.need _, y.zoned k⟩) hP
  refine ⟨u.1, u.2, ?_⟩
  unfold outside Build.outside at hP
  split at hP
  · rename_i a
    obtain rfl := Option.some.inj hP
    refine ⟨rfl, fun x => ⟨fun G hG => ?_, (((need_refused ..).1 a.1).2 x).2⟩⟩
    have l := h.sound.regions_le
    have := h.sound.small
    have v : (vec (placed (c.plan.regions.val.map (restream fun _ => .Release)))).val = _ := vec_val (by rw [(placed_all _).1]; simp; omega)
    generalize hP : ({ (fitCovering c).plan with regions := _ } : Plan) = P at hG
    replace v : P.regions.val = placed (c.plan.regions.val.map (restream fun _ => .Release)) := by rw [← hP]; exact v
    obtain ⟨r, hr, rfl⟩ := mem_get hG
    have hr' : r < c.plan.regions.val.length := placed_length _ v ▸ hr
    exact (congrArg Region.family (placed_region _ v hr')).trans ((((need_refused ..).1 a.1).2 x).1 c.plan.regions.val[r]! (get_mem hr'))
  · cases hP⟩

end Refine.SeedEngine.Batch.Spread
