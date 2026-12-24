import Refine.OutsideTables.Statement.Joined
import Refine.OutsideTables.Proof.Coordinator
import Refine.OutsideTables.Proof.Joined.Ends
import Refine.Frazil.Proof.Joined
import Refine.Frazil.Proof.Joined.Holds
/-! # The coordinator leads on -/
namespace Refine.OutsideTables.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Rust outside_tables Refine.SeedEngine Refine.OutsideTables.Joined Refine.OutsideTables.Desk
open Refine.OutsideTables.Desk.Proof
open outside_tables.coordinator (Coordinator)
variable [X : Ext] {c c' : Coordinator} {b b' : Board}

theorem leading_moved (h : Leading c b) (m : Moved c c' b') (e : b'.work = b.work ∨ b'.work = none) : Leads c c' :=
  ⟨m.2.1, m.2.2.1, b', m.1, fun w hw => by
    rcases e with e | e <;> rw [e] at hw
    exacts [by rw [m.2.1, m.2.2.1]; exact h.2 w hw, by cases hw]⟩
theorem leading_same (h : Leading c b) : Leads c c := ⟨rfl, rfl, b, h⟩
theorem plan_ok (W : Words64) {p t o} (hp : Row p) (ht : Frazil.Serves t p.inner) (f : Fits p o) :
    ∃ G, frazil.batch.plan p.inner t (inner o) = .ok (.Ok G) ∧ SeedEngine.Batch.Plain G := by
  obtain ⟨⟨L, G⟩, e⟩ := (Frazil.Joined.accepts Frazil.Joined.engine W _ t hp.base.1 ht).2 _ 0#u64 (fits_admits W hp f)
  obtain ⟨k, hk, -⟩ := spec_imp_exists (Frazil.Tables.Proof.laws_holds p.inner.row)
  obtain ⟨r, hr, pr⟩ := spec_imp_exists (Frazil.Joined.plans Frazil.Joined.engine W _ t (inner o) 0#u64 hp.base.1.eleven)
  obtain rfl : r = .Ok (L, G) := by simpa using hr.symm.trans e
  obtain ⟨-, -, ⟨-, -, -, -, ok, -⟩, -⟩ := pr L G rfl
  exact ⟨G, by rw [(Frazil.Batch.Proof.layouts_holds W _ k t _ 0#u64 hp.base.1 hk).2.1, e, bind_tc_ok], ok.plain⟩

theorem leadsOn_holds : Joined.LeadsOn := by
  refine fun aes R rich => ⟨fun g t s hg => spec_mono ((fields_holds aes R).1 g t s hg) ?_, fun c b h small => ?_⟩
  · rintro r hr c rfl
    exact ⟨hr.2.1, _, hr.1, fun w hw => by cases hw⟩
  have W := R.words
  have f := (fields_holds aes R).2 c b h.1
  have l := lists_holds aes R c b h.1 small
  have ba := batches_holds aes R c b h.1 small
  have empty : Messages := (alloc.vec.Vec.new (alloc.vec.Vec U8)).deref
  have rel := Frazil.Joined.engine.relays W
  have plan := fun o => plan_ok W (o := o) h.1.core.row h.1.fixed.2.1
  refine ⟨spec_mono f.2.2.1 fun _ t => leading_moved h t (.inr rfl), spec_mono f.2.2.2.1 fun _ t => leading_moved h t (.inl rfl),
    spec_mono l.2.2.1 fun _ t => leading_moved h t (.inl (abandon_stays ..).2), spec_mono l.2.1 fun ⟨_, _⟩ t => leading_moved h t.2 (.inl (resume_stays ..).2.1),
    fun s => spec_mono (f.2.1 s) fun ⟨_, _⟩ t => leading_moved h t.2 (.inl (by split <;> rfl)),
    fun S => ⟨spec_mono ((ba empty).1 S).2 fun ⟨_, _⟩ t => leading_moved h t.2 (.inl (by unfold Board.retire; split <;> rfl)),
      fun ctx M => spec_mono (l.1 S ctx M) fun ⟨_, _⟩ t => leading_moved h t.2 (.inl (begin_work ..))⟩,
    fun o f => (plan o f).imp fun _ => And.left, fun m => ⟨fun S => spec_mono ((ba m).1 S).1 fun ⟨_, _⟩ t => leading_moved h t.2 (.inl ?_), fun o => ?_, ?_, ?_, ?_⟩⟩
  · unfold Board.enrolled
    split
    · rfl
    · split <;> rfl
  · have a := (ba m).2.1 o
    split at a
    · rw [a]; exact (spec_ok _).2 (leading_same h)
    split at a
    · rw [a]; exact (spec_ok _).2 (leading_same h)
    rename_i c1 _
    obtain ⟨G, pe, pl⟩ := plan o (by_contra fun n => c1 (Or.inr (Or.inl n)))
    let id : Array U8 64#usize := arr 64#usize (fix 64 (Frazil.Desk.batchName (Board.requestFor c.record o (owned m.val))))
    obtain ⟨v, hv, co⟩ := spec_imp_exists ((rel G pl).1 id)
    refine spec_mono (a _ pe id v ?_ hv) fun ⟨_, _⟩ t => ⟨t.2.2.1, t.2.2.2.1, _, t.2.1, fun w hw => ?_⟩
    · exact (bytes_arr ..).trans (ofFn_fix _ _ (by simp [Frazil.Desk.batchName, digest, Refine.Mldsa.read]))
    · cases hw; exact ⟨G, _, by rw [t.2.2.1, t.2.2.2.1]; exact pe, pl, co⟩
  · have a := (ba m).2.2
    split at a
    · rw [a.1]; exact (spec_ok _).2 (leading_same h)
    · rename_i o id v e
      obtain ⟨G, x, pe, pl, co⟩ := h.2 _ e
      obtain ⟨⟨y, v'⟩, e1, -, co'⟩ := spec_imp_exists (((rel G pl).2 v x co).1 m)
      obtain ⟨last, e2, -⟩ := spec_imp_exists ((rel G pl).2 v' _ co').2.1
      exact spec_mono (a.1 y v' last e1 e2) fun ⟨_, _⟩ t => ⟨t.2.2.1, t.2.2.2.1, _, t.2.1, fun w hw => by
        cases hw; exact ⟨G, _, by rw [t.2.2.1, t.2.2.2.1]; exact pe, pl, co'⟩⟩
  · have a := (ba m).2.2
    split at a
    · rw [a.2]; exact (spec_ok _).2 (leading_same h)
    · rename_i o id v e
      obtain ⟨G, x, pe, pl, co⟩ := h.2 _ e
      obtain ⟨last, e1, -⟩ := spec_imp_exists ((rel G pl).2 v x co).2.1
      refine spec_mono (a.2 last e1) fun ⟨_, _⟩ t => leading_moved h t.2 (.inr ?_)
      split
      · rename_i y ey
        split at ey
        · rw [add_eq] at ey
          split at ey <;> try cases ey
          split at ey <;> cases ey
          rfl
        · cases ey
      · rfl
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 ((ends_holds rich).2.2 c.record b (owned m.val) h.1.fit)
    exact spec_mono (l.2.2.2 m x hx) fun ⟨_, _⟩ t => leading_moved h t.2 (.inl (round_cases hx).1)

end Refine.OutsideTables.Proof
