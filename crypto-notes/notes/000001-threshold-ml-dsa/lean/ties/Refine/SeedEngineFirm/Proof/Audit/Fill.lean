import Refine.SeedEngineFirm.Statement.Audit
import Refine.SeedEngineFirm.Proof.Mirror.New
import Refine.SeedEngineFirm.Proof.Plans.Reads
import Refine.SeedEngine.Proof.Parts
/-! # Filling the parts of an audit -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Build (vec)
namespace Audit

theorem theres (src : Slice store.Data) (l : Slice (Usize × Usize)) (good : Bool) {body}
    (hb : ∀ it g, body (it, g) = firm.audit.wires_there_loop.body l src it g) : loop body ((⟨0#usize, l.len⟩ : Span), good) ⦃ (r : Bool) =>
      r = true ↔ good = true ∧ ∀ a ∈ l.val, src.val.getD a.1.val .None ≠ .None ⦄ := by
  refine Batch.Proof.list_loop l.val _ (fun k (g : Bool) => g = true ↔ good = true ∧ ∀ a ∈ k, src.val.getD a.1.val .None ≠ .None) _ _ good (by simp)
    (by simp) ?_ ?_
  · rintro i it it' g hi e h -
    simp only [hb, firm.audit.wires_there_loop.body, e, bind_tc_ok]
    refine spec_bind (Slice.index_usize_spec l i hi) ?_
    rintro ⟨a, b⟩ ea
    have : firm.audit.there src a g ⦃ r => r = true ↔ g = true ∧ src.val.getD a.val .None ≠ .None ⦄ := by
      unfold firm.audit.there
      dsimp only
      split_ifs with c1 c2
      · step as ⟨d, hd⟩
        exact spec_mono (is_some_spec d) fun r hr => by rw [hr, List.getD_eq_getElem _ _ (by scalar_tac), hd]; simp [c1]
      · rw [List.getD_eq_default _ _ (by scalar_tac)]; simp
      · simp [c1]
    refine spec_bind this fun r hr => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hr, h, List.forall_mem_append, ← ea, and_assoc]; simp
  · rintro it it' g e h
    simp only [hb, firm.audit.wires_there_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem copies (src : Slice store.Data) (hs : ∀ d ∈ src.val, ∀ l, d ≠ .Six l) (l : Slice (Usize × Usize)) (into : Slice store.Data) (good : Bool) {G : Prop}
    (hg : good = true ↔ G) (there : G → ∀ a ∈ l.val, src.val.getD a.1.val .None ≠ .None) (hl : ∀ a ∈ l.val, a.2.val < into.val.length) {body}
    (hb : ∀ it x, body (it, x) = firm.audit.copy_wires_loop.body l src good it x) : loop body ((⟨0#usize, l.len⟩ : Span), into) ⦃ (r : Slice store.Data) =>
      r.val = poured G (l.val.map fun x => (x.1.val, x.2.val)) src.val into.val ⦄ := by
  refine Batch.Proof.list_loop l.val _ (fun k (s : Slice store.Data) => s.val.length = into.val.length ∧
    s.val = poured G (k.map fun x => (x.1.val, x.2.val)) src.val into.val) _ _ into (by simp) ⟨rfl, rfl⟩ ?_ ?_
  · rintro i it it' x hi e ⟨k1, k2⟩ -
    simp only [hb, firm.audit.copy_wires_loop.body, e, bind_tc_ok]
    refine spec_bind (Slice.index_usize_spec l i hi) ?_
    rintro ⟨a, b⟩ ea
    have m : (a, b) ∈ l.val := ea ▸ List.getElem_mem hi
    have : b.val < into.val.length := hl _ m
    have pick : firm.audit.copied src a good ⦃ d => d = if G then src.val.getD a.val .None else .None ⦄ := by
      unfold firm.audit.copied
      split
      · have g := hg.1 ‹_›
        have c : a.val < src.val.length := not_le.1 fun c => there g _ m (List.getD_eq_default _ _ c)
        step as ⟨d, hd⟩
        rw [Mirror.copy_same (hs d (hd ▸ List.getElem_mem c)), if_pos g, List.getD_eq_getElem _ _ c, hd]; simp
      · rw [if_neg (mt hg.2 ‹_›)]; simp
    simp only [uncurry_apply_pair]
    step with pick as ⟨d, hd⟩
    step as ⟨d1, back, _, eb⟩
    have : (back d1).length = x.length := by simp [eb]
    step as ⟨z, hz⟩
    refine ⟨_, rfl, by simp [hz, eb, k1], ?_⟩
    unfold poured at k2 ⊢
    rw [List.map_append, List.foldl_append, ← k2, ← ea]
    simp [hz, eb, hd]
  · rintro it it' x e ⟨-, k⟩
    simp only [hb, firm.audit.copy_wires_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, k⟩
theorem copy_spec (A : firm.audit.Audit) (i : Usize) (s u : store.Store) (h : Fillable A u) :
    firm.audit.Audit.copy A i s u ⦃ x s' => Filled A i.val s u x s' ⦄ := by
  unfold firm.audit.Audit.copy Filled
  refine spec_bind (Pₘ := fun b => b = true ↔ s.points.val.length = A.plan.nodes.val.length ∧ A.plan.publics.val.length ≤ s.publics.val.length)
    (by split <;> simp <;> scalar_tac) fun room hr => ?_
  dsimp only
  split
  · rw [List.getElem?_eq_none (by scalar_tac)]; exact (spec_ok _).2 ⟨rfl, rfl⟩
  have lt : i.val < A.taken.val.length := by scalar_tac
  rw [List.getElem?_eq_getElem lt]
  split
  swap
  · rw [Option.filter_eq_none_iff.2 (by simpa using fun a b => ‹¬ _› (hr.2 ⟨a, b⟩))]; exact (spec_ok _).2 ⟨rfl, rfl⟩
  obtain ⟨len, len'⟩ := hr.1 ‹_›
  rw [Option.filter_some_pos (by simpa using ⟨len, len'⟩)]
  obtain ⟨k1, k2⟩ := h.1 _ (List.getElem_mem lt)
  obtain ⟨t, et, rfl⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec A.taken i lt)
  simp only [alloc.vec.Vec.index_slice_index, et, bind_tc_ok, lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair, firm.audit.copy_wires,
    firm.audit.copy_wires_loop, firm.audit.copy_publics, firm.audit.copy_publics_loop, firm.audit.wires_there, firm.audit.wires_there_loop,
    firm.audit.publics_there, firm.audit.publics_there_loop, List.forall_mem_map]
  refine spec_bind (theres u.points.deref _ true fun _ _ => rfl) fun g hg => spec_bind (theres u.publics.deref _ g fun _ _ => rfl) fun g1 h1 => ?_
  simp only [hg, deref_val, true_and] at h1
  refine spec_bind (copies u.points.deref (fun d m => h.2 d (List.mem_append_left _ (by simpa using m))) _ s.points.slice g1 h1
    (by simpa only [deref_val] using fun c => c.1) (fun a m => len ▸ k1 a (by simpa using m)) fun _ _ => rfl) fun s3 e1 => ?_
  refine spec_bind (copies u.publics.deref (fun d m => h.2 d (List.mem_append_right _ (by simpa using m))) _ s.publics.slice g1 h1
    (by simpa only [deref_val] using fun c => c.2) (fun a m => (k2 a (by simpa using m)).trans_le len') fun _ _ => rfl) fun s7 e2 => ?_
  simp only [deref_val, show s.points.slice.val = s.points.val from rfl, show s.publics.slice.val = s.publics.val from rfl] at e1 e2
  have v3 : vec s3.val = ⟨s3⟩ := (Mirror.vec_eq rfl).symm
  have v7 : vec s7.val = ⟨s7⟩ := (Mirror.vec_eq rfl).symm
  rw [← h1] at e1 e2
  simp only [← h1, ← e1, ← e2, v3, v7]
  split <;> simp [*]
theorem stop_returns (r : run.Run) : run.Run.stop r ⦃ _ => True ⦄ := by
  have wipe : Polys.Wipes (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes) := fun _ => ⟨_, rfl⟩
  unfold run.Run.stop run.firm.Run.stop_firm
  simp only [alloc.vec.Vec.clear, bind_tc_ok]
  refine spec_bind (helps_holds.1 _) fun _ _ => spec_bind (helps_holds.1 _) fun _ _ => spec_bind (helps_holds.1 _) fun _ _ =>
    spec_bind (wipe.vec _) fun _ _ => spec_bind (wipe.vec _) fun _ _ => ?_
  split
  · simp
  · exact spec_bind ((wipe.arrays _).array _) fun _ _ => by simp
theorem closed_spec (u : run.Run) (b : Bool) (p : Prop) (h : b = true ↔ u.firm.isSome ∧ u.plan.run ∧ ¬ IsAudit u.plan ∧ p) :
    (if b = true then do
      let x ← run.firm.Run.phase u
      run.firm.Phase.Insts.CoreCmpPartialEqPhase.eq x run.firm.Phase.Closed
    else ok false : Result Bool) ⦃ a => (a = true ↔ p ∧ ClosedRun u) ⦄ := by
  unfold ClosedRun
  split <;> rename_i c
  · obtain ⟨h1, h2, h3, h4⟩ := h.1 c
    obtain ⟨s, e⟩ := Option.isSome_iff_exists.1 h1
    simp only [run.firm.Run.phase, run.firm.Run.state, e, run.Stage.Insts.CoreCmpPartialEqStage.eq,
      run.firm.Phase.Insts.CoreCmpPartialEqPhase.eq, bind_tc_ok]
    cases u.stage <;> cases z : s.phase <;>
      simp [h2, h3, h4, z, read_discriminant, run.Stage.read_discriminant, run.firm.Phase.read_discriminant]
  · exact (spec_ok _).2 (iff_of_false nofun fun ⟨a, b, d, _, _, e, _⟩ => c (h.2 ⟨Option.isSome_of_mem e, b, d, a⟩))

end Audit
open Audit

theorem audits_holds : Audits := by
  refine fun _ X A => ⟨fun k nm first coins => ?_, fun nm => ?_, fun i r u h => ?_, fun i r u h => ?_⟩
  · simp only [firm.audit.Audit.open, lift, Clone.plan, bind_tc_ok, uncurry_apply_pair]
  · simp only [firm.audit.Audit.relay, Clone.plan, bind_tc_ok]
  · have stop (r : run.Run) (x : core.result.Result Unit Abort) {post} (h : ∀ r', run.Run.stop r = ok r' → post (x, r')) :
        (do let r' ← run.Run.stop r; ok (x, r')) ⦃ post ⦄ := by
      obtain ⟨r', e, -⟩ := spec_imp_exists (stop_returns r)
      rw [e, bind_tc_ok]; exact (spec_ok _).2 (h r' e)
    have first : run.Run.open_until r 0#usize = ok (decide ((r.stage = .Ready ∨ r.stage = .Prepared) ∧ r.done.val = 0)) := by
      unfold run.Run.open_until run.Stage.Insts.CoreCmpPartialEqStage.eq
      cases r.stage <;> simp [read_discriminant, run.Stage.read_discriminant]
    obtain ⟨b, eb, hb⟩ := spec_imp_exists (reads_holds r.plan).2.1
    obtain ⟨b', eb', hb'⟩ := spec_imp_exists (reads_holds u.plan).2.1
    unfold firm.audit.Audit.pour
    refine spec_bind (Pₘ := fun y => y = (r, u.plan, decide (u.firm.isSome ∧ u.plan.run ∧ ¬ IsAudit u.plan ∧ r.setup = u.setup))) ?_ ?_
    · have same (v) (e : u.plan.run = v) : { u.plan with run := v } = u.plan := e ▸ rfl
      simp only [eb', bind_tc_ok, ← hb', array_eq, core.option.Option.is_some, eq_comm (a := r.setup)]
      split_ifs <;> simp_all
    rintro _ rfl
    refine spec_bind (closed_spec u _ (r.setup = u.setup) decide_eq_true_iff) fun o ho => ?_
    refine spec_bind (Pₘ := fun a => a = decide _) (by rw [first]; exact (spec_ok _).2 rfl) fun a ha => spec_bind (Pₘ := fun y => y = (r,
      decide ((r.stage = .Ready ∨ r.stage = .Prepared) ∧ r.done.val = 0 ∧ IsAudit r.plan ∧ r.me = u.me ∧ r.setup = u.setup ∧ ClosedRun u))) ?_ ?_
    · replace ho : o = decide (r.setup = u.setup ∧ ClosedRun u) := Bool.eq_iff_iff.2 (ho.trans decide_eq_true_iff.symm)
      simp only [eb, bind_tc_ok, ← hb, ha, ho]
      split_ifs <;> simp_all
    rintro _ rfl
    simp only [uncurry_apply_pair, decide_eq_true_eq]
    split
    · simp only [bind_assoc]
      refine spec_bind (copy_spec A i _ _ h) ?_
      rintro ⟨_ | _, s⟩ e <;> simp only [uncurry_apply_pair, bind_tc_ok, core.result.Result.is_err, Bool.false_eq_true, if_false, if_true]
      · exact (spec_ok _).2 ⟨s, e, by simp⟩
      · exact stop _ _ fun r' e' => ⟨s, e, by simpa using e'⟩
    · simp only [uncurry_apply_pair, bind_tc_ok, core.result.Result.is_err, if_true]
      exact stop _ _ fun r' e' => ⟨rfl, e'⟩
  · unfold firm.audit.Audit.fill
    by_cases c : r.shadow = u.shadow
    · rw [if_neg (by simp [c])]
      exact spec_bind (copy_spec A i _ _ h) fun ⟨x, s⟩ e => (spec_ok _).2 (by simp only [uncurry', if_pos c]; exact ⟨s, rfl, e⟩)
    · rw [if_pos (by simp [c])]
      exact (spec_ok _).2 (by simp only [uncurry', if_neg c]; exact ⟨trivial, trivial⟩)

end Refine.SeedEngineFirm.Proof
