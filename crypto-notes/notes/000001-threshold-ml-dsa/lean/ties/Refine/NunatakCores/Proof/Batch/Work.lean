import Refine.NunatakCores.Proof.Batch.Deal
import Refine.NunatakCores.Proof.Batch.Terms
import Refine.NunatakCores.Proof.Batch.Tags
/-! # What the next round needs -/
noncomputable section
namespace Refine.NunatakCores.Prep
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Classical
open nunatak_cores.profile (Profile Form Roles)
open nunatak_cores.layout (Origin)
open Refine.NunatakCores.Proof
open seed_engine (Abort keys.Keys)
open seed_engine.program (Plan)
open nunatak_cores.layout (Layout Slot Fresh Piece)
open Terms
variable {sh : key.Share} {b : batch.Batch} {y y' : State}

/-! ## Steps that may refuse -/
theorem lift_bind {α β : Type} {m : Halts α} {f : α → Work β} {e : Except Abort β} :
    ((liftM m : Work α) >>= f) = .ok e ↔ ∃ a, m = .ok a ∧ f a = .ok e := by
  simp only [work_bind, work_lift]
  constructor
  · rintro (⟨a, ⟨c, h, e⟩, h'⟩ | ⟨c, ⟨a, -, e⟩, -⟩)
    · cases e; exact ⟨a, h, h'⟩
    · cases e
  · rintro ⟨a, h, h'⟩; exact .inl ⟨a, ⟨a, h, rfl⟩, h'⟩

theorem done_lt (h : Prepares sh b y) : y.x.done < 2 ^ 32 := by
  have := h.run.1.bounds.2.1
  have := h.run.2.1.plain.lengths.2.2.2.2.2.1
  unfold cap at this; omega
theorem sums_round (h : Prepares sh b y) {u v} (e : b.layout.difference = (u, v)) :
    seed_engine.program.Plan.round y.x.plan u ⦃ r => r.val = sumsAt y.x.plan y.layout ⦄ := by
  rw [show u = b.layout.difference.1 by rw [e], h.layout.1]
  exact spec_mono (Batch.Proof.round_spec _ _ h.layout.2.difference.1.1) fun r e => by rw [e]; rfl

theorem before_sum_spec (W : Words64) (hs : FitShare sh) (h : Prepares sh b y) (d : Usize) (hd : d.val = y.x.done) {a : Except Abort State}
    (e : beforeSum sh sh.group.profile (matrix sh.group) y = .ok a) :
    batch.Batch.before_sum b sh d ⦃ o b' => Matches (fun _ c => Prepares sh b' c ∧ Keeps y c) o a ⦄ := by
  have := done_lt h
  have um := Refine.SeedEngine.Batch.Proof.umax W
  unfold batch.Batch.before_sum
  step as ⟨i, hi⟩
  step with plan_spec (h.live W) as ⟨P, hP⟩
  subst hP
  rcases ed : b.layout.difference with ⟨u, v⟩
  step with sums_round h ed as ⟨j, hj⟩
  unfold beforeSum at e
  by_cases c : y.x.done + 1 ≠ sumsAt y.x.plan y.layout
  · rw [if_pos c, work_pure] at e
    subst e
    rw [if_pos (by simp only [bne_iff_ne, ne_eq, UScalar.eq_equiv]; omega)]
    simpa [Matches] using ⟨h, .refl y⟩
  · rw [if_neg c] at e
    rw [if_neg (by simp only [bne_iff_ne, ne_eq, UScalar.eq_equiv]; omega)]
    simp only [formEq_eq, bind_tc_ok, decide_eq_true_eq]
    split_ifs at e ⊢ with f
    · obtain ⟨y1, e1, e2⟩ := lift_bind.1 e
      obtain ⟨y2, e3, rfl⟩ := work_lift.1 e2
      step with round_spec W h e1 as ⟨b1, h1, k1⟩
      step with coarse_terms_spec W hs h1 e3 as ⟨b2, h2, k2⟩
      exact ⟨h2, k1.trans k2⟩
    · step with exact_terms_spec W hs h (by cases g : sh.group.profile.form <;> simp_all) e as ⟨o, b1, h1, z, L⟩
      cases o with
      | Ok u => simpa [core.result.Result.is_err] using h1
      | Err c =>
        simp only [core.result.Result.is_err, bind_tc_ok, if_true]
        step with (finishes W _ z L.ok L.runs).2.1 as ⟨r, hr⟩
        cases a <;> simp_all [Matches]

theorem after_sum_spec (W : Words64) (hs : FitShare sh) (h : Prepares sh b y) (d : Usize) (hd : d.val = y.x.done)
    (e : afterSum sh.group.profile (matrix sh.group) y = .ok y') : batch.Batch.after_sum b sh d ⦃ b' => Prepares sh b' y' ∧ Keeps y y' ⦄ := by
  have um := Refine.SeedEngine.Batch.Proof.umax W
  simp only [afterSum, bind_ok] at e
  obtain ⟨y1, e1, y2, e2, e3⟩ := e
  unfold batch.Batch.after_sum
  simp only [formEq_eq, bind_tc_ok, decide_eq_true_eq]
  refine spec_bind (Pₘ := fun b1 => Prepares sh b1 y1 ∧ Keeps y y1) ?_ fun b1 ⟨h1, k1⟩ => ?_
  · split_ifs with f
    · step with plan_spec (h.live W) as ⟨P, hP⟩
      subst hP
      rcases ed : b.layout.difference with ⟨u, v⟩
      step with sums_round h ed as ⟨j, hj⟩
      by_cases c : y.x.done = sumsAt y.x.plan y.layout
      · rw [if_pos ⟨f, c⟩] at e1
        rw [if_pos (UScalar.eq_of_val_eq (by omega))]
        exact sides_spec W h e1
      · rw [if_neg (fun a => c a.2), pure_ok] at e1
        rw [if_neg fun a => c (by rw [← hd, a, hj])]
        subst e1
        simpa using ⟨h, .refl y⟩
    · rw [if_neg (fun a => f a.1), pure_ok] at e1
      subst e1
      simpa using ⟨h, .refl y⟩
  refine spec_bind (Pₘ := fun b2 => Prepares sh b2 y2 ∧ Keeps y1 y2) ?_ fun b2 ⟨h2, k2⟩ => ?_
  · split_ifs with f
    · step with plan_spec (h1.live W) as ⟨P, hP⟩
      subst hP
      have cp := h1.run.2.1.readers.2.2.1
      step with Batch.Proof.weights_ready_spec y1.x.plan (fun l m => by have := cp l m; unfold cap at this; omega) as ⟨o, ho⟩
      have key : AtLink y.x.plan 1 y.x.done ↔ some d = o := by
        rw [k1.2.2.1] at ho
        unfold AtLink
        cases o <;> cases g : y.x.plan.link <;> simp_all
        exact ⟨fun a => UScalar.eq_of_val_eq (by omega), fun a => by rw [← hd, a, ho]⟩
      have eq : core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqUsize (some d) o = ok (decide (some d = o)) := by
        cases o <;> simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq, liftFun2, core.cmp.impls.PartialEqUsize.eq]
      simp only [eq, bind_tc_ok, decide_eq_true_eq]
      split_ifs with c
      · rw [if_pos ⟨f, key.2 c⟩] at e2
        exact factors_spec W hs h1 f e2
      · rw [if_neg (fun a => c (key.1 a.2)), pure_ok] at e2
        subst e2
        simpa using ⟨h1, .refl y1⟩
    · rw [if_neg (fun a => f a.1), pure_ok] at e2
      subst e2
      simpa using ⟨h1, .refl y1⟩
  have k := k1.trans k2
  have L := h2.layout.2
  have s0 := L.row.slots_le
  have m5 := L.row.digits
  have U := (L.upper (s := 0) (by omega)).j
  have ls := L.slots.1
  step with plan_spec (h2.live W) as ⟨P, hP⟩
  subst hP
  rw [h2.layout.1]
  step as ⟨s, hs'⟩
  have es : s = slot y2.layout 0 := by rw [hs', slot, getElem!_pos _ _ (by omega)]
  subst es
  step as ⟨u, hu⟩
  have mu := U.2 u (hu ▸ List.getElem_mem _)
  step with Batch.Proof.ready_public_spec y2.x.plan u mu.1.1 as ⟨i, hi⟩
  have ei : i.val = knownAt y.x.plan y.layout := by rw [hi, mu.2.2, k.2.1, k.2.2.1]
  by_cases c : y.x.done = knownAt y.x.plan y.layout
  · rw [if_pos c, bind_ok] at e3
    obtain ⟨y3, e4, e5⟩ := e3
    rw [if_pos (UScalar.eq_of_val_eq (by omega))]
    step with round_spec W h2 e4 as ⟨b3, h3, k3⟩
    exact spec_mono (cells_spec W hs h3 e5) fun b4 ⟨h4, k4⟩ => ⟨h4, (k.trans k3).trans k4⟩
  · rw [if_neg c, pure_ok] at e3
    rw [if_neg fun a => c (by rw [← hd, a, ei])]
    subst e3
    simpa using ⟨h2, k⟩

theorem work_spec (W : Words64) (hs : FitShare sh) (h : Prepares sh b y) {a : Except Abort State}
    (e : work sh sh.group.profile (matrix sh.group) y = .ok a) :
    batch.Batch.work b sh ⦃ o b' => Matches (fun _ c => Prepares sh b' c ∧ Keeps y c) o a ⦄ := by
  have um := Refine.SeedEngine.Batch.Proof.umax W
  have := done_lt h
  obtain ⟨y1, e1, e2⟩ := lift_bind.1 e
  unfold batch.Batch.work
  step with done_spec (h.live W) as ⟨d, hd⟩
  refine spec_bind (Pₘ := fun b1 => Prepares sh b1 y1 ∧ Keeps y y1) ?_ fun b1 ⟨h1, k1⟩ => ?_
  · by_cases c : y.x.done = 0
    · rw [if_pos c] at e1
      rw [if_pos (UScalar.eq_of_val_eq (by simp; omega))]
      exact joined_spec W hs h e1
    · rw [if_neg c, pure_ok] at e1
      rw [if_neg fun a => c (by rw [← hd, a]; rfl)]
      subst e1
      simpa using ⟨h, .refl y⟩
  rcases work_bind.1 e2 with ⟨y2, e3, e4⟩ | ⟨c, e3, rfl⟩
  · obtain ⟨y3, e5, e6⟩ := lift_bind.1 e4
    obtain ⟨y4, e7, rfl⟩ := work_lift.1 e6
    step with before_sum_spec W hs h1 d (hd.trans k1.2.2.2.2.2.1.symm) e3 as ⟨o, b2, m⟩
    obtain u | c := o
    swap
    · exact m.elim
    obtain ⟨h2, k2⟩ := m
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    step with after_sum_spec W hs h2 d (hd.trans (k1.trans k2).2.2.2.2.2.1.symm) e5 as ⟨b3, h3, k3⟩
    have k := (k1.trans k2).trans k3
    have L := h3.layout.2
    have lt : 0 < y3.layout.tags.val.length := by rw [L.tags.1]; unfold T; omega
    step as ⟨i, hi⟩
    step with plan_spec (h3.live W) as ⟨P, hP⟩
    subst hP
    rw [h3.layout.1]
    step as ⟨t, ht⟩
    have et : t = y3.layout.tags.val[0]! := by rw [ht, getElem!_pos y3.layout.tags.val 0 lt]
    rcases eb : t.bits with ⟨u, v⟩
    have eu : u = t.bits.1 := by rw [eb]
    step with Batch.Proof.round_spec y3.x.plan u (by rw [eu, ht]; exact (L.tags.2 0 lt).2.1.1) as ⟨j, hj⟩
    have ej : j.val = tagsAt y3.x.plan y3.layout := by rw [hj, eu, et]; rfl
    have ed := k.2.2.2.2.2.1
    unfold lastly at e7
    by_cases c : y3.x.done + 1 ≠ tagsAt y3.x.plan y3.layout
    · rw [if_pos c, pure_ok] at e7
      rw [if_neg fun a => c (by rw [← ej, ← a]; omega)]
      subst e7
      simpa [Matches] using ⟨h3, k⟩
    · simp only [if_neg c, bind_ok, need_ok] at e7
      obtain ⟨_, st, e8⟩ := e7
      rw [if_pos (UScalar.eq_of_val_eq (by omega))]
      step with settle_spec (h3.live W) st as ⟨o, r, ho, L'⟩
      subst ho
      simp only [bind_tc_ok]
      have h4 := h3.with L' (form_still _)
      rw [h3.layout.1] at h4
      step with bit_tags_spec W hs h4 e8 as ⟨b5, h5, k5⟩
      exact ⟨h5, k.trans k5⟩
  · step with before_sum_spec W hs h1 d (hd.trans k1.2.2.2.2.2.1.symm) e3 as ⟨o, b2, m⟩
    obtain u | c' := o
    · exact m.elim
    simpa [core.result.Result.Insts.CoreOpsTry.branch, Matches,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] using m

end Refine.NunatakCores.Prep
