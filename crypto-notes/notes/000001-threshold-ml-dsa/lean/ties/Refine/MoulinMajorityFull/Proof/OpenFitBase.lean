import Refine.MoulinMajorityFull.Proof.FipsBitsMath
import Refine.MoulinMajorityFull.Proof.OpenSpecRows
import Refine.MoulinMajorityFull.Proof.QuorumLoops
open MoulinMajority
open moulin_majority_full.quorum
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full
variable [X : MoulinMajority.Rust.Ext] {F O : Type} {m : ℕ} [Fact m.Prime] {G : Setup}

structure PartyIs (OI : open.Opener O) (cr : Quorum) (t : MoulinMajority.Task G) (Live : O → Prop) : Prop where
  (group : ∀ p : O, Live p → OI.prepRunningInst.quorum p ⦃ a => QuorumIs a.val t ⦄)
  (link : ∀ p : O, OI.prepRunningInst.link p ⦃ _ => True ⦄)
  (is : QuorumIs cr t)
  (ok : G.Ok)
  (points : NewPoints t)
  (small : Small t)
  (task : t.Ok)

omit X [Fact m.Prime] in
theorem quorumIs_unique {a b : Quorum} {t : MoulinMajority.Task G} (ha : QuorumIs a t) (hb : QuorumIs b t) : a = b := by
  obtain ⟨k1, o1, n1, f1, nf1, s1, c1, w1, -⟩ := ha
  obtain ⟨k2, o2, n2, f2, nf2, s2, c2, w2, -⟩ := hb
  have ho : a.old.val = b.old.val := by
    rw [← o2] at o1
    exact List.map_injective_iff.2 (fun x y h => UScalar.eq_of_val_eq h) o1
  cases a; cases b
  simp only at k1 k2 n1 n2 f1 f2 nf1 nf2 s1 s2 c1 c2 w1 w2 ho
  congr 1
  · exact k1.trans k2.symm
  · exact (alloc.vec.Vec.eq_iff _ _).mpr ho
  · exact UScalar.eq_of_val_eq (n1.trans n2.symm)
  · exact UScalar.eq_of_val_eq (f1.trans f2.symm)
  · exact UScalar.eq_of_val_eq (nf1.trans nf2.symm)
  · exact UScalar.eq_of_val_eq (c1.trans c2.symm)
  · exact UScalar.eq_of_val_eq (w1.trans w2.symm)
  · exact Std.Array.ext _ _ (s1.trans s2.symm)

omit X [Fact m.Prime] in
theorem PartyIs.quorum_eq {OI : open.Opener O} {cr : Quorum} {t : MoulinMajority.Task G} {Live : O → Prop} (hp : PartyIs OI cr t Live)
    (p : O) (hl : Live p) : OI.prepRunningInst.quorum p ⦃ a => a.val = cr ⦄ :=
  spec_mono (hp.group p hl) fun _ h => quorumIs_unique h hp.is

omit X [Fact m.Prime] in
theorem PartyIs.mono {OI : open.Opener O} {cr : Quorum} {t : MoulinMajority.Task G} {A B : O → Prop} (hp : PartyIs OI cr t A)
    (h : ∀ p, B p → A p) : PartyIs OI cr t B :=
  ⟨fun p hb => hp.group p (h p hb), hp.link, hp.is, hp.ok, hp.points, hp.small, hp.task⟩

omit X in
theorem allM_same' {T : Type} [DecidableEq T] (l : List (T × T)) {f : T × T → Result Bool}
    (h : ∀ x, f x = ok (decide (x.1 = x.2))) : List.allM f l = ok (decide (∀ x ∈ l, x.1 = x.2)) := by
  induction l with
  | nil => simp [List.allM, pure]
  | cons x l ih => rw [List.allM, h, bind_tc_ok]; by_cases e : x.1 = x.2 <;> simp [e, ih, pure]
omit X in
theorem zip_same' {T : Type} {a b : List T} (h : a.length = b.length) : (∀ x ∈ a.zip b, x.1 = x.2) ↔ a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b => simp only [List.zip_cons_cons, List.forall_mem_cons, List.cons.injEq]; rw [ih (by simpa using h)]
omit X [Fact m.Prime] in
open Classical in
theorem vec_eq_laws {I : field.Scalar F} (L : Laws I m) (v w : alloc.vec.Vec F) :
    alloc.vec.partial_eq.PartialEqVec.eq I.corecmpPartialEqInst v w = ok (decide (v = w)) := by
  have he (x : F × F) : I.corecmpPartialEqInst.eq x.1 x.2 = ok (decide (x.1 = x.2)) := by
    obtain ⟨r, e, h⟩ := spec_imp_exists (L.eq x.1 x.2)
    rw [e]; congr 1; by_cases q : x.1 = x.2 <;> simp_all
  unfold alloc.vec.partial_eq.PartialEqVec.eq
  by_cases l : v.length = w.length
  · rw [if_pos l, allM_same' _ he]; simp only [zip_same' l, alloc.vec.Vec.eq_iff]
  · rw [if_neg l, decide_eq_false (show ¬ v = w from fun e => l (congrArg _ e))]
omit X [Fact m.Prime] in
theorem list_eq_of_laws {I : field.Scalar F} (L : Laws I m) {a b : List F} (ha : Goods L a) (hb : Goods L b)
    (h : a.map L.val = b.map L.val) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b =>
      simp only [List.map_cons, List.cons.injEq] at h
      have hx : x = y := L.inj (ha x (by simp)) (hb y (by simp)) h.1
      rw [hx, ih (fun z hz => ha z (by simp [hz])) (fun z hz => hb z (by simp [hz])) h.2]
omit X [Fact m.Prime] in
theorem open_deref_val {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref]
omit X [Fact m.Prime] in
theorem usize_32 : (2 : ℕ) ^ 32 - 1 ≤ Usize.max := by scalar_tac
omit X in
theorem check_ite (t : Test) {b : Bool} {p : Prop} [Decidable p] (h : b = true ↔ p) :
    check t b = ok (if p then .Ok () else .Err (.Failed t)) := by
  unfold check holds; cases b <;> simp_all

omit X [Fact m.Prime] in
theorem olds_le {t : MoulinMajority.Task G} (hG : G.Ok) (ht : t.Ok) : t.partyList.length ≤ 128 := by
  have e : t.partyList.length = t.parties.card := by simp [Task.partyList]
  rw [e]
  have h1 : ∀ a ∈ t.parties, G.point a ∈ Finset.Icc 1 128 := fun a _ => Finset.mem_Icc.2 (hG.1 a)
  have h2 : Set.InjOn G.point t.parties := fun a ha b hb h => ((hG.2 t.committee).1.injOn) (ht.1 ha) (ht.1 hb) h
  simpa using Finset.card_le_card_of_injOn G.point h1 h2
omit X [Fact m.Prime] in
theorem f_lt_olds {t : MoulinMajority.Task G} (ht : t.Ok) : t.f + 1 ≤ t.partyList.length := by
  have e : t.partyList.length = t.parties.card := by simp [Task.partyList]
  have h1 := ht.2.1.card_pos
  have h2 := ht.2.2.1
  rw [e]; unfold Task.f Setup.f; omega

def fittedL (t : MoulinMajority.Task G) (rows : List (ZMod m)) : List (ZMod m) × Option ℕ :=
  (FitL.atZero (t.partyList.map G.point) t.f).read rows

@[step] theorem open_fitted_spec (OpI : open.Opens F) (OI : open.Opener O) (L : Laws OpI.fieldScalarInst m)
    {cr : Quorum} {t : MoulinMajority.Task G} (Inv : O → Prop) (hp : PartyIs OI cr t Inv) (hmis : ∀ p (rows : Slice F) (first : Usize), Inv p → OI.misfits OpI p rows first ⦃ q => Inv q ⦄)
    (party : O) (hInv : Inv party) (rows : Slice F) (hg : Goods L rows.val)
    (hr : rows.val.length = rows.val.length / t.partyList.length * t.partyList.length) (hc : rows.val.length < 2 ^ 32)
    (hm : rows.val.length * t.partyList.length ≤ Usize.max) :
    open.fitted OpI OI party rows ⦃ p => (match p.1 with
      | .Ok v => (fittedL t (rows.val.map L.val)).2 = none ∧ Goods L v.val ∧
          v.val.map L.val = (fittedL t (rows.val.map L.val)).1
      | .Err e => (fittedL t (rows.val.map L.val)).2 ≠ none ∧ e = End.Failed Test.OpenedDegree) ∧ Inv p.2 ⦄ := by
  have hf := f_lt_olds hp.task
  have h128 := olds_le hp.ok hp.task
  unfold open.fitted
  step with hp.quorum_eq party hInv as ⟨a, ha⟩
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, ha, bind_tc_ok]
  step with quorum_points_spec hp.ok hp.points hp.is hp.small Side.Old as ⟨v, hv⟩
  simp only [sideParties, Rust.nats] at hv
  step with hp.quorum_eq party hInv as ⟨a1, ha1⟩
  have hvl : v.val.length = t.partyList.length := by simpa using congrArg List.length hv
  have hf1 : a1.val.f.val = t.f := by rw [ha1]; exact hp.is.f
  step with points_Fit_at_zero_spec L v.deref a1.val.f (by simp [alloc.vec.Vec.deref, hvl, hf1, hf]) as ⟨fit, hfit⟩
  have hv' : (v.deref.val.map fun x => x.val) = t.partyList.map G.point := by simpa [alloc.vec.Vec.deref] using hv
  rw [hv', hf1] at hfit
  obtain ⟨FL, hFL⟩ : ∃ FL : FitL (ZMod m), FL = FitL.atZero (t.partyList.map G.point) t.f := ⟨_, rfl⟩
  rw [← hFL] at hfit
  have hseats : fit.parties.val = t.partyList.length := by rw [hfit.1, hFL]; simp [FitL.atZero, FitL.new]
  have hwl : fit.weights.val.length ≤ t.partyList.length := by
    have := congrArg List.length hfit.2.2.1
    simp only [List.length_map] at this
    rw [this, hFL]
    simp only [FitL.atZero, FitL.new, List.length_append, List.length_singleton, List.length_map, List.length_drop, numL]
    omega
  have hopens : fit.opens.val = 1 := by rw [hfit.2.1, hFL]; rfl
  have hmax := usize_32
  have hfl : fittedL t (rows.val.map L.val) = FL.read (rows.val.map L.val) := by rw [hFL]; rfl
  have hreadspec := points_Fit_read_spec L fit FL hfit rows hg
    (by omega) (by omega) (by omega) (by rw [hseats]; exact hr) hc
    (le_trans (Nat.mul_le_mul_left _ hwl) hm)
  step with hreadspec as ⟨values, misfit, hgv, hval, hmis'⟩
  simp only [secret.Secret.new, bind_tc_ok]
  cases misfit with
  | none =>
    simp only [bind_tc_ok, Option.isNone_none]
    rw [check_ite Test.OpenedDegree (p := True) (by simp), if_pos trivial, bind_tc_ok]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    step with hp.link party as ⟨o⟩
    have hn : (fittedL t (rows.val.map L.val)).2 = none := by rw [hfl, ← hmis']; rfl
    split
    · simp only [core.hint.black_box, bind_tc_ok]
      step with hreadspec as ⟨again, misfit1, hga, hvala, hmisa⟩
      have e1 : again = values := (alloc.vec.Vec.eq_iff _ _).2 (list_eq_of_laws L hga hgv (hvala.trans hval.symm))
      have e2 : misfit1 = none := by
        have h3 := hmisa.trans hmis'.symm
        cases misfit1 with
        | none => rfl
        | some x => simp at h3
      subst e1 e2
      simp only [secret.Secret.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, vec_eq_laws L, decide_true, if_true,
        Option.isNone_none, guard.hold, spec_ok]
      exact ⟨⟨hn, hgv, by rw [hfl, hval]⟩, hInv⟩
    · simp only [spec_ok]
      exact ⟨⟨hn, hgv, by rw [hfl, hval]⟩, hInv⟩
  | some first =>
    simp only [Option.isNone_some]
    step with hmis party rows first hInv as ⟨party1, hI1⟩
    rw [check_ite Test.OpenedDegree (p := False) (by simp), if_neg not_false, bind_tc_ok]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, spec_ok]
    exact ⟨⟨by rw [hfl, ← hmis']; simp, rfl⟩, hI1⟩

@[step] theorem open_listed_spec (OpI : open.Opens F) (OI : open.Opener O) (L : Laws OpI.fieldScalarInst m)
    {cr : Quorum} {t : MoulinMajority.Task G} (Inv : O → Prop) (hp : PartyIs OI cr t Inv) (hmis : ∀ p (rows : Slice F) (first : Usize), Inv p → OI.misfits OpI p rows first ⦃ q => Inv q ⦄)
    (party : O) (hInv : Inv party) (landed : link.received.Received) (i vector : Usize) (R : ℕ → List (ZMod m))
    (hE : ∀ p : Usize, p.val < t.partyList.length → ∀ out : alloc.vec.Vec F, Goods L out.val →
      out.val.length + (R p.val).length ≤ Usize.max →
      open.append_entry OpI.fieldScalarInst out landed cr i vector p ⦃ r => ∃ l, r.val = out.val ++ l ∧ Goods L l ∧
        l.map L.val = R p.val ⦄)
    (hlen : ∃ k, ∀ p < t.partyList.length, (R p).length = k) (hc : ((List.range t.partyList.length).flatMap R).length < 2 ^ 32)
    (hm : ((List.range t.partyList.length).flatMap R).length * t.partyList.length ≤ Usize.max) :
    open.listed OpI OI party landed i vector ⦃ p => (match p.1 with
      | .Ok v => (fittedL t ((List.range t.partyList.length).flatMap R)).2 = none ∧ Goods L v.val ∧
          v.val.map L.val = (fittedL t ((List.range t.partyList.length).flatMap R)).1
      | .Err e => (fittedL t ((List.range t.partyList.length).flatMap R)).2 ≠ none ∧ e = End.Failed Test.OpenedDegree) ∧ Inv p.2 ⦄ := by
  have hmax := usize_32
  obtain ⟨k, hk⟩ := hlen
  have hflat : ((List.range t.partyList.length).flatMap R).length = t.partyList.length * k := by
    rw [List.length_flatMap]
    rw [List.sum_eq_card_nsmul _ k (by intro x hx; simp only [List.mem_map, List.mem_range] at hx; obtain ⟨p, hp', rfl⟩ := hx; exact hk p hp')]
    simp [mul_comm]
  unfold open.listed
  step with hp.quorum_eq party hInv as ⟨a, ha⟩
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, ha, bind_tc_ok]
  step with hp.quorum_eq party hInv as ⟨a1, ha1⟩
  simp only [ha1]
  step with quorum_places_spec hp.is hp.small Side.Old as ⟨r, hr1, hr2⟩
  simp only [placesOf] at hr1 hr2
  step with open_rows_at_spec L landed cr i vector r R
    (fun p hp1 hp2 out hout hroom => by
      rw [hr1, Nat.sub_zero] at *
      exact hE p (by omega) out hout hroom)
    (by rw [hr1, hr2, Nat.sub_zero, ← List.length_flatMap]; omega) as ⟨rows, hgr, hrows⟩
  rw [hr1, hr2, Nat.sub_zero] at hrows
  have hrl : rows.val.length = t.partyList.length * k := by rw [← List.length_map L.val, hrows, hflat]
  have hpos : 0 < t.partyList.length := by have := f_lt_olds hp.task; omega
  have hdv : rows.deref.val = rows.val := by simp [alloc.vec.Vec.deref]
  simp only [secret_deref, bind_tc_ok]
  step with open_fitted_spec OpI OI L Inv hp hmis party hInv rows.deref (by rw [hdv]; exact hgr)
    (by rw [hdv, hrl, Nat.mul_div_cancel_left _ hpos, mul_comm])
    (by rw [hdv, hrl, ← hflat]; exact hc) (by rw [hdv, hrl, ← hflat]; exact hm)
    as ⟨res, party1, hres, hI1⟩
  rw [hdv, hrows] at hres
  cases res with
  | Ok val =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    step as ⟨v1, hv1⟩
    case h => exact fun x _ => L.clone x
    obtain ⟨h1, h2, h3⟩ := hres
    have e : v1.val = val.val := by
      have := congrArg (fun s => s.val) hv1; simp only [open_deref_val] at this; exact this.symm
    exact ⟨h1, by rw [e]; exact h2, by rw [e]; exact h3, hI1⟩
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, spec_ok]
    exact ⟨hres, hI1⟩

end Refine.MoulinMajorityFull
