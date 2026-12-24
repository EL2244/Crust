import Refine.FrazilRobust.Proof.Coordinator.Settle
/-! # Events, counts and calls for certificates -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Bureau
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group)
open frazil.view (Name)
open seed_engine (Abort)
open seed_engine.keys (Terms)
open seed_engine.firm.claims (Roster)
open Common (Bytes Vec)
open frazil_robust.watch (Watch Next Inquiry Kept Stored)
open frazil_robust.coordinator (Coordinator Choice Blame Job Turn)
open frazil_robust.coordinator.run (Run Signer)
open frazil_robust.coordinator.trial (Exhibit)
open Refine.SeedEngineFirm (Board)
open Refine.Frazil.Script (word vec)

variable [X : frazil_robust.Ext] {g : Group} {t : Terms} {B : Board} {R : Roster} {a : ℕ} {β : Option (Course × Got)} {C : Coordinator}
  {O : Office} {E : Tagged} {r : Run} {c : Course}

/-- New counts, and more calls for certificates. -/
theorem St.counts (h : St g t B R a β C O E) (k : coordinator.Counts) {s a'} (e : scoreIn k = s) (l : Low a' s) (ha : a ≤ a') :
    St g t B R a' β { C with counts := k } { O with score := s } E :=
  h.move { h.fields with score := e } { h.inv.mono ha with score := l }
theorem St.file (h : St g t B R a β C O E) (v : alloc.vec.Vec Exhibit) {l} (e : v.val = O.docket ++ l) (hl : ∀ x ∈ l, Filed x) :
    St g t B R (a + l.length) β { C with docket := v } { O with docket := O.docket ++ l } E :=
  h.move { h.fields with docket := e } { h.inv.mono (Nat.le_add_right ..) with
    docket := ⟨by have := h.inv.docket.1; simp; omega, fun x m => (List.mem_append.1 m).elim (h.inv.docket.2 x) (hl x)⟩ }
theorem St.stop (h : St g t B R a β C O E) (b : Bool) : St g t B R a β { C with broken := C.broken || b } { O with broken := O.broken || b } E :=
  h.move { h.fields with broken := by rw [← h.fields.broken] } { h.inv with stock := h.inv.stock.weaken (by simp +contextual) }
theorem strike_spec (v : alloc.vec.Vec (Stored × Usize × U32)) (b : Blame) : Coordinator.settle_loop ⟨0#usize, v.len⟩ v b.named b.late ⦃ r =>
    batchesOf r = (batchesOf v).map fun x => (x.1, x.2.1, x.2.2.ldiff (blamed b).any) ⦄ := by
  unfold Coordinator.settle_loop
  refine index_loop _ (fun k u => batchesOf u = (batchesOf v).mapIdx fun j x => if j < k then (x.1, x.2.1, x.2.2.ldiff (blamed b).any) else x)
    _ _ _ _ (by simp) (mapIdx_none ..).symm ?_ ?_
  · intro i it it' u hi e hu
    have hi : i.val < (batchesOf v).length := by simpa using hi
    obtain ⟨iu, eu⟩ := ahead_at hu hi
    simp only [Coordinator.settle_loop.body, e, bind_tc_ok, Std.lift]
    step with any_spec as ⟨y, hy⟩
    step as ⟨s, c, w, back, hs, hback⟩
    refine ⟨_, rfl, ?_⟩
    rw [← mapIdx_take _ (fun _ x => (x.1, x.2.1, x.2.2.ldiff (blamed b).any)) hi, ← hu, ← eu, ← hs, hback, ← hy, ← and_not]
    simp [batchesOf, List.map_set]
  · intro it it' u e hu
    simp only [Coordinator.settle_loop.body, e, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, hu.trans (List.ext_getElem (by simp) fun j h1 h2 => ?_)⟩
    rw [List.getElem_mapIdx, if_pos (by simpa using h1)]
    simp
theorem settle_spec (h : St g t B R a β C O E) (ha : a < 2 ^ 57) (b : Blame) {y} (e : blamed b = y) (hy : y.any < 2 ^ g.profile.n.val) :
    Coordinator.settle C b ⦃ C' => St g t B R (a + 2 ^ 43) β C' (O.settle g y) E ⦄ := by
  have G := h.ground; have := G.sizes; have f := h.fields; have q := h.inv.queue
  subst e
  unfold Coordinator.settle Office.settle
  step with any_spec as ⟨i, hi⟩
  step with active_spec h as ⟨u, hu⟩
  simp only [Std.lift, bind_tc_ok]
  step with ones_spec as ⟨n, hn, _⟩
  have en : (C.named ||| b.named).val = O.named ||| (blamed b).named := by rw [UScalar.val_or, f.named]; rfl
  have eh : (i &&& u).val = (blamed b).any &&& O.active g := by rw [UScalar.val_and, hi, hu]
  have ef : C.terms.f.val = g.profile.f.val := by rw [h.terms]; omega
  rw [← en, ← hn, ← eh]
  split
  · rw [if_pos (by scalar_tac)]
    exact (spec_ok _).2 (by simpa using (h.stop true).mono (Nat.le_add_right ..))
  rw [if_neg (by scalar_tac)]
  step with members_spec as ⟨v, hv⟩
  rw [and_not] at hv
  have fresh : ∀ j ∈ rising ((i &&& u).val.ldiff (C.named ||| b.named).val), (j < g.profile.n.val ∧ ¬ (C.named ||| b.named).val.testBit j) ∧ j ∉ O.late :=
      fun j m => by
    have := (mem_rising.1 m).2
    simp only [eh, Office.active, Office.unnamed, Nat.testBit_ldiff, Nat.testBit_and, testBit_setOf, testBit_everyone] at this
    simp_all
  step with queue_spec h (by omega) _ ⟨en ▸ Nat.or_lt_two_pow q.1 (any_lt.1 hy).1, by scalar_tac⟩ v.deref (by
    rw [deref_val, hv]
    exact List.nodup_append.2 ⟨q.2.1.filter _, rising_nodup _, fun x m z m' c => (fresh z m').2 (c ▸ List.mem_of_mem_filter m)⟩)
    (by rw [deref_val, hv]; exact fun j m => (fresh j m).1) as ⟨C1, h2⟩
  rw [deref_val, hv] at h2
  obtain ⟨N, hN, eN⟩ : ∃ N, Office.queue g { O with named := (C.named ||| b.named).val } (rising ((i &&& u).val.ldiff (C.named ||| b.named).val)) = N ∧
    N.named = (C.named ||| b.named).val := ⟨_, rfl, rfl⟩
  rw [hN] at h2 ⊢
  have f2 := h2.fields
  step with ones_spec as ⟨m, hm, _⟩
  have ev : C1.counts.events.val = N.score.events := congrArg Score.events f2.score
  have : N.score.events < 2 ^ 60 + (a + 32) := h2.inv.score.plain _ (by simp)
  step as ⟨ev', hev⟩
  step with strike_spec as ⟨w, hw⟩
  rw [f2.batches] at hw
  have h3 : St g t B R (a + 64) β { C1 with batches := w, counts := { C1.counts with events := ev' } }
      { N with score.events := N.score.events + card (i &&& u).val, batches := N.batches.map fun x => (x.1, x.2.1, x.2.2.ldiff (blamed b).any) } E :=
    h2.move { f2 with batches := hw, score := by rw [← f2.score, ← hm]; simp only [scoreIn, hev, show (UScalar.cast .U64 m).val = m.val by scalar_tac] } { h2.inv.mono (by omega) with
      stock := h2.inv.stock.strike _, few := by simpa [loose] using h2.inv.few
      score := ⟨fun c k => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at k
        have p := h2.inv.score.plain
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at p
        omega, (h2.inv.score.mono (by omega)).spent⟩ }
  step with sift_spec h3 (by omega) 0#usize (by simp) as ⟨C2, h4⟩
  step with sift_spec h4 (by omega) 1#usize (by simp) as ⟨C3, h5⟩
  step with sift_spec h5 (by omega) 2#usize (by simp) as ⟨C4, h6⟩
  exact spec_mono (forget_spec h6 ((congrArg Office.named (((sift_framed ..).trans (sift_framed ..)).trans (sift_framed ..))).trans eN))
    fun C5 h7 => h7.mono (a' := a + 2 ^ 43) (by omega)

end Refine.FrazilRobust.Proof.Bureau
