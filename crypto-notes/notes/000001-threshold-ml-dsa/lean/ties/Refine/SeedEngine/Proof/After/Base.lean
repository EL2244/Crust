import Refine.SeedEngine.Proof.After.Serves
import Refine.SeedEngine.Proof.After.Extends
/-! # A run after the message: what a stop keeps, the keys and the weights -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.After
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.SeedEngine.Proof
variable {r : run.Run} {x : Online}

theorem me_bit (R : Drives r x) : x.me < 32 ∧ (preparers x.plan).testBit x.me := mem_listed.1 R.bounds.1
theorem holder_lt {P : Plan} (h : Running P) {v : ℕ} (hv : v ∈ listed (preparers P)) : v < P.terms.n.val :=
  (Nat.pow_lt_pow_iff_right (by decide)).1 ((Nat.ge_two_pow_of_testBit (mem_listed.1 hv).2).trans_lt h.parties.1)

theorem core (R : Drives r x) : Core r x.toParty :=
  ⟨R.fixed, ⟨R.view.1, R.view.2.2.1, R.view.2.2.2.2⟩, R.store, R.panels,
    mem_listed.2 ⟨(me_bit R).1, by rw [Nat.testBit_or, (me_bit R).2, Bool.true_or]⟩⟩
theorem fits_spec (W : Words64) (R : Drives r x) (k : keys.Keys) : run.Run.fits r k ⦃ b => (b = true ↔ x.On k) ⦄ := (core R).fits W R.seals.2.1 k

theorem stop_spec (R : Drives r x) : run.Run.stop r ⦃ r' => Drives r' x.stop ⦄ := by
  refine spec_mono (stop_plain r R.seals.1) fun r' ⟨e, h1, h2, h3, h4, S⟩ => ?_
  have S := S _ (R.fixed.1 ▸ R.store.publics)
  rw [e]
  exact ⟨R.fixed, ⟨R.view.1, rfl, R.view.2.2.1, congrArg bytes h2, congrArg bytes h3⟩, R.fixed.1 ▸ S, R.coins, R.waiting, R.tables, R.panels,
    R.bounds, ⟨rfl, rfl, h1, rfl, R.unused.2.2.2.2⟩, R.names, ⟨⟨.nil, h4 ▸ .nil⟩, by simp [Online.stop, cap]⟩, R.seals⟩

theorem ends_spec {o : core.result.Result Unit Abort} {a : Online.Move Unit} (E : Matches Done o a.1) (R : Drives r a.2) :
    run.Run.ends r o ⦃ o' r' => Matches Done o' (Online.ends a).1 ∧ Drives r' (Online.ends a).2 ⦄ := by
  obtain ⟨e, x⟩ := a
  unfold run.Run.ends
  cases o <;> cases e <;> simp only [Matches] at E <;> simp only [core.result.Result.is_err, bind_tc_ok, Online.ends]
  · simpa [Matches] using R
  · rw [if_pos trivial]
    step with stop_spec R as ⟨r', h⟩
    exact ⟨E, h⟩

/-- The weight over a panel, from the list of those met so far or new. -/
theorem weight_spec (W : Words64) (h : Running x.plan) (R : Drives r x) (panel : U32) (slot : Usize)
    (hp : panel.val < 2 ^ x.plan.terms.n.val) (hs : slot.val < x.plan.terms.slots.val) :
    run.Run.weight r panel slot ⦃ w r' => IsWeight x.plan.terms panel.val x.me slot.val w ∧ Drives r' x ∧
      r' = { r with panels := r'.panels } ⦄ := by
  refine spec_mono (core_weight W h.plain.1 (core R) panel slot hp hs) fun ⟨w, r'⟩ ⟨h1, C, e⟩ => ⟨h1, ?_, e⟩
  rw [e]
  exact ⟨R.fixed, R.view, R.store, R.coins, R.waiting, R.tables, C.panels, R.bounds, R.unused, R.names, R.pending, R.seals⟩

/-- The check and the ring of a claim, as the code reads them. -/
theorem check_at {P : Plan} (c : Usize) (h : c.val < P.checks.val.length) : cell P.checks c ⦃ y => y = checkOf P c.val ⦄ := cell_spec _ _ h
theorem check_mem {P : Plan} {c : ℕ} (h : c < P.checks.val.length) : checkOf P c ∈ P.checks.val := by
  rw [checkOf, getElem!_pos P.checks.val c h]; exact List.getElem_mem h
theorem folds_at {P : Plan} {c : ℕ} (i : Usize) (h : i.val < (checkOf P c).folds.val.length) :
    cell (checkOf P c).folds i ⦃ y => y = foldsAt P c i.val ⦄ := cell_spec _ _ h
theorem folds_mem {P : Plan} {c i : ℕ} (h : i < (checkOf P c).folds.val.length) : foldsAt P c i ∈ (checkOf P c).folds.val := by
  rw [foldsAt, getElem!_pos (checkOf P c).folds.val i h]; exact List.getElem_mem h

end Refine.SeedEngine.Batch.Proof.After
