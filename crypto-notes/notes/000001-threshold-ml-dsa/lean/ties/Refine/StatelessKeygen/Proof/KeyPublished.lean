import Refine.StatelessKeygen.Proof.KeyHash
import Refine.StatelessKeygen.Proof.KeyRho
import Refine.StatelessKeygen.Proof.SeedsMake1
import Refine.Stateless.Proof.Tags
/-! # The published key -/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless Aeneas.Std.WP
open Refine.Stateless (Brief Words64 str8 ascii Gives xor)
open Refine.Nunatak (RustTag)

theorem vectors_get (r : List (alloc.vec.Vec U32)) {i : ℕ} (h : i < r.length) : (vectors r)[i]! = vals r[i].val := by
  simp [vectors, h]
theorem RepliesFit.lengths {r : List (alloc.vec.Vec U32)} (h : RepliesFit (vectors r)) : ∃ a b c d, r = [a, b, c, d] ∧
    a.val.length = 5635 ∧ b.val.length = 5635 ∧ c.val.length = 5655 ∧ d.val.length = 1536 := by
  have l : r.length = 4 := by simpa [vectors] using congrArg List.length h
  match r, l with
  | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl, by simpa [RepliesFit, vectors] using h⟩
theorem Low.drop {l : List U32} (h : Low l) (n : ℕ) : Low (l.drop n) := fun x hx => h x (List.mem_of_mem_drop hx)
theorem Low.take {l : List U32} (h : Low l) (n : ℕ) : Low (l.take n) := fun x hx => h x (List.mem_of_mem_take hx)
theorem published_of_spec (kd) (r : Slice (alloc.vec.Vec U32)) (finals) (fit : RepliesFit (vectors r.val))
    (lo : ∀ v ∈ r.val, Low v.val) : keygen.published.Published.of kd r finals ⦃ x =>
      toPublished x = ⟨bytes kd.val, rhoOf ((vectors r.val)[2]!.drop 5635), (vectors r.val)[3]!, toSigs finals⟩ ∧
      GoodVector x.t ∧ x.finals = finals ⦄ := by
  have hv := key_values
  obtain ⟨a, b, c, d, e, la, lb, lc, ld⟩ := fit.lengths
  have lc' : Low c.val := lo c (by simp [e])
  have ld' : Low d.val := lo d (by simp [e])
  unfold keygen.published.Published.of
  simp only [vec_copy, bind_tc_ok]
  step as ⟨v, ev⟩
  · simp [e]
  obtain rfl : v = c := by simp [ev, e]
  step as ⟨s, es, _⟩
  step with rho_of_spec s (by rw [es]; exact lc'.drop _) as ⟨ρ, eρ⟩
  step as ⟨t, et⟩
  · simp [e]
  obtain rfl : t = d := by simp [et, e]
  refine ⟨?_, ld', by omega⟩
  simp [toPublished, eρ, es, hv, e, vectors, vals]

variable [Outside] {C : Calls} (law : Laws C) (w : Words64)
include law w
theorem signed_by_spec (x : keygen.published.Published) (u : keygen.seeds.Purpose) (n : Usize)
    (hu : u.task.val.length < 2 ^ 48 ∧ ∀ y ∈ u.identities.val, y.val.length < 2 ^ 48) (ht : x.t.val.length ≤ 2 ^ 14)
    (hf : (toSigs x.finals).Fits) : keygen.published.Published.signed_by x u n ⦃ r =>
      r.map (bytes ·.val) = if Low x.t.val then C.shows (toPurpose u) n.val (toPublished x) else none ⦄ := by
  have hc := Stateless.commit_len; have hq := ring_q
  unfold keygen.published.Published.signed_by keygen.published.Published.signed_by_loop Calls.shows
  step with well_formed_spec law u as ⟨b, eb⟩
  refine spec_bind (Pₘ := fun y : keygen.published.Published × Bool => y.1 = x ∧
    (y.2 = true ↔ C.Serves (toPurpose u) ∧ x.t.val.length = 1536)) ?_ ?_
  · refine key_ite (fun c => (spec_ok _).2 ⟨rfl, ?_⟩) fun c => (spec_ok _).2 ⟨rfl, by simp [← eb, c]⟩
    simp only [decide_eq_true_eq, ← eb, c, true_and]
    exact ⟨fun h => by scalar_tac, fun h => by scalar_tac⟩
  rintro ⟨x, fits⟩ ⟨rfl, ef⟩
  dsimp only at ef ⊢
  refine spec_bind (all_loop _ (fun i => (x.t.val[i]!).val < q) _ _ fits (by simp) ?_ ?_) fun ok' eo => ?_
  · intro i it it' y _ hi e
    simp only [keygen.published.Published.signed_by_loop.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
    refine key_ite (fun c => ?_) fun c => (spec_ok _).2 ⟨_, rfl, by simp [c]⟩
    step with Nunatak.vec_read x.t i (by simpa using hi) as ⟨v, ev⟩
    exact ⟨_, rfl, by simp only [decide_eq_true_eq, c, true_and, ← ev]; exact ⟨fun h => by scalar_tac, fun h => by scalar_tac⟩⟩
  · intro it it' y e
    simp [keygen.published.Published.signed_by_loop.body, e]
  have low : (∀ j, (0#usize).val ≤ j → j < x.t.len.val → (x.t.val[j]!).val < q) ↔ Low x.t.val :=
    ⟨fun h y hy => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
      rw [← getElem!_pos x.t.val j hj]; exact h j (by simp) (by simpa using hj), fun h j _ _ => h.get j⟩
  rw [low, ef] at eo
  step with final_body_spec law x.kd x.rho x.t.deref (by simpa using ht) as ⟨body, lb, ebody⟩
  rw [Stateless.deref_val] at ebody
  refine key_ite (fun c => ?_) fun c => (spec_ok _).2 ?_
  · obtain ⟨⟨sv, lt⟩, lo⟩ := eo.1 c
    step with purpose_digest_spec law w u hu.1 hu.2 as ⟨π, eπ⟩
    step as ⟨s, es⟩
    step with enough_spec (E := C.env (toPurpose u)) law u.identities π x.finals s body.deref n rfl eπ (by simp [es])
      (by simp [lb]) as ⟨en, een⟩
    have een := een "final" (by rw [es]; rfl)
    rw [Stateless.deref_val, ebody lo] at een
    rw [if_pos lo]
    refine key_ite (fun z => ?_) fun z => (spec_ok _).2 ?_
    · step with public_key_spec x.rho x.t.deref (by simpa using lo) (by simpa using lt) as ⟨pk, t0, epk, _, _⟩
      rw [if_pos ⟨sv, by simpa [toPublished] using lt, een.1 z⟩, Option.map_some, epk, Stateless.deref_val]; rfl
    · rw [if_neg fun h => z (een.2 h.2.2)]; rfl
  · split_ifs with lo h
    · exact absurd (eo.2 ⟨⟨h.1, by simpa [toPublished] using h.2.1⟩, lo⟩) c
    all_goals rfl
theorem proved_spec (x : keygen.published.Published) (u : keygen.seeds.Purpose)
    (hu : u.task.val.length < 2 ^ 48 ∧ ∀ y ∈ u.identities.val, y.val.length < 2 ^ 48) (ht : x.t.val.length ≤ 2 ^ 14)
    (hf : (toSigs x.finals).Fits) : keygen.published.Published.proved x u ⦃ r =>
      r.map (bytes ·.val) = if Low x.t.val then C.shows (toPurpose u) 2 (toPublished x) else none ⦄ := by
  unfold keygen.published.Published.proved
  rw [faults]
  step as ⟨n, en⟩
  exact (show n.val = 2 from en) ▸ signed_by_spec law w x u n hu ht hf
theorem ready_spec (x : keygen.published.Published) (u : keygen.seeds.Purpose)
    (hu : u.task.val.length < 2 ^ 48 ∧ ∀ y ∈ u.identities.val, y.val.length < 2 ^ 48) (ht : x.t.val.length ≤ 2 ^ 14)
    (hf : (toSigs x.finals).Fits) : keygen.published.Published.ready x u ⦃ r =>
      r.map (bytes ·.val) = if Low x.t.val then C.shows (toPurpose u) 3 (toPublished x) else none ⦄ := by
  unfold keygen.published.Published.ready
  rw [quorum, bind_tc_ok]
  exact signed_by_spec law w x u 3#usize hu ht hf

end Refine.StatelessKeygen
