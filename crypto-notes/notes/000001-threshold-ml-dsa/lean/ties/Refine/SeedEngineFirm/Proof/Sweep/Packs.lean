import Refine.SeedEngineFirm.Proof.Sweep.Kit
import Refine.SeedEngineFirm.Proof.Slots.Lam
/-! # Joining points and residues to elements of the check rings -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Pass
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Classical Finset
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.firm.sweep (Logs Table Job Drawn Units)

variable {m : ℕ} {e : small.Small}

/-- The planes of one element hold zeros from place each on. -/
def Padded (m each : ℕ) (l : List U64) : Prop := l.length = 256 * m ∧ ∀ c < m, ∀ j < 256, each ≤ j → (l[c * 256 + j]!).val = 0
theorem packed_one (W : Words64) (n : Usize) (hn : n.val = m) (hm : m ≤ 8) (x : alloc.vec.Vec U64) (lanes each i : Usize) (he : each.val ≤ 256)
    (hx : x.val.length = m * lanes.val) (hi : each.val * i.val + each.val ≤ lanes.val) (one : zeroize.Zeroizing (alloc.vec.Vec U64))
    (h : Padded m each.val one.val.val) : firm.sweep.packed_loop0_loop0 ⟨0#usize, n⟩ x lanes each one i ⦃ r => Padded m each.val r.val.val ∧
      ∀ c < m, ∀ j < each.val, r.val.val[c * 256 + j]! = x.val[c * lanes.val + (each.val * i.val + j)]! ⦄ := by
  have := umax W
  have := x.property
  unfold firm.sweep.packed_loop0_loop0
  refine index_loop _ (fun k (r : zeroize.Zeroizing (alloc.vec.Vec U64)) => Padded m each.val r.val.val ∧
    ∀ c < k, ∀ j < each.val, r.val.val[c * 256 + j]! = x.val[c * lanes.val + (each.val * i.val + j)]!) _ _ _ _ (by simp) ⟨h, by simp⟩ ?_ ?_
  · rintro c it it' r hc ee ⟨⟨l, p⟩, q⟩
    have := row_le (n := lanes.val) (hn ▸ hc)
    simp only [firm.sweep.packed_loop0_loop0.body, ee, bind_tc_ok, z_lend]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    refine spec_bind (range_vec_mut _ i1 i3 (by omega) (by omega)) fun ⟨s, back⟩ ⟨ls, hb⟩ => ?_
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    refine part_vec x i6 each (by omega) fun s2 h2 l2 => spec_bind (Polys.copy_spec _ s s2 (by omega)) fun s3 h3 => (spec_ok _).2 ⟨_, rfl, ?_⟩
    have g := get_put r.val.val s2.val (a := i1.val) (by omega)
    dsimp only
    rw [hb, h3]
    refine ⟨⟨by simp [l], fun d hd j hj hj' => ?_⟩, fun d hd j hj => ?_⟩
    · rw [g, if_neg (by omega)]; exact p d hd j hj hj'
    · rw [g]
      split
      · obtain rfl : d = c.val := by omega
        rw [h2, get_part _ _ (by omega)]; congr 1; omega
      · exact q d (by omega) j hj
  · rintro it it' r ee h
    simp only [firm.sweep.packed_loop0_loop0.body, ee, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hn ▸ h⟩
theorem packed_spec (W : Words64) (he : IsSmall e m) (count : Usize) (x : alloc.vec.Vec U64) {each : ℕ} (h256 : each ≤ 256)
    (hx : x.val.length = m * (count.val * each)) : firm.sweep.packed e count x ⦃ d => IsVec m 1 (.L 32#usize) count.val d (.two 32
      ((List.range count.val).map fun i => ∑ c ∈ range each, genL 32 ^ c * (pointsZ m 32 m (count.val * each) x.val).getD (each * i + c) 0)) ⦄ := by
  have := umax W
  obtain ⟨m2, m8, -⟩ := he.1.bounds
  have em := he.2.1
  unfold firm.sweep.packed
  refine spec_bind (Slots.basis_spec he) fun z hz => ?_
  step as ⟨lanes, hl⟩
  have hl : lanes.val = count.val * each := by rw [hl, vec_len_val, hx, em, Nat.mul_div_cancel_left _ (by omega)]
  have : (if count > 0#usize then ok count else ok 1#usize : Result Usize) ⦃ c => c.val = max count.val 1 ⦄ := by
    split <;> rw [spec_ok] <;> scalar_tac
  refine spec_bind this fun c1 h1 => ?_
  step as ⟨ea, ee⟩
  have ee : 0 < count.val → ea.val = each := fun h => by rw [ee, hl, h1, max_eq_left h, Nat.mul_div_cancel_left _ h]
  step as ⟨i1, e1⟩
  refine spec_bind (fromElem_spec _ _ rfl i1) fun v hv => ?_
  simp only [z_new, bind_tc_ok]
  refine spec_bind (Pₘ := fun r : alloc.vec.Vec lam.Lam => r.val.length = count.val ∧ ∀ i < count.val, IsL 32 r.val[i]!
    (∑ c ∈ range each, genL 32 ^ c * (pointsZ m 32 m (count.val * each) x.val).getD (each * i + c) 0)) ?_ fun r ⟨l, p⟩ =>
    spec_bind (wipe64 x) fun _ _ => (spec_ok _).2 ⟨⟨_, rfl, rfl, by omega, by omega⟩, l, all_of_get fun i hi => (p i (l ▸ hi)).1,
      map_of_get l fun i hi => (p i hi).2⟩
  unfold firm.sweep.packed_loop0
  refine index_loop _ (fun k (s : alloc.vec.Vec lam.Lam × zeroize.Zeroizing (alloc.vec.Vec U64)) => Padded m each s.2.val.val ∧ s.1.val.length = k ∧
    ∀ i < k, IsL 32 s.1.val[i]! (∑ c ∈ range each, genL 32 ^ c * (pointsZ m 32 m (count.val * each) x.val).getD (each * i + c) 0)) _ _ _ _ (by simp)
    ⟨⟨by simp [hv, e1, em], fun c _ j _ _ => by rw [hv]; exact zero_rep rfl _ _⟩, rfl, by simp⟩ ?_ ?_
  · rintro i it it' ⟨out, one⟩ hi nx ⟨h1, l, p⟩
    dsimp only at h1 l p
    obtain rfl := ee (by omega)
    have := row_le (n := ea.val) hi
    simp only [firm.sweep.packed_loop0.body, nx, bind_tc_ok]
    refine spec_bind (packed_one W e.m em m8 x lanes ea i h256 (by rw [hx, hl]) (by rw [hl, mul_comm]; omega) one h1) fun one' ⟨h2, h3⟩ => ?_
    simp only [z_read, bind_tc_ok]
    refine spec_bind (Polys.lam_pack he.1 z.deref one'.val.deref 256#usize 0#usize 32#usize (by simp) (by simp) (by simpa using hz)
      (by simpa [mul_comm] using h2.1) (by simp)) fun y hy => ?_
    step as ⟨out', ho⟩
    refine ⟨_, rfl, h2, by simp [ho, l], fun j hj => ?_⟩
    dsimp only
    rw [ho]
    by_cases c : j = i.val
    · subst c
      rw [List.getElem!_append_right _ _ _ (by omega), l, Nat.sub_self]
      refine ⟨hy.1, hy.2.trans ?_⟩
      show packL m 32 256 one'.val.deref.val 0 = _
      rw [packL, filter_true_of_mem fun a ha => by simpa using ha, ← sum_subset (range_subset_range.2 h256) fun a ha hb => ?_]
      · refine sum_congr rfl fun a ha => ?_
        have := mem_range.1 ha
        rw [pointsZ, getD_range _ (by rw [mul_comm ea.val]; omega), laneG, intoL_along he.1 (by omega), along_congr _ fun c hc => ?_]
        rw [Gr.nats_at, Gr.nats_at, deref_val, zero_add, h3 c hc a this, hl]
      · rw [laneG, intoL_along he.1 (by omega), along, sum_eq_zero fun c hc => ?_, mul_zero]
        rw [Gr.nats_at, deref_val, zero_add, h2.2 c (mem_range.1 hc) a (mem_range.1 ha) (by simpa using hb)]; simp
    · rw [List.getElem!_append_left _ _ _ (by omega)]; exact p j (by omega)
  · rintro it it' ⟨out, one⟩ nx ⟨-, h⟩
    simp only [firm.sweep.packed_loop0.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem typed_same (x : alloc.vec.Vec U32) {ring : Ring} (h : ring = .Residue ∨ ring = .Short) : firm.sweep.typed ring x = .ok (.Residues x) := by
  rcases h with rfl | rfl <;> simp [firm.sweep.typed, ringEq_eq]
theorem typed_f (x : alloc.vec.Vec U32) {count : ℕ} (h : Red x.val) (hl : x.val.length = 11 * count) :
    firm.sweep.typed .F x ⦃ d => IsVec m 1 .F count d (wholeF count (nats x.val)) ⦄ := by
  have d1 := Residue.degree_val
  have := x.property
  simp only [firm.sweep.typed, ringEq_eq, reduceCtorEq, decide_false, decide_true, bind_tc_ok, Bool.false_eq_true, if_false, if_true]
  step as ⟨n, hn⟩
  have hn : n.val = count := by rw [hn, vec_len_val, hl, d1]; omega
  refine spec_bind (fromElem_spec _ _ rfl n) fun f hf => ?_
  have lf : f.val.length = count := by simp [hf, hn]
  refine spec_bind (Pₘ := fun r : alloc.vec.Vec fq.F => r.val.length = count ∧ ∀ i < count, (r.val[i]!).val = (x.val.drop (11 * i)).take 11) ?_
    fun r ⟨l, p⟩ => spec_bind (wipe32 x) fun _ _ => (spec_ok _).2 ⟨rfl, l, all_of_get fun i hi y hy => ?_, map_of_get l fun i hi => ?_⟩
  · unfold firm.sweep.typed_loop
    refine spec_mono (set_loop (·.val) _ (fun i (v : fq.F) => v.val = (x.val.drop (11 * i)).take 11) (fun _ => True) _ _ f (by simp) (by simp) trivial
      ?_ ?_) fun r h => ⟨h.1.trans lf, fun i hi => h.2.2.1 i (by simp) (by simpa [lf] using hi)⟩
    · intro i it it' y _ hi nx ly _ _
      have hi : i.val < count := by simpa [lf] using hi
      simp only [firm.sweep.typed_loop.body, nx, bind_tc_ok]
      step as ⟨a, back, _, hb⟩
      refine spec_bind (Polys.lend_array a) fun ⟨s, back1⟩ ⟨h1, h2⟩ => ?_
      step as ⟨i1, e1⟩
      rw [d1] at e1
      have ls : s.val.length = 11 := by rw [h1]; exact a.property
      refine part_vec x i1 _ (by omega) fun s2 h3 l3 => spec_bind (Polys.copy_spec _ s s2 (by omega)) fun s3 h4 => (spec_ok _).2
        ⟨_, _, rfl, by rw [hb, alloc.vec.Vec.set_val_eq], by rw [h2 _ (by rw [h4, l3, d1]; rfl), h4, h3, e1, d1]⟩
    · intro it it' y nx
      simp only [firm.sweep.typed_loop.body, nx, bind_tc_ok]
      exact (spec_ok _).2 rfl
  · rw [p i (l ▸ hi)] at hy
    exact h y (List.mem_of_mem_drop (List.mem_of_mem_take hy))
  · rw [elF, p i hi, nats, nats, List.map_take, List.map_drop]
theorem typed_p (x : alloc.vec.Vec U32) {count : ℕ} (h : RedS x.val) (hl : x.val.length = 26 * count) :
    firm.sweep.typed .P26 x ⦃ d => IsVec m 1 .P26 count d (.p26 (pList count (nats x.val))) ⦄ := by
  simp only [firm.sweep.typed, ringEq_eq, reduceCtorEq, decide_false, decide_true, bind_tc_ok, Bool.false_eq_true, if_false, if_true]
  refine spec_bind (fp.elements_spec x.deref (by simpa using h)) fun v ⟨h1, h2⟩ => spec_bind (wipe32 x) fun _ _ => (spec_ok _).2 ?_
  rw [deref_val, hl, Nat.mul_div_cancel_left _ (by omega)] at h2
  exact ⟨rfl, by simpa [elsP, pList] using congrArg List.length h2, h1, h2⟩
theorem typed_six (x : alloc.vec.Vec U64) {count : ℕ} (h : Large.RedP x.val) (hl : x.val.length = 6 * count) :
    firm.sweep.typed_large .Large6 x ⦃ d => IsVec m 1 .Large6 count d (wholeLarge count (nats x.val)) ⦄ := by
  have := x.property
  simp only [firm.sweep.typed_large, ringEq_eq, reduceCtorEq, decide_false, bind_tc_ok, Bool.false_eq_true, if_false, Large.defaultSix_eq]
  step as ⟨n, hn⟩
  have hn : n.val = count := by rw [hn, vec_len_val, hl]; simp
  refine spec_bind (fromElem_spec _ _ rfl n) fun f hf => ?_
  have lf : f.val.length = count := by simp [hf, hn]
  refine spec_bind (Pₘ := fun r : alloc.vec.Vec large.Six => r.val.length = count ∧ ∀ i < count, (r.val[i]!).val = (x.val.drop (6 * i)).take 6) ?_
    fun r ⟨l, p⟩ => spec_bind (wipe64 x) fun _ _ => (spec_ok _).2 ⟨rfl, l, all_of_get fun i hi => ?_, map_of_get l fun i hi => ?_⟩
  · unfold firm.sweep.typed_large_loop
    refine spec_mono (set_loop (·.val) _ (fun i (v : large.Six) => v.val = (x.val.drop (6 * i)).take 6) (fun _ => True) _ _ f (by simp) (by simp) trivial
      ?_ ?_) fun r h => ⟨h.1.trans lf, fun i hi => h.2.2.1 i (by simp) (by simpa [lf] using hi)⟩
    · intro i it it' y _ hi nx ly _ _
      have hi : i.val < count := by simpa [lf] using hi
      simp only [firm.sweep.typed_large_loop.body, nx, bind_tc_ok]
      step as ⟨a, back, _, hb⟩
      refine spec_bind (Polys.lend_array a) fun ⟨s, back1⟩ ⟨h1, h2⟩ => ?_
      step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      step as ⟨i3, e3⟩
      have ls : s.val.length = 6 := by rw [h1]; exact a.property
      refine spec_bind (range_vec x i1 i3 (by omega) (by omega)) fun s2 ⟨h3, l3⟩ => spec_bind (Polys.copy_spec _ s s2 (by omega)) fun s3 h4 => (spec_ok _).2
        ⟨_, _, rfl, by rw [hb, alloc.vec.Vec.set_val_eq], by rw [h2 _ (by rw [h4, l3]; simp; omega), h4, h3, e1]; congr 1; omega⟩
    · intro it it' y nx
      simp only [firm.sweep.typed_large_loop.body, nx, bind_tc_ok]
      exact (spec_ok _).2 rfl
  · rw [p i (l ▸ hi)]; exact Large.redP_take h _ _
  · rw [Large.elSix, p i hi, Large.sixFrom, Large.sixFrom]
    refine sum_congr rfl fun c hc => ?_
    rw [Gr.nats_at, get_part _ _ (mem_range.1 hc), get_drop, Gr.nats_at]

theorem packs : Packs := fun W => ⟨fun _ _ count x _ he h _ hx => packed_spec W he count x h hx,
  fun x _ _ => ⟨fun _ => typed_same x, typed_f x, typed_p x⟩⟩

end Refine.SeedEngineFirm.Proof.Pass
