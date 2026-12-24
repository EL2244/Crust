import Refine.SeedEngineFirm.Proof.Prove.Lists
import Refine.SeedEngine.Proof.Check
/-! # Tests for zero -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Prove
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
variable {R T : Type} [CommRing R] {C : Field R T} {B : check.Big T}
open Slots (Levels Laws Weighs)
open Refine.SeedEngineFirm.Proof
theorem flat_iff {n d : ℕ} (hd : 0 < d) (p : ℕ → ℕ → Prop) : (∀ j < n * d, p (j / d) (j % d)) ↔ ∀ i < n, ∀ c < d, p i c :=
  ⟨fun h i hi c hc => by have := h _ (place_lt' hi hc); rwa [(place_div hc).1, (place_div hc).2] at this,
    fun h j hj => h _ (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])) _ (Nat.mod_lt _ hd)⟩
theorem zero_iff {ty N} {el : Array (UScalar ty) N → R} {good : Array (UScalar ty) N → Prop} (inj : ∀ a b, good a → good b → el a = el b → a = b)
    (z : UScalar ty) (hz : z.val = 0) (g0 : good (Array.repeat N z)) (e0 : el (Array.repeat N z) = 0) (a) (ha : good a) :
    (∀ c < N.val, (a.val[c]!).val = 0) ↔ el a = 0 := by
  refine ⟨fun h => ?_, fun h c hc => ?_⟩
  · rw [← e0]
    refine congrArg el (Aeneas.Std.Array.ext _ _ (List.ext_getElem (by simp) fun i h1 h2 => UScalar.eq_of_val_eq ?_))
    have := h i (by simpa using h1)
    rw [getElem!_pos a.val i h1] at this
    simp only [Array.repeat_val, List.getElem_replicate, this, hz]
  · rw [inj a _ ha g0 (h.trans e0.symm), Array.repeat_val, getElem!_pos _ _ (by simpa using hc), List.getElem_replicate, hz]
theorem zeroK (a : k.K) : (∀ c < 4, (a.val[c]!).val = 0) ↔ elK a = 0 :=
  zero_iff (good := fun _ => True) (fun _ _ _ _ e => elK_inj e) 0#u64 rfl trivial (by simp [elK, wide, nats, Nat.ofDigits]) a trivial
theorem zeroF (a : fq.F) (ha : Red a.val) : (∀ c < 11, (a.val[c]!).val = 0) ↔ elF a = 0 :=
  zero_iff (good := fun a => Red a.val) (fun _ _ => Rings.elF_inj) 0#u32 rfl (by simp [Red, q]) (by
    rw [Residue.elF_eq]; exact sum_eq_zero fun i hi => by rw [Array.repeat_val, getElem!_pos _ _ (by simpa using hi), List.getElem_replicate]; simp) a ha
theorem zeroP (a : fp.P) (ha : RedS a.val) : (∀ c < 26, (a.val[c]!).val = 0) ↔ elP a = 0 :=
  zero_iff (good := fun a => RedS a.val) (fun _ _ => elP_inj) 0#u32 rfl (by simp [RedS]) (by
    rw [elP_eq]; exact sum_eq_zero fun i hi => by rw [Array.repeat_val, getElem!_pos _ _ (by simpa using hi), List.getElem_replicate]; simp) a ha
theorem zeroG (a : large.Six) (ha : Large.RedP a.val) : (∀ c < 6, (a.val[c]!).val = 0) ↔ Large.elSix a = 0 :=
  zero_iff (good := fun a => Large.RedP a.val) Large.elSix_inj 0#u64 rfl (by simp [Large.RedP, Large.P]) (by
    simp [Large.elSix, Large.sixFrom, nats, sum_range_succ]) a ha
theorem zeroL {n : ℕ} (h : 1 ≤ n) (a : lam.Lam) : (∀ c < 256, (a.val[c]!).val % 2 ^ n = 0) ↔ elL n a = 0 := by
  unfold elL SeedEngine.along
  refine ⟨fun k => sum_eq_zero fun i hi => ?_, fun e c hc => ?_⟩
  · obtain ⟨v, hv⟩ := Nat.dvd_of_mod_eq_zero (k i (mem_range.1 hi))
    have two : (2 : Lam n) ^ n = 0 := two_pow_adjoin _
    simp only [Residue.nats_get, hv]
    push_cast
    rw [two, zero_mul, zero_mul]
  · have := along_inj (monic_L n) (degree_L h) (a := ((nats a.val)[·]!)) (b := fun _ => 0) (e.trans (by simp [SeedEngine.along])) c hc
    simpa only [Residue.nats_get, Nat.zero_mod] using this
/-- From words to elements. -/
theorem all_zero {α : Type} [Inhabited α] {good : α → Prop} {el : α → R} {l : List α} {y} (h : Are good el l y) {p : α → Prop}
    (e : ∀ a, good a → (p a ↔ el a = 0)) : (∀ i < l.length, p l[i]!) ↔ ∀ v ∈ y, v = 0 := by
  rw [← h.2, List.forall_mem_map, List.forall_mem_iff_forall_getElem]
  exact forall₂_congr fun i hi => by rw [getElem!_pos l i hi]; exact e _ (h.1 _ (List.getElem_mem hi))
theorem slice_at {α : Type} [Inhabited α] (s : Slice α) (i : Usize) (h : i.val < s.val.length) : s.index_usize i ⦃ r => r = s.val[i.val]! ⦄ :=
  spec_mono (Slice.index_usize_spec s i h) fun r e => by rw [e, getElem!_pos s.val _ h]
theorem array_at {α : Type} [Inhabited α] {N} (s : Array α N) (i : Usize) (h : i.val < N.val) : s.index_usize i ⦃ r => r = s.val[i.val]! ⦄ :=
  spec_mono (Array.index_usize_spec s i (by simpa using h)) fun r e => by rw [e, getElem!_pos s.val _ (by simpa using h)]

theorem any_k_spec {x : Slice k.K} {y} (h : fieldK.Are x.val y) : check.prove.any_k x ⦃ r => (r.val = 0 ↔ ∀ v ∈ y, v = 0) ⦄ := by
  unfold check.prove.any_k check.prove.any_k_loop
  refine spec_mono (any_loop _ (fun j => ∀ c < (4 : ℕ), ((x.val[j]!).val[c]!).val = 0) _ _ ?_ fun it it' x e => by simp [check.prove.any_k_loop.body, e])
    fun r hr => hr.trans ((and_iff_right (show (0#u64).val = 0 from rfl)).trans (all_zero h fun a _ => zeroK a))
  intro i it it' u hi e
  have s := slice_at x i hi
  simp only [check.prove.any_k_loop.body, e, bind_tc_ok, lift]
  refine spec_bind s fun a ea => spec_bind (array_at a _ (by simp)) fun b eb => spec_bind s fun a1 ea1 => spec_bind (array_at a1 _ (by simp)) fun b1 eb1 => ?_
  refine spec_bind s fun a2 ea2 => spec_bind (array_at a2 _ (by simp)) fun b2 eb2 => spec_bind s fun a3 ea3 => ?_
  refine spec_bind (array_at a3 _ (by simp)) fun b3 eb3 => (spec_ok _).2 ⟨_, rfl, ?_⟩
  simp only [or_zero, eb, eb1, eb2, eb3, ea, ea1, ea2, ea3, Nat.forall_lt_succ_right, Nat.not_lt_zero, false_imp_iff, implies_true, true_and]
  rfl
variable (W : Words64)
include W
theorem any_f_spec {x : Slice fq.F} {y} (h : fieldF.Are x.val y) (hl : y.length < 2 ^ 32) :
    check.prove.any_f x ⦃ r => (r.val = 0 ↔ ∀ v ∈ y, v = 0) ⦄ := by
  have l := Are.length h
  unfold check.prove.any_f check.prove.any_f_loop
  refine spec_bind (mul_ok W _ _ (by simp; omega)) fun n en => ?_
  have en : n.val = x.val.length * 11 := by simpa using en
  refine spec_mono (any_loop _ (fun j => ((x.val[j / 11]!).val[j % 11]!).val = 0) _ _ ?_ fun it it' x e => by simp [check.prove.any_f_loop.body, e])
    fun r hr => hr.trans ((and_iff_right rfl).trans (en ▸ (flat_iff (by omega) fun i c => ((x.val[i]!).val[c]!).val = 0).trans (all_zero h zeroF)))
  intro i it it' u hi e
  simp only [check.prove.any_f_loop.body, e, bind_tc_ok, lift]
  refine spec_bind (Usize.div_spec _ (by simp)) fun a ea => spec_bind (Usize.rem_spec _ (by simp)) fun b eb => ?_
  refine spec_bind (slice_at x a (by simp at ea; omega)) fun c ec => spec_bind (array_at c b (by simp at eb ⊢; omega)) fun d ed => ?_
  exact (spec_ok _).2 ⟨_, rfl, by rw [U32.cast_U64_val_eq, ed, ec, ea, eb]; rfl⟩
theorem any_p_spec {x : Slice fp.P} {y} (h : fieldP.Are x.val y) (hl : y.length < 2 ^ 32) :
    check.prove.any_p x ⦃ r => (r.val = 0 ↔ ∀ v ∈ y, v = 0) ⦄ := by
  have l := Are.length h
  have d := degreeP_val
  unfold check.prove.any_p check.prove.any_p_loop
  refine spec_bind (mul_ok W _ _ (by simp [d]; omega)) fun n en => ?_
  have en : n.val = x.val.length * 26 := by simpa [d] using en
  refine spec_mono (any_loop _ (fun j => ((x.val[j / 26]!).val[j % 26]!).val = 0) _ _ ?_ fun it it' x e => by simp [check.prove.any_p_loop.body, e])
    fun r hr => hr.trans ((and_iff_right rfl).trans (en ▸ (flat_iff (by omega) fun i c => ((x.val[i]!).val[c]!).val = 0).trans (all_zero h zeroP)))
  intro i it it' u hi e
  simp only [check.prove.any_p_loop.body, e, bind_tc_ok, lift]
  refine spec_bind (Usize.div_spec _ (by omega)) fun a ea => spec_bind (Usize.rem_spec _ (by omega)) fun b eb => ?_
  rw [d] at ea eb
  refine spec_bind (slice_at x a (by omega)) fun c ec => spec_bind (array_at c b (by simp; omega)) fun d ed => ?_
  exact (spec_ok _).2 ⟨_, rfl, by rw [U32.cast_U64_val_eq, ed, ec, ea, eb]⟩
theorem any_l_spec {n : Usize} (h1 : 1 ≤ n.val) (h2 : n.val < 64) {x : Slice lam.Lam} {y} (h : (overTwo n.val).Are x.val y) (hl : y.length < 2 ^ 32) :
    check.prove.any_l x n ⦃ r => (r.val = 0 ↔ ∀ v ∈ y, v = 0) ⦄ := by
  have l := Are.length h
  unfold check.prove.any_l check.prove.any_l_loop
  refine spec_bind (mul_ok W _ _ (by simp; omega)) fun m en => ?_
  have en : m.val = x.val.length * 256 := by simp at en; omega
  refine spec_mono (any_loop _ (fun j => ((x.val[j / 256]!).val[j % 256]!).val % 2 ^ n.val = 0) _ _ ?_
    fun it it' x e => by simp [check.prove.any_l_loop.body, e]) fun r hr => hr.trans ((and_iff_right rfl).trans
      (en ▸ (flat_iff (by omega) fun i c => ((x.val[i]!).val[c]!).val % 2 ^ n.val = 0).trans (all_zero h fun a _ => zeroL h1 a)))
  intro i it it' u hi e
  simp only [check.prove.any_l_loop.body, e, bind_tc_ok, lift]
  refine spec_bind (Usize.div_spec _ (by simp)) fun a ea => spec_bind (Usize.rem_spec _ (by simp)) fun b eb => ?_
  refine spec_bind (slice_at x a (by simp at ea; omega)) fun c ec => spec_bind (array_at c b (by simp at eb ⊢; omega)) fun d ed => ?_
  exact spec_bind (Batch.Proof.mask_spec n h2) fun v ev => (spec_ok _).2 ⟨_, rfl, by rw [Scalar.and_low ev, ed, ec, ea, eb]; rfl⟩
theorem any_large_spec {x : Slice large.Six} {y} (h : fieldG.Are x.val y) (hl : y.length < 2 ^ 32) :
    check.prove.any_large x ⦃ r => (r.val = 0 ↔ ∀ v ∈ y, v = 0) ⦄ := by
  have l := Are.length h
  unfold check.prove.any_large check.prove.any_large_loop
  refine spec_bind (mul_ok W _ _ (by simp; omega)) fun n en => ?_
  have en : n.val = x.val.length * 6 := by simp at en; omega
  refine spec_mono (any_loop _ (fun j => ((x.val[j / 6]!).val[j % 6]!).val = 0) _ _ ?_ fun it it' x e => by simp [check.prove.any_large_loop.body, e])
    fun r hr => hr.trans ((and_iff_right rfl).trans (en ▸ (flat_iff (by omega) fun i c => ((x.val[i]!).val[c]!).val = 0).trans (all_zero h zeroG)))
  intro i it it' u hi e
  simp only [check.prove.any_large_loop.body, e, bind_tc_ok, lift]
  refine spec_bind (Usize.div_spec _ (by simp)) fun a ea => spec_bind (Usize.rem_spec _ (by simp)) fun b eb => ?_
  refine spec_bind (slice_at x a (by simp at ea; omega)) fun c ec => spec_bind (array_at c b (by simp at eb ⊢; omega)) fun d ed => ?_
  exact (spec_ok _).2 ⟨_, rfl, by rw [ed, ec, ea, eb]; rfl⟩

end Refine.SeedEngineFirm.Prove
