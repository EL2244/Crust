import Refine.LargeEngine.Proof.Macs.Mac
/-! # The sums of MACs toward each holder -/
noncomputable section
namespace Refine.LargeEngine.Proof.Pairs
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust large_engine Classical Refine.SeedEngine Refine.SeedEngine.Proof
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.keys (Keys Salt Request)
open large_engine.list (Part)
open seed_engine (Abort)
open Common (Bytes)
open Calls
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
variable [W : Fact Words64]

omit W in
theorem owned_at (m : List (alloc.vec.Vec U8)) {j : ℕ} (h : j < m.length) : (owned m).getD j [] = bytes m[j]!.val := by
  simp [owned, h]
omit W in
theorem piece_at (b : List U8) {a i : ℕ} (hi : i < 32) (h : a + 32 ≤ b.length) : ((b.drop a).take 32)[i]! = b[a + i]'(by omega) := by
  rw [getElem!_pos _ i (by simp; omega)]; simp
theorem sums_inner (m : Slice (alloc.vec.Vec U8)) (out : alloc.vec.Vec (alloc.vec.Vec U8)) (j l : Usize) (v : ℕ) (hj : j.val < m.val.length)
    (hv : v = l.val + if j.val ≤ l.val then 1 else 0) (hv' : v < out.val.length) (ho : out.val[v]!.val.length = 32)
    (hm : 32 * l.val + 32 ≤ m.val[j.val]!.val.length) : macs.sums_loop1_loop0_loop0 ⟨0#usize, 32#usize⟩ m out j l ⦃ r =>
      r.val.length = out.val.length ∧ (∀ u, u ≠ v → r.val[u]! = out.val[u]!) ∧
      bytes r.val[v]!.val = xorBytes (bytes out.val[v]!.val) (((bytes m.val[j.val]!.val).drop (32 * l.val)).take 32) ⦄ := by
  have := umax; have := m.val[j.val]!.property
  unfold macs.sums_loop1_loop0_loop0
  refine index_loop _ (fun i (x : alloc.vec.Vec (alloc.vec.Vec U8)) => x.val.length = out.val.length ∧ (∀ u, u ≠ v → x.val[u]! = out.val[u]!) ∧
    Xored i out.val[v]!.val ((m.val[j.val]!.val.drop (32 * l.val)).take 32) x.val[v]!.val) _ _ _ _ (by simp) ⟨rfl, fun _ _ => rfl, Xored.zero _ _⟩ ?_ ?_
  · rintro i it it' x hi e ⟨h1, h2, h3⟩
    have hi : i.val < 32 := by simpa using hi
    simp only [macs.sums_loop1_loop0_loop0.body, e, lift, bind_tc_ok]
    step as ⟨a, ha⟩
    rw [← getElem!_pos m.val j.val hj] at ha
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step with alloc.vec.Vec.index_usize_spec a c (by rw [ha]; scalar_tac) as ⟨d, hd⟩
    have one : (UScalar.cast_fromBool .Usize (decide (l ≥ j))).val = if j.val ≤ l.val then 1 else 0 := by
      split <;> rename_i c <;> simp [c]
    step as ⟨t, ht⟩
    have et : t.val = v := by rw [ht, one, hv]
    step as ⟨y, back, hy, hback⟩
    have ey : y = x.val[v]! := by rw [hy, getElem!_pos _ v (by omega)]; simp [et]
    have ly : y.val.length = 32 := by rw [ey, h3.1, ho]
    step as ⟨z, back', hz, hback'⟩
    refine ⟨_, rfl, by simp [hback, h1], fun u hu => ?_, ?_⟩
    · rw [← h2 u hu, hback, alloc.vec.Vec.set_val_eq, et]; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hu)]
    · have : ((x.val.set v (y.set i (z ^^^ d)))[v]!) = y.set i (z ^^^ d) := by rw [getElem!_pos _ v (by simp; omega)]; simp
      rw [hback, hback', alloc.vec.Vec.set_val_eq, et, this, alloc.vec.Vec.set_val_eq, ey]
      refine h3.step (by omega) ?_
      rw [piece_at _ hi hm, hz, hd, ← ey, getElem!_pos y.val i.val (by omega)]
      simp only [ha, hc, hb]
  · rintro it it' x e ⟨h1, h2, h3⟩
    simp only [macs.sums_loop1_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, h2, by rw [h3.done (n := 32) ho (by rw [List.length_take, List.length_drop]; omega), bytes_take, bytes_drop]⟩

theorem sums_middle (m : Slice (alloc.vec.Vec U8)) (out : alloc.vec.Vec (alloc.vec.Vec U8)) (j e : Usize) (hj : j.val < m.val.length)
    (he : e.val + 1 = m.val.length) (lo : out.val.length = m.val.length) (ho : ∀ v < m.val.length, out.val[v]!.val.length = 32)
    (hm : 32 * e.val ≤ m.val[j.val]!.val.length) : macs.sums_loop1_loop0 ⟨0#usize, e⟩ m out j ⦃ r =>
      r.val.length = out.val.length ∧ ∀ v < m.val.length, bytes r.val[v]!.val = if v = j.val then bytes out.val[v]!.val else
        xorBytes (bytes out.val[v]!.val) (part j.val (fun _ => 32) (bytes m.val[j.val]!.val) v) ⦄ := by
  unfold macs.sums_loop1_loop0
  refine index_loop _ (fun l (x : alloc.vec.Vec (alloc.vec.Vec U8)) => x.val.length = out.val.length ∧ ∀ v < m.val.length,
    bytes x.val[v]!.val = if v ≠ j.val ∧ (if j.val < v then v - 1 else v) < l then
      xorBytes (bytes out.val[v]!.val) (part j.val (fun _ => 32) (bytes m.val[j.val]!.val) v) else bytes out.val[v]!.val) _ _ _ _ (by simp)
    ⟨rfl, fun v _ => by simp⟩ ?_ ?_
  · rintro l it it' x hl e' ⟨h1, h2⟩
    simp only [macs.sums_loop1_loop0.body, e', bind_tc_ok]
    obtain ⟨v, hv⟩ : ∃ v, v = l.val + if j.val ≤ l.val then 1 else 0 := ⟨_, rfl⟩
    have v1 : v < m.val.length := by split at hv <;> omega
    have v2 : v ≠ j.val ∧ (if j.val < v then v - 1 else v) = l.val := by split at hv <;> split <;> omega
    have v3 := h2 v v1
    rw [if_neg (by omega)] at v3
    step with sums_inner m x j l v hj hv (by omega) (by rw [← bytes_length, v3, bytes_length, ho v v1]) (by omega) as ⟨y, y1, y2, y3⟩
    refine ⟨_, rfl, by omega, fun u hu => ?_⟩
    by_cases c : u = v
    · subst c
      rw [y3, v3, if_pos (by omega), part, total_const, v2.2]
    · rw [y2 u c, h2 u hu]
      refine if_congr ?_ rfl rfl
      split at hv <;> split <;> omega
  · rintro it it' x e' ⟨h1, h2⟩
    simp only [macs.sums_loop1_loop0.body, e', bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h1, fun v hv => ?_⟩
    rw [h2 v hv]
    by_cases c : v = j.val
    · simp [c]
    · rw [if_neg c, if_pos ⟨c, by split <;> omega⟩]

omit W in
theorem xorBytes_length (a b : Bytes) : (xorBytes a b).length = min a.length b.length := by simp [xorBytes]
theorem sums_spec (m : Slice (alloc.vec.Vec U8)) (h : m.val.length < 2 ^ 32) :
    macs.sums m ⦃ r => Matches (fun a b => owned a.val = b) r (macSums (owned m.val)) ⦄ := by
  have := umax
  have L0 : macs.sums_loop0 ⟨0#usize, m.len⟩ m m.len false ⦃ r => (r = false ↔ ∀ j < m.val.length, 32 * (m.val.length - 1) ≤ m.val[j]!.val.length) ⦄ := by
    unfold macs.sums_loop0
    refine index_loop _ (fun i (x : Bool) => x = false ↔ ∀ j < i, 32 * (m.val.length - 1) ≤ m.val[j]!.val.length) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro j it it' x hj e hx
      have hj : j.val < m.val.length := by simpa using hj
      simp only [macs.sums_loop0.body, e, bind_tc_ok]
      step as ⟨a, ha⟩
      step as ⟨b, hb⟩
      step as ⟨c, hc⟩
      refine ⟨_, rfl, ?_⟩
      rw [Bool.or_eq_false_iff, hx, Nat.forall_lt_succ_right, getElem!_pos m.val j.val hj, ← ha]
      refine and_congr_right fun _ => ?_
      simp only [decide_eq_false_iff_not, not_lt]
      scalar_tac
    · intro it it' x e hx
      simp only [macs.sums_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa using hx⟩
  have key : (∀ x ∈ owned m.val, 32 * ((owned m.val).length - 1) ≤ x.length) ↔ ∀ j < m.val.length, 32 * (m.val.length - 1) ≤ m.val[j]!.val.length := by
    simp only [owned, List.forall_mem_map, List.length_map, bytes_length]
    exact ⟨fun a j hj => by rw [getElem!_pos m.val j hj]; exact a _ (List.getElem_mem hj), fun a x hx => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      simpa [hj] using a j hj⟩
  unfold macs.sums macSums
  dsimp only
  step with L0 as ⟨s, hs⟩
  split <;> rename_i c
  · rw [if_neg (by rw [key, ← hs, c]; simp)]; simp [Matches]
  have long := hs.1 (by simpa using c)
  rw [if_pos (key.2 long)]
  step as ⟨z, hz, lz⟩
  step with alloc.vec.from_elem_spec (core.clone.CloneallocvecVec core.clone.CloneU8) z m.len (Rust.vec_clone z) as ⟨out, ho, lo⟩
  have L1 : macs.sums_loop1 ⟨0#usize, m.len⟩ m m.len out ⦃ r => r.val.length = m.val.length ∧
      ∀ v < m.val.length, bytes r.val[v]!.val = sumToward (owned m.val) 0 v ⦄ := by
    unfold macs.sums_loop1
    refine index_loop _ (fun j (x : alloc.vec.Vec (alloc.vec.Vec U8)) => x.val.length = m.val.length ∧ ∀ v < m.val.length,
      x.val[v]!.val.length = 32 ∧
      bytes x.val[v]!.val = xorAll ((others j v).map fun j => part j (fun _ => 32) (((owned m.val).getD j []).drop 0) v)) _ _ _ _ (by simp)
      ⟨by simpa using lo, fun v hv => ?_⟩ ?_ ?_
    · have : out.val[v]! = z := by rw [ho, getElem!_pos _ v (by simpa using hv)]; simp
      rw [this, hz]; simp [xorAll, zeros, bytes]; rfl
    · rintro j it it' x hj e ⟨h1, h2⟩
      have hj : j.val < m.val.length := by simpa using hj
      simp only [macs.sums_loop1.body, e, bind_tc_ok]
      step as ⟨i, hi⟩
      have hi : i.val + 1 = m.val.length := by scalar_tac
      have lj := long j.val hj
      step with sums_middle m x j i hj hi h1 (fun v hv => (h2 v hv).1) (by rw [← hi] at lj; simpa using lj) as ⟨y, y1, y2⟩
      refine ⟨_, rfl, by omega, fun v hv => ?_⟩
      obtain ⟨a, b⟩ := h2 v hv
      have := y2 v hv
      rw [others_succ]
      by_cases c : v = j.val
      · rw [if_pos c] at this
        exact ⟨by rw [← bytes_length, this, bytes_length, a], by rw [this, b, if_pos c.symm, List.append_nil]⟩
      · rw [if_neg c] at this
        refine ⟨?_, by rw [this, b, if_neg (Ne.symm c), List.map_append, List.map_singleton, xorAll_snoc, owned_at _ hj, List.drop_zero]⟩
        rw [← bytes_length, this, xorBytes_length, part, total_const]
        simp only [bytes_length, a, List.length_take, List.length_drop]
        split <;> omega
    · rintro it it' x e ⟨h1, h2⟩
      simp only [macs.sums_loop1.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h1, fun v hv => by rw [(h2 v hv).2, sumToward]; simp [owned]⟩
  step with L1 as ⟨r, r1, r2⟩
  refine List.ext_getElem (by simp [owned, r1]) fun v a b => ?_
  have hv : v < m.val.length := by simpa [owned] using b
  rw [List.getElem_map, List.getElem_range, ← r2 v hv, getElem!_pos r.val v (by omega)]; simp [owned]

end Refine.LargeEngine.Proof.Pairs
