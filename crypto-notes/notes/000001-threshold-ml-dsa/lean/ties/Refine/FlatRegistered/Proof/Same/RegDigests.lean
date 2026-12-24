-- Copied by test/flat-copies.py. Do not edit.
import Refine.FlatRegistered.Proof.Same.RegRows
import Refine.FlatRegistered.Proof.Same.Merkle
import Refine.Flat.Proof.Loops
import Refine.Flat203.Proof.Math.Digests
import Rust.FlatVerifyRegistered.Funs.RegisteredDerive
/-! # The digests of tree 0 -/
noncomputable section
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result Aeneas.Std.WP Aggregate.Iop Aggregate.Iop.Compile Refine.Aggregate Refine.Flat aggregate_flat_verify_registered
open Refine.Flat203 (TreeBy)
open Refine.Flat203.Reg (valueAt packRow modOf digestAt chunk_flatMap valueAt_lt)
open Aggregate.Flat3 (Frame Srt Val Dig)
open oracle.plain.keyed (Start)

variable [F : Frame] {g : Cell Srt → Val} {rows : ℕ → List Word}
variable (g rows) in
/-- The list holds the n digests of height h from index first on. -/
def Level (v : List Digest) (h first n : ℕ) : Prop := v.length = n ∧ ∀ j < n, fn v[j]! = digestAt g rows h (first + j)

theorem Level.nil (h first : ℕ) : Level g rows [] h first 0 := ⟨rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
theorem Level.append {v w : List Digest} {h first n m : ℕ} (hv : Level g rows v h first n)
    (hw : Level g rows w h (first + n) m) : Level g rows (v ++ w) h first (n + m) := by
  refine ⟨by rw [List.length_append, hv.1, hw.1], fun j hj => ?_⟩
  have l1 := hv.1
  have l2 := hw.1
  rw [getElem!_pos _ j (by rw [List.length_append]; omega)]
  by_cases c : j < n
  · rw [List.getElem_append_left (by omega), ← hv.2 j c, getElem!_pos v j (by omega)]
  · rw [List.getElem_append_right (by omega), show first + j = first + n + (j - n) by omega, ← hw.2 _ (by omega),
      getElem!_pos w _ (by omega)]
    simp only [l1]
omit F in
theorem digest_clone (a : Digest) : (core.clone.CloneArray HW core.clone.CloneU64).clone a = ok a := by
  obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU64 a fun _ _ => rfl)
  exact e
omit F in
theorem usize_shr (x k : Usize) (h : k.val ≤ 31) : (x >>> k : Result Usize) ⦃ r => r.val = x.val / 2 ^ k.val ⦄ := by
  have hb : k.val < System.Platform.numBits := by cases System.Platform.numBits_eq <;> omega
  step as ⟨r, hr, _⟩
  rw [hr, Nat.shiftRight_eq_div_pow]
omit F in
theorem TREE_val : registered.TREE.val = 0 := by simp [registered.TREE, aggregate_hash.frame.REGISTRY]

variable [X : Ext] (hF : F.hw = hw) {start : Start} (hT : TreeBy X.sha512 (labelOf start) (fn start.key) g (byte registered.TREE))
include hF hT

theorem up_spec (height first : Usize) (below : Slice Digest) {h n : ℕ} (hh : height.val = h + 1) (h1 : h < 200)
    (hb : Level g rows below.val h (2 * first.val) (2 * n)) (hn : first.val + n ≤ 2 ^ 23) :
    tree.parents_of start registered.TREE height first below ⦃ out => Level g rows out.val (h + 1) first.val n ⦄ := by
  have l := hb.1
  refine spec_mono (parents_of_spec hF hT height first (by omega) (by omega) below (by omega) (by omega)) fun out ho => ?_
  refine ⟨by omega, fun j hj => ?_⟩
  rw [ho.2 j (by omega), hb.2 _ (by omega), hb.2 _ (by omega), TREE_val, hh, digestAt, Nat.mul_add, Nat.add_assoc]

theorem block_digest_spec (hr : ∀ x, (rows x).length = 136) (first : Usize) (w : Slice U64) {b : ℕ} (hf : first.val = 64 * b)
    (hb : b < 2 ^ 17) (hw' : wds w.val = (List.range 64).flatMap fun t => rows (first.val + t)) :
    registered.encode.plain.block_digest start first w ⦃ a => fn a = digestAt g rows 6 b ⦄ := by
  have e136 : registered.LEAF_WORDS.val = 136 := by simp [registered.LEAF_WORDS]
  have e6 : registered.LOG_PLACES.val = 6 := by simp [registered.LOG_PLACES]
  have lw : w.val.length = 136 * 64 := by
    rw [← wds_length, hw', List.length_flatMap]; simp [hr]
  unfold registered.encode.plain.block_digest registered.encode.plain.block_digest_loop
  step with leaves_from_spec hF hT first w registered.LEAF_WORDS (by omega) (by omega) (by rw [lw, e136]; omega) as ⟨v, l0, h0⟩
  rw [lw, e136] at l0
  have base : Level g rows v.val 0 first.val 64 := ⟨l0, fun j hj => by
    rw [h0 j (by omega), e136, hw', chunk_flatMap _ (fun t => hr _) 64 j hj, TREE_val, digestAt]⟩
  step as ⟨i, hi⟩
  refine spec_bind (Rust.range_loop _ 7 (fun u (s : alloc.vec.Vec Digest) => 1 ≤ u ∧
      Level g rows s.val (u - 1) (2 ^ (7 - u) * b) (2 ^ (7 - u))) (fun s => Level g rows s.val 6 b 1) _ _ (by simp; omega) (by simp)
    ⟨le_rfl, by simpa [hf] using base⟩ ?_ ?_) fun s hs => ?_
  · rintro u it it' s hu e ⟨h1, h2⟩
    simp only [registered.encode.plain.block_digest_loop.body, e, bind_tc_ok]
    step with usize_shr first u (by omega) as ⟨j, hj⟩
    have ej : j.val = 2 ^ (6 - u.val) * b := by
      rw [hj, hf]
      generalize u.val = k at *
      interval_cases k <;> omega
    have p : 2 ^ (7 - u.val) = 2 * 2 ^ (6 - u.val) := by rw [← pow_succ']; congr 1; omega
    have q : 2 ^ (6 - u.val) ≤ 2 ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    have q' : 2 ^ (6 - u.val) * b ≤ 2 ^ 5 * b := Nat.mul_le_mul_right _ q
    step with up_spec hF hT u j _ (h := u.val - 1) (n := 2 ^ (6 - u.val)) (by omega) (by omega)
      (by rw [Rust.deref_val, ej, ← Nat.mul_assoc, ← p]; exact h2) (by omega) as ⟨o, ho⟩
    refine ⟨_, rfl, by omega, ?_⟩
    rw [show 7 - (u.val + 1) = 6 - u.val by omega, ← ej, show u.val + 1 - 1 = u.val - 1 + 1 by omega]
    exact ho
  · rintro it s e ⟨-, h2⟩
    simp only [registered.encode.plain.block_digest_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h2⟩
  · have l := hs.1
    step as ⟨a, ha⟩
    have := hs.2 0 (by omega)
    rwa [getElem!_pos _ _ (by omega), ← ha] at this

variable {len : ℕ} {col : ℕ → ℕ → ℕ} (c : registered.columns.plain.Columns) (hc : Lists c.values.val len col)
  (hl : len ≤ 2 ^ 20) (hb : ∀ a z, col a z < modOf a) (hr : rows = fun x => packRow fun a => valueAt len col a x)
include hc hl hb hr

theorem coset_digests_spec (k : Usize) (hk : k.val < 1024) :
    registered.encode.plain.coset_digests start c k ⦃ v => Level g rows v.val 6 (128 * k.val) 128 ⦄ := by
  have := Rust.usize_big
  have e6 : registered.LOG_PLACES.val = 6 := by simp [registered.LOG_PLACES]
  have e13 : registered.LOG_COSET.val = 13 := by simp [registered.LOG_COSET]
  have eC : registered.encode.plain.COSET ⦃ r => r.val = 8192 ⦄ := by
    unfold registered.encode.plain.COSET
    exact spec_mono (Refine.Flat.shl_one registered.LOG_COSET (by omega)) fun r h => by rw [h, e13]; rfl
  have eB : registered.encode.BLOCK ⦃ r => r.val = 64 ⦄ := by
    unfold registered.encode.BLOCK
    exact spec_mono (Refine.Flat.shl_one registered.LOG_PLACES (by omega)) fun r h => by rw [h, e6]; rfl
  have eS : registered.encode.BLOCKS ⦃ r => r.val = 128 ⦄ := by
    unfold registered.encode.BLOCKS
    step as ⟨i, hi⟩
    exact spec_mono (Refine.Flat.shl_one i (by omega)) fun r h => by rw [h, hi, e13, e6]; rfl
  unfold registered.encode.plain.coset_digests registered.encode.plain.coset_digests_loop
  step with coset_values_spec c hc hl hb k hk as ⟨v, hv⟩
  step with eS as ⟨n, hn⟩
  refine Rust.range_loop _ 128 (fun u (s : alloc.vec.Vec Digest) => Level g rows s.val 6 (128 * k.val) u) _ _ _ hn (by simp)
    (Level.nil _ _) ?_ ?_
  · intro u it it' s hu e h
    have l := h.1
    simp only [registered.encode.plain.coset_digests_loop.body, e, bind_tc_ok]
    step with eC as ⟨i, hi⟩
    step as ⟨i1, h1⟩
    step with eB as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    have e4 : i4.val = 64 * (128 * k.val + u.val) := by rw [h4, h3, h2, h1, hi]; omega
    step with rows_spec _ (by rw [Rust.deref_val]; exact hv) (fun a y => valueAt_lt _ _ _ _) u hu as ⟨w, hw'⟩
    step with block_digest_spec hF hT (rows := rows) (by intro x; simp [hr, packRow]) i4 _ e4 (by omega) (by
      rw [Rust.deref_val, hw', hr]
      exact List.flatMap_congr fun t _ => by rw [show 8192 * k.val + (64 * u.val + t) = i4.val + t by omega]) as ⟨a, ha⟩
    step as ⟨s1, hs1⟩
    refine ⟨_, rfl, ?_⟩
    rw [hs1]
    exact h.append ⟨rfl, fun j hj => by rw [show j = 0 by omega]; exact ha⟩
  · intro it s e h
    simp only [registered.encode.plain.coset_digests_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem block_level_spec {R : Type} (rn : run.Runner R) (u : R) :
    registered.encode.plain.block_level rn start c u ⦃ v => Level g rows v.val 6 0 (2 ^ 17) ⦄ := by
  have := Rust.usize_big
  have e : registered.COSETS.val = 1023 := by simp [registered.COSETS]
  unfold registered.encode.plain.block_level registered.encode.plain.block_level_loop
  step as ⟨n, hn⟩
  refine spec_bind (Rust.range_loop _ 1024 (fun u (s : alloc.vec.Vec (alloc.vec.Vec Digest)) => s.val.length = u ∧
      ∀ k (hk : k < s.val.length), Level g rows s.val[k].val 6 (128 * k) 128) (fun s => s.val.length = 1024 ∧
      ∀ k (hk : k < s.val.length), Level g rows s.val[k].val 6 (128 * k) 128) _ _ (by simp; omega) (by simp)
    ⟨rfl, fun k hk => absurd hk (Nat.not_lt_zero _)⟩ ?_ ?_) fun s hs => ?_
  · rintro k it it' s hk e ⟨h1, h2⟩
    simp only [registered.encode.plain.block_level_loop.body, e, bind_tc_ok]
    step with coset_digests_spec hF hT c hc hl hb hr k hk as ⟨v, hv⟩
    step as ⟨s1, hs1⟩
    refine ⟨_, rfl, by rw [hs1, List.length_append, h1]; rfl, fun j hj => ?_⟩
    simp only [hs1, List.length_append, List.length_singleton] at hj ⊢
    by_cases q : j < s.val.length
    · rw [List.getElem_append_left q]; exact h2 j q
    · rw [List.getElem_append_right (by omega), List.getElem_singleton, show j = k.val by omega]; exact hv
  · rintro it s e h
    simp only [registered.encode.plain.block_level_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
  · unfold registered.encode.plain.chained registered.encode.plain.chained_loop
    refine Rust.range_loop _ 1024 (fun u (v : alloc.vec.Vec Digest) => Level g rows v.val 6 0 (128 * u)) _ _ _
      (by simpa using hs.1) (by simp) (Level.nil _ _) ?_ ?_
    · intro k it it' v hk e h
      have l := h.1
      have ls := hs.1
      simp only [registered.encode.plain.chained_loop.body, e, bind_tc_ok]
      step with Slice.index_usize_spec (alloc.vec.Vec.deref s) k (by rw [Slice.length, Rust.deref_val]; omega) as ⟨x, hx⟩
      have hx' := hs.2 k.val (by omega)
      simp only [Rust.deref_val] at hx
      rw [← hx] at hx'
      have lx := hx'.1
      step with Rust.extend_spec' _ digest_clone v (alloc.vec.Vec.deref x) (by rw [Rust.deref_val]; omega) as ⟨v1, hv1⟩
      refine ⟨_, rfl, ?_⟩
      rw [hv1, Rust.deref_val, Nat.mul_succ]
      exact h.append (by rw [Nat.zero_add]; exact hx')
    · intro it v e h
      simp only [registered.encode.plain.chained_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h⟩

omit hc hl hb hr in
theorem levels_spec (kept : alloc.vec.Vec Digest) (hk : Level g rows kept.val 6 0 (2 ^ 17)) :
    registered.derive.levels start kept ⦃ v => ∃ h : 17 < v.val.length, Level g rows v.val[17].val 23 0 1 ⦄ := by
  have := Rust.usize_big
  have e6 : registered.derive.KEPT.val = 6 := by simp [registered.derive.KEPT, registered.LOG_PLACES]
  have e23 : registered.DEPTH.val = 23 := by simp [registered.DEPTH]
  unfold registered.derive.levels registered.derive.levels_loop
  step as ⟨l0, h0⟩
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  have ei : i.val = 7 := by omega
  refine Rust.range_loop _ 24 (fun u (s : alloc.vec.Vec (alloc.vec.Vec Digest)) => 7 ≤ u ∧ s.val.length = u - 6 ∧
      ∀ h : u - 7 < s.val.length, Level g rows s.val[u - 7].val (u - 1) 0 (2 ^ (24 - u))) _ _ _ (by simp; omega) (by simp; omega)
    (by simp only [ei, h0]; exact ⟨le_rfl, rfl, fun _ => hk⟩) ?_ ?_
  · rintro u it it' s hu e ⟨h1, h2, h3⟩
    simp only [registered.derive.levels_loop.body, e, bind_tc_ok]
    step as ⟨j, hj⟩
    step as ⟨j1, hj1⟩
    step as ⟨x, hx⟩
    have ej : j1.val = u.val - 7 := by omega
    have hx' := h3 (by omega)
    simp only [← ej, ← hx] at hx'
    have p : 2 ^ (24 - u.val) = 2 * 2 ^ (23 - u.val) := by rw [← pow_succ']; congr 1; omega
    have q : 2 ^ (23 - u.val) ≤ 2 ^ 23 := Nat.pow_le_pow_right (by omega) (by omega)
    step with up_spec hF hT u 0#usize _ (h := u.val - 1) (n := 2 ^ (23 - u.val)) (by omega) (by omega)
      (by rw [Rust.deref_val, ← p]; exact hx') (by simpa using q) as ⟨o, ho⟩
    step as ⟨s1, hs1⟩
    refine ⟨_, rfl, by omega, by rw [hs1, List.length_append, h2]; simp; omega, fun h => ?_⟩
    simp only [hs1]
    rw [List.getElem_append_right (by omega), List.getElem_singleton, show 24 - (u.val + 1) = 23 - u.val by omega,
      show u.val + 1 - 1 = u.val - 1 + 1 by omega]
    exact ho
  · rintro it s e ⟨-, h2, h3⟩
    simp only [registered.derive.levels_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by omega, h3 (by omega)⟩

end Refine.FlatRegistered.Code
