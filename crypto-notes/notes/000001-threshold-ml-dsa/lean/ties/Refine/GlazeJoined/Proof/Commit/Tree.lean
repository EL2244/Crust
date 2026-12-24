import Refine.GlazeJoined.Proof.Commit.Cells
import Refine.GlazeJoined.Proof.Setup
import Refine.GlazeProof.Proof.HashSponge
/-! # Trees over digests -/
noncomputable section
namespace Refine.GlazeJoined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open Glaze.Argument (Rows After At InterpIs Fps used eval)
open glaze_proof.field (Fp)
open Glaze.Argument (push_loop getD_map_range map_range_getD)
open ControlFlow

theorem Padded.cut {d : Digest} {x : Bytes} {n : ℕ} (h : Padded d x) (l : x.length = n) : Glaze.Argument.used n d = x := by
  rw [Glaze.Argument.used, h, List.take_left' l]
theorem short_size (H n l x) : (short H n l x).length = n := by simp [short, Mldsa.read]
theorem grown_length {S : Sizes} {leaf : ℕ → Bytes} (k i : ℕ) (h : (leaf i).length = S.hash) : (grown cshake S leaf k i).length = S.hash := by
  cases k with
  | zero => exact h
  | succ k => exact short_size ..
/-- The n digests of v hold the strings of g. -/
def Nodes (S : Sizes) (v : List Digest) (n : ℕ) (g : ℕ → Bytes) : Prop :=
  v.length = n ∧ ∀ i (hi : i < v.length), Padded v[i] (g i) ∧ (g i).length = S.hash
theorem Nodes.push {S v n g} (h : Nodes S v n g) {d : Digest} (e : Padded d (g n) ∧ (g n).length = S.hash) : Nodes S (v ++ [d]) (n + 1) g :=
  ⟨by simp [h.1], fun j hj => by
    by_cases q : j < v.length
    · rw [List.getElem_append_left q]; exact h.2 j q
    · have : j = n := by have := h.1; simp at hj; omega
      subst this; rw [List.getElem_append_right (by omega)]; simpa using e⟩
theorem Nodes.of {S v n} {g : ℕ → Bytes} (h : List.Forall₂ Padded v ((List.range n).map g)) (l : ∀ i < n, (g i).length = S.hash) : Nodes S v n g := by
  obtain ⟨h1, h2⟩ := List.forall₂_iff_get.1 h
  have e : v.length = n := by simpa using h1
  exact ⟨e, fun i hi => ⟨by simpa using h2 i hi (by simpa [← e] using hi), l i (e ▸ hi)⟩⟩
theorem Nodes.all {S v n} {g : ℕ → Bytes} (h : Nodes S v n g) : List.Forall₂ Padded v ((List.range n).map g) :=
  List.forall₂_iff_get.2 ⟨by simpa using h.1, fun i h1 _ => by simpa using (h.2 i h1).1⟩
theorem Nodes.congr {S v n} {g g' : ℕ → Bytes} (h : Nodes S v n g) (e : ∀ i < n, g i = g' i) : Nodes S v n g' :=
  ⟨h.1, fun i hi => e i (h.1 ▸ hi) ▸ h.2 i hi⟩
/-- The levels of a tree over 2^k leaves. -/
def TreeIs (S : Sizes) (t : List (alloc.vec.Vec Digest)) (m k : ℕ) (leaf : ℕ → Bytes) : Prop :=
  t.length = m ∧ ∀ h (hh : h < t.length), Nodes S t[h].val (2 ^ (k - h)) (grown cshake S leaf h)

variable {S : Sizes} (f : Fine S) {h ctx} (hh : HashersIs h S ctx)
include f hh
theorem above_spec (v : Slice Digest) (n : ℕ) (hn : n ≤ 2 ^ 20) (g : ℕ → Bytes) (hv : Nodes S v.val (2 * n) g) :
    glaze_proof.hash.above v h.node ⦃ r => Nodes S r.val n fun i => treeNode cshake S (g (2 * i)) (g (2 * i + 1)) ⦄ := by
  unfold glaze_proof.hash.above glaze_proof.hash.above_loop
  have := usize_big
  have l := hv.1
  step as ⟨i1, _⟩
  step as ⟨i3, e3⟩
  have v3 : i3.val = n := by simp [l] at e3; omega
  refine index_loop _ (fun k (r : alloc.vec.Vec Digest) => Nodes S r.val k fun i => treeNode cshake S (g (2 * i)) (g (2 * i + 1))) _ _ _ _ (by simp)
    ⟨rfl, nofun⟩ ?_ ?_
  · intro i it it' r hi e hr
    have := hr.1
    simp only [glaze_proof.hash.above_loop.body, e, bind_tc_ok]
    step as ⟨j, ej⟩
    step as ⟨a, ea⟩
    step as ⟨j2, ej2⟩
    step as ⟨j3, ej3⟩
    step as ⟨b, eb⟩
    step with tree_node_spec f hh a b as ⟨d, hd⟩
    step as ⟨r', er⟩
    obtain ⟨a1, a2⟩ := hv.2 j.val (by omega)
    obtain ⟨b1, b2⟩ := hv.2 j3.val (by omega)
    rw [← ea] at a1
    rw [← eb] at b1
    rw [a1.cut a2, b1.cut b2, ej, ej3, ej2] at hd
    exact ⟨r', rfl, er ▸ hr.push ⟨hd, short_size ..⟩⟩
  · intro it it' r e hr
    simp only [glaze_proof.hash.above_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, v3 ▸ hr⟩
theorem build_spec (v : alloc.vec.Vec Digest) (k : ℕ) (hk : k ≤ 14) (g : ℕ → Bytes) (hv : Nodes S v.val (2 ^ k) g) :
    glaze_proof.hash.Tree.build v h.node ⦃ t => TreeIs S t.levels.val (k + 1) k g ⦄ := by
  unfold glaze_proof.hash.Tree.build glaze_proof.hash.Tree.build_loop
  have := usize_big
  have push {t : List (alloc.vec.Vec Digest)} {m} {w : alloc.vec.Vec Digest} (a : TreeIs S t m k g) (b : Nodes S w.val (2 ^ (k - m)) (grown cshake S g m)) :
      TreeIs S (t ++ [w]) (m + 1) k g := ⟨by simp [a.1], fun j hj => by
    by_cases q : j < t.length
    · rw [List.getElem_append_left q]; exact a.2 j q
    · have : j = m := by have := a.1; simp at hj; omega
      subst this; rw [List.getElem_append_right (by omega)]; simpa using b⟩
  have p2 : v.len.val.isPowerOfTwo := ⟨k, by simp [hv.1]⟩
  simp only [core.num.Usize.is_power_of_two, p2, decide_true, bind_tc_ok, massert, if_true]
  refine spec_bind (Pₘ := fun x : alloc.vec.Vec (alloc.vec.Vec Digest) × alloc.vec.Vec Digest =>
    TreeIs S x.1.val k k g ∧ Nodes S x.2.val (2 ^ (k - k)) (grown cshake S g k)) ?_ ?_
  · apply loop.spec_decr_nat (fun x => k - x.1.val.length)
      (fun x => ∃ m ≤ k, TreeIs S x.1.val m k g ∧ Nodes S x.2.val (2 ^ (k - m)) (grown cshake S g m))
    · rintro ⟨t, w⟩ ⟨m, h1, h2, h3⟩
      dsimp only at *
      unfold glaze_proof.hash.Tree.build_loop.body
      have l := h3.1
      have := h2.1
      dsimp only
      split
      · rename_i c
        have c : 1 < 2 ^ (k - m) := by rw [← l]; scalar_tac
        have lt : m < k := by by_contra q; simp [show k - m = 0 by omega] at c
        have e : 2 ^ (k - m) = 2 * 2 ^ (k - (m + 1)) := by rw [← pow_succ']; congr 1; omega
        step with above_spec f hh w.deref (2 ^ (k - (m + 1))) (Nat.pow_le_pow_right two_pos (by omega)) _ (by simpa [← e] using h3) as ⟨u, hu⟩
        step as ⟨t', et⟩
        exact ⟨⟨m + 1, lt, et ▸ push h2 h3, hu⟩, by simp [et]; omega⟩
      · rename_i c
        have c : 2 ^ (k - m) ≤ 1 := by rw [← l]; scalar_tac
        have : k - m = 0 := by by_contra q; have := Nat.one_lt_two_pow q; omega
        obtain rfl : m = k := by omega
        exact (spec_ok _).2 ⟨h2, h3⟩
    · exact ⟨0, Nat.zero_le _, ⟨rfl, nofun⟩, hv⟩
  · rintro ⟨t, w⟩ ⟨h2, h3⟩
    have := h2.1
    dsimp only at *
    step as ⟨t', et⟩
    exact et ▸ push h2 h3
omit f hh
theorem root_spec' {t : glaze_proof.hash.Tree} {k g} (ht : TreeIs S t.levels.val (k + 1) k g) :
    glaze_proof.hash.Tree.root t ⦃ d => Padded d (grown cshake S g k 0) ∧ (grown cshake S g k 0).length = S.hash ⦄ := by
  unfold glaze_proof.hash.Tree.root
  have l := ht.1
  step as ⟨i, ei⟩
  have vi : i.val = k := by simp [l] at ei; omega
  step as ⟨v, ev⟩
  have n := ht.2 i.val (by omega)
  rw [← ev, vi] at n
  have := n.1
  rw [Nat.sub_self, pow_zero] at this
  step as ⟨d, ed⟩
  exact ed ▸ n.2 0 (by omega)
theorem level_spec {t : glaze_proof.hash.Tree} {k g} (ht : TreeIs S t.levels.val (k + 1) k g) (m : Usize) (hm : m.val ≤ k) :
    glaze_proof.hash.Tree.level t m ⦃ s => Nodes S s.val (2 ^ (k - m.val)) (grown cshake S g m.val) ⦄ := by
  unfold glaze_proof.hash.Tree.level
  have l := ht.1
  step as ⟨v, ev⟩
  simpa [ev] using ht.2 m.val (by omega)
theorem cut_get (w n i : ℕ) (b : Bytes) (hi : i < n) : (cut w n b)[i]! = (b.drop (w * i)).take w := by
  rw [getElem!_pos _ _ (by simpa [cut] using hi)]; simp [cut]
theorem cut_length {w n i : ℕ} {b : Bytes} (hb : b.length = n * w) (hi : i < n) : ((cut w n b)[i]!).length = w := by
  have : w * i + w ≤ n * w := by rw [← mul_add_one, mul_comm]; exact Nat.mul_le_mul_right _ hi
  rw [cut_get _ _ _ _ hi]; simp; omega
theorem cut_range (w n : ℕ) (b : Bytes) : (List.range n).map ((cut w n b)[·]!) = cut w n b :=
  (List.map_congr_left fun i hi => cut_get w n i b (List.mem_range.1 hi)).trans rfl
theorem cut_flat {w : ℕ} (g : ℕ → Bytes) (n : ℕ) (l : ∀ i < n, (g i).length = w) :
    ((List.range n).flatMap g).length = n * w ∧ ∀ i < n, (((List.range n).flatMap g).drop (w * i)).take w = g i := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi => l i (by omega)
    have := l n (by omega)
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine ⟨by rw [List.length_append, h1, this]; ring, fun i hi => ?_⟩
    by_cases q : i < n
    · have : w * i + w ≤ n * w := by rw [← mul_add_one, mul_comm]; exact Nat.mul_le_mul_right _ q
      rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp only [List.length_drop]; omega), h2 i q]
    · obtain rfl : i = n := by omega
      rw [List.drop_left' (by rw [h1, mul_comm]), List.take_of_length_le this.le]
theorem read_cap_spec {p} (f : Fine S) (h : SizesAre p S) (b : Slice U8) (hb : b.length = 512 * S.hash) :
    argument.read_cap p b ⦃ o => ∃ v ∈ o, Nodes S v.val 512 ((cut S.hash 512 (bytes b.val))[·]!) ⦄ := by
  unfold argument.read_cap argument.read_cap_loop
  have := usize_big
  have := f.facts.hash
  have vd := h.hash
  have hb : b.val.length = 512 * S.hash := hb
  step with cap_bytes_spec f h as ⟨i, ei⟩
  rw [if_neg (by simp [UScalar.eq_equiv, ei, hb])]
  step as ⟨n, en⟩
  have vn : n.val = 512 := by rw [en, vd]; simp only [Slice.len_val, Slice.length, hb]; exact Nat.mul_div_cancel _ (by omega)
  step with alloc.vec.from_elem_spec (core.clone.CloneArray 64#usize core.clone.CloneU8) _ n (array_clone (Array.repeat 64#usize 0#u8)) as ⟨v, ev, _⟩
  have lv : v.val.length = 512 := by rw [ev, List.length_replicate, vn]
  refine spec_bind (Pₘ := fun r : alloc.vec.Vec Digest => Nodes S r.val 512 ((cut S.hash 512 (bytes b.val))[·]!)) ?_
    fun r hr => (spec_ok _).2 ⟨r, rfl, hr⟩
  refine index_loop _ (fun k (r : alloc.vec.Vec Digest) => r.val.length = 512 ∧ ∀ i (hi : i < r.val.length),
    Padded r.val[i] (if i < k then (cut S.hash 512 (bytes b.val))[i]! else [])) _ _ _ _ (by simp) ⟨lv, fun i hi => ?_⟩ ?_ ?_
  · simp only [ev, List.getElem_replicate]
    rw [if_neg (by simp)]
    exact Glaze.Argument.zeros_drop 64#usize 0
  · rintro k it it' r hk e ⟨h1, h2⟩
    have hk : k.val < 512 := by simpa [lv] using hk
    have up : k.val * S.hash + S.hash ≤ 512 * S.hash := by rw [← add_one_mul]; exact Nat.mul_le_mul_right _ hk
    simp only [argument.read_cap_loop.body, e, bind_tc_ok]
    step as ⟨a, back, ea, eb⟩
    step as ⟨s, back', _, ls, eb'⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    rw [vd] at e2
    rw [vd, e3, add_one_mul] at e4
    step as ⟨t, et, lt⟩
    step as ⟨u, eu⟩
    · rw [ls, lt, vd]; omega
    refine ⟨_, rfl, by simp [eb, h1], fun i hi => ?_⟩
    simp only [eb, alloc.vec.Vec.set_val_eq, List.getElem_set]
    by_cases q : k.val = i
    · subst q
      have z := h2 k.val (by omega)
      rw [if_neg (by omega), ← ea] at z
      have lb : (bytes b.val).length = 512 * S.hash := by simpa using hb
      have x : bytes t.val = (cut S.hash 512 (bytes b.val))[k.val]! := by
        rw [cut_get _ _ _ _ hk, et, e2, e4, List.slice, Nat.add_sub_cancel_left, mul_comm, bytes_take, bytes_drop]
      have lt' : t.val.length = S.hash := by simp at lt; omega
      rw [if_pos rfl, if_pos (by omega), Padded, eb', eu, Glaze.Argument.setSlice_zero _ _ (by simp; omega), bytes_append, x, bytes_drop, z,
        cut_length lb hk, lt']
      simp only [zeros, List.nil_append, List.drop_replicate, List.length_nil, Nat.sub_zero]
    · rw [if_neg q, if_congr (show i < k.val + 1 ↔ i < k.val by omega) rfl rfl]
      exact h2 i (by simpa [eb] using hi)
  · rintro it it' r e ⟨h1, h2⟩
    simp only [argument.read_cap_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h1, fun i hi => ⟨?_, cut_length (by simpa using hb) (by omega)⟩⟩
    have := h2 i hi
    rwa [if_pos (by simp only [vec_len_val, lv]; omega)] at this

end Refine.GlazeJoined
