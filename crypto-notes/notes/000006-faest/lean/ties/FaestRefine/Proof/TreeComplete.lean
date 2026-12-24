import FaestRefine.Proof.Prg
import Faest.Proof.TreeLeaves
/-! tree.rs: the inner nodes and the leaves -/
namespace FaestRefine
open Aeneas Aeneas.Std Aeneas.Std.WP Result Faest Faest.Ctx TfCore faest tf_core tf_core.bits
variable (E : Env)

/-- The node keys that a vector holds. -/
def nodeKeys (v : alloc.vec.Vec K) : _root_.Array (BitVec 128) := (v.val.map (·.val)).toArray
theorem nodeKeys_getD (v : alloc.vec.Vec K) {i : Nat} (h : i < v.val.length) : (nodeKeys v).getD i 0 = v.val[i].val := by
  simp [nodeKeys, h]
theorem nodeKeys_set (v : alloc.vec.Vec K) (i : Usize) (x : K) :
    nodeKeys (v.set i x) = (nodeKeys v).setIfInBounds i.val x.val := by simp [nodeKeys, List.map_set]

/-- Block `j` of the generator's output. -/
theorem prg_block (seed : E.C.Key) (iv : BitVec 128) (t : Nat) {m j : Nat} (h : 128 * (j + 1) ≤ m) :
    (E.C.prg seed iv t m).extractLsb' (128 * j) 128 = Faest.aes 128 seed (ivAdd iv t j) := bv_ext fun i hi => by
  rw [BitVec.getLsbD_extractLsb', getLsbD_prg, show (128 * j + i) / 128 = j by omega, show (128 * j + i) % 128 = i by omega]
  simp [hi, show 128 * j + i < m by omega]

theorem expand_spec (b : Bytes 16#usize) (iv : BitVec 128) (h : Enc b.val iv) (S : Nat → Bool) (hid : Slice Bool)
    (hS : hid.val = tab (2 * E.P.L - 1) S) (v : alloc.vec.Vec K) (hv : v.val.length = 2 * E.P.L - 1)
    (n : Usize) (hn : n.val = E.P.L - 1) :
    tree.Tree.complete_loop0 ⟨0#usize, n⟩ v b hid ⦃ r =>
      nodeKeys r = E.C.expandTree iv S (nodeKeys v) ∧ r.val.length = 2 * E.P.L - 1 ⦄ := by
  have hL : E.P.L ≤ 22528 := by have := E.sizes; omega
  rw [expandTree, List.range_eq_range', ← show n.val - (0#usize).val = E.C.P.L - 1 from hn]
  refine fold_loop _ nodeKeys _ (fun _ r => r.val.length = 2 * E.P.L - 1) 0#usize n v (by simp) hv ?_ ?_
  · intro i it it' x _ hi e hx
    have hl : i.val < hid.length := by simp [hS]; omega
    have hx' : 2 * i.val + 2 < x.val.length ∧ i.val < 22528 := by omega
    simp only [tree.Tree.complete_loop0.body, e, bind_tc_ok]
    step as ⟨s, hs⟩
    simp only [hS, getElem_tab] at hs
    rw [← hs]
    split
    · simp [*]
    · step; step as ⟨i_1⟩
      step with prg_spec 2#usize (by simp) g b iv h
      rw [show i_1.val = i.val by scalar_tac] at children_post
      step*
      · rw [index_mut_back_post]; scalar_tac
      refine ⟨_, rfl, ?_, by simp [*]⟩
      rw [index_mut_back1_post, index_mut_back_post, nodeKeys_set, nodeKeys_set]
      erw [nodeKeys_getD _ (by omega), ← g_post, prg_block E _ _ _ (j := 0) (by decide), prg_block E _ _ _ (j := 1) (by decide)]
      simp only [*, getElem_tab]
  · intro it it' x e; simp [tree.Tree.complete_loop0.body, e]

@[local step] theorem extend_commitment_spec (v : alloc.vec.Vec U8) (s : Slice U8) (h : v.val.length + s.val.length ≤ Usize.max) :
    v.extend_from_slice core.clone.CloneU8 s ⦃ r => r.val = v.val ++ s.val ⦄ := by
  obtain ⟨_, h1, rfl⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneU8.clone) (s := s) fun _ _ => rfl)
  unfold alloc.vec.Vec.extend_from_slice
  rw [dif_pos h]
  split <;> rename_i e <;> simp [h1] at e
  subst e
  simp

theorem bitsK_take_succ (l : List K) {i : Nat} (h : i < l.length) : bitsK (l.take (i + 1)) = bitsK (l.take i) ++ toBits l[i].val := by
  rw [List.take_succ_eq_append_getElem h, bitsK, List.flatMap_append]; exact congrArg _ (List.append_nil _)

theorem push_two_spec (v : alloc.vec.Vec U8) (hv : v.val.length ≤ 2 ^ 30) (a : Std.Array K 2#usize) :
    tree.Tree.complete_loop1_loop0_loop0 ⟨0#usize, 2#usize⟩ v a ⦃ r => bits r.val = bits v.val ++ bitsK a.val ⦄ := by
  refine index_loop _ (fun i (r : alloc.vec.Vec U8) => bits r.val = bits v.val ++ bitsK (a.val.take i)) _ _ _ _ (by simp)
    (by simp [bitsK]) (fun i it it' x hi e hx => ?_) fun it it' x e hx => ?_
  · simp only [tree.Tree.complete_loop1_loop0_loop0.body, e, bind_tc_ok]
    have := congrArg List.length hx
    simp at this hi
    step*
    exact ⟨_, rfl, by rw [bitsK_take_succ _ (by simpa)]; simp [*]⟩
  · simpa [tree.Tree.complete_loop1_loop0_loop0.body, e, List.take_of_length_le] using hx

theorem push_three_spec (v : alloc.vec.Vec U8) (hv : v.val.length ≤ 2 ^ 30) (a : Std.Array K 4#usize) (c : Std.Array K 3#usize) :
    tree.Tree.complete_loop1_loop0_loop1 ⟨0#usize, 3#usize⟩ v a c ⦃ r =>
      bits r.val = bits v.val ++ bitsK (List.zipWith (· + ·) c.val a.val.tail) ⦄ := by
  refine index_loop _ (fun i (r : alloc.vec.Vec U8) =>
    bits r.val = bits v.val ++ bitsK ((List.zipWith (· + ·) c.val a.val.tail).take i)) _ _ _ _ (by simp)
    (by simp [bitsK]) (fun i it it' x hi e hx => ?_) fun it it' x e hx => ?_
  · simp only [tree.Tree.complete_loop1_loop0_loop1.body, e, bind_tc_ok]
    have := congrArg List.length hx
    simp at this hi
    step*
    exact ⟨_, rfl, by rw [bitsK_take_succ _ (by simpa)]; simp [*]⟩
  · simpa [tree.Tree.complete_loop1_loop0_loop1.body, e, List.take_of_length_le] using hx

theorem bitsK_prg (seed : E.C.Key) (iv : BitVec 128) (t : Nat) {n m : Nat} (h : 128 * n = m) :
    bitsK (tab n fun j => (⟨Faest.aes 128 seed (ivAdd iv t j)⟩ : K)) = toBits (E.C.prg seed iv t m) :=
  bitsK_eq (by simpa) fun j hj i hi => by
    rw [length_tab] at hj
    rw [getD_tab _ _ _ hj, getLsbD_prg, show (128 * j + i) / 128 = j by omega, show (128 * j + i) % 128 = i by omega]
    simp [show 128 * j + i < m by omega]

theorem leafCommit_em (h : E.em = true) (uh iv i) (r : E.C.Key) : (E.C.leafCommit uh iv i r).1 = r ∧
    toBits (E.C.leafCommit uh iv i r).2 = bitsK (tab 2 fun j => (⟨Faest.aes 128 r (ivAdd iv (i + E.P.L - 1) j)⟩ : K)) := by
  rw [leafCommit, if_pos h]
  exact ⟨rfl, (bitsK_prg E _ _ _ (by simp [Params.ncom, h])).symm⟩

theorem leafCommit_aes (h : E.em = false) (uh iv i) (r : E.C.Key) {a c : List K}
    (ha : a = tab 4 fun j => ⟨Faest.aes 128 r (ivAdd iv (i + E.P.L - 1) j)⟩)
    (hc : bitsK c = toBits (E.C.leafHash uh (a.getD 0 0).val 0)) : (E.C.leafCommit uh iv i r).1 = (a.getD 0 0).val ∧
    toBits (E.C.leafCommit uh iv i r).2 = bitsK (List.zipWith (· + ·) c a.tail) := by
  have e0 := prg_block E r iv (i + E.P.L - 1) (m := 4 * 128) (j := 0) (by decide)
  have hl : c.length = 3 := by have := congrArg List.length hc; simp at this; omega
  have hn : E.P.ncom = 384 := by simp [Params.ncom, h]
  rw [ha, getD_tab _ _ _ (by decide)] at hc ⊢
  rw [leafCommit, if_neg (by simp [h])]
  refine ⟨e0, (bitsK_eq (by simp [hl, hn]) fun j hj t ht => ?_).symm⟩
  have hj : j < 3 := by simpa [hl] using hj
  have := congrArg (·.getD (128 * j + t) false) hc
  simp only [getD_bitsK (show 0 < 128 by decide), toBits_getD, show (128 * j + t) / 128 = j by omega,
    show (128 * j + t) % 128 = t by omega, leafHash, GF.val_add, BitVec.getLsbD_xor] at this
  dsimp only
  erw [e0]
  simp only [leafHash, GF.val_add, BitVec.getLsbD_xor, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', getLsbD_prg,
    show (128 + (128 * j + t)) / 128 = j + 1 by omega, show (128 + (128 * j + t)) % 128 = t by omega]
  rw [List.getD_eq_getElem _ _ (hl ▸ hj)] at this
  rw [List.getD_eq_getElem _ _ (by simp; omega)]
  simp only [List.getElem_zipWith, List.getElem_tail, getElem_tab, GF.val_add, BitVec.getLsbD_xor, this]
  simp [hn, show 128 * j + t < 384 by omega, show 128 + (128 * j + t) < 512 by omega]

/-- One value for each leaf of the first `n` vectors. -/
def Env.flat {α : Type} (f : Nat → Nat → α) (n : Nat) : List α := (List.range n).flatMap fun i => tab (E.P.N i) (f i)
theorem Env.flat_succ {α : Type} (f : Nat → Nat → α) (n : Nat) : E.flat f (n + 1) = E.flat f n ++ tab (E.P.N n) (f n) := by
  simp [flat, List.range_succ]
theorem Env.length_flat {α : Type} (f : Nat → Nat → α) (n : Nat) : (E.flat f n).length = E.first n := by
  induction n with
  | zero => exact E.first_zero.symm
  | succ n ih => rw [flat_succ, first_succ, List.length_append, ih, length_tab]

/-- The vectors hold these seeds and commitments. -/
structure LeavesOf (s : alloc.vec.Vec K) (c : alloc.vec.Vec U8) (l : List (E.C.Key × E.C.Com)) : Prop where
  seeds : s.val.map (·.val) = l.map (·.1)
  coms : bits c.val = bitsL (l.map (·.2))

theorem LeavesOf.push {s s' c c' l} (h : LeavesOf E s c l) {x : K} {y : E.C.Key × E.C.Com} (hs : s'.val = s.val ++ [x])
    (hx : y.1 = x.val) (hc : bits c'.val = bits c.val ++ toBits y.2) : LeavesOf E s' c' (l ++ [y]) :=
  ⟨by simp [hs, h.seeds, hx], by simp [hc, h.coms, bitsL]⟩
theorem LeavesOf.small {s c l} (h : LeavesOf E s c l) (hl : l.length ≤ E.P.L) : s.val.length ≤ 22528 ∧ c.val.length ≤ 2 ^ 30 := by
  have h1 := congrArg List.length h.seeds
  have h2 := congrArg List.length h.coms
  have := E.sizes
  have : l.length * E.P.ncom ≤ 22528 * 384 := Nat.mul_le_mul (by omega) (by omega)
  simp at h1 h2; omega

variable {b : Bytes 16#usize} {iv : BitVec 128} (h : Enc b.val iv) {key : Bytes 48#usize}
  (hk : Enc key.val (xof .H0 (toBits iv) (3 * 128))) {v : alloc.vec.Vec K} (hv : v.val.length = 2 * E.P.L - 1)
include h hk hv

theorem leaf_vector_spec (i n : Usize) (hi : i.val < E.tau) (hn : n.val = E.P.N i.val) (t : U32) (ht : t.val = i.val + E.P.L - 1)
    {s c} (h0 : LeavesOf E s c (E.flat (E.C.leafAt (uhash E iv) iv (nodeKeys v)) i.val)) :
    tree.Tree.complete_loop1_loop0 ⟨0#usize, n⟩ E.p.id E.p.even_mansour E.p.ell E.p.tau E.p.w_grind E.p.t_open v b key s c i t
      ⦃ r => r.1 = E.p.even_mansour ∧ LeavesOf E r.2.1 r.2.2 (E.flat (E.C.leafAt (uhash E iv) iv (nodeKeys v)) (i.val + 1)) ⦄ := by
  generalize hf : E.C.leafAt (uhash E iv) iv (nodeKeys v) = f at h0 ⊢
  refine index_loop _ (fun j (r : Bool × _ × _) => r.1 = E.p.even_mansour ∧
    LeavesOf E r.2.1 r.2.2 (E.flat f i.val ++ tab j (f i.val))) _ _ _ _ (by simp) (by simpa [tab] using h0) ?_ ?_
  · rintro j it it' ⟨_, s, c⟩ hj e ⟨rfl, hx⟩
    have hs := hx.small E (by
      have := E.first_mono (show i.val + 1 ≤ E.tau by omega)
      rw [E.first_succ, E.first_tau] at this
      simp [E.length_flat]; omega)
    have hp := Params.pos_lt E.ok hi (hn ▸ hj)
    simp only [tree.Tree.complete_loop1_loop0.body, e, bind_tc_ok]
    step with leaf_node_spec E i j hi (hn ▸ hj) as ⟨q, hq⟩
    have hq' : q.val < v.length := by scalar_tac
    step as ⟨x, hx'⟩
    have hy : f i.val j.val = E.C.leafCommit (uhash E iv) iv i.val x.val := by
      rw [← hf, leafAt, hx', ← nodeKeys_getD, hq]
    rw [tab, List.range_succ, List.map_append, ← List.append_assoc, List.map_singleton, hy]
    split
    · have := leafCommit_em E (E.p_em ▸ ‹_›) (uhash E iv) iv i.val x.val
      step with prg_spec 2#usize (by simp) x b iv h as ⟨a, ha⟩
      step as ⟨s', hs'⟩
      step with push_two_spec c hs.2 as ⟨c', hc'⟩
      exact ⟨_, rfl, Eq.symm ‹_›, hx.push E hs' this.1 (by rw [hc', this.2, ha, ht])⟩
    · have em : E.em = false := E.p_em ▸ Bool.eq_false_iff.2 ‹_›
      step with prg_spec 4#usize (by simp) x b iv h as ⟨a, ha⟩
      step as ⟨g, hg⟩
      step with leaf_hash_spec E g key _ hk as ⟨w, hw⟩
      step as ⟨s', hs'⟩
      step with push_three_spec c hs.2 as ⟨c', hc'⟩
      have e0 : a.val.getD 0 0 = g := by rw [hg, List.getD_eq_getElem]
      have := leafCommit_aes E em (uhash E iv) iv i.val x.val (ht ▸ ha) (by rw [hw, e0, uhash, em]; rfl)
      exact ⟨_, rfl, em.symm.trans E.p_em.symm, hx.push E hs' (e0 ▸ this.1) (by rw [hc', this.2])⟩
  · rintro it it' ⟨_, s, c⟩ e ⟨rfl, hx⟩
    simp only [tree.Tree.complete_loop1_loop0.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, rfl, by rwa [E.flat_succ, ← hn]⟩

omit h hk hv in
theorem leaf_tweak_spec (i : Usize) (hi : i.val < E.tau) : tree.leaf_tweak E.p i ⦃ t => t.val = i.val + E.P.L - 1 ⦄ := by
  have := E.sizes
  have := Params.L_ge E.ok
  unfold tree.leaf_tweak
  step with leaves_spec E
  step*
  scalar_tac

omit hk in
theorem complete_spec (S : Nat → Bool) (hid : Slice Bool) (hS : hid.val = tab (2 * E.P.L - 1) S) :
    tree.Tree.complete E.p v b hid ⦃ t => LeavesOf E t.seeds t.leaf_commitments
      (E.flat (E.C.leafAt (uhash E iv) iv (E.C.expandTree iv S (nodeKeys v))) E.tau) ∧
      nodeKeys t.nodes = E.C.expandTree iv S (nodeKeys v) ∧ t.nodes.val.length = 2 * E.P.L - 1 ⦄ := by
  have := E.sizes
  have := Params.L_ge E.ok
  have := E.ok.tau_ge
  unfold tree.Tree.complete
  step with leaves_spec E
  step
  step with expand_spec E b iv h S hid hS v hv as ⟨w, hw, hw'⟩
  have hkey : hash.leaf_key b ⦃ key => Enc key.val (xof .H0 (toBits iv) (3 * 128)) ⦄ := by
    simp only [hash.leaf_key, shake.Shake.new, shake.Shake.absorb, Std.lift, if_pos, bind_tc_ok, UScalar.ofNatCore_val_eq]
    step as ⟨a, _, a_post⟩
    have := a_post .H0 (by simp [hash.LEAF_KEY, domain])
    rwa [List.nil_append, Array.val_to_slice, show bits b.val = _ from h] at this
  step with hkey as ⟨key, hk⟩
  step with leaves_spec E
  step with leaf_commitment_bytes_spec E
  have : i2.val * i3.val ≤ 22528 * 48 := Nat.mul_le_mul (by omega) (by omega)
  step
  rw [← hw]
  refine spec_bind (index_loop _ (fun i (r : Bool × _ × _) => r.1 = E.p.even_mansour ∧
    LeavesOf E r.2.1 r.2.2 (E.flat (E.C.leafAt (uhash E iv) iv (nodeKeys w)) i))
    (fun r => LeavesOf E r.1 r.2 (E.flat (E.C.leafAt (uhash E iv) iv (nodeKeys w)) E.tau)) _ _ _ (by simp)
    ⟨rfl, rfl, rfl⟩ ?_ ?_) fun ⟨_, _⟩ hr => (spec_ok _).2 ⟨hr, rfl, hw'⟩
  · rintro i it it' ⟨_, s, c⟩ hi e ⟨rfl, hx⟩
    rw [E.p_tau] at hi
    simp only [tree.Tree.complete_loop1.body, e, bind_tc_ok]
    step with leaf_tweak_spec E i hi as ⟨t, ht⟩
    step with vector_leaves_spec E i as ⟨n, hn⟩
    step with leaf_vector_spec E h hk hw' i n hi hn t ht hx
    exact ⟨_, rfl, ‹_›, ‹_›⟩
  · rintro it it' ⟨_, s, c⟩ e ⟨rfl, hx⟩
    simpa [tree.Tree.complete_loop1.body, e, E.p_tau] using hx

end FaestRefine
