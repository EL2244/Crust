import Refine.GlazeSamples.Proof.Signed.Row
import Refine.GlazeJoined.Proof.Prove.Words
/-! # The matrix G, in fixed time and on a public stream -/
noncomputable section
namespace Refine.GlazeSamples.Score.Sig
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting_samples Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (Flow Runs rounded roundedUp)
open Glaze.Argument (many)
open GlazeJoined (sizes)
open GlazeJoined.Rel (fits valueOf redraw read_part fold_kept valueOf_le runs_map)
open Rust.Scalar
attribute [local irreducible] Glaze.Runs

open GlazeJoined.Prover (signed_loop signed32)

def sizeOf (w : ℕ) : ℕ := (sizes.take 190).countP (· ≤ w / 2)
theorem sizeOf_le (w : ℕ) : sizeOf w ≤ 190 := List.countP_le_length.trans (by simp)
theorem sizes_len : sizes.length = 191 := by simp [sizes]
theorem signed_spec (n w : U32) (h : n.val = sizeOf w.val) : relation.signed.signed n w ⦃ r => r.val = valueOf w.val ⦄ := by
  unfold relation.signed.signed
  simp only [lift, bind_tc_ok]
  have cb : n.val < 191 := by have := sizeOf_le w.val; omega
  have := GlazeJoined.Rel.signed n.val cb (w.val % 2) (Nat.mod_lt _ (by norm_num))
  refine (spec_ok _).2 ?_
  rw [valueOf, ← sizeOf, ← h, ← this]
  have e1 : BitVec.ofNat 32 n.val = n.bv := by simp
  have e2 : BitVec.ofNat 32 (w.val % 2) = w.bv &&& 1#32 := BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact (Nat.and_one_is_mod _).symm)
  rw [e1, e2]; rfl
theorem sorted_count : ∀ (l : List ℕ), l.Pairwise (· ≤ ·) → ∀ v i (h : i < l.length), l[i] ≤ v ↔ i < l.countP (· ≤ v)
  | a :: l, p, v, i, h => by
    obtain ⟨p1, p2⟩ := List.pairwise_cons.1 p
    by_cases c : a ≤ v
    · rw [List.countP_cons_of_pos (by simpa using c)]
      cases i with
      | zero => simpa using c
      | succ i => simpa using sorted_count l p2 v i (by simpa using h)
    · rw [List.countP_cons_of_neg (by simpa using c), List.countP_eq_zero.2 fun x m => by have := p1 x m; simp; omega]
      cases i with
      | zero => simpa using c
      | succ i => have := p1 _ (List.getElem_mem (show i < l.length by simpa using h)); simp; omega
theorem sizes_sorted : (sizes.take 190).Pairwise (· ≤ ·) := by unfold sizes glaze_joined.short.SIZES; decide +kernel
theorem sizes_small : ∀ x ∈ sizes, x < 2 ^ 31 := by unfold sizes glaze_joined.short.SIZES; decide +kernel
theorem size_at (i : Usize) (h : i.val < 191) : Array.index_usize glaze_joined.short.SIZES i ⦃ t => t.val = sizes[i.val]'(sizes_len ▸ h) ⦄ := by
  step as ⟨t, ht⟩
  simp [sizes, nats, ht]

/-- The search by halves finds the count of sizes that the word reaches. -/
theorem search_spec (w : Row) (i : Usize) (hi : i.val < 391) :
    relation.signed.matrix_loop0_loop0_loop0 ⟨0#i32, 8#i32⟩ w i 0#usize ⦃ r => r.val = sizeOf w.val[i.val]!.val ⦄ := by
  have le := sizeOf_le w.val[i.val]!.val
  have big := @usize_big
  unfold relation.signed.matrix_loop0_loop0_loop0
  refine signed_loop signed32 _ (fun k s => s.val ≤ sizeOf w.val[i.val]!.val ∧ sizeOf w.val[i.val]!.val < s.val + 256 / 2 ^ k) _ _ _ 8 rfl rfl _
    ⟨Nat.zero_le _, by show _ < 0 + 256 / 2 ^ 0; omega⟩ ?_ ?_
  · rintro b k it it' s hb hk e ⟨s1, s2⟩
    simp only [relation.signed.matrix_loop0_loop0_loop0.body, e, bind_tc_ok, lift]
    obtain ⟨t, et, ht, -⟩ := spec_imp_exists (UScalar.ShiftRight_IScalar_spec 128#usize b (by omega) (by have := System.Platform.numBits_eq; simp only [UScalarTy.numBits]; omega))
    simp only [uncurry_apply_pair, et, bind_tc_ok]
    have vt : t.val = 256 / 2 ^ (k + 1) ∧ 256 / 2 ^ k = 2 * t.val ∧ 1 ≤ t.val ∧ t.val ≤ 128 := by
      rw [ht, show b.toNat = k by simp [IScalar.toNat, hb], Nat.shiftRight_eq_div_pow, show (128#usize).val = 128 from rfl]
      interval_cases k <;> simp
    step as ⟨u, hu⟩
    have len : (Array.to_slice glaze_joined.short.SIZES).len.val = 191 := by simp
    split
    · rename_i c
      have c : u.val < 191 := by rw [← len]; exact c
      step with at_row w i hi as ⟨x, hx⟩
      step as ⟨y, hy⟩
      step as ⟨u1, hu1⟩
      step as ⟨u2, hu2⟩
      step with size_at u2 (by omega) as ⟨z, hz⟩
      have key := sorted_count _ sizes_sorted (w.val[i.val]!.val / 2) u2.val (by simp [sizes_len]; omega)
      rw [List.getElem_take, ← hz, ← sizeOf, ← hx, show x.val / 2 = y.val by rw [hy, Nat.shiftRight_eq_div_pow], hx] at key
      split
      · rename_i q
        have := key.1 q
        step as ⟨s', hs'⟩
        exact ⟨_, rfl, by omega, by omega⟩
      · rename_i q
        have : ¬ u2.val < _ := fun h => q (key.2 h)
        exact (spec_ok _).2 ⟨_, rfl, s1, by omega⟩
    · rename_i c
      have c : ¬ u.val < 191 := by rw [← len]; exact c
      exact (spec_ok _).2 ⟨_, rfl, s1, by omega⟩
  · rintro it it' s e ⟨s1, s2⟩
    simp only [relation.signed.matrix_loop0_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [show 256 / 2 ^ 8 = 1 from rfl] at s2; omega⟩
theorem push_row (w : Row) (g : alloc.vec.Vec I16) (hg : g.val.length ≤ 59 * 391) : relation.signed.matrix_loop0_loop0 ⟨0#usize, 391#usize⟩ w g ⦃ r =>
    ints r.val = ints g.val ++ (List.range 391).map fun i => valueOf w.val[i]!.val ⦄ := by
  have big := @usize_big
  unfold relation.signed.matrix_loop0_loop0
  refine index_loop _ (fun k (r : alloc.vec.Vec I16) => ints r.val = ints g.val ++ (List.range k).map fun i => valueOf w.val[i]!.val) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' r hi e q
    have hi : i.val < 391 := hi
    have lr : r.val.length = g.val.length + i.val := by simpa using congrArg List.length q
    simp only [relation.signed.matrix_loop0_loop0.body, e, bind_tc_ok, lift]
    step with search_spec w i hi as ⟨n, hn⟩
    step with at_row w i hi as ⟨x, hx⟩
    have le := sizeOf_le w.val[i.val]!.val
    step with signed_spec (UScalar.cast .U32 n) x (by rw [UScalar.cast_val_eq, hn, hx]; exact Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)) as ⟨y, hy⟩
    step as ⟨r', hr'⟩
    refine ⟨_, rfl, ?_⟩
    rw [hr', List.range_succ, List.map_append, ← List.append_assoc, ← q, List.map_singleton, ← hx, ← hy]
    simp [ints]
  · intro it it' r e q
    simp only [relation.signed.matrix_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, q⟩
theorem matrix_runs {f} (s : mldsa.keccak.Stream) (hs : Gives s f 0) : Runs (relation.signed.matrix s) (matrix f) fun r G => ints r.1.val = G := by
  unfold relation.signed.matrix relation.signed.matrix_loop0 matrix many
  have rows := rows_val
  have big := @usize_big
  simp only [tested, bind_tc_ok]
  refine Glaze.Runs.step ?_
  step as ⟨n, hn⟩
  rw [← rows]
  refine runs_map (Glaze.Runs.draws_loop _ _ (fun xs j (x : mldsa.keccak.Stream × Row × alloc.vec.Vec I16) => Gives x.1 _ j ∧
    ints x.2.2.val = xs.flatten ∧ x.2.2.val.length = 391 * xs.length) (fun (r : alloc.vec.Vec I16 × mldsa.keccak.Stream) y => ints r.1.val = y.1.flatten)
    relation.values.ROWS (s, _, _) 0 ⟨hs, rfl, rfl⟩ ?_ ?_)
  · rintro k it it' ⟨t, w, v⟩ xs j hk e lx ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    simp only [relation.signed.matrix_loop0.body, e, bind_tc_ok, tested]
    rw [← Option.map_id' (x := matrixRow _ j)]
    refine Glaze.Runs.map (row_runs t h1 w) ?_
    rintro ⟨t', w'⟩ q - ⟨a1, a2⟩
    step with push_row w' v (by omega) as ⟨v', hv⟩
    refine ⟨_, rfl, a1, by rw [hv, h2, List.flatten_append, a2]; simp, ?_⟩
    have := congrArg List.length hv
    simp at this ⊢; omega
  · rintro it it' ⟨t, w, v⟩ xs j e lx ⟨h1, h2, h3⟩
    simp only [relation.signed.matrix_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h2⟩

abbrev Sizes := zeroize.Zeroizing (Std.Array I32 391#usize)
theorem at_sizes (w : Std.Array I32 391#usize) (i : Usize) (h : i.val < 391) : Array.index_usize w i ⦃ x => x = w.val[i.val]! ⦄ := by
  step as ⟨x, hx⟩
  rw [hx, getElem!_pos w.val _ (by simpa using h)]
theorem count_spec (w : zeroize.Zeroizing Row) (n : Usize) (hn : n.val = 190) (z : Sizes) (hz : ∀ i < 391, (z.val.val[i]!.val : ℤ) = 0) :
    relation.signed.hidden_matrix_loop0_loop0 ⟨0#usize, n⟩ w z ⦃ r => ∀ i < 391, (r.val.val[i]!.val : ℤ) = sizeOf w.val.val[i]!.val ⦄ := by
  unfold relation.signed.hidden_matrix_loop0_loop0
  have ls := sizes_len
  refine index_loop _ (fun k (r : Sizes) => ∀ i < 391, (r.val.val[i]!.val : ℤ) = ((sizes.take k).countP (· ≤ w.val.val[i]!.val / 2) : ℕ)) _ _ _ _ (by simp)
    (fun i hi => hz i hi) ?_ ?_
  · intro j it it' r hj e q
    simp only [relation.signed.hidden_matrix_loop0_loop0.body, e, bind_tc_ok, tested, relation.signed.hidden_matrix_loop0_loop0_loop0]
    refine spec_bind (index_loop _ (fun k (x : Sizes) => ∀ i < 391, (x.val.val[i]!.val : ℤ) =
        ((sizes.take (if i < k then j.val + 1 else j.val)).countP (· ≤ w.val.val[i]!.val / 2) : ℕ))
      (fun x => ∀ i < 391, (x.val.val[i]!.val : ℤ) = ((sizes.take (j.val + 1)).countP (· ≤ w.val.val[i]!.val / 2) : ℕ)) _ _ _ (by simp) (fun i hi => q i hi) ?_ ?_)
      fun y hy => (spec_ok _).2 ⟨y, rfl, hy⟩
    · intro i it it' x hi e same
      have hi : i.val < 391 := hi
      simp only [relation.signed.hidden_matrix_loop0_loop0_loop0.body, e, bind_tc_ok, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
      step with at_sizes x.val i hi as ⟨u, hu⟩
      step with at_row w.val i hi as ⟨v, hv⟩
      step as ⟨v2, h2⟩
      step with size_at j (by omega) as ⟨t, ht⟩
      step as ⟨x', hx'⟩
      have uv := same i.val hi
      rw [if_neg (lt_irrefl _), ← hu] at uv
      have ub : (sizes.take j.val).countP (· ≤ w.val.val[i.val]!.val / 2) ≤ j.val := List.countP_le_length.trans (by simp)
      have tb : t.val < 2 ^ 31 := ht ▸ sizes_small _ (List.getElem_mem _)
      have v2v : v2.val = w.val.val[i.val]!.val / 2 := by rw [h2, Nat.shiftRight_eq_div_pow, hv]
      have vb : v2.val < 2 ^ 31 := by have : v.val < 2 ^ 32 := v.hBounds; rw [v2v, ← hv]; omega
      have hc (y : U32) (h : y.val < 2 ^ 31) : (UScalar.hcast .I32 y).val = y.val := by
        rw [UScalar.hcast_val_eq]; exact GlazeJoined.Prover.bmod_id' (n := 31) (by omega)
      have cv : (IScalar.cast_fromBool .I32 (UScalar.hcast .I32 v2 >= UScalar.hcast .I32 t)).val = if t.val ≤ v2.val then 1 else 0 := by
        have : (UScalar.hcast .I32 v2 >= UScalar.hcast .I32 t) ↔ t.val ≤ v2.val := by
          rw [ge_iff_le, IScalar.le_equiv, hc _ vb, hc _ tb]; exact Nat.cast_le
        by_cases q : t.val ≤ v2.val <;> simp only [this, q, decide_true, decide_false] <;> rfl
      refine ⟨_, rfl, fun k hk => ?_⟩
      dsimp only
      rw [hx', Array.set_val_eq, List.getElem!_eq_getElem?_getD]
      by_cases c : k = i.val
      · rw [c, List.getElem?_set_self (by simpa using hi), Option.getD_some, GlazeJoined.Prover.add32 _ _ (by rw [cv, uv, abs_lt]; split <;> omega), uv, cv,
          if_pos (Nat.lt_succ_self _), List.take_succ_eq_append_getElem (by omega), List.countP_append, ← ht, ← v2v]
        split <;> rename_i q <;> simp [q]
      · rw [List.getElem?_set_ne (Ne.symm c), ← List.getElem!_eq_getElem?_getD, same k hk]
        congr 3
        split <;> split <;> omega
    · intro it it' x e q
      simp only [relation.signed.hidden_matrix_loop0_loop0_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, fun i hi => by have := q i hi; rwa [if_pos (show i < (391#usize).val from hi)] at this⟩
  · intro it it' r e q
    simp only [relation.signed.hidden_matrix_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨r, rfl, by rw [hn] at q; exact q⟩
theorem write_row (w : zeroize.Zeroizing Row) (z : Sizes) (hz : ∀ i < 391, (z.val.val[i]!.val : ℤ) = sizeOf w.val.val[i]!.val) (g : Slice I16) (j : Usize)
    (hj : j.val < 59) (hg : g.val.length = 59 * 391) : relation.signed.hidden_matrix_loop0_loop1 ⟨0#usize, 391#usize⟩ g w z j ⦃ r => r.val.length = 59 * 391 ∧
      ints (r.val.take (391 * j.val + 391)) = ints (g.val.take (391 * j.val)) ++ (List.range 391).map fun i => valueOf w.val.val[i]!.val ⦄ := by
  have big := @usize_big
  unfold relation.signed.hidden_matrix_loop0_loop1
  refine index_loop _ (fun k (r : Slice I16) => r.val.length = 59 * 391 ∧
    ints (r.val.take (391 * j.val + k)) = ints (g.val.take (391 * j.val)) ++ (List.range k).map fun i => valueOf w.val.val[i]!.val) _ _ _ _ (by simp)
    ⟨hg, by simp⟩ ?_ ?_
  · rintro i it it' r hi e ⟨h1, h2⟩
    have hi : i.val < 391 := hi
    simp only [relation.signed.hidden_matrix_loop0_loop1.body, e, bind_tc_ok, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, tested]
    step with at_sizes z.val i hi as ⟨u, hu⟩
    step with at_row w.val i hi as ⟨v, hv⟩
    have le := sizeOf_le v.val
    have uv : u.val = sizeOf v.val := by rw [hu, hv, hz _ hi]
    step with signed_spec (IScalar.hcast .U32 u) v (by rw [IScalar.hcast_val_eq, uv]; simp; omega) as ⟨y, hy⟩
    step as ⟨p, hp⟩
    step as ⟨q, hq⟩
    step as ⟨r', hr'⟩
    have qv : q.val = 391 * j.val + i.val := by omega
    refine ⟨_, rfl, by simp [hr', h1], ?_⟩
    rw [hr', Slice.set_val_eq, List.range_succ, List.map_append, ← List.append_assoc, ← h2, ← Nat.add_assoc, ← qv,
      List.take_succ_eq_append_getElem (by simp; omega), List.take_set_of_le le_rfl, List.getElem_set_self, List.map_singleton, ← hv, ← hy]
    simp [ints]
  · rintro it it' r e q
    simp only [relation.signed.hidden_matrix_loop0_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, q⟩
theorem hidden_runs {f} (s : mldsa.keccak.Stream) (hs : Gives s f 0) (g : Slice I16) (hg : g.length = 59 * 391) :
    Runs (relation.signed.hidden_matrix s g) (matrix f) fun r G => ints r.2.val = G := by
  unfold relation.signed.hidden_matrix relation.signed.hidden_matrix_loop0 matrix many
  have rows := rows_val
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  rw [← rows]
  refine runs_map (Glaze.Runs.draws_loop _ _ (fun xs j (x : mldsa.keccak.Stream × Slice I16 × zeroize.Zeroizing Row × Sizes) => Gives x.1 _ j ∧
    x.2.1.val.length = 59 * 391 ∧ ints (x.2.1.val.take (391 * xs.length)) = xs.flatten) (fun (r : mldsa.keccak.Stream × Slice I16) y => ints r.2.val = y.1.flatten)
    relation.values.ROWS (s, g, _, _) 0 ⟨hs, hg, rfl⟩ ?_ ?_)
  · rintro k it it' ⟨t, v, w, z⟩ xs j hk e lx ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    simp only [relation.signed.hidden_matrix_loop0.body, e, bind_tc_ok, tested, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, Array.to_slice_mut]
    rw [← Option.map_id' (x := matrixRow _ j)]
    refine Glaze.Runs.map (row_runs t h1 w.val) ?_
    rintro ⟨t', w'⟩ q - ⟨a1, a2⟩
    step as ⟨u, lu, hu⟩
    have len : (Array.to_slice glaze_joined.short.SIZES).len.val = 191 := by simp
    step as ⟨n, hn⟩
    step with count_spec ⟨w'⟩ n (by omega) ⟨z.val.from_slice u⟩ (fun i hi => by
      dsimp only
      rw [Array.from_slice_val _ _ (by simpa using lu), hu, getElem!_pos (List.replicate _ _) _ (by rw [List.length_replicate]; simpa using hi), List.getElem_replicate]; rfl) as ⟨z', hz⟩
    step with write_row ⟨w'⟩ z' hz v k (by omega) h2 as ⟨v', l', hv⟩
    refine ⟨_, rfl, a1, l', ?_⟩
    dsimp only at hv a2 ⊢
    rw [List.length_append, List.length_singleton, lx, Nat.mul_succ, hv, ← lx, h3, List.flatten_append, a2]; simp
  · rintro it it' ⟨t, v, w, z⟩ xs j e lx ⟨h1, h2, h3⟩
    simp only [relation.signed.hidden_matrix_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [← h3, List.take_of_length_le (by dsimp only at h2 ⊢; omega)]⟩

end Refine.GlazeSamples.Score.Sig
