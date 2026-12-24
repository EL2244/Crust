import Refine.RangeKeys.Statement
import Refine.RangeKeys.Proof.Wire
import Refine.Mldsa.Proof.Keccak
/-! # The stream of values is cSHAKE256 -/
noncomputable section
namespace Refine.RangeKeys
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust Spec Classical

/-- The first n candidates below q among the first m. -/
def taken (c : ℕ → ℕ) (n m : ℕ) : List ℕ := (List.range (min n (Nat.count (c · < q) m))).map fun k => c (Nat.nth (c · < q) k)
theorem taken_length (c : ℕ → ℕ) (n m : ℕ) : (taken c n m).length = min n (Nat.count (c · < q) m) := by simp [taken]
theorem taken_succ (c : ℕ → ℕ) (n m : ℕ) :
    taken c n (m + 1) = if c m < q ∧ (taken c n m).length < n then taken c n m ++ [c m] else taken c n m := by
  rw [taken_length]
  unfold taken
  rw [Nat.count_succ]
  by_cases h : c m < q
  · by_cases h' : Nat.count (c · < q) m < n
    · rw [if_pos h, if_pos ⟨h, by omega⟩, min_eq_right h', min_eq_right h'.le, List.range_succ, List.map_append, List.map_singleton,
        Nat.nth_count (p := (c · < q)) h]
    · rw [if_pos h, if_neg (by omega), min_eq_left (by omega), min_eq_left (by omega)]
  · rw [if_neg h, if_neg fun c => h c.1, add_zero]

theorem three_bytes (a b c : U8) (x : U32) (i7 i14 : U32) (h7 : i7.val = b.val <<< 8 % U32.size)
    (h14 : i14.val = (c.val &&& 127) <<< 16 % U32.size) (hx : x.val = (a.val ||| i7.val) ||| i14.val) :
    x.val = a.val + 256 * b.val + 65536 * (c.val % 128) := by
  have ha : a.val < 2 ^ 8 := by scalar_tac
  have hb : b.val < 2 ^ 8 := by scalar_tac
  have hs : U32.size = 2 ^ 32 := by simp [U32.size, U32.numBits]
  rw [show (127 : ℕ) = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at h14
  rw [hs, Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega)] at h7 h14
  rw [hx, h7, h14, Nat.or_comm a.val, ← Nat.shiftLeft_add_eq_or_of_lt ha, Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt
    (by rw [Nat.shiftLeft_eq]; omega), Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  omega

theorem block_spec (c : ℕ → ℕ) (n : Usize) (m : ℕ) (v : alloc.vec.Vec U32) (block : Std.Array U8 408#usize)
    (hv : nats v.val = taken c n.val m) (hc : ∀ j < 136, c (m + j) = (block.val[3 * j]!).val + 256 * (block.val[3 * j + 1]!).val +
      65536 * ((block.val[3 * j + 2]!).val % 128)) :
    range_keys_hash.hash.g_values_loop0_loop0 ⟨0#usize, 136#usize⟩ n v block ⦃ r => nats r.val = taken c n.val (m + 136) ⦄ := by
  have hQ : mldsa.ring.Q.val = q := by unfold mldsa.ring.Q; rfl
  have lb : block.val.length = 408 := block.property
  unfold range_keys_hash.hash.g_values_loop0_loop0
  refine index_loop _ (fun j (r : alloc.vec.Vec U32) => nats r.val = taken c n.val (m + j)) _ _ _ _ (by simp) hv ?_ ?_
  · intro j it it' r hj e hr
    have hj' : j.val < 136 := hj
    have lr : r.val.length = (taken c n.val (m + j.val)).length := by rw [← hr, nats_length]
    unfold range_keys_hash.hash.g_values_loop0_loop0.body
    simp only [e, bind_tc_ok]
    step*
    all_goals
      have hx : x.val = c (m + j.val) := by
        rw [hc _ hj', three_bytes i1 i5 i11 x i7 i14 (by rw [i7_post, i6_post]; simp)
          (by rw [i14_post, i13_post, i12_post]; simp) (by rw [x_post, UScalar.val_or, i8_post, i2_post]; simp),
          i1_post, i5_post, i11_post, getElem!_pos _ _ (by omega), getElem!_pos _ _ (by omega), getElem!_pos _ _ (by omega)]
        simp only [i_post, i4_post, i3_post, i10_post, i9_post]
      have hb : b = true ↔ c (m + j.val) < q := by rw [b_post, decide_eq_true_iff, ← hx, ← hQ]; rfl
      refine ⟨_, rfl, ?_⟩
      rw [← Nat.add_assoc, taken_succ, ← lr]
    · rw [if_pos ⟨hb.1 ‹_›, by scalar_tac⟩, values1_post, ← hr, ← hx]; simp [nats]
    · rw [if_neg fun h => by scalar_tac, hr]
    · rw [if_neg fun h => ‹¬ b = true› (hb.2 h.1), hr]
  · intro it it' r e h
    unfold range_keys_hash.hash.g_values_loop0_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem read_get (f : ℕ → Fin 256) (a n : ℕ) {i : ℕ} (h : i < n) : (Refine.Mldsa.read f a n)[i]! = f (a + i) := by
  simp [Refine.Mldsa.read, h]
/-- The stream stands at candidate m, and k more blocks reach candidate N. -/
def Reading (f : ℕ → Fin 256) (head n N : ℕ) (x : mldsa.keccak.Stream × alloc.vec.Vec U32 × Std.Array U8 408#usize) (k : ℕ) : Prop :=
  ∃ m, Refine.Mldsa.Gives x.1 f (head + 3 * m) ∧ nats x.2.1.val = taken (candidate f head) n m ∧ N ≤ m + 136 * k
theorem candidates_spec (f : ℕ → Fin 256) (head : ℕ) (n : Usize) (h : {j | candidate f head j < q}.Infinite) (s : mldsa.keccak.Stream)
    (v : alloc.vec.Vec U32) (block : Std.Array U8 408#usize) (hs : Refine.Mldsa.Gives s f head) (hv : v.val = []) :
    range_keys_hash.hash.g_values_loop0 n s v block ⦃ r _ =>
      nats r.val = (List.range n.val).map fun k => candidate f head (Nat.nth (candidate f head · < q) k) ⦄ := by
  have hN := Nat.count_nth_of_infinite (p := (candidate f head · < q)) h n.val
  generalize Nat.nth (candidate f head · < q) n.val = N at hN
  unfold range_keys_hash.hash.g_values_loop0
  refine loop.spec_decr_nat (fun x => sInf {k | Reading f head n.val N x k}) (fun x => ∃ k, Reading f head n.val N x k) _ _ _ ?_
    ⟨N, 0, hs, by simp [hv, taken, nats], by omega⟩
  rintro ⟨s, v, block⟩ hx
  obtain ⟨m, h1, h2, h3⟩ := Nat.sInf_mem (s := {k | Reading f head n.val N (s, v, block) k}) hx
  have lv : v.val.length = min n.val (Nat.count (candidate f head · < q) m) := by rw [← taken_length, ← h2, nats_length]
  unfold range_keys_hash.hash.g_values_loop0.body
  dsimp only at h1 h2 ⊢
  split
  swap
  · refine (spec_ok _).2 ?_
    show nats v.val = _
    rw [h2, taken, min_eq_left (by scalar_tac)]
  have hm : m < N := by
    by_contra c
    have := Nat.count_monotone (candidate f head · < q) (not_lt.1 c)
    scalar_tac
  step as ⟨t, back, ht, hb⟩
  step with Refine.Mldsa.squeeze_spec s t h1 as ⟨s', y, y1, y2, y3⟩
  have lt : t.val.length = 408 := by rw [ht]; exact block.property
  have ey : (back y).val = y.val := by rw [hb]; exact Array.from_slice_val _ _ (y1.trans lt)
  have at' (i : ℕ) (hi : i < 408) : ((back y).val[i]!).val = (f (head + 3 * m + i)).val := by
    rw [ey, ← read_get f _ _ (lt ▸ hi), ← y2, bytes_get]; rfl
  step with block_spec (candidate f head) n m v (back y) h2 (fun j hj => by
    rw [at' _ (by omega), at' _ (by omega), at' _ (by omega), candidate]
    simp only [Nat.mul_add, Nat.add_assoc]) as ⟨v', hv'⟩
  have hk (k : ℕ) (hk : N ≤ m + 136 * (k + 1)) : Reading f head n.val N (s', v', back y) k :=
    ⟨m + 136, by rw [lt] at y3; rwa [Nat.mul_add, ← Nat.add_assoc], hv', by omega⟩
  generalize sInf {k | Reading f head n.val N (s, v, block) k} = k at h3 ⊢
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  exact ⟨⟨k, hk k h3⟩, Nat.lt_succ_of_le (Nat.sInf_le (hk k h3))⟩

theorem hashes : Hashes := by
  intro _ l x head n h1 h2 f fits h
  unfold range_keys_hash.hash.g_values
  step with Refine.Mldsa.labelled_spec l h1 h2 as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨s, hs⟩
  rw [Refine.Mldsa.labelled_eq _ _ (by simpa [bytes] using h1)] at hs
  step as ⟨z, hz⟩
  simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok, uncurry_apply_pair]
  step with Refine.Mldsa.squeeze_spec s z.slice hs as ⟨s', y, y1, y2, y3⟩
  have lz : z.slice.val.length = head.val := by show z.val.length = _; simp [hz]
  rw [lz, Nat.zero_add] at y3
  step with candidates_spec f head.val n h s' (alloc.vec.Vec.with_capacity U32 n) (Array.repeat 408#usize 0#u8) y3 rfl as ⟨v, k, hv⟩
  apply spec_bind (Refine.Nilas.array_zeroize_spec _ (h := ⟨fun _ => .ret trivial⟩) k)
  intro _ _
  refine (spec_ok _).2 ⟨?_, fun w hw => ?_, ?_⟩
  · show bytes y.val = _
    rw [y2, lz]; simp [Refine.Mldsa.read, Refine.Nilas.first, f]
  · have : w.val ∈ nats v.val := List.mem_map_of_mem hw
    rw [hv] at this
    obtain ⟨k, -, e⟩ := List.mem_map.1 this
    exact e ▸ Nat.nth_mem_of_infinite h k
  · rw [fq_eq_points, hv, points, List.map_map]; rfl

end Refine.RangeKeys
