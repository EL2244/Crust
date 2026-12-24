import Refine.FrazilRobust.Statement.Audit
import Refine.FrazilRobust.Proof.Commit
import Refine.FrazilRobust.Proof.Letter
import Refine.SeedEngine.Proof.Terms.Pieces
import Refine.SeedEngine.Proof.Wide
/-! # The audited set, and elements of K -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Values
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group)
open frazil.sources (Want)
open frazil_robust.commit (At)
open Common (Bytes Vec)
open Refine.Mldsa (Gives)
open Rust.Scalar Refine.SeedEngine.Proof Refine.Frazil.Proof.Commit
open Refine.SeedEngine.Proof.Roots (sget vget vmut set_same set_other)
open Refine.SeedEngine.Proof.Gr (nats_at aget each_loop mask_spec)
open seed_engine (Abort)
open frazil_robust.letter (Reader)
open Refine.SeedEngine.Batch.Proof.Codes (unpack_some unpack_pack unpackQ_some unpackQ_pack unpackBits_some chunks chunk_length kBytes_kOf)

theorem set_bytes_spec (count : Usize) : audit.set_bytes count ⦃ r => r.val = (count.val + 7) / 8 ⦄ :=
  spec_mono (core.num.Usize.div_ceil_spec count 8#usize (by simp)) fun _ h => h
theorem most_val : audit.MOST.val = 8 := by simp [audit.MOST]

theorem take_set_spec (W : Words64) (count : Usize) (hc : count.val ≤ 128) (b : Slice U8) :
    audit.take_set count b ⦃ r => Matches (nats ·.val = ·) r (orElse .Malformed (setIn count.val (bytes b.val))) ⦄ := by
  have big := usize_big
  unfold audit.take_set setIn
  refine spec_bind (take_bits_spec W b count (by omega)) fun r hr => ?_
  obtain ⟨rfl, e⟩ | ⟨v, n, rfl, e, lv, hv⟩ := Take.cases hr <;> rw [e]
  · simp [Matches, orElse]
  rw [branch_ok, bind_tc_ok]
  refine spec_bind (Pₘ := fun o : alloc.vec.Vec Usize => nats o.val = (List.range count.val).filter n.testBit) ?_ fun o ho => ?_
  · unfold audit.take_set_loop
    refine index_loop _ (fun k (o : alloc.vec.Vec Usize) => nats o.val = (List.range k).filter n.testBit) _ _ _ _ (by simp) rfl ?_ ?_
    · intro i it it' o hi nx ho
      have lo : o.val.length ≤ i.val := by rw [← nats_length, ho]; exact (List.length_filter_le ..).trans (by simp)
      simp only [audit.take_set_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
      step as ⟨j, hj⟩
      rw [Roots.vget' v j (by omega), bind_tc_ok]
      step as ⟨k, hk⟩
      step as ⟨y, hy, _⟩
      have bit : (y &&& 1#u64).val = (n.testBit i.val).toNat := by
        rw [UScalar.val_and, hy, ← hv, ← bit, bit_eq, hj, hk]; exact Gr.bit_val ..
      simp only [lift, bind_tc_ok, List.range_succ, List.filter_append, List.filter_singleton, ← ho, UScalar.eq_equiv, bit]
      cases n.testBit i.val
      · simp
      · rw [if_pos (by rfl)]
        step as ⟨w, hw⟩
        exact ⟨_, rfl, by rw [hw, nats_append]; rfl⟩
    · intro it it' o nx ho
      simp only [audit.take_set_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, ho⟩
  have l : o.val.length = ((List.range count.val).filter n.testBit).length := by rw [← ho, nats_length]
  have := most_val
  dsimp only
  split <;> rename_i c
  · exact (spec_ok _).2 (Take.accept (by rw [Option.map_some, Option.filter_some, if_pos (by simp only [← l]; scalar_tac)]) ho)
  · exact (spec_ok _).2 (Take.refuse (by rw [Option.map_some, Option.filter_some, if_neg (by simp only [← l]; scalar_tac)]))

theorem elements_spec (b : Slice U8) : audit.elements b ⦃ r => elsK r.val = elementsIn (bytes b.val) ⦄ := by
  have := b.property
  unfold audit.elements audit.elements_loop
  step as ⟨n⟩
  step as ⟨m, hm⟩
  have hm : m.val = b.val.length / 32 := by simpa using hm
  refine index_loop _ (fun k (o : alloc.vec.Vec seed_engine.k.K) => elsK o.val =
    (List.range k).map fun i => kOf (((bytes b.val).drop (32 * i)).take 32)) _ _ _ _ (by simp) rfl ?_ ?_
  · intro i it it' o hi nx ho
    have lo : o.val.length = i.val := by simpa [elsK] using congrArg List.length ho
    simp only [audit.elements_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨s, hs, ls⟩
    refine spec_bind (decodeK_spec s (by simp only [Slice.length] at ls; omega)) fun k hk => ?_
    step as ⟨w, hw⟩
    refine ⟨_, rfl, ?_⟩
    rw [hw, elsK, List.map_append, ← elsK, ho, List.range_succ, List.map_append, List.map_singleton, List.map_singleton, hk, hs, List.slice,
      bytes_take, bytes_drop, e1, show i3.val - 32 * i.val = 32 by omega, List.take_take, min_self]
  · intro it it' o nx ho
    simp only [audit.elements_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rw [ho, hm, elementsIn, bytes_length]⟩
theorem elementsIn_length (b : Bytes) : (elementsIn b).length = b.length / 32 := by simp [elementsIn]
theorem elements_flat (l : List K) : elementsIn (l.flatMap kBytes) = l := by
  refine List.ext_getElem (by rw [elementsIn_length, (chunkK l).1]; omega) fun i _ h => ?_
  simp only [elementsIn, List.getElem_map, List.getElem_range, (chunkK l).2 i h, Batch.Proof.Terms.kOf_kBytes]
theorem flat_elements {b : Bytes} {n : ℕ} (h : b.length = 32 * n) : (elementsIn b).flatMap kBytes = b := by
  rw [elementsIn, h, Nat.mul_div_cancel_left _ (by norm_num), List.flatMap_map]
  exact (List.flatMap_congr fun i hi => kBytes_kOf (chunk_length h (List.mem_range.1 hi))).trans (chunks 32 n b h)

theorem has_spec (K : Slice Usize) (y : Usize) : audit.has K y ⦃ r => (r = true ↔ y ∈ K.val) ⦄ := by
  unfold audit.has audit.has_loop
  refine index_loop _ (fun k (r : Bool) => r = true ↔ y ∈ K.val.take k) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' r hi nx hr
    have hi : i.val < K.val.length := by simpa using hi
    simp only [audit.has_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨x, hx⟩
    exact ⟨_, rfl, by
      rw [List.take_add_one, List.getElem?_eq_getElem hi, ← hx, List.mem_append, Bool.or_eq_true, hr, decide_eq_true_eq, Option.toList_some,
        List.mem_singleton, eq_comm]⟩
  · intro it it' r nx hr
    simp only [audit.has_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hr⟩

theorem put_set_spec (count : Usize) (K : Slice Usize) (h : ∀ y ∈ K.val, y.val < count.val) :
    audit.put_set count K ⦃ r => bytes r.val = setBytes count.val (nats K.val) ⦄ := by
  unfold audit.put_set audit.put_set_loop
  refine spec_bind (set_bytes_spec count) fun n hn => spec_bind (Draw.fromElem_spec _ _ rfl _) fun v hv => ?_
  refine index_loop _ (fun k (o : alloc.vec.Vec U8) => o.val.length = n.val ∧
    ∀ i < n.val, ∀ c < 8, (o.val[i]!).val.testBit c = decide (8 * i + c ∈ (nats K.val).take k)) _ _ _ _ (by simp)
    ⟨by simp [hv], fun i hi c _ => by simp [hv, hi]⟩ ?_ ?_
  · rintro g it it' o hg nx ⟨h1, h2⟩
    have hg : g.val < K.val.length := by simpa using hg
    have lt := h K.val[g.val]! (by rw [getElem!_pos K.val _ hg]; exact List.getElem_mem _)
    simp only [audit.put_set_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, sget K g hg, take_next (show g.val < (nats K.val).length by simpa using hg),
      nats_at]
    generalize K.val[g.val]! = y at *
    step as ⟨a, ha⟩
    step as ⟨m, hm, _⟩
    step as ⟨j, hj⟩
    have em : m.val = 2 ^ (y.val % 8) := by
      rw [hm, ha, Nat.shiftLeft_eq, U8.size, U8.numBits]
      simpa using Nat.mod_eq_of_lt (Nat.pow_lt_pow_right one_lt_two (show y.val % 8 < 8 by omega))
    rw [Roots.vmut' o j (by omega)]
    simp only [lift, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, by simpa using h1, fun i hi c hc => ?_⟩
    simp only [alloc.vec.Vec.set_val_eq, List.mem_append, List.mem_singleton, Bool.decide_or]
    by_cases e : j.val = i
    · subst e
      rw [set_same (by omega), UScalar.val_or, Nat.testBit_or, h2 _ hi c hc, em, Nat.testBit_two_pow]
      congr 1; exact decide_eq_decide.2 (by omega)
    · rw [set_other _ e, h2 i hi c hc, decide_eq_false (show ¬ 8 * i + c = y.val by omega), Bool.or_false]
  · rintro it it' o nx ⟨h1, h2⟩
    simp only [audit.put_set_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, List.ext_getElem (by simp [setBytes, h1, hn]) fun i l1 l2 => Fin.ext ?_⟩
    have hi : i < n.val := by simpa [h1] using l1
    simp only [bytes, setBytes, le, List.getElem_map, List.getElem_range, byte_val, Fin.ofNat]
    rw [← getElem!_pos]
    show _ = _ / (2 ^ 8) ^ i % 2 ^ 8
    refine Nat.eq_of_testBit_eq fun c => ?_
    rw [← pow_mul, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Frazil.Proof.testBit_sum]
    by_cases hc : c < 8
    · rw [h2 i hi c hc, List.take_of_length_le (by simp)]; simp [hc, Nat.add_comm]
    · rw [Nat.testBit_lt_two_pow ((o.val[i]!).hBounds.trans_le (Nat.pow_le_pow_right two_pos (not_lt.1 hc)))]; simp [hc]

theorem set_again {count : ℕ} {K : List ℕ} (hs : K.Pairwise (· < ·)) (h8 : K.length ≤ 8) (h : ∀ y ∈ K, y < count) :
    setIn count (setBytes count K) = some K := by
  have lt : ∑ a ∈ K.toFinset, 2 ^ a < 2 ^ count := Nat.geomSum_lt le_rfl fun k hk => h k (List.mem_toFinset.1 hk)
  have e : number (setBytes count K) = ∑ a ∈ K.toFinset, 2 ^ a := by
    rw [setBytes, number_le, Nat.mod_eq_of_lt]
    rw [show 256 = 2 ^ 8 from rfl, ← pow_mul]
    exact lt.trans_le (Nat.pow_le_pow_right two_pos (by omega))
  have f : (List.range count).filter (∑ a ∈ K.toFinset, 2 ^ a).testBit = K :=
    List.Pairwise.eq_of_mem_iff (List.pairwise_lt_range.filter _) hs fun a => by
      simpa [Frazil.Proof.testBit_sum] using h a
  rw [setIn, unpackBits, if_pos ⟨by simp [setBytes], e ▸ lt⟩, e, Option.map_some, f, Option.filter_some, if_pos (by simpa using h8)]

theorem sets : Sets := fun W => ⟨most_val, fun count hc => ⟨set_bytes_spec count, fun b => ⟨take_set_spec W count hc b, elements_spec b⟩,
  fun K => ⟨has_spec K, put_set_spec count K⟩, fun _ => set_again⟩⟩

/-- A reader with these bytes left takes len of them, or refuses. -/
theorem take_rest (r : Reader) (b : Slice U8) (len : Usize) {rest : Bytes} (h : r.val ≤ b.val.length ∧ (bytes b.val).drop r.val = rest) :
    (rest.length < len.val ∧ Reader.take r b len = ok (.Err .Malformed, r)) ∨ ∃ y r', Reader.take r b len = ok (.Ok y, r') ∧ len.val ≤ rest.length ∧
      bytes y.val = rest.take len.val ∧ r'.val ≤ b.val.length ∧ (bytes b.val).drop r'.val = rest.drop len.val := by
  obtain ⟨h, rfl⟩ := h
  rw [List.length_drop, bytes_length]
  by_cases c : r.val + len.val ≤ b.val.length
  · obtain ⟨y, r', e, hy, hr⟩ := take_ok r b len c
    exact .inr ⟨y, r', e, by omega, by rw [hy, bytes_take, bytes_drop], by omega, by rw [hr, List.drop_drop]⟩
  · exact .inl ⟨by omega, take_err r b len (by omega)⟩
theorem cut {α : Type} {a r b : List α} {n : ℕ} (h : a.length = n) (e : a ++ r = b) : n ≤ b.length ∧ b.take n = a ∧ b.drop n = r :=
  e ▸ ⟨by rw [List.length_append]; omega, List.take_left' h, List.drop_left' h⟩

end Refine.FrazilRobust.Proof.Values
