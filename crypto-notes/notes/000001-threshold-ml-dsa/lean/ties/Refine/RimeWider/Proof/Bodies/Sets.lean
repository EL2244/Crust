import Refine.RimeWider.Proof.Bodies.Base
/-! # The draw of a family of sets -/
noncomputable section
namespace Refine.RimeWider.Body
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Fips204 Rust rime_wider_hash
open Refine.Mldsa (Took cshakeHead labelled_spec with_spec finish_spec squeeze_spec digest64_spec labelled_eq)
open AllLive.Tie (first blocks)
open Rime (ascii)
open Finset (Ico)
open AllLive.Tie (Stream)

/-! ## The parties that a stretch of bytes names -/
section
variable (x : Stream) (N a : ℕ)
theorem named_self : named x N a a = ∅ := by simp [named]
theorem named_succ {b : ℕ} (h : a ≤ b) : named x N a (b + 1) =
    if (x b).val < 256 - 256 % N then insert ((x b).val % N + 1) (named x N a b) else named x N a b := by
  unfold named
  rw [← Finset.insert_Ico_right_eq_Ico_add_one h, Finset.filter_insert]
  split_ifs
  · rw [Finset.image_insert]
  · rfl
theorem named_mono {b c : ℕ} (h : b ≤ c) : named x N a b ⊆ named x N a c :=
  Finset.image_subset_image (Finset.filter_subset_filter _ (Finset.Ico_subset_Ico_right h))
theorem named_mem {b i : ℕ} (h : i ∈ named x N a b) : 1 ≤ i := by
  obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 h; omega
end
/-- The bits of the integer of a set whose members count from 1. -/
theorem testBit_bitset {S : Parties} (h : ∀ i ∈ S, 1 ≤ i) (k : ℕ) : (bitset S).testBit k = decide (k + 1 ∈ S) := by
  have e : bitset S = ∑ j ∈ S.image (· - 1), 2 ^ j := by
    rw [bitset, Finset.sum_image fun i hi j hj e => by have := h i hi; have := h j hj; omega]
  have m : k ∈ S.image (· - 1) ↔ k + 1 ∈ S := by
    simp only [Finset.mem_image]
    exact ⟨fun ⟨i, hi, e⟩ => by have := h i hi; rwa [show k + 1 = i by omega], fun hk => ⟨k + 1, hk, by omega⟩⟩
  rw [e, Bool.eq_iff_iff, decide_eq_true_iff, ← m]
  have := Finset.toFinset_bitIndices_sum_two_pow (S.image (· - 1))
  rw [← this, List.mem_toFinset, this]
  exact Nat.mem_bitIndices.symm
theorem bitset_insert {S : Parties} (h : ∀ i ∈ S, 1 ≤ i) (k : ℕ) : bitset (insert (k + 1) S) = bitset S ||| 2 ^ k := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [Nat.testBit_or, testBit_bitset h, testBit_bitset (fun i hi => (Finset.mem_insert.1 hi).elim (by omega) (h i)),
    Nat.testBit_two_pow]
  by_cases c : k = j <;> simp [c, eq_comm]
theorem and_two_pow_eq_zero {S : Parties} (h : ∀ i ∈ S, 1 ≤ i) (k : ℕ) : bitset S &&& 2 ^ k = 0 ↔ k + 1 ∉ S := by
  rw [Nat.and_two_pow, testBit_bitset h]
  by_cases c : k + 1 ∈ S <;> simp [c]

/-- One set: the loop reads on until it has g parties, and so ends at the first place e where the stretch names g parties. -/
theorem one_set (n : U16) (g : Usize) (top : U32) (hn : 1 ≤ n.val ∧ n.val ≤ 64) (ht : top.val = 256 - 256 % n.val) (x : Stream)
    (a e : ℕ) (s : mldsa.keccak.Stream) (hs : Mldsa.Gives s x a) (ha : a ≤ e) (he : (named x n.val a e).card = g.val)
    (least : ∀ b, a ≤ b → g.val ≤ (named x n.val a b).card → e ≤ b) :
    labels.sets_loop0_loop0 n s g top 0#u64 0#usize ⦃ t held => Mldsa.Gives t x e ∧ held.val = bitset (named x n.val a e) ⦄ := by
  unfold labels.sets_loop0_loop0
  have main : ∀ d b (t : mldsa.keccak.Stream) (held : U64) (count : Usize), e - b = d → a ≤ b → b ≤ e → Mldsa.Gives t x b →
      held.val = bitset (named x n.val a b) → count.val = (named x n.val a b).card →
      loop (fun (z : mldsa.keccak.Stream × U64 × Usize) => labels.sets_loop0_loop0.body n g top z.1 z.2.1 z.2.2) (t, held, count)
        ⦃ t held => Mldsa.Gives t x e ∧ held.val = bitset (named x n.val a e) ⦄ := by
    intro d
    induction d with
    | zero =>
      intro b t held count h0 h1 h2 h3 h4 h5
      obtain rfl : b = e := by omega
      rw [loop]
      unfold labels.sets_loop0_loop0.body
      dsimp only
      rw [if_neg (by scalar_tac)]
      exact spec_bind (Pₘ := (· = done (t, held))) ((spec_ok _).2 rfl) fun r hr => by subst hr; exact (spec_ok _).2 ⟨h3, h4⟩
    | succ d ih =>
      intro b t held count h0 h1 h2 h3 h4 h5
      have short : count.val < g.val := by
        by_contra c
        have := least b h1 (by omega); omega
      have pos := fun i (hi : i ∈ named x n.val a b) => named_mem x n.val a hi
      have step : labels.sets_loop0_loop0.body n g top t held count ⦃ r => ∃ t' held' count', r = cont (t', held', count') ∧
          Mldsa.Gives t' x (b + 1) ∧ held'.val = bitset (named x n.val a (b + 1)) ∧ count'.val = (named x n.val a (b + 1)).card ⦄ := by
        unfold labels.sets_loop0_loop0.body
        rw [if_pos (by scalar_tac), named_succ x n.val a h1]
        refine spec_bind (Mldsa.byte_spec t h3) ?_
        rintro ⟨y, t'⟩ ⟨y1, y2⟩
        have yv : (x b).val = y.val := by rw [← y1]; rfl
        have wide : (core.convert.num.FromU32U8.from y).val = y.val := by simp
        have nw : (core.convert.num.FromU32U16.from n).val = n.val := by simp
        simp only [lift, bind_tc_ok, uncurry_apply_pair]
        rw [yv]
        split <;> rename_i c
        · have c' : y.val < 256 - 256 % n.val := by rw [← ht, ← wide]; exact c
          rw [if_pos c']
          refine spec_bind (U32.rem_spec _ (by rw [nw]; omega)) fun r hr => ?_
          rw [wide, nw] at hr
          have r64 : r.val < 64 := by have := Nat.mod_lt y.val (show 0 < n.val by omega); omega
          refine spec_bind (UScalar.ShiftLeft_spec _ _ _ (by simpa using r64) rfl) fun one ⟨ho, _⟩ => ?_
          have ho : one.val = 2 ^ r.val := by
            rw [ho, Nat.shiftLeft_eq]
            show 1 * _ % _ = _
            rw [one_mul]
            exact Nat.mod_eq_of_lt (by simp only [UScalar.size, UScalarTy.numBits]; exact Nat.pow_lt_pow_right (by norm_num) r64)
          rw [← hr]
          have zero : (held &&& one) = 0#u64 ↔ r.val + 1 ∉ named x n.val a b := by
            rw [← and_two_pow_eq_zero pos, ← h4, ← ho, ← UScalar.val_and]
            exact ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq h⟩
          split <;> rename_i k
          · have new := zero.1 k
            step as ⟨count', hc⟩
            refine ⟨_, _, _, rfl, y2, ?_, ?_⟩
            · rw [UScalar.val_or, h4, ho, bitset_insert pos]
            · rw [hc, h5, Finset.card_insert_of_notMem new]
          · have old : r.val + 1 ∈ named x n.val a b := not_not.1 fun h => k (zero.2 h)
            rw [Finset.insert_eq_of_mem old]
            exact (spec_ok _).2 ⟨_, _, _, rfl, y2, h4, h5⟩
        · have c' : ¬ y.val < 256 - 256 % n.val := by rw [← ht, ← wide]; exact c
          rw [if_neg c']
          exact (spec_ok _).2 ⟨_, _, _, rfl, y2, h4, h5⟩
      rw [loop]
      refine spec_bind step ?_
      rintro _ ⟨t', held', count', rfl, k1, k2, k3⟩
      exact ih (b + 1) t' held' count' (by omega) (by omega) (by omega) k1 k2 k3
  exact main _ a s _ _ rfl le_rfl ha hs (by rw [named_self]; rfl) (by rw [named_self]; rfl)

/-- Where set j is full, it ends at the first place at which it is. -/
theorem begins_facts (x : Stream) (N g j : ℕ) (h : (named x N (begins x N g j) (begins x N g (j + 1))).card = g) (hg : 0 < g) :
    begins x N g j ≤ begins x N g (j + 1) ∧ ∀ b, g ≤ (named x N (begins x N g j) b).card → begins x N g (j + 1) ≤ b := by
  refine ⟨?_, fun b hb => Nat.sInf_le hb⟩
  by_contra c
  have : named x N (begins x N g j) (begins x N g (j + 1)) = ∅ := by
    unfold named; rw [Finset.Ico_eq_empty_of_le (by omega)]; rfl
  rw [this] at h; simp at h; omega
theorem begins_zero (x : Stream) (N : ℕ) : ∀ j, begins x N 0 j = 0
  | 0 => rfl
  | j + 1 => by rw [begins]; simp

theorem sets_body (head : Slice U8) (n g : U16) (m : Usize) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 64)
    (full : ∀ S ∈ drawSets (Keccak.shake256 (bytes head.val)) n.val g.val m.val, S.card = g.val) :
    labels.sets head n g m ⦃ v => nats v.val = (drawSets (Keccak.shake256 (bytes head.val)) n.val g.val m.val).map bitset ⦄ := by
  unfold labels.sets labels.sets_loop0
  refine spec_bind Mldsa.shake256_spec fun x0 h0 => spec_bind (with_spec _ head h0) fun x1 k1 =>
    spec_bind (finish_spec _ k1) fun s hs => ?_
  rw [Mldsa.shake256_eq, List.nil_append] at hs
  replace hs : Mldsa.Gives s (Keccak.shake256 (bytes head.val)) 0 := hs
  generalize Keccak.shake256 (bytes head.val) = x at hs full ⊢
  have nw : (core.convert.num.FromU32U16.from n).val = n.val := by simp
  have gw : (core.convert.num.FromUsizeU16.from g).val = g.val := by simp
  simp only [lift, bind_tc_ok]
  refine spec_bind (U32.rem_spec _ (by rw [nw]; omega)) fun r hr => ?_
  rw [nw] at hr
  have hr : r.val = 256 % n.val := hr
  have := Nat.mod_le 256 n.val
  step as ⟨top, ht⟩
  refine index_loop _ (fun j (z : mldsa.keccak.Stream × alloc.vec.Vec U64) => Mldsa.Gives z.1 x (begins x n.val g.val j) ∧
    nats z.2.val = (drawSets x n.val g.val j).map bitset) _ _ _ _ (by simp) ⟨hs, rfl⟩ ?_ ?_
  · rintro j it it' ⟨t, out⟩ hj e ⟨a1, a2⟩
    dsimp only at a1 a2
    have card := full _ (List.mem_map.2 ⟨j.val, List.mem_range.2 hj, rfl⟩)
    have facts : begins x n.val g.val j.val ≤ begins x n.val g.val (j.val + 1) ∧ ∀ b, begins x n.val g.val j.val ≤ b →
        g.val ≤ (named x n.val (begins x n.val g.val j.val) b).card → begins x n.val g.val (j.val + 1) ≤ b := by
      rcases Nat.eq_zero_or_pos g.val with z | p
      · rw [z, begins_zero, begins_zero]; exact ⟨le_rfl, fun b _ _ => Nat.zero_le b⟩
      · exact ⟨(begins_facts x _ _ _ card p).1, fun b _ => (begins_facts x _ _ _ card p).2 b⟩
    unfold labels.sets_loop0.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (one_set n _ top ⟨h1, h2⟩ (by omega) x _ _ t a1 facts.1 (gw ▸ card) (gw ▸ facts.2)) ?_
    rintro ⟨t', held⟩ ⟨b1, b2⟩
    have lo : out.val.length = j.val := by simpa [drawSets] using congrArg List.length a2
    simp only [uncurry_apply_pair]
    step as ⟨out', ho⟩
    refine ⟨_, rfl, b1, ?_⟩
    show nats out'.val = _
    rw [ho, nats_append, a2, drawSets, drawSets, List.range_succ, List.map_append, List.map_append]
    exact congrArg _ (congrArg (fun y => [y]) b2)
  · rintro it it' ⟨t, out⟩ e ⟨_, a2⟩
    unfold labels.sets_loop0.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, a2⟩
end Refine.RimeWider.Body
