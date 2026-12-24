import Refine.Frazil.Proof.Batch.Reads
/-! # Sums of lifted bits, and the test on squares -/
noncomputable section
namespace Refine.Frazil.Batch
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Classical
open frazil.profile (Profile)
open frazil.items (Order Made)
open frazil.key (Share)
open frazil.batch (Lift Nonces Kits Layout)
open seed_engine.program (Plan Wire Public)
open seed_engine.run (Run)
open seed_engine.store (Data)
open Refine.Frazil.Script (word)
open Refine.SeedEngine.Large (P)
open _root_.MoulinTables.Two (near)
open Refine.SeedEngine.Proof (two_pow_G)
open Refine.SeedEngine.Proof.Gr (nats_at add64 mul64 sub64 each_loop)
variable {m count : ℕ}

theorem passed_on {T : Type} (e : seed_engine.Abort) :
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T (core.convert.FromSame seed_engine.Abort) (.Err e) =
      ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]
theorem at_slice {T : Type} (s : Slice T) (i : Usize) (h : i.val < s.val.length) : Slice.index_usize s i = ok s.val[i.val] := by
  obtain ⟨x, e, rfl⟩ := spec_imp_exists (Slice.index_usize_spec s i h)
  exact e
theorem shl_spec (i : Usize) (h : i.val < 64) : (1#u64 <<< i : Result U64) ⦃ r => r.val = 2 ^ i.val ⦄ := by
  step as ⟨r, hr⟩
  rw [hr, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt]
  rw [show U64.size = 2 ^ 64 by simp [U64.size, U64.numBits]]
  exact Nat.pow_lt_pow_right (by norm_num) h

/-! ## Odd squares -/
theorem oddIn_nil (r : Run) : ¬ OddIn r [] := by simp [OddIn]
theorem oddIn_append (r : Run) (a b : List Lift) : OddIn r (a ++ b) ↔ OddIn r a ∨ OddIn r b := by
  simp only [OddIn, List.mem_append, or_and_right, exists_or]
theorem take_next {α : Type} (l : List α) {k : ℕ} (h : k < l.length) : l.take (k + 1) = l.take k ++ [l[k]] :=
  (List.take_concat_get' l k h).symm
/-- 1 if p holds, and else 0. -/
def flag (p : Prop) : ℕ := if p then 1 else 0
theorem flag_or (p q : Prop) : flag p ||| flag q = flag (p ∨ q) := by
  unfold flag; by_cases p <;> by_cases q <;> simp [*]
theorem flag_odd (x : U64) : (x &&& 1#u64).val = flag (Odd x.val) := by
  rw [UScalar.val_and, show (1#u64 : U64).val = 1 from rfl, Nat.and_one_is_mod, flag]
  rcases Nat.mod_two_eq_zero_or_one x.val with e | e <;> simp [Nat.odd_iff, e]

theorem any_odd_spec (x : Slice U64) : batch.any_odd x ⦃ r => r.val = flag (∃ θ ∈ nats x.val, Odd θ) ⦄ := by
  unfold batch.any_odd batch.any_odd_loop
  refine index_loop _ (fun k (out : U64) => out.val = flag (∃ θ ∈ nats (x.val.take k), Odd θ)) _ _ _ _ (by simp) (by simp [flag, nats]) ?_ ?_
  · intro i it it' out hi nx e
    have hi : i.val < x.val.length := by simpa using hi
    simp only [batch.any_odd_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, at_slice x i hi, lift, spec_ok]
    refine ⟨_, rfl, ?_⟩
    rw [UScalar.val_or, e, flag_odd, flag_or, take_next _ hi, nats_append]
    congr 1
    simp [nats, or_and_right, exists_or]
  · intro it it' out nx e
    simp only [batch.any_odd_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by simpa using e⟩
theorem odd_square_spec (r : Run) (l : Lift) (h : ∀ s ∈ l.square, s.val < r.store.publics.val.length) :
    batch.odd_square r l ⦃ x => x.val = flag (OddIn r [l]) ⦄ := by
  obtain ⟨drawn, _ | s, kept⟩ := l
  · simp [batch.odd_square, flag, OddIn]
  · unfold batch.odd_square
    step with public_wide_spec r s (h s rfl) as ⟨v, hv⟩
    refine spec_mono (any_odd_spec v) fun x e => ?_
    rw [e, hv]
    simp [OddIn]
theorem odd_spec (r : Run) (lifts : Slice Lift) (h : ∀ l ∈ lifts.val, ∀ s ∈ l.square, s.val < r.store.publics.val.length) :
    batch.odd r lifts ⦃ b => (b = true ↔ OddIn r lifts.val) ⦄ := by
  unfold batch.odd batch.odd_loop
  apply spec_bind (index_loop _ (fun k (out : U64) => out.val = flag (OddIn r (lifts.val.take k)))
    (fun out : U64 => out.val = flag (OddIn r lifts.val)) _ _ _ (by simp) (by simp [flag, OddIn]) ?_ ?_)
  · intro out e
    rw [spec_ok, decide_eq_true_eq, UScalar.eq_equiv, e, flag]
    split <;> simp [*]
  · intro i it it' out hi nx e
    have hi : i.val < lifts.val.length := by simpa using hi
    simp only [batch.odd_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, at_slice lifts i hi]
    step with odd_square_spec r _ (h _ (List.getElem_mem hi)) as ⟨x, hx⟩
    simp only [lift, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, ?_⟩
    rw [UScalar.val_or, e, hx, flag_or, take_next _ hi, oddIn_append]
  · intro it it' out nx e
    simp only [batch.odd_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by simpa using e⟩
theorem at_vec {T : Type} (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i = ok v.val[i.val] := by
  have : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i ⦃ x => x = v.val[i.val] ⦄ := by step*
  obtain ⟨x, e, rfl⟩ := spec_imp_exists this
  exact e
theorem deref_val {T : Type} (v : alloc.vec.Vec T) : v.deref.val = v.val := by simp [alloc.vec.Vec.deref]
theorem all_odd_spec (B : batch.Batch) (h : ∀ l ∈ allLifts B.layout, ∀ s ∈ l.square, s.val < B.run.store.publics.val.length) :
    batch.Batch.odd B ⦃ b => (b = true ↔ OddIn B.run (allLifts B.layout)) ⦄ := by
  unfold batch.Batch.odd batch.Batch.odd_loop0 batch.Batch.odd_loop1
  apply spec_bind (index_loop _
    (fun k (out : Bool) => out = true ↔ OddIn B.run ((B.layout.nonces.val.take k).flatMap fun l => ofNonces l 0 ++ ofNonces l 1))
    (fun out : Bool => out = true ↔ OddIn B.run (B.layout.nonces.val.flatMap fun l => ofNonces l 0 ++ ofNonces l 1)) _ _ _ (by simp)
    (by simp [OddIn]) ?_ ?_)
  · intro out e
    refine index_loop _ (fun k (out : Bool) => out = true ↔ OddIn B.run
      ((B.layout.nonces.val.flatMap fun l => ofNonces l 0 ++ ofNonces l 1) ++ (B.layout.kits.val.take k).flatMap ofKits)) _ _ _ _ (by simp)
      (by simpa using e) ?_ ?_
    · intro i it it' out hi nx e
      have hi : i.val < B.layout.kits.val.length := by simpa using hi
      have hk : ∀ l ∈ ofKits B.layout.kits.val[i.val], ∀ s ∈ l.square, s.val < B.run.store.publics.val.length := fun l hl =>
        h l (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, List.getElem_mem hi, hl⟩))
      simp only [batch.Batch.odd_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair, at_vec _ i hi]
      step with odd_spec B.run _ (fun l hl => hk l (List.mem_append_left _ (by rwa [deref_val] at hl))) as ⟨a, ha⟩
      step with odd_spec B.run _ (fun l hl => hk l (List.mem_append_right _ (by rwa [deref_val] at hl))) as ⟨b, hb⟩
      refine ⟨_, rfl, ?_⟩
      rw [take_next _ hi, List.flatMap_append, ← List.append_assoc, oddIn_append, ← e, List.flatMap_singleton, ofKits, oddIn_append,
        Bool.or_eq_true, Bool.or_eq_true, ha, hb, deref_val, deref_val, or_assoc]
    · intro it it' out nx e
      simp only [batch.Batch.odd_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, by simpa [allLifts] using e⟩
  · intro i it it' out hi nx e
    have hi : i.val < B.layout.nonces.val.length := by simpa using hi
    have hk : ∀ l ∈ ofNonces B.layout.nonces.val[i.val] 0 ++ ofNonces B.layout.nonces.val[i.val] 1, ∀ s ∈ l.square,
        s.val < B.run.store.publics.val.length := fun l hl =>
      h l (List.mem_append_left _ (List.mem_flatMap.2 ⟨_, List.getElem_mem hi, hl⟩))
    simp only [batch.Batch.odd_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair, at_vec _ i hi,
      Refine.SeedEngine.Proof.Gr.aget B.layout.nonces.val[i.val].lifts 0#usize (by simp),
      Refine.SeedEngine.Proof.Gr.aget B.layout.nonces.val[i.val].lifts 1#usize (by simp)]
    refine spec_bind (odd_spec B.run _ fun l hl => hk l (List.mem_append_left _ (by rwa [deref_val] at hl))) fun a ha => ?_
    refine spec_bind (odd_spec B.run _ fun l hl => hk l (List.mem_append_right _ (by rwa [deref_val] at hl))) fun b hb => ?_
    rw [spec_ok]
    refine ⟨_, rfl, ?_⟩
    rw [take_next _ hi, List.flatMap_append, oddIn_append, ← e, List.flatMap_singleton, oddIn_append,
      Bool.or_eq_true, Bool.or_eq_true, ha, hb, deref_val, deref_val, or_assoc]
    rfl
  · intro it it' out nx e
    simp only [batch.Batch.odd_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by simpa using e⟩

/-! ## Sums of lifted bits -/
theorem add_low_spec (into drawn : Slice U64) (w : U64) (ht : into.val.length = m * count) (hd : drawn.val.length = m * count) :
    batch.add_low into drawn w ⦃ out => out.val.length = m * count ∧ ∀ n ≤ 64, ∀ i < count,
      laneG m n count out.val i = laneG m n count into.val i + (w.val : GR m n) * laneG m n count drawn.val i ⦄ := by
  unfold batch.add_low batch.add_low_loop
  refine spec_mono (each_loop _ (fun j (x : U64) =>
    x = core.num.U64.wrapping_add into.val[j]! (core.num.U64.wrapping_mul drawn.val[j]! w)) _ _ (by simp) ?_ ?_) fun r ⟨l, p, _⟩ => ?_
  · rintro i it it' y hi nx l e
    have hi : i.val < into.val.length := by simpa using hi
    simp only [batch.add_low_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, Refine.SeedEngine.Proof.Roots.sget y i (by omega),
      Refine.SeedEngine.Proof.Roots.sget drawn i (by omega), lift]
    step as ⟨t, et⟩
    rw [et, e]
  · rintro it it' y nx
    simp only [batch.add_low_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
  · refine ⟨l.trans ht, fun n hn i hi => ?_⟩
    have two := two_pow_G m hn
    simp only [laneG, along, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hc := Finset.mem_range.1 hc
    have : c * count + i < m * count := by
      have := Nat.mul_le_mul_right count (show c + 1 ≤ m from hc)
      rw [Nat.succ_mul] at this; omega
    rw [nats_at, nats_at, nats_at, p _ (by simpa [ht] using this), add64 two, mul64 two]
    ring
theorem add_spec (r : Run) (l : Lift) (w : U64) (into : Slice U64) (hm : Degree m) (hc : 0 < count) (hl : Holds r m count l)
    (ht : into.val.length = m * count) : batch.add r l w into ⦃ res out => out.val.length = m * count ∧
      if OddIn r [l] then res = .Err .Test else res = .Ok () ∧ ∀ n, 1 ≤ n → n ≤ 64 → ∀ i < count,
        laneG m n count out.val i = laneG m n count into.val i + (w.val : GR m n) * lifted r m n count l i ⦄ := by
  have m0 : 0 < m * count := Nat.mul_pos (by rcases hm with e | e | e <;> omega) hc
  obtain ⟨h1, h2, h3⟩ := hl
  unfold batch.add
  step with wide_spec r l.drawn (numbers_lt (List.ne_nil_of_length_pos (by omega))) as ⟨d, hd⟩
  obtain ⟨drawn, _ | s, kept⟩ := l
  · step with add_low_spec (m := m) (count := count) into d w ht (hd ▸ h1) as ⟨out, lo, e⟩
    refine ⟨lo, ?_⟩
    rw [if_neg (by simp [OddIn])]
    exact fun n _ hn i hi => by rw [e n hn i hi, hd]; rfl
  · have hs := h2 s rfl
    have odd : ∀ v : Slice U64, v.val = numbers r.store.publics s → ((∃ θ ∈ nats v.val, Odd θ) ↔ OddIn r [⟨drawn, some s, kept⟩]) := by
      intro v hv; rw [hv]; simp [OddIn]
    obtain _ | e := kept
    · step with public_wide_spec r s (numbers_lt (List.ne_nil_of_length_pos (by omega))) as ⟨v, hv⟩
      have lv : v.val.length = count := hv ▸ hs
      refine spec_mono (Refine.SeedEngine.Proof.Gr.lifts_holds.2 m hm into d v none w (by omega) (lv ▸ ht) (lv ▸ hd ▸ h1) (by simp)) ?_
      rintro ⟨res, out⟩ h
      simp only [Std.uncurry_apply_pair, odd v hv, lv] at h ⊢
      split_ifs at h ⊢
      · exact ⟨h.2 ▸ ht, h.1⟩
      · exact ⟨h.2.1.trans ht, h.1, fun n n1 hn i hi => by rw [h.2.2 n n1 hn i hi, hd, hv]; rfl⟩
    · have he := h3 e rfl
      step with public_wide_spec r s (numbers_lt (List.ne_nil_of_length_pos (by omega))) as ⟨v, hv⟩
      step with public_bits_spec r e (packedBits_lt (List.ne_nil_of_length_pos (by omega))) as ⟨u, hu⟩
      have lv : v.val.length = count := hv ▸ hs
      refine spec_mono (Refine.SeedEngine.Proof.Gr.lifts_holds.2 m hm into d v (some u) w (by omega) (lv ▸ ht) (lv ▸ hd ▸ h1)
        (by rintro _ ⟨rfl⟩; rw [lv, hu]; exact he)) ?_
      rintro ⟨res, out⟩ h
      simp only [Std.uncurry_apply_pair, odd v hv, lv] at h ⊢
      split_ifs at h ⊢
      · exact ⟨h.2 ▸ ht, h.1⟩
      · exact ⟨h.2.1.trans ht, h.1, fun n n1 hn i hi => by rw [h.2.2 n n1 hn i hi, hd, hv, keptBit, hu]; rfl⟩
theorem binary_next (r : Run) (n : ℕ) (a : List Lift) (l : Lift) (i : ℕ) :
    binary r m n count (a ++ [l]) i = binary r m n count a i + 2 ^ a.length * lifted r m n count l i := by
  simp [binary, List.mapIdx_append]

theorem add_number_spec (r : Run) (bits : Slice Lift) (factor : U64) (into : Slice U64) (hm : Degree m) (hc : 0 < count)
    (hb : bits.val.length ≤ 64) (hl : ∀ l ∈ bits.val, Holds r m count l) (ht : into.val.length = m * count) :
    batch.add_number r bits factor into ⦃ res out => out.val.length = m * count ∧ if OddIn r bits.val then res = .Err .Test else
      res = .Ok () ∧ ∀ n, 1 ≤ n → n ≤ 64 → ∀ i < count,
        laneG m n count out.val i = laneG m n count into.val i + (factor.val : GR m n) * binary r m n count bits.val i ⦄ := by
  unfold batch.add_number batch.add_number_loop
  refine index_loop _ (fun k (s : Slice U64 × core.result.Result Unit seed_engine.Abort) => s.1.val.length = m * count ∧
    if OddIn r (bits.val.take k) then s.2 = .Err .Test else s.2 = .Ok () ∧ ∀ n, 1 ≤ n → n ≤ 64 → ∀ i < count,
      laneG m n count s.1.val i = laneG m n count into.val i + (factor.val : GR m n) * binary r m n count (bits.val.take k) i)
    _ _ _ _ (by simp) ⟨ht, by simp [oddIn_nil, binary]⟩ ?_ ?_
  · rintro i it it' ⟨y, res⟩ hi nx ⟨ly, e⟩
    have hi : i.val < bits.val.length := by simpa using hi
    dsimp only at ly e
    simp only [batch.add_number_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, at_slice bits i hi]
    step with shl_spec i (by omega) as ⟨w, hw⟩
    simp only [lift, bind_tc_ok, batch.add_after, take_next _ hi, oddIn_append]
    split_ifs at e with c
    · subst e
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, passed_on, Std.uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, ly, by rw [if_pos (Or.inl c)]⟩
    · obtain ⟨rfl, e⟩ := e
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
      step with add_spec r _ _ y hm hc (hl _ (List.getElem_mem hi)) ly as ⟨res, out, lo, h⟩
      refine ⟨_, rfl, lo, ?_⟩
      split_ifs at h with d
      · rw [if_pos (Or.inr d)]; exact h
      · rw [if_neg (not_or.2 ⟨c, d⟩)]
        refine ⟨h.1, fun n n1 hn j hj => ?_⟩
        rw [h.2 n n1 hn j hj, e n n1 hn j hj, binary_next, mul64 (two_pow_G m hn), hw, List.length_take, Nat.min_eq_left hi.le]
        push_cast
        ring
  · rintro it it' ⟨y, res⟩ nx e
    simp only [batch.add_number_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by simpa using e⟩
theorem add_place_spec (r : Run) (lifts : Slice Lift) (into : Slice U64) (hm : Degree m) (hc : 0 < count)
    (hb : 0 < lifts.val.length ∧ lifts.val.length ≤ 64) (hl : ∀ l ∈ lifts.val, Holds r m count l) (ht : into.val.length = m * count) :
    batch.add_place r lifts into ⦃ res out => out.val.length = m * count ∧ if OddIn r lifts.val then res = .Err .Test else
      res = .Ok () ∧ ∀ n, 1 ≤ n → n ≤ 64 → ∀ i < count,
        laneG m n count out.val i = laneG m n count into.val i + signed r m n count lifts.val i ⦄ := by
  unfold batch.add_place
  step as ⟨width, hw⟩
  have hw : width.val = lifts.val.length - 1 := by simpa using hw
  have lt : width.val < lifts.val.length := by omega
  step as ⟨s, hs⟩
  have hs : s.val = lifts.val.take width.val := by simpa [List.slice] using hs
  have all : lifts.val = s.val ++ [lifts.val[width.val]] := by
    rw [hs, ← take_next _ lt, List.take_of_length_le (by omega)]
  have odd : OddIn r lifts.val ↔ OddIn r s.val ∨ OddIn r [lifts.val[width.val]] := by rw [← oddIn_append, ← all]
  step with add_number_spec r s 1#u64 into hm hc (by rw [hs, List.length_take]; omega)
    (fun l h => hl l (List.mem_of_mem_take (hs ▸ h))) ht as ⟨res, y, ly, e⟩
  simp only [odd]
  split_ifs at e with c
  · subst e
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, passed_on, spec_ok, Std.uncurry_apply_pair]
    exact ⟨ly, by rw [if_pos (Or.inl c)]⟩
  · obtain ⟨rfl, e⟩ := e
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, at_slice lifts width lt]
    step with shl_spec width (by omega) as ⟨w, ew⟩
    simp only [lift, bind_tc_ok]
    refine spec_mono (add_spec r _ _ y hm hc (hl _ (List.getElem_mem lt)) ly) ?_
    rintro ⟨res, out⟩ ⟨lo, h⟩
    refine ⟨lo, ?_⟩
    split_ifs at h with d
    · rw [if_pos (Or.inr d)]; exact h
    · rw [if_neg (not_or.2 ⟨c, d⟩)]
      refine ⟨h.1, fun n n1 hn j hj => ?_⟩
      have last : lifts.val.getLast? = some lifts.val[width.val] := by
        rw [List.getLast?_eq_getElem?, ← hw, List.getElem?_eq_getElem lt]
      rw [h.2 n n1 hn j hj, e n n1 hn j hj, sub64 (two_pow_G m hn), ew, signed, last, List.dropLast_eq_take, ← hw, ← hs]
      simp only [Option.map_some, Option.getD_some, show (1#u64 : U64).val = 1 from rfl]
      push_cast
      ring

end Refine.Frazil.Batch
