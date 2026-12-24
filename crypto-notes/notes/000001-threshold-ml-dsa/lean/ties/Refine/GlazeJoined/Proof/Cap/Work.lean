import Refine.GlazeJoined.Proof.Cap.Digest
import Refine.GlazeJoined.Proof.Defs
/-! # The least counter that does the work -/
noncomputable section
namespace Refine.GlazeJoined.Tree
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined
open Common (Bytes)
open Fips204 Fips204.Keccak Mldsa Mldsa.Sponge
open Glaze (cshake eight label)

theorem feed_zero (A : State) (p : ℕ) (h : p < 16) : feed (A, p) 0 = (A, p + 1) := by
  rw [feed, if_neg (by simp; omega)]
  refine congrArg (·, p + 1) (lane_ext fun l hl => ?_)
  rw [lane_set]
  split_ifs with c
  · rw [← c.1]; simp
  · rfl
theorem fold_zeros (A : State) (n : ℕ) (h : n ≤ 16) : (List.replicate n 0).foldl feed (A, 0) = (A, n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ', List.foldl_append, ih (by omega), List.foldl_cons, List.foldl_nil, feed_zero _ _ (by omega)]
theorem cshake_eq {l : Bytes} {step : String} (h : l = label step) (h0 : 0 < l.length) (X : Bytes) :
    spongeP 136 24 4 (cshakeHead [] l ++ X) = cshake step X := by
  subst h; exact labelled_eq _ _ (List.ne_nil_of_length_pos h0)
/-- The test on the first word of a stream. -/
theorem works_iff (f : Glaze.Flow) (w : Lane) (h : wordsB [w] = read f 0 8) (bits : ℕ) (hb : bits < 32) :
    Works f bits ↔ w.toNat &&& (2 ^ bits - 1) = 0 := by
  have e : read f 0 4 = le 4 w.toNat := by
    have : read f 0 4 = (read f 0 8).take 4 := by simp [Mldsa.read, List.ofFn_succ]
    rw [this, ← h]; simp [wordsB, le, List.range_succ]
  rw [Works, e, number_le, Nat.and_two_pow_sub_one_eq_mod, show 256 ^ 4 = 2 ^ 32 by norm_num, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hb.le)]

/-- What the search has found below n. -/
def Found (good : ℕ → Prop) (n : ℕ) : Option U32 → Prop
  | none => ∀ i < n, ¬ good i
  | some v => v.val < n ∧ good v.val ∧ ∀ i < v.val, ¬ good i
theorem least_spec (good : ℕ → Prop) (out : Std.Array U64 4#usize) (bits first : U32) (hb : bits.val < 32) (hf : first.val < 2 ^ 24)
    (h0 : Found good first.val none) (ho : ∀ l < 4, good (first.val + l) ↔ (W out l).toNat &&& (2 ^ bits.val - 1) = 0) :
    tree.least out bits first ⦃ r => Found good (first.val + 4) r ⦄ := by
  unfold tree.least tree.least_loop
  refine index_loop _ (fun k r => Found good (first.val + k) r) _ _ _ _ (by simp) h0 ?_ ?_
  · intro l it it' r hl e hr
    have hl' : l.val < 4 := by simpa using hl
    simp only [tree.least_loop.body, e, bind_tc_ok, lift]
    cases r with
    | some v => exact (spec_ok _).2 ⟨_, rfl, by have := hr.1; omega, hr.2⟩
    | none =>
      simp only [core.option.Option.is_none, Option.isNone_none, if_true]
      step with get_W out l (by simpa using hl') as ⟨u, hu⟩
      step as ⟨i, hi, _⟩
      have p : 2 ^ bits.val < 2 ^ 32 := Nat.pow_lt_pow_right (by omega) hb
      have q : 0 < 2 ^ bits.val := by positivity
      replace hi : i.val = 2 ^ bits.val := by
        rw [hi, Nat.one_shiftLeft, Nat.mod_eq_of_lt]; simp [U64.size, U64.numBits]; omega
      step as ⟨j, hj⟩
      have t : (u &&& j = 0#u64) ↔ good (first.val + l.val) := by
        rw [ho _ hl', ← hu, ← hi, ← hj]
        exact ⟨fun h => by simpa using congrArg UScalar.val h, fun h => UScalar.eq_of_val_eq (by simpa using h)⟩
      have c : (UScalar.cast .U32 l).val = l.val := by simp [UScalar.cast_val_eq]; omega
      split
      · rename_i z
        step as ⟨v, hv⟩
        exact ⟨_, rfl, by omega, by rw [hv, c]; exact t.1 z, fun i hi => hr i (by omega)⟩
      · rename_i z
        refine (spec_ok _).2 ⟨_, rfl, fun i hi => ?_⟩
        by_cases d : i = first.val + l.val
        · rw [d]; exact fun g => z (t.2 g)
        · exact hr i (by omega)
  · intro it it' r e hr
    simp only [tree.least_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨r, rfl, hr⟩

theorem count_spec (x : Std.Array U64 36#usize) (first : U32) (h : ∀ m, m % 9 ≠ 8 → W x m = 0) :
    tree.work_loop0_loop0 ⟨0#usize, 4#usize⟩ x first ⦃ r => (∀ m, m % 9 ≠ 8 → W r m = 0) ∧ ∀ l < 4, (W r (9 * l + 8)).toNat = first.val + l ⦄ := by
  unfold tree.work_loop0_loop0
  refine index_loop _ (fun k r => (∀ m, m % 9 ≠ 8 → W r m = 0) ∧ ∀ l < k, (W r (9 * l + 8)).toNat = first.val + l) _ _ _ _ (by simp)
    ⟨h, fun l h => by simp at h⟩ ?_ ?_
  · intro l it it' r hl e ⟨h1, h2⟩
    have hl' : l.val < 4 := by simpa using hl
    simp only [tree.work_loop0_loop0.body, e, bind_tc_ok, lift]
    have c1 : (UScalar.cast .U64 first).val = first.val := by simp
    have c2 : (UScalar.cast .U64 l).val = l.val := by simp [UScalar.cast_val_eq]; omega
    step as ⟨v, hv⟩
    step as ⟨i, hi⟩
    step as ⟨j, hj⟩
    step with put_W r j v (by simp; omega) as ⟨a, ha⟩
    refine ⟨_, rfl, fun m hm => by rw [ha, if_neg (by omega), h1 m hm], fun k hk => ?_⟩
    rw [ha]
    split_ifs with c
    · show v.val = _; omega
    · exact h2 k (by omega)
  · intro it it' r e hr
    simp only [tree.work_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨r, rfl, hr⟩

theorem W_zero (n : Usize) (m : ℕ) : W (Array.repeat n 0#u64) m = 0 := by
  rw [W, Array.repeat_val, List.getElem!_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl
theorem sponges_new (n : Usize) : tree.Sponges.new n ⦃ s => s.words = n ⦄ := by
  simp [tree.Sponges.new, zeroize.Zeroizing.new]
open Classical in
theorem found_least {good : ℕ → Prop} {n : ℕ} {r : Option U32} (h : Found good n r) (hn : n ≤ 2 ^ 24) (he : r = none → n = 2 ^ 24) :
    r.map (·.val) = leastOf good := by
  unfold leastOf
  cases r with
  | none => rw [dif_neg fun ⟨i, h1, h2⟩ => h i (he rfl ▸ h1) h2]; rfl
  | some v =>
    have x : ∃ n, n < 2 ^ 24 ∧ good n := ⟨v.val, by have := h.1; omega, h.2.1⟩
    rw [dif_pos x]
    exact congrArg some ((Nat.find_eq_iff x).2 ⟨⟨by have := h.1; omega, h.2.1⟩, fun i hi g => h.2.2 i hi g.2⟩).symm

theorem work_run (lab : Slice U8) (step : String) (hl : bytes lab.val = label step ∧ 0 < lab.length ∧ lab.length < 32) (d : Digest)
    (bits : U32) (hb : bits.val < 32) (n : U32) (hn : n.val = 2 ^ 24) : tree.work lab d bits n ⦃ o => o.map (·.val) =
      leastOf fun i => Works (cshake step (bytes d.val ++ eight i)) bits.val ⦄ := by
  unfold tree.work
  generalize hg : (fun i => Works (cshake step (bytes d.val ++ eight i)) bits.val) = good
  refine spec_bind (labelled_spec lab hl.2) fun s hs => ?_
  simp only [lift, bind_tc_ok]
  refine spec_bind (add_bytes_spec s d.to_slice (by simp)) fun A hA => ?_
  have sit : Sits (st A, 8) (cshakeHead [] (bytes lab.val) ++ bytes d.val) := by
    have z : (cshakeHead [] (bytes lab.val)).length % 136 = 0 := hs.2
    refine ⟨?_, by simp; omega⟩
    rw [taken_run (by omega) _ _ _ (by simp; omega), z, ← hs.1]; simpa using hA
  refine spec_bind (sponges_new 1#usize) fun four h4 => ?_
  unfold tree.work_loop0
  refine loop.spec_decr_nat (fun q => 2 ^ 24 - q.2.2.2.1.val) (fun q => q.1.words = 1#usize ∧ (∀ m, m % 9 ≠ 8 → W q.2.1 m = 0) ∧
    q.2.2.2.1.val % 4 = 0 ∧ q.2.2.2.1.val ≤ 2 ^ 24 ∧ Found good q.2.2.2.1.val q.2.2.2.2) _ _ _ ?_
    ⟨h4, fun m _ => ?_, by simp, by simp, fun i h => by simp at h⟩
  · rintro ⟨four, x, out, first, found⟩ ⟨h1, h2, h3, h4, h5⟩
    dsimp only at h1 h2 h3 h4 h5 ⊢
    unfold tree.work_loop0.body
    split
    · have lt : first.val < 2 ^ 24 := by scalar_tac
      cases found with
      | some v => exact (spec_ok _).2 (found_least h5 h4 nofun)
      | none =>
        simp only [core.option.Option.is_none, Option.isNone_none, if_true, lift, bind_tc_ok, Array.to_slice_mut]
        refine spec_bind (count_spec x first h2) fun y ⟨y1, y2⟩ => ?_
        step with hash_spec four A y.to_slice 9#usize out.to_slice (by simp [h1]) (by simp) (by simp [h1]) as ⟨four', o, a1, a2, _, a4⟩
        refine spec_bind (least_spec good _ bits first hb lt h5 fun l hl' => ?_) fun r hr => ?_
        · have e : seg y.val (l * 9) 9 = List.replicate 8 0 ++ [W y (9 * l + 8)] := by
            rw [seg_succ, Nat.mul_comm l 9]
            congr 1
            exact List.ext_getElem (by simp [seg]) fun i hi _ => by
              have : i < 8 := by simpa [seg] using hi
              rw [List.getElem_replicate]; simp only [seg, List.getElem_map, List.getElem_range]; exact y1 (9 * l + i) (by omega)
          have t := (sit.feed (W y (9 * l + 8))).read 1 (by omega)
          rw [y2 l hl', List.append_assoc, cshake_eq hl.1 (by simpa using hl.2.1)] at t
          have w := a4 l hl' 0 (by simp [h1])
          simp only [h1, UScalar.ofNatCore_val_eq, Nat.mul_one, Nat.add_zero, Array.val_to_slice] at w
          rw [e, squeezed, List.foldl_append, fold_zeros _ _ (by omega)] at w
          rw [← hg, show W (out.from_slice o) l = V o.val l by rw [W, Array.from_slice_val _ _ (by simpa using a2)]; rfl, w]
          exact works_iff _ _ t _ hb
        · step as ⟨f, hf⟩
          exact ⟨a1.trans h1, y1, by omega, by omega, hf ▸ hr, by omega⟩
    · exact (spec_ok _).2 (found_least h5 h4 fun _ => by scalar_tac)
  · exact W_zero _ m

end Refine.GlazeJoined.Tree
