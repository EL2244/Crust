import Refine.MoulinMajorityFull.Proof.CircuitCoinParts
import Refine.MoulinMajorityFull.Proof.KeyMakingDefs
import Rust.MoulinMajorityFull.Funs.Key
open Moulin moulin_majority_full.program
open moulin_majority_full.dist
noncomputable section
namespace Refine.MoulinMajorityFull.Key
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Moulin.Proof MoulinMajority Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ Classical
open moulin_majority_full.program (Program)
variable {c : program.Program}

theorem candidates_spec (c : program.Program) {rest : program.Wires} {B n : ℕ} (hw : wv rest = Wv.run B n) (hn : 264 ≤ n)
    (hB : B + n < 2 ^ 32) :
    key.candidates rest ⦃ v => v.val.length = 6 ∧ ∀ i < 6, wv v.val[i]! = Wv.run (B + 44 * i) 44 ⦄ := by
  unfold key.candidates key.candidates_loop
  have h6 : key.CANDIDATES.val = 6 := by simp [key.CANDIDATES]
  have hc : CANDIDATE_BITS.val = 44 := by simp [CANDIDATE_BITS]
  refine span_loop _ (fun k (s : alloc.vec.Vec program.Wires) => s.val.length = k ∧
    ∀ i < k, wv s.val[i]! = Wv.run (B + 44 * i) 44) _ _ _ _ (by simp) (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_
  · intro i it it' s _ hi e ⟨hl, hs⟩
    have := big
    have hi6 : i.val < 6 := by rw [h6] at hi; exact hi
    unfold key.candidates_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step with slice_run c hw as ⟨v, hv⟩
    step as ⟨s', hs'⟩
    refine ⟨_, rfl, by simp [hs', hl], fun j hj => ?_⟩
    rw [hs']
    by_cases q : j = i.val
    · subst q
      rw [show ((s.val ++ [v])[i.val]!) = v by simp [hl], hv, h1, h3, h2, hc]
      congr 1; omega
    · rw [show (s.val ++ [v])[j]! = s.val[j]! by rw [getElem!_pos _ _ (by simp; omega), getElem!_pos _ _ (by omega)]; simp [List.getElem_append_left (show j < s.val.length by omega)]]
      exact hs j (by omega)
  · intro it it' s e ⟨hl, hs⟩
    unfold key.candidates_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h6 ▸ hl, h6 ▸ hs⟩

theorem all_bits_spec (v : Slice U64) (n : ℕ) (f : ℕ → Fp) (h : Fps v.val n f) :
    key.all_bits v ⦃ r => r = true ↔ ∀ i < n, f i = 0 ∨ f i = 1 ⦄ := by
  unfold key.all_bits key.all_bits_loop
  have hn : v.len.val = n := by simpa using h.1
  refine span_loop _ (fun k (b : Bool) => b = true ↔ ∀ i < k, f i = 0 ∨ f i = 1) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' b _ hi e hb
    have hl : i.val < n := by simpa [hn] using hi
    have hl' : i.val < v.val.length := by simpa using hi
    have more (c : f i.val = 0 ∨ f i.val = 1) (hs : ∀ j < i.val, f j = 0 ∨ f j = 1) (j : ℕ) (hj : j < i.val + 1) :
        f j = 0 ∨ f j = 1 := if q : j = i.val then q ▸ c else hs j (by omega)
    unfold key.all_bits_loop.body field.Fp.Insts.CoreCmpPartialEqFp.eq
    simp only [e, bind_tc_ok]
    split
    · next c =>
      have hs := hb.1 c
      step as ⟨u, hu⟩
      have fu : Fp1 u (f i.val) := by rw [hu]; simpa [getElem!_pos v.val i.val hl'] using h.2 i.val hl
      split
      · next c0 =>
        have z : f i.val = 0 := (fu.inj zero_fp).1 (by simpa using c0)
        exact (spec_ok _).2 ⟨_, rfl, iff_of_true rfl (more (.inl z) hs)⟩
      · next c0 =>
        have z : f i.val ≠ 0 := fun q => c0 (by simpa using (fu.inj zero_fp).2 q)
        step as ⟨u', hu'⟩
        have fu' : Fp1 u' (f i.val) := by rw [hu']; simpa [getElem!_pos v.val i.val hl'] using h.2 i.val hl
        refine ⟨_, rfl, ?_⟩
        by_cases o : f i.val = 1
        · have : u' = field.Fp.ONE := (fu'.inj one_fp).2 o
          simp only [this, decide_true, true_iff]; exact more (.inr o) hs
        · have : u' ≠ field.Fp.ONE := fun q => o ((fu'.inj one_fp).1 q)
          simp only [this, decide_false, Bool.false_eq_true, false_iff]
          intro q
          exact (q i.val (by omega)).elim z o
    · next c =>
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      have : ¬ ∀ j < i.val, f j = 0 ∨ f j = 1 := fun q => c (hb.2 q)
      simp only [Bool.false_eq_true, false_iff]
      exact fun q => this fun j hj => q j (by omega)
  · intro it it' b e hb
    unfold key.all_bits_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hn ▸ hb⟩

theorem two_good_loop_spec (good : Slice U64) (n : ℕ) (f : ℕ → Fp) (h : Fps good.val n f) (hn : 6 ≤ n) :
    key.two_good_loop ⟨0#usize, key.CANDIDATES⟩ good (Array.repeat 2#usize 0#usize) 0#usize ⦃ z =>
      (z.1.val.map (·.val)).take z.2.val = (goodIn f 6).take 2 ∧ z.2.val = min (goodIn f 6).length 2 ⦄ := by
  unfold key.two_good_loop
  have h6 : key.CANDIDATES.val = 6 := by simp [key.CANDIDATES]
  refine span_loop _ (fun k (s : Array Usize 2#usize × Usize) => (s.1.val.map (·.val)).take s.2.val = (goodIn f k).take 2 ∧
    s.2.val = min (goodIn f k).length 2) _ _ _ _ (by simp) (by simp [goodIn]) ?_ ?_
  · rintro i it it' ⟨found, count⟩ _ hi e ⟨hf, hc⟩
    have hl : i.val < n := by rw [h6] at hi; omega
    have hl' : i.val < good.val.length := by rw [h.1]; exact hl
    unfold key.two_good_loop.body
    simp only [e, bind_tc_ok]
    simp only at hf hc
    have gs := goodIn_succ f i.val
    have fl : found.val.length = 2 := found.property
    split
    · next c2 =>
      have c2 : count.val < 2 := by scalar_tac
      have hlen : (goodIn f i.val).length = count.val := by omega
      step as ⟨u, hu⟩
      have fu : Fp1 u (f i.val) := by rw [hu]; simpa [getElem!_pos good.val i.val hl'] using h.2 i.val hl
      unfold field.Fp.Insts.CoreCmpPartialEqFp.eq
      simp only [bind_tc_ok]
      split
      · next c1 =>
        have q : f i.val = 1 := (fu.inj one_fp).1 (by simpa using c1)
        step as ⟨a, ha⟩
        step as ⟨count1, hc1⟩
        have e1 : goodIn f i.val = (found.val.map (·.val)).take count.val := by
          rw [hf, List.take_of_length_le (by omega)]
        refine ⟨_, rfl, ?_, ?_⟩
        · simp only
          rw [hc1, ha, gs, if_pos q, e1]
          obtain ⟨x0, x1, hx⟩ : ∃ x0 x1, found.val = [x0, x1] := by
            match found.val, fl with
            | [x0, x1], _ => exact ⟨x0, x1, rfl⟩
          have sv : (found.set count i).val = found.val.set count.val i := by simp [Std.Array.set]
          rw [sv, hx]
          rcases (by omega : count.val = 0 ∨ count.val = 1) with e0 | e0 <;> simp [e0]
        · simp only; rw [hc1, gs, if_pos q]; simp; omega
      · next c1 =>
        have q : f i.val ≠ 1 := fun q => c1 (by simpa using (fu.inj one_fp).2 q)
        refine ⟨_, rfl, ?_, ?_⟩ <;> simp only [gs, if_neg q, List.append_nil] <;> assumption
    · next c2 =>
      have c2 : 2 ≤ count.val := by scalar_tac
      have hlen : 2 ≤ (goodIn f i.val).length := by omega
      refine (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩ <;> simp only [gs]
      · rw [hf, List.take_append_of_le_length hlen]
      · simp; omega
  · rintro it it' ⟨found, count⟩ e ⟨hf, hc⟩
    unfold key.two_good_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h6 ▸ hf, h6 ▸ hc⟩

theorem two_good_spec (good : Slice U64) (n : ℕ) (f : ℕ → Fp) (h : Fps good.val n f) (hn : 6 ≤ n) :
    key.two_good good ⦃ r => (2 ≤ (goodIn f 6).length ∧ ∃ a : Array Usize 2#usize, r = .Ok a ∧
      a.val.map (·.val) = (goodIn f 6).take 2) ∨ ((goodIn f 6).length < 2 ∧ r = .Err .FewCandidates) ⦄ := by
  unfold key.two_good
  step with two_good_loop_spec good n f h hn as ⟨found, count, hf, hc⟩
  split
  · next e =>
    have e : count.val = 2 := by scalar_tac
    have fl : found.val.length = 2 := found.property
    refine (spec_ok _).2 (.inl ⟨by omega, found, rfl, ?_⟩)
    rw [← hf, e, List.take_of_length_le (by simp [fl])]
  · next e =>
    have e : count.val ≠ 2 := fun q => e (UScalar.eq_of_val_eq (by simpa using q))
    exact (spec_ok _).2 (.inr ⟨by omega, rfl⟩)

end Refine.MoulinMajorityFull.Key
