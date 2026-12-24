import Refine.MoulinMajorityFull.Proof.CircuitAt
import Refine.MoulinMajorityFull.Proof.Program
open Moulin MoulinMajority
open moulin_majority_full.dist
noncomputable section
namespace Refine.MoulinMajorityFull.Circ
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Moulin.Proof Refine.MoulinMajorityFull.Prog Classical
open moulin_majority_full.program (Program)
variable {c : program.Program} {m : Prog}

theorem slice_run (c : program.Program) {w : program.Wires} {B n : ℕ} (hw : wv w = Wv.run B n) (r : core.ops.range.Range Usize)
    (ab : r.start.val ≤ r.end.val) (hb : r.end.val ≤ n) (hn : B + n < 2 ^ 32) :
    program.Wires.slice w r ⦃ w' => wv w' = Wv.run (B + r.start.val) (r.end.val - r.start.val) ⦄ := by
  refine spec_mono (Wires.slice_spec (c := c) (isW_run c hw) r ab hb (by simp [Wv.run]; omega)) fun w' e => e.1.symm.trans ?_
  simp [Wv.slice, Wv.run]
theorem parts_spec (c : program.Program) (C : Usize) {w : program.Wires} {B n : ℕ} (hw : wv w = Wv.run B n) (first width : Usize)
    (hb : first.val + width.val * C.val ≤ n) (hn : B + n < 2 ^ 32) :
    circuit.parts C w first width ⦃ r => ∀ i < C.val, wv r.val[i]! = Wv.run (B + first.val + width.val * i) width.val ⦄ := by
  unfold circuit.parts circuit.parts_loop
  refine span_loop _ (fun k (s : Array program.Wires C) => ∀ i < k, wv s.val[i]! = Wv.run (B + first.val + width.val * i) width.val)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' s _ hi e hs
    have := big
    have le : width.val * (i.val + 1) ≤ width.val * C.val := Nat.mul_le_mul_left _ hi
    have le' : width.val * (i.val + 1) = width.val * i.val + width.val := Nat.mul_succ ..
    unfold circuit.parts_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    have : width.val * i3.val ≤ Usize.max := by rw [h3]; omega
    step as ⟨i4, h4⟩
    rw [h3] at h4
    step as ⟨i5, h5⟩
    step with slice_run c hw as ⟨v, hv⟩
    step as ⟨a, ha⟩
    refine ⟨_, rfl, fun j hj => ?_⟩
    subst ha
    by_cases q : j = i.val
    · subst q
      rw [show ∀ x : program.Wires, (s.set i x).val[i.val]! = x by intro x; simp_lists, hv]
      congr 1 <;> omega
    · rw [show (s.set i v).val[j]! = s.val[j]! by simp_lists]; exact hs j (by omega)
  · intro it it' s e hs
    unfold circuit.parts_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hs⟩
def TermsAre (v : List program.Term) (t : List (ℕ × Fp)) : Prop := v.map termOf = t ∧ ∀ z ∈ v, FpOk z.2
theorem TermsAre.push {v t} (h : TermsAre v t) {w : U32} {f : U64} {a : Fp} (hf : Fp1 f a) :
    TermsAre (v ++ ([(w, f)] : List program.Term)) (t ++ [(w.val, a)]) :=
  ⟨by rw [List.map_append, h.1, ← hf.2]; rfl, fun z hz => (List.mem_append.1 hz).elim (h.2 z) fun e => by rw [List.mem_singleton.1 e]; exact hf.1⟩
theorem add_bits_spec (h : Is c m) {w : program.Wires} {a n : ℕ} {t} (hw : wv w = Wv.run a n) (hm : a + n ≤ m.wires) (count period : Usize)
    (v : alloc.vec.Vec program.Term) (hc : count.val = n) (hp : 0 < period.val ∧ period.val < 63) (hv : TermsAre v.val t)
    (ht : t.length + n < 2 ^ 31) :
    circuit.add_bits c w count period v ⦃ r => TermsAre r.val (t ++ bitTerms a n period.val) ⦄ := by
  unfold circuit.add_bits circuit.add_bits_loop
  refine span_loop _ (fun k (s : alloc.vec.Vec program.Term) => TermsAre s.val (t ++ bitTerms a k period.val))
    _ _ _ _ (by simp) (by simpa [bitTerms]) ?_ ?_
  · intro i it it' s _ hi e hs
    have := big
    have len : s.val.length = t.length + i.val := by simpa [bitTerms] using congrArg List.length hs.1
    unfold circuit.add_bits_loop.body
    simp only [e, bind_tc_ok]
    step with at_spec h (isW_run c hw) (fun j hj => by rw [get_run]; exact lt_of_lt_of_le (Nat.add_lt_add_left hj a) hm) i
      (show i.val < n by omega) as ⟨x, hx⟩
    step as ⟨j, hj⟩
    have : j.val < period.val := hj ▸ Nat.mod_lt _ hp.1
    step as ⟨f, hf⟩
    step with alloc.vec.Vec.push_spec s ((x, f) : program.Term) (by omega) as ⟨s', hs'⟩
    refine ⟨_, rfl, ?_⟩
    rw [hs', bitTerms, List.range_succ, List.map_append, ← List.append_assoc, List.map_singleton, ← get_run m.lists a n, ← hx, ← hj]
    exact hs.push hf
  · intro it it' s e hs
    unfold circuit.add_bits_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hc ▸ hs⟩
theorem threshold_spec (r : Usize) (h : r.val < 13) : Array.index_usize THRESHOLDS r ⦃ i t e =>
    i.val = min r.val 11 ∧ t.val = th (.ofNat 13 r.val) ∧ e.val = 31 + min r.val 11 ⦄ := by
  have all : ∀ k < 13, let z := THRESHOLDS.val[k]!; z.1.val = min k 11 ∧ z.2.1.val = th (.ofNat 13 k) ∧ z.2.2.val = 31 + min k 11 := by
    intro k hk
    unfold THRESHOLDS
    interval_cases k <;> exact ⟨rfl, rfl, rfl⟩
  step as ⟨i, t, e, he⟩
  have := all _ h
  rwa [getElem!_pos _ _ (by simpa using h), ← he] at this
variable {x : circuit.Coin} {B : ℕ} {b : ℕ → Fp}
theorem coin_number_spec (hb : CoinBits m x B b) (i : Usize) (hi : i.val < 14) :
    circuit.Coin.number x i ⦃ w => wv w = Wv.run (B + coinNumAt i.val) (numWidth i.val) ⦄ := by
  unfold circuit.Coin.number NUMBERS coinNumAt numWidth
  split
  · have q : i.val < 12 := by scalar_tac
    step as ⟨w, hw⟩
    rw [if_pos q, if_pos q, ← hb.numbers _ q, hw, getElem!_pos]
  · have q : ¬ i.val < 12 := by scalar_tac
    step as ⟨j, hj⟩
    step as ⟨w, hw⟩
    rw [if_neg q, if_neg q, ← add_assoc, show i.val - 12 = j.val by scalar_tac, ← hb.candidates _ (by scalar_tac), hw, getElem!_pos]
end Refine.MoulinMajorityFull.Circ
