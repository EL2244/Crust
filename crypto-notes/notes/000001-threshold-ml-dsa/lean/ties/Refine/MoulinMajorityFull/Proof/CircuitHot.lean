import Refine.MoulinMajorityFull.Proof.CircuitEach
import Refine.MoulinMajorityFull.Proof.CircuitHotMath
import Refine.MoulinMajorityFull.Proof.SlotsBase
import Rust.MoulinMajorityFull.Funs.CircuitHot
open Moulin
open moulin_majority_full.dist
namespace Refine.MoulinMajorityFull.Circ
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Moulin.Proof Refine.MoulinMajorityFull.Hot

@[step] theorem top_bits_spec : TOP_BITS ⦃ r => r.val = 7 ⦄ := by
  unfold TOP_BITS CANDIDATE_BITS CELL_LOG; step*
@[step] theorem sets_spec : circuit.hot.SETS ⦃ r => r.val = 128 ⦄ := by
  unfold circuit.hot.SETS
  step as ⟨i, hi⟩
  have : i.val < System.Platform.numBits := by rcases System.Platform.numBits_eq with e | e <;> omega
  step as ⟨r, hr, _⟩
  rw [hr, hi]; rcases System.Platform.numBits_eq with e | e <;> simp [Usize.size, Usize.numBits, e]

theorem take_bit_spec (x : Slice U64) (bit : Usize) (a : ℕ → Fp) (t : ℕ) (ht : t < 7) (hb : bit.val = 2 ^ t)
    (h : Fps x.val 128 (hotStage a t)) : circuit.hot.take_bit x bit ⦃ r => Fps r.val 128 (hotStage a (t + 1)) ⦄ := by
  unfold circuit.hot.take_bit circuit.hot.take_bit_loop
  step as ⟨n, hn⟩
  refine span_loop _ (fun k (s : Slice U64) => Fps s.val 128 fun j => if j < k then hotStage a (t + 1) j else hotStage a t j) _ _ _ _
    (by simp) (h.congr fun _ _ => by simp) ?_ ?_
  · intro i it it' s _ hi e hs
    have hi : i.val < 128 := hn ▸ hi
    have len := hs.1
    obtain ⟨b1, b2⟩ := bit_facts t ht i.val hi
    unfold circuit.hot.take_bit_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨j, hj, _⟩
    split
    · next z =>
      have z : i.val &&& 2 ^ t = 0 := by rw [← hb, ← UScalar.val_and, ← hj, z]; rfl
      step as ⟨u, hu⟩
      step as ⟨k, hk, _⟩
      have hk : k.val = i.val ||| 2 ^ t := by rw [hk, UScalar.val_or, hb]
      step as ⟨v, hv⟩
      have fu : Fp1 u (hotStage a t i.val) := by simpa [hu] using hs.get (i := i.val) (by omega)
      have fv : Fp1 v (hotStage a t (i.val ||| 2 ^ t)) := by
        have := hs.get (i := k.val) (by omega)
        rw [← hv, hk] at this
        have c : hotStage a (t + 1) (i.val ||| 2 ^ t) = hotStage a t (i.val ||| 2 ^ t) := by rw [hot_step a ht b1, if_neg b2]
        rwa [c, ite_self] at this
      step with sub_spec _ _ _ _ fu fv as ⟨w, hw⟩
      step as ⟨s', hs'⟩
      refine ⟨_, rfl, ?_⟩
      rw [hs', Slice.set_val_eq]
      refine (hs.set i.val hw).congr fun j _ => ?_
      by_cases c : j = i.val
      · rw [if_pos c, if_pos (by omega), c, hot_step a ht hi, if_pos z]
      · rw [if_neg c]; simp only [show j < i.val + 1 ↔ j < i.val by omega]
    · next z =>
      have z : i.val &&& 2 ^ t ≠ 0 := fun c => z (UScalar.eq_of_val_eq (by rw [hj, UScalar.val_and, hb, c]; rfl))
      refine spec_ok _ |>.2 ⟨_, rfl, hs.congr fun j _ => ?_⟩
      by_cases c : j = i.val
      · rw [if_neg (by omega), if_pos (by omega), c, hot_step a ht hi, if_neg z]
      · simp only [show j < i.val + 1 ↔ j < i.val by omega]
  · intro it it' s e hs
    unfold circuit.hot.take_bit_loop.body
    simp only [e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, hs.congr fun j hj => if_pos (by omega)⟩

theorem on_sets_spec (x : Slice U64) (a : ℕ → Fp) (h : Fps x.val 128 a) :
    circuit.hot.on_sets x ⦃ r => Fps r.val 128 (Mapping.oneHot.whole a) ⦄ := by
  unfold circuit.hot.on_sets circuit.hot.on_sets_loop
  step as ⟨n, hn⟩
  refine span_loop _ (fun k (s : Slice U64) => Fps s.val 128 (hotStage a k)) _ _ _ _
    (by simp) (h.congr fun j hj => (hot_zero a hj).symm) ?_ ?_
  · intro i it it' s _ hi e hs
    have hi : i.val < 7 := hn ▸ hi
    unfold circuit.hot.on_sets_loop.body
    simp only [e, bind_tc_ok]
    have : i.val < System.Platform.numBits := by rcases System.Platform.numBits_eq with e | e <;> omega
    step as ⟨b, hb, _⟩
    have hb : b.val = 2 ^ i.val := by
      have : 2 ^ i.val < 2 ^ 7 := Nat.pow_lt_pow_right (by omega) hi
      rw [hb, Nat.one_shiftLeft, Nat.mod_eq_of_lt (by scalar_tac)]
    step with take_bit_spec _ _ a _ hi hb hs as ⟨r, hr⟩
    exact ⟨_, rfl, hr⟩
  · intro it it' s e hs
    unfold circuit.hot.on_sets_loop.body
    simp only [e, bind_tc_ok]
    refine spec_ok _ |>.2 ⟨_, rfl, (hn ▸ hs).congr fun j hj => ?_⟩
    simp only [hot_all a hj, Mapping.whole, Mapping.size, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj, mul_zero, zero_add]

@[step] theorem one_hot_spec (x : Slice U64) (n : ℕ) (f : ℕ → Fp) (h : Fps x.val n f) :
    circuit.hot.one_hot x ⦃ r => Fps r.val n (Mapping.oneHot.apply n f) ⦄ := by
  unfold circuit.hot.one_hot circuit.hot.one_hot_loop
  step as ⟨z, hz⟩
  step as ⟨c, hc⟩
  have hc : c.val = n / Mapping.oneHot.size := by rw [hc, hz, ← h.1]; rfl
  have hn : n ≤ Usize.max := by have := h.1; scalar_tac
  refine span_loop _ (fun k (s : Slice U64) => Fps s.val n (upTo .oneHot f k)) _ _ _ _ (by simp) (upTo_zero _ h) ?_ ?_
  · intro b it it' s _ hb e hs
    have hb : b.val < n / Mapping.oneHot.size := hc ▸ hb
    have le : 128 * (b.val + 1) ≤ n := block_le _ hb
    have len := hs.1
    unfold circuit.hot.one_hot_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨p, hp⟩
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨q, hq⟩
    step as ⟨i4, h4⟩
    have h1 : i1.val = 128 * b.val := by rw [h1, hp]
    have h4 : i4.val = 128 * (b.val + 1) := by rw [h4, hq, h2]
    step as ⟨u, back, hu, _, hback⟩
    have fu : Fps u.val 128 fun i => f (128 * b.val + i) := by rw [hu, h1, h4]; exact upTo_block .oneHot hs hb
    step with on_sets_spec _ _ fu as ⟨r, hr⟩
    refine ⟨_, rfl, ?_⟩
    rw [hback, Slice.setSlice!_val, h1]
    exact upTo_step .oneHot hs hb hr
  · intro it it' s e hs
    unfold circuit.hot.one_hot_loop.body
    simp only [e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, upTo_all _ (hc ▸ hs)⟩
end Refine.MoulinMajorityFull.Circ
