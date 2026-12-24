import Refine.MoulinMajorityFull.Proof.SlotsCyclic
open Moulin
open moulin_majority_full.ntt
namespace Refine.MoulinMajorityFull.Circ
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Moulin.Proof Refine.MoulinMajorityFull.Slots Finset

theorem shl_small {x k : ℕ} (hx : x < 256) (hk : k ≤ 4) : x <<< k % Usize.size = x <<< k := by
  refine Nat.mod_eq_of_lt ?_
  have : 2 ^ k ≤ 2 ^ 4 := Nat.pow_le_pow_right (by omega) hk
  have : x * 2 ^ k ≤ 256 * 2 ^ 4 := Nat.mul_le_mul hx.le this
  rw [Nat.shiftLeft_eq]; scalar_tac
theorem and_small (x : ℕ) {k : ℕ} (hk : k < 256) : x &&& k < 256 := Nat.and_le_right.trans_lt hk

theorem reversed_spec (i : Usize) : reversed i ⦃ r => r.val = brv i.val ⦄ := by
  unfold reversed
  have nb : 4 < System.Platform.numBits := by rcases System.Platform.numBits_eq with e | e <;> omega
  have nb1 : 1 < System.Platform.numBits := by omega
  have nb2 : 2 < System.Platform.numBits := by omega
  simp only [lift, bind_tc_ok]
  step as ⟨a, ha, _⟩
  step as ⟨b, hb, _⟩
  step as ⟨c, hc, _⟩
  step as ⟨d, hd, _⟩
  step as ⟨e, he, _⟩
  step as ⟨f, hf, _⟩
  simp only [UScalar.val_and, UScalar.val_or] at *
  rw [shl_small (and_small _ (by simp)) (by simp)] at ha hc he
  rw [he, hf, hc, hd, ha, hb]
  simp [brv]

def swapped (f : ℕ → Fp) (k g : ℕ) : Fp := if g < k ∨ brv g < k then f (brv g) else f g

theorem permute_spec (x : Slice U64) (f : ℕ → Fp) (h : Fps x.val 256 f) :
    permute x ⦃ r => Fps r.val 256 fun k => f (brv k) ⦄ := by
  unfold permute permute_loop
  refine span_loop _ (fun k (s : Slice U64) => Fps s.val 256 (swapped f k)) _ _ _ _
    (by simp) (h.congr fun _ _ => by simp [swapped]) ?_ ?_
  · intro i it it' s _ hi e hs
    have hi : i.val < 256 := n_val ▸ hi
    have len := hs.1
    have b1 := brv_lt i.val hi
    have b2 := brv_brv i.val hi
    unfold permute_loop.body
    simp only [e, bind_tc_ok]
    step with reversed_spec as ⟨j, hj⟩
    split
    · next lt =>
      have lt : i.val < brv i.val := hj ▸ lt
      step as ⟨s', l, a, b, c⟩
      refine ⟨_, rfl, l.trans len, fun k hk => ?_⟩
      have bk := brv_brv k hk
      unfold swapped
      by_cases c1 : k = i.val
      · rw [c1, a, if_pos (.inl (by omega)), hj]
        have := hs.2 _ b1
        rwa [swapped, b2, if_neg (by omega)] at this
      by_cases c2 : k = j.val
      · rw [c2, b, hj, b2, if_pos (.inr (by omega))]
        have := hs.2 _ hi
        rwa [swapped, if_neg (by omega)] at this
      · have c3 : brv k ≠ i.val := fun z => c2 (by rw [hj, ← z, bk])
        rw [c k c1 c2]
        simpa only [swapped, show (k < i.val + 1 ∨ brv k < i.val + 1) ↔ (k < i.val ∨ brv k < i.val) by omega] using hs.2 k hk
    · next ge =>
      have ge : brv i.val ≤ i.val := by rw [← hj]; scalar_tac
      refine spec_ok _ |>.2 ⟨_, rfl, hs.congr fun k hk => ?_⟩
      have bk := brv_brv k hk
      unfold swapped
      by_cases c : k < i.val ∨ brv k < i.val
      · rw [if_pos c, if_pos (by omega)]
      by_cases c' : k = i.val ∨ brv k = i.val
      · have : brv k = k := by
          rcases c' with z | z
          · rw [z] at c ⊢; omega
          · rw [z] at bk; omega
        rw [if_neg c, this, ite_self]
      · rw [if_neg c, if_neg (by omega)]
  · intro it it' s e hs
    unfold permute_loop.body
    simp only [e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, hs.congr fun j hj => if_pos (.inl (n_val ▸ hj))⟩

theorem cyclic_spec (x : Slice U64) (roots : Std.Array U64 128#usize) (f : ℕ → Fp) (w : Fp) (hw : w ^ 128 = -1)
    (h : Fps x.val 256 f) (hr : Fps roots.val 128 (w ^ ·)) :
    cyclic x roots ⦃ r => Fps r.val 256 fun k => ∑ i ∈ range 256, f i * w ^ (i * k) ⦄ := by
  unfold cyclic cyclic_loop
  step with permute_spec _ _ h as ⟨y, hy⟩
  refine loop.spec_decr_nat (fun z => 256 - z.2.val)
    (fun z => ∃ t ≤ 8, z.2.val = 2 ^ t ∧ Fps z.1.val 256 (stage w f (2 ^ t))) _ _ _ ?_
    ⟨0, by omega, rfl, hy.congr fun k _ => by rw [pow_zero, stage_one]⟩
  rintro ⟨s, len⟩ ⟨t, ht, hl, hs⟩
  dsimp only at hl hs
  unfold cyclic_loop.body
  dsimp only
  split
  · next lt =>
    have lt : 2 ^ t < 2 ^ 8 := by have : len.val < N.val := lt; rwa [n_val, hl] at this
    have t8 : t < 8 := (Nat.pow_lt_pow_iff_right (by omega)).1 lt
    step with layer_spec s len roots _ _ t t8 hl hs hr as ⟨r, hr'⟩
    step as ⟨l, hl'⟩
    have : 0 < 2 ^ t := by positivity
    refine ⟨⟨t + 1, t8, by rw [hl', hl, pow_succ], hr'.congr fun k hk => ?_⟩, by omega⟩
    rw [pow_succ, mul_comm, stage_step hw f t8 hk]
  · next ge =>
    have ge : 2 ^ 8 ≤ 2 ^ t := by have : ¬ len.val < N.val := ge; rw [n_val, hl] at this; omega
    obtain rfl : t = 8 := le_antisymm ht ((Nat.pow_le_pow_iff_right (by omega)).1 ge)
    rw [show 2 ^ 8 = 256 from rfl] at hs
    exact spec_ok _ |>.2 (hs.congr fun k hk => stage_all w f hk)
end Refine.MoulinMajorityFull.Circ
