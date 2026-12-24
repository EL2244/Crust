import Refine.Graupel.Proof.HashOracles
/-! # The PRF -/
noncomputable section
namespace Refine.Graupel.Hash
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust _root_.Graupel Finset
open Fips204.Keccak hiding State
open Refine.Mldsa (Took Gives)
open graupel_hash ControlFlow
theorem read_take (f : Stream) (n k : ℕ) (h : k ≤ n) : Refine.Mldsa.read f 0 k = (Refine.Mldsa.read f 0 n).take k :=
  List.ext_getElem (by simp [Refine.Mldsa.read, h]) fun i _ _ => by simp [Refine.Mldsa.read]
theorem noise_read (n : ℕ) (f : Stream) :
    noiseBytes (fun (i : Fin n) j b => f (320 * i + 16 * j + b)) = Refine.Mldsa.read f 0 (n * (20 * 16)) := by
  unfold noiseBytes row
  simp only [Refine.Mldsa.read, Nat.zero_add]
  exact ofFn_flat3 n 20 16 320 _ rfl rfl f id
theorem start_read (n : ℕ) (f : Stream) : List.ofFn (start f n) = Refine.Mldsa.read f 0 n := by
  simp only [Refine.Mldsa.read, Nat.zero_add]; rfl
def coinCount : Use → ℕ
  | .coinOpener | .wOpener => 48 | .unlock => 32 | .wideNoise | .responseNoise => 5 * 256 * (20 * 16)
  | .narrowNoise => 6 * 256 * (20 * 16) | .valueNoise => 1 * (20 * 16) | .lockNoise => 64 * 256 * (20 * 16)
theorem coinBytes_read (i s u c) (f : Stream) :
    coinBytes u (prfAnswer (.coins i s u c) f) = Refine.Mldsa.read f 0 (coinCount u) := by
  cases u
  exacts [start_read 48 f, noise_read _ f, noise_read _ f, start_read 48 f, noise_read _ f, start_read 32 f, noise_read _ f,
    noise_read _ f]
theorem coinBytes_answer (k : Key) (i s u c) : coinBytes u (standardPrf k (.coins i s u c)) = Refine.Mldsa.read
    (kmacXof256 (List.ofFn k) (parts (prfInput (.coins i s u c)).2) (ascii "graupel/draw")) 0 (coinCount u) :=
  coinBytes_read i s u c _
def padCount : Masked → ℕ | .w => 6 * 256 | .value => 1 | .lock => 64 * 256 | .response => 5 * 256
theorem padValues_answer (k : Key) (i j m c) : padValues m (standardPrf k (.pad i j m c)) =
    draws (width (padModulus m)) (keepBelow (padModulus m))
      (kmacXof256 (List.ofFn k) (parts (prfInput (.pad i j m c)).2) (ascii (padName m))) (padCount m) 0 := by
  cases m
  exacts [vals_below _ _ _, vals_below (2 ^ 8 * P4) 1 _, vals_below _ _ _, vals_below _ _ _]

theorem prfs : Prfs own standardPrf where
  draw k i fresh word n view source length key j string u c hk hi hf hw hc hl := by
    obtain ⟨hv, hn, hs⟩ := hc
    show hash.draw k i fresh word n view source length ⦃ _ ⦄
    unfold hash.draw
    step with new_spec as ⟨p0, h0⟩
    step as ⟨c1, ec1⟩
    step with party_spec _ _ _ ec1 hi as ⟨a1, n1⟩
    step as ⟨s1, e1⟩
    step with with_spec _ _ h0 (by simp) (show bytes s1.val = _ by rw [e1, to_slice_val, n1]) (by simp [party, two]) as ⟨p1, h1⟩
    step with with_spec _ _ h1 (by simp) hf (by simp) as ⟨p2, h2⟩
    step with with_spec _ _ h2 (by simp) hw ((useName_le u).trans (by norm_num)) as ⟨p3, h3⟩
    step with number_spec _ (hn.trans_lt (c.attempt.2.trans (by norm_num))) as ⟨a4, n4⟩
    step as ⟨s4, e4⟩
    step with with_spec _ _ h3 (by simp) (show bytes s4.val = _ by rw [e4, to_slice_val, n4, hn]) (by simp [two]) as ⟨p4, h4⟩
    step as ⟨s5, e5⟩
    step with with_spec _ _ h4 (by simp) (show bytes s5.val = _ by rw [e5, to_slice_val, dig_bytes]) (by simp) as ⟨p5, h5⟩
    step with source_spec as ⟨a6, n6⟩
    step as ⟨s6, e6⟩
    step with with_spec _ _ h5 (by simp) (show bytes s6.val = _ by rw [e6, to_slice_val, n6, hs]) (by simp) as ⟨p6, h6⟩
    rw [hv] at h6
    step as ⟨v, ev⟩
    step as ⟨z, ez⟩
    step with kmac_spec k hash.label.DRAW _ "graupel/draw" key hk h6 (by unfold hash.label.DRAW; decide) (by decide) as ⟨t, ht⟩
    simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
    step as ⟨t', y, ly, hy, _⟩
    have ls : z.val.slice.val.length = length.val := by rw [ez]; exact (congrArg List.length ev).trans (by simp)
    rw [coinBytes_answer] at hl ⊢
    rw [← read_take _ _ _ (by simpa [Refine.Mldsa.read] using hl), ← ls]
    exact hy
  pad k word low high view n source count modulus key i j m c hk hw hi hj hc hm hl := by
    obtain ⟨hv, hn, hs⟩ := hc
    show hash.pad k word low high view n source count modulus ⦃ _ ⦄
    unfold hash.pad
    step with new_spec as ⟨p0, h0⟩
    step as ⟨c1, ec1⟩
    step with party_spec _ _ _ ec1 hi as ⟨a1, n1⟩
    step as ⟨s1, e1⟩
    step with with_spec _ _ h0 (by simp) (show bytes s1.val = _ by rw [e1, to_slice_val, n1]) (by simp [party, two]) as ⟨p1, h1⟩
    step as ⟨c2, ec2⟩
    step with party_spec _ _ _ ec2 hj as ⟨a2, n2⟩
    step as ⟨s2, e2⟩
    step with with_spec _ _ h1 (by simp) (show bytes s2.val = _ by rw [e2, to_slice_val, n2]) (by simp [party, two]) as ⟨p2, h2⟩
    step as ⟨s3, e3⟩
    step with with_spec _ _ h2 (by simp) (show bytes s3.val = _ by rw [e3, to_slice_val, dig_bytes]) (by simp) as ⟨p3, h3⟩
    step with number_spec _ (hn.trans_lt (c.attempt.2.trans (by norm_num))) as ⟨a4, n4⟩
    step as ⟨s4, e4⟩
    step with with_spec _ _ h3 (by simp) (show bytes s4.val = _ by rw [e4, to_slice_val, n4, hn]) (by simp [two]) as ⟨p4, h4⟩
    step with source_spec as ⟨a5, n5⟩
    step as ⟨s5, e5⟩
    step with with_spec _ _ h4 (by simp) (show bytes s5.val = _ by rw [e5, to_slice_val, n5, hs]) (by simp) as ⟨p5, h5⟩
    rw [hv] at h5
    step with kmac_spec k word _ (padName m) key hk h5 hw (by cases m <;> decide) as ⟨t, ht⟩
    refine spec_mono (below_spec _ _ _ ht (by rw [hm]; cases m <;> decide)) fun v e => ?_
    rw [padValues_answer] at hl ⊢
    rw [e, hm, draws_take _ _ _ (by rwa [draws_length] at hl)]; rfl
  view_key k low high view target key i j l hk hi hj hl := by
    show hash.view_key k low high view target ⦃ _ ⦄
    unfold hash.view_key
    step with new_spec as ⟨p0, h0⟩
    step as ⟨c1, ec1⟩
    step with party_spec _ _ _ ec1 hi as ⟨a1, n1⟩
    step as ⟨s1, e1⟩
    step with with_spec _ _ h0 (by simp) (show bytes s1.val = _ by rw [e1, to_slice_val, n1]) (by simp [party, two]) as ⟨p1, h1⟩
    step as ⟨c2, ec2⟩
    step with party_spec _ _ _ ec2 hj as ⟨a2, n2⟩
    step as ⟨s2, e2⟩
    step with with_spec _ _ h1 (by simp) (show bytes s2.val = _ by rw [e2, to_slice_val, n2]) (by simp [party, two]) as ⟨p2, h2⟩
    step as ⟨s3, e3⟩
    step with with_spec _ _ h2 (by simp) (show bytes s3.val = _ by rw [e3, to_slice_val, dig_bytes]) (by simp) as ⟨p3, h3⟩
    step as ⟨c4, ec4⟩
    step with party_spec _ _ _ ec4 hl as ⟨a4, n4⟩
    step as ⟨s4, e4⟩
    step with with_spec _ _ h3 (by simp) (show bytes s4.val = _ by rw [e4, to_slice_val, n4]) (by simp [party, two]) as ⟨p4, h4⟩
    step with kmac_spec k hash.label.VIEW_KEY _ "graupel/view-key" key hk h4 (by unfold hash.label.VIEW_KEY; decide) (by decide)
      as ⟨t, ht⟩
    exact bytes_spec _ _ ht
end Refine.Graupel.Hash
