import Refine.MoulinMajorityFull.Proof.SlotsBase
import Refine.MoulinMajorityFull.Proof.SlotsMath
import Rust.MoulinMajorityFull.Funs.Ntt
open Moulin
open moulin_majority_full.ntt
namespace Refine.MoulinMajorityFull.Circ
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Moulin.Proof Refine.MoulinMajorityFull.Slots Finset

theorem n_val : N.val = 256 := by unfold N; rfl

theorem scale_spec (x : Slice U64) (y : Std.Array U64 256#usize) (f g : ℕ → Fp) (h : Fps x.val 256 f) (hy : Fps y.val 256 g) :
    scale x y ⦃ r => Fps r.val 256 fun i => f i * g i ⦄ := by
  unfold scale scale_loop
  refine span_loop _ (fun k (s : Slice U64) => Fps s.val 256 fun j => if j < k then f j * g j else f j) _ _ _ _
    (by simp) (h.congr fun _ _ => by simp) ?_ ?_
  · intro i it it' s _ hi e hs
    have hi : i.val < 256 := n_val ▸ hi
    have len := hs.1
    unfold scale_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    have fu : Fp1 u (f i.val) := by simpa [hu] using hs.get (i := i.val) (by omega)
    have fv : Fp1 v (g i.val) := hv ▸ hy.get _
    step with mul_spec _ _ _ _ fu fv as ⟨w, hw⟩
    step as ⟨s', hs'⟩
    refine ⟨_, rfl, ?_⟩
    rw [hs', Slice.set_val_eq]
    refine (hs.set i.val hw).congr fun j _ => ?_
    by_cases c : j = i.val
    · rw [if_pos c, if_pos (by omega), c]
    · rw [if_neg c]; simp only [show j < i.val + 1 ↔ j < i.val by omega]
  · intro it it' s e hs
    unfold scale_loop.body
    simp only [e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, hs.congr fun j hj => if_pos (by rw [n_val]; omega)⟩

def joinedTo (w : ℕ → Fp) (f : ℕ → Fp) (s m k g : ℕ) : Fp :=
  if s ≤ g ∧ g < s + k then f g + f (g + m) * w (g - s)
  else if s + m ≤ g ∧ g < s + m + k then f (g - m) - f g * w (g - m - s) else f g

theorem butterflies_spec (x : Slice U64) (start len stp : Usize) (roots : Std.Array U64 128#usize) (f g : ℕ → Fp)
    (h : Fps x.val 256 f) (hr : Fps roots.val 128 g) (h1 : start.val + 2 * len.val ≤ 256) (h2 : len.val * stp.val = 128) :
    butterflies x start len stp roots ⦃ r =>
      Fps r.val 256 (joinedTo (fun j => g (j * stp.val)) f start.val len.val len.val) ⦄ := by
  unfold butterflies butterflies_loop
  refine span_loop _ (fun k (s : Slice U64) => Fps s.val 256 (joinedTo (fun j => g (j * stp.val)) f start.val len.val k)) _ _ _ _
    (by simp) (h.congr fun _ _ => by rw [joinedTo, if_neg (by simp), if_neg (by simp)]) ?_ ?_
  · intro j it it' s _ hj e hs
    have len1 := hs.1
    have js : j.val * stp.val < 128 := by
      rw [← h2]; exact Nat.mul_lt_mul_of_pos_right hj (Nat.pos_of_ne_zero fun z => by simp [z] at h2)
    unfold butterflies_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨a, ha⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨b, hb⟩
    step as ⟨i3, hi3⟩
    step as ⟨c, hc⟩
    have fa : Fp1 a (f (start.val + j.val)) := by
      have := hs.get (i := i.val) (by omega)
      rwa [← ha, joinedTo, if_neg (by omega), if_neg (by omega), hi] at this
    have fb : Fp1 b (f (start.val + j.val + len.val)) := by
      have := hs.get (i := i2.val) (by omega)
      rwa [← hb, joinedTo, if_neg (by omega), if_neg (by omega), show i2.val = start.val + j.val + len.val by omega] at this
    have fc : Fp1 c (g (j.val * stp.val)) := hi3 ▸ hc ▸ hr.get _
    step with mul_spec _ _ _ _ fb fc as ⟨t, ht⟩
    step with add_spec _ _ _ _ fa ht as ⟨u, hu⟩
    step as ⟨i4, hi4⟩
    step as ⟨x1, hx1⟩
    step with sub_spec _ _ _ _ fa ht as ⟨v, hv⟩
    step as ⟨i5, hi5⟩
    step as ⟨i6, hi6⟩
    have len2 : x1.val.length = 256 := by rw [hx1]; simpa using len1
    step as ⟨s', hs'⟩
    refine ⟨_, rfl, ?_⟩
    rw [hs', hx1, Slice.set_val_eq, Slice.set_val_eq]
    refine ((hs.set i4.val hu).set i6.val hv).congr fun k _ => ?_
    unfold joinedTo
    by_cases c6 : k = i6.val
    · rw [if_pos c6, if_neg (by omega), if_pos (by omega), show k - len.val = start.val + j.val by omega,
        show k = start.val + j.val + len.val by omega, add_tsub_cancel_left]
    by_cases c4 : k = i4.val
    · rw [if_neg c6, if_pos c4, if_pos (by omega), show k = start.val + j.val by omega, add_tsub_cancel_left]
    · rw [if_neg c6, if_neg c4]
      simp only [show (start.val ≤ k ∧ k < start.val + (j.val + 1)) ↔ (start.val ≤ k ∧ k < start.val + j.val) by omega,
        show (start.val + len.val ≤ k ∧ k < start.val + len.val + (j.val + 1)) ↔
          (start.val + len.val ≤ k ∧ k < start.val + len.val + j.val) by omega]
  · intro it it' s e hs
    unfold butterflies_loop.body
    simp only [e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, hs⟩

theorem joined_block {m b : ℕ} (m0 : 0 < m) (w f : ℕ → Fp) (k : ℕ) :
    let L := Slots.layer m (fun j x y => x + y * w j) (fun j x y => x - y * w j) f
    joinedTo w (fun j => if j < 2 * m * b then L j else f j) (2 * m * b) m m k = if k < 2 * m * (b + 1) then L k else f k := by
  intro L
  unfold joinedTo
  rw [mul_add, mul_one]
  have e (x : ℕ) : (2 * m * b + x) % m = x % m := by rw [show 2 * m * b + x = m * (2 * b) + x by ring, Nat.mul_add_mod]
  split
  · next h =>
    obtain ⟨x, rfl⟩ : ∃ x, k = 2 * m * b + x := ⟨k - 2 * m * b, by omega⟩
    have hx : x < m := by omega
    simp only [if_neg (show ¬ 2 * m * b + x < 2 * m * b by omega), if_neg (show ¬ 2 * m * b + x + m < 2 * m * b by omega),
      if_pos (show 2 * m * b + x < 2 * m * b + 2 * m by omega), L, Slots.layer, Nat.mul_add_mod, Nat.mod_eq_of_lt (show x < 2 * m by omega),
      if_pos hx, e, Nat.mod_eq_of_lt hx, add_tsub_cancel_left]
  split
  · next h =>
    obtain ⟨x, rfl⟩ : ∃ x, k = 2 * m * b + (x + m) := ⟨k - 2 * m * b - m, by omega⟩
    have hx : x < m := by omega
    simp only [if_neg (show ¬ 2 * m * b + (x + m) - m < 2 * m * b by omega), if_neg (show ¬ 2 * m * b + (x + m) < 2 * m * b by omega),
      if_pos (show 2 * m * b + (x + m) < 2 * m * b + 2 * m by omega), L, Slots.layer, Nat.mul_add_mod,
      Nat.mod_eq_of_lt (show x + m < 2 * m by omega), if_neg (show ¬ x + m < m by omega), e, Nat.add_mod_right, Nat.mod_eq_of_lt hx,
      show 2 * m * b + (x + m) - m - 2 * m * b = x by omega]
  · by_cases c : k < 2 * m * b
    · simp only [if_pos c, if_pos (show k < 2 * m * b + 2 * m by omega)]
    · simp only [if_neg c, if_neg (show ¬ k < 2 * m * b + 2 * m by omega)]

theorem layer_spec (x : Slice U64) (len : Usize) (roots : Std.Array U64 128#usize) (f g : ℕ → Fp) (t : ℕ) (ht : t < 8)
    (hl : len.val = 2 ^ t) (h : Fps x.val 256 f) (hr : Fps roots.val 128 g) :
    ntt.layer x len roots ⦃ r => Fps r.val 256 (Slots.layer (2 ^ t) (fun j x y => x + y * g (j * (128 / 2 ^ t)))
      (fun j x y => x - y * g (j * (128 / 2 ^ t))) f) ⦄ := by
  have facts : ∀ t < 8, 2 ^ t * (128 / 2 ^ t) = 128 ∧ 256 / (2 * 2 ^ t) = 128 / 2 ^ t ∧ 2 ^ t ≤ 128 := by decide
  obtain ⟨f1, f2, f3⟩ := facts t ht
  have m0 : 0 < 2 ^ t := by positivity
  unfold ntt.layer layer_loop
  step as ⟨d, hd⟩
  step as ⟨st, hst⟩
  rw [n_val, hd, hl, f2] at hst
  generalize 2 ^ t = m at *
  rw [← hst] at f1 ⊢
  refine span_loop _ (fun b (s : Slice U64) => Fps s.val 256 fun j => if j < 2 * m * b then
    Slots.layer m (fun j x y => x + y * g (j * st.val)) (fun j x y => x - y * g (j * st.val)) f j else f j) _ _ _ _
    (by simp) (h.congr fun _ _ => by simp) ?_ ?_
  · intro b it it' s _ hb e hs
    have le : m * (b.val + 1) ≤ 128 := f1 ▸ Nat.mul_le_mul_left m hb
    rw [mul_add, mul_one] at le
    unfold layer_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨i, hi⟩
    have ib : i.val * b.val = 2 * (m * b.val) := by rw [hi, hl]; ring
    step as ⟨i1, hi1⟩
    step with butterflies_spec s i1 len st _ _ _ hs hr (by omega) (by rw [hl, f1]) as ⟨r, hr'⟩
    refine ⟨_, rfl, hr'.congr fun k _ => ?_⟩
    rw [hl, show i1.val = 2 * m * b.val by rw [hi1, ib]; ring]
    exact joined_block m0 (fun j => g (j * st.val)) f k
  · intro it it' s e hs
    unfold layer_loop.body
    simp only [e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, hs.congr fun j hj => if_pos (by rw [mul_assoc, f1]; omega)⟩
end Refine.MoulinMajorityFull.Circ
