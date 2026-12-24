import Refine.RimeEarned.Proof.Test.Words
/-! # The product of a challenge with a rest -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
open ControlFlow Basics Signed Fx
namespace Exact
/-- Coefficient i of X^e a. -/
def spun (a : ℕ → ℤ) (e i : ℕ) : ℤ := if e ≤ i then a (i - e) else -a (256 + i - e)
omit [rime_earned.Ext] in section
theorem spun_turn (z : R) (a : ℕ → ℤ) {i : ℕ} (hi : i < 256) :
    ∑ e ∈ range 256, co z e * spun a e i = ∑ b ∈ range 256, turn z i b * a b := by
  refine sum_nbij' (fun b => if b ≤ i then i - b else 256 + i - b) (fun a => if a ≤ i then i - a else 256 + i - a) ?_ ?_ ?_ ?_ ?_
  all_goals simp only [mem_range]
  · intro b hb; split_ifs <;> omega
  · intro b hb; split_ifs <;> omega
  · intro b hb; split_ifs <;> omega
  · intro b hb; split_ifs <;> omega
  · intro b hb
    unfold turn spun
    by_cases c : b ≤ i
    · rw [if_pos c, if_pos c, if_pos (by omega), show i - (i - b) = b by omega]
    · rw [if_neg c, if_neg c, if_neg (by omega), show 256 + i - (256 + i - b) = b by omega]; ring
theorem add64' (a b : I64) : (core.num.I64.wrapping_add a b).val ≡ a.val + b.val [ZMOD 2 ^ 64] := by
  rw [core.num.I64.wrapping_add_val_eq]; exact bmod_mod _ (2 ^ 64)
theorem sub64' (a b : I64) : (core.num.I64.wrapping_sub a b).val ≡ a.val - b.val [ZMOD 2 ^ 64] := by
  rw [core.num.I64.wrapping_sub_val_eq]; exact bmod_mod _ (2 ^ 64)
theorem mul64' (a b : I64) : (core.num.I64.wrapping_mul a b).val ≡ a.val * b.val [ZMOD 2 ^ 64] := by
  rw [core.num.I64.wrapping_mul_val_eq]; exact bmod_mod _ (2 ^ 64)
theorem exact64 {r : I64} {z : ℤ} (h : r.val ≡ z [ZMOD 2 ^ 64]) (hz : |z| < 2 ^ 63) : r.val = z := by
  have b : -2 ^ 63 ≤ r.val ∧ r.val < 2 ^ 63 := r.hBounds
  rw [abs_lt] at hz
  unfold Int.ModEq at h
  omega
theorem set_at (a : Long) (i : Usize) (v : I64) (j : ℕ) (hi : i.val < 256) :
    ((a.set i v).val[j]!) = if j = i.val then v else a.val[j]! := by
  rw [Array.set_val_eq, get_set _ _ _ _ (by simpa using hi)]
end
theorem add_turned_spec (sum a : Long) (e : Usize) (he : e.val < 256) (sign : I64) : test.add_turned sum a e sign ⦃ r => ∀ i < 256,
    (r.val[i]!).val ≡ (sum.val[i]!).val + sign.val * spun (fun j => (a.val[j]!).val) e.val i [ZMOD 2 ^ 64] ⦄ := by
  unfold test.add_turned test.add_turned_loop0 test.add_turned_loop1
  step as ⟨n, hn⟩
  refine spec_bind (Pₘ := fun r : Long => ∀ i < 256, (r.val[i]!).val ≡ (sum.val[i]!).val +
    (if e.val ≤ i then sign.val * (a.val[i - e.val]!).val else 0) [ZMOD 2 ^ 64]) ?_ fun s1 h1 => ?_
  · refine index_loop _ (fun k (r : Long) => ∀ i < 256, (r.val[i]!).val ≡ (sum.val[i]!).val +
      (if e.val ≤ i ∧ i < e.val + k then sign.val * (a.val[i - e.val]!).val else 0) [ZMOD 2 ^ 64]) _ _ _ _ (by simp)
      (fun i _ => by rw [if_neg (by simp), add_zero]) ?_ ?_
    · rintro j it it' r hj en h
      simp only [test.add_turned_loop0.body, en, bind_tc_ok, lift]
      step as ⟨p, hp⟩
      refine spec_bind (array_index r p (by simp; omega)) fun u hu => spec_bind (array_index a j (by simp; omega)) fun v hv => ?_
      step as ⟨p', hp'⟩
      step as ⟨r', hr⟩
      refine ⟨_, rfl, fun i hi => ?_⟩
      rw [hr, set_at _ _ _ _ (by omega)]
      by_cases c : i = p'.val
      · have := h i hi
        rw [if_neg (by omega), add_zero] at this
        rw [if_pos c, if_pos (by omega), show i - e.val = j.val by omega, ← hv, mul_comm sign.val]
        refine (add64' _ _).trans (Int.ModEq.add ?_ (mul64' _ _))
        rwa [hu, hp, ← hp', ← c]
      · rw [if_neg c]
        have := h i hi
        rwa [if_congr (show e.val ≤ i ∧ i < e.val + j.val ↔ e.val ≤ i ∧ i < e.val + (j.val + 1) by omega) rfl rfl] at this
    · rintro it it' r en h
      simp only [test.add_turned_loop0.body, en, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, fun i hi => ?_⟩
      have := h i hi
      rwa [if_congr (show e.val ≤ i ∧ i < e.val + n.val ↔ e.val ≤ i by omega) rfl rfl] at this
  step as ⟨n', hn'⟩
  refine index_loop _ (fun k (r : Long) => n'.val ≤ k ∧ ∀ i < 256, (r.val[i]!).val ≡ (s1.val[i]!).val -
    (if i + 256 < e.val + k then sign.val * (a.val[256 + i - e.val]!).val else 0) [ZMOD 2 ^ 64]) _ _ _ _ (by simp; omega)
    ⟨le_rfl, fun i _ => by rw [if_neg (by omega), sub_zero]⟩ ?_ ?_
  · rintro j it it' r hj en ⟨lj, h⟩
    have hj : j.val < 256 := hj
    simp only [test.add_turned_loop1.body, en, bind_tc_ok, lift]
    step as ⟨p, hp⟩
    step as ⟨q, hq⟩
    refine spec_bind (array_index r q (by simp; omega)) fun u hu => spec_bind (array_index a j (by simp; omega)) fun v hv => ?_
    step as ⟨p', hp'⟩
    step as ⟨q', hq'⟩
    step as ⟨r', hr⟩
    refine ⟨_, rfl, by omega, fun i hi => ?_⟩
    rw [hr, set_at _ _ _ _ (by omega)]
    by_cases c : i = q'.val
    · have := h i hi
      rw [if_neg (by omega), sub_zero] at this
      rw [if_pos c, if_pos (by omega), show 256 + i - e.val = j.val by omega, ← hv, mul_comm sign.val]
      refine (sub64' _ _).trans (Int.ModEq.sub ?_ (mul64' _ _))
      rwa [hu, show q.val = i by omega]
    · rw [if_neg c]
      have := h i hi
      rwa [if_congr (show i + 256 < e.val + j.val ↔ i + 256 < e.val + (j.val + 1) by omega) rfl rfl] at this
  · rintro it it' r en ⟨-, h⟩
    simp only [test.add_turned_loop1.body, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, fun i hi => ((h i hi).trans ((h1 i hi).sub_right _)).trans ?_⟩
    unfold spun
    by_cases c : e.val ≤ i
    · rw [if_pos c, if_pos c, if_neg (by simp; omega), sub_zero]
    · rw [if_neg c, if_neg c, if_pos (by simp; omega), add_zero, mul_neg, sub_eq_add_neg]
/-- The words of a challenge. -/
theorem ball_word {c z} (hc : IsBall c z) {e : ℕ} (he : e < 256) :
    ((c.val[e]!).val = 1 ↔ co z e = 1) ∧ ((c.val[e]!).val = 8380416 ↔ co z e = -1) := by
  have h1 := congrArg (·[e]'he) hc.centre
  have h2 : (c.val[e]!).val < 8380417 := hc.1 e he
  simp only [Mldsa.centre1, rq, Vector.getElem_map, Vector.getElem_ofFn] at h1
  rw [ZMod.val_cast_of_lt h2] at h1
  rw [co, getElem!_pos z e he, ← h1]
  simp only [modpm, q]
  constructor <;> constructor <;> intro h <;> first | (rw [h]; decide) | (revert h; split_ifs <;> omega)
theorem add_product_spec {c z} (hc : IsBall c z) (sum a : Long) : test.add_product sum c a ⦃ r => ∀ i < 256,
    (r.val[i]!).val ≡ (sum.val[i]!).val + ∑ b ∈ range 256, turn z i b * (a.val[b]!).val [ZMOD 2 ^ 64] ⦄ := by
  unfold test.add_product test.add_product_loop
  refine index_loop _ (fun k (r : Long) => ∀ i < 256, (r.val[i]!).val ≡ (sum.val[i]!).val +
    ∑ e ∈ range k, co z e * spun (fun j => (a.val[j]!).val) e i [ZMOD 2 ^ 64]) _ _ _ _ (by simp) (fun i _ => by simp) ?_ ?_
  · rintro e it it' r he en h
    have he : e.val < 256 := he
    obtain ⟨w1, w2⟩ := ball_word hc he
    simp only [test.add_product_loop.body, en, bind_tc_ok]
    have next (r' : Long) (s : ℤ) (hs : co z e.val = s) (h' : ∀ i < 256,
        (r'.val[i]!).val ≡ (r.val[i]!).val + s * spun (fun j => (a.val[j]!).val) e.val i [ZMOD 2 ^ 64]) : ∀ i < 256,
        (r'.val[i]!).val ≡ (sum.val[i]!).val + ∑ e ∈ range (e.val + 1), co z e * spun (fun j => (a.val[j]!).val) e i [ZMOD 2 ^ 64] :=
      fun i hi => by rw [sum_range_succ, ← add_assoc, hs]; exact (h' i hi).trans ((h i hi).add_right _)
    refine spec_bind (array_index c e he) fun u hu => ?_
    split_ifs with c1
    · refine spec_bind (add_turned_spec r a e he _) fun r' h' => (spec_ok _).2 ⟨_, rfl, next r' 1 (w1.1 (by rw [← hu, c1]; rfl)) h'⟩
    · refine spec_bind (array_index c e he) fun v hv => ?_
      have := Mldsa.Q_val
      step as ⟨t, ht⟩
      have ht : t.val = 8380416 := by rw [ht, this]
      split_ifs with c2
      · exact spec_bind (add_turned_spec r a e he _) fun r' h' => (spec_ok _).2 ⟨_, rfl, next r' (-1) (w2.1 (by rw [← hv, c2, ht])) h'⟩
      · refine (spec_ok _).2 ⟨_, rfl, next r 0 ?_ fun i _ => by simp⟩
        rcases hc.2.2.1 e.val he with k | k | k
        · exact absurd (UScalar.eq_of_val_eq (by rw [hv, w2.2 k, ht])) c2
        · exact k
        · exact absurd (UScalar.eq_of_val_eq (by rw [hu, w1.2 k]; rfl)) c1
  · rintro it it' r en h
    simp only [test.add_product_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun i hi => by rw [← spun_turn z _ hi]; exact h i hi⟩
omit [rime_earned.Ext] in
theorem clone_long (a : Long) : (core.clone.CloneArray 256#usize core.clone.CloneI64).clone a = ok a := by
  obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneI64 a fun _ _ => rfl)
  exact e
theorem shift_spec {c z} (hc : IsBall c z) (v : Slice Long) {n X} (hv : Holds n v.val X) (hX : Within (256 * n) (2 ^ 56) X) :
    test.shift c v ⦃ w => Holds n w.val (times z X) ⦄ := by
  unfold test.shift test.shift_loop
  have hW := times_within hc.2.2 hX
  have la : v.len.val = n := by simpa using hv.1
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ (clone_long _)) fun o ⟨eo, lo⟩ => ?_
  step as ⟨o', eo'⟩
  refine index_loop _ (fun k (o : alloc.vec.Vec Long) => o.val.length = n ∧ ∀ l < n, ∀ i < 256,
    ((o.val[l]!).val[i]!).val = if l < k then times z X (256 * l + i) else 0) _ _ _ _ (by simp) ⟨by rw [eo', ← la]; exact lo, ?_⟩ ?_ ?_
  · intro l hl j hj
    rw [eo', eo, getElem!_pos _ l (by rw [List.length_replicate]; omega), List.getElem_replicate]
    rw [if_neg (by simp), Array.repeat_val, getElem!_pos _ j (by rw [List.length_replicate]; exact hj), List.getElem_replicate]; rfl
  · rintro l it it' o hl e ⟨a1, a2⟩
    simp only [test.shift_loop.body, e, bind_tc_ok]
    refine spec_bind (vec_write o l (by omega)) ?_
    rintro ⟨s, back⟩ ⟨es, hb⟩
    refine spec_bind (slice_read v l (by rw [hv.1]; omega)) fun a ea => ?_
    refine spec_bind (add_product_spec hc s a) fun r hr => (spec_ok _).2 ⟨_, rfl, by simp [hb, a1], fun k hk i hi => ?_⟩
    rw [hb, list_set _ _ _ _ (by omega)]
    by_cases c : k = l.val
    · rw [if_pos c, if_pos (by omega)]
      have s0 := a2 l.val (by omega) i hi
      rw [if_neg (by omega), ← es] at s0
      have := hr i hi
      rw [s0, zero_add] at this
      have e' : ∑ b ∈ range 256, turn z i b * (a.val[b]!).val = times z X (256 * k + i) := by
        rw [times, show (256 * k + i) % 256 = i by omega, show (256 * k + i) / 256 = k by omega, c]
        exact sum_congr rfl fun b hb => by rw [ea, hv.at (by omega) (mem_range.1 hb)]
      exact exact64 (e' ▸ this) ((hW _ (by omega)).trans_lt (by norm_num))
    · rw [if_neg c, a2 k hk i hi]
      exact if_congr (by omega) rfl rfl
  · rintro it it' o e ⟨a1, a2⟩
    simp only [test.shift_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, .of_at a1 fun l hl i hi => by rw [a2 l hl i hi, if_pos (by omega)]⟩
end Exact
end Refine.RimeEarned
