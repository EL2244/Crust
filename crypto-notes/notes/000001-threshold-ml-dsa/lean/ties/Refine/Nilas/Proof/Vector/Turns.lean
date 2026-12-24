import Refine.Nilas.Proof.Vector.Words
/-! # Rotations and sums -/
namespace Refine.Nilas
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust Rust.Scalar nilas Refine.Flurry

@[step] theorem rotate_spec (p : Words) (g : U16) (hp : Within q 1 [p]) (hg : g.val < 512) :
    vector.rotate p g ⦃ r => Within q 1 [r] ∧ modQ 1 [r] = rot (g.val : ZMod 512) (modQ 1 [p]) ⦄ := by
  rw [within_one] at hp
  unfold vector.rotate vector.rotate_loop0 vector.rotate_loop1
  simp only [lift, bind_tc_ok]
  step as ⟨e, ee⟩
  have he : e.val = g.val % 256 := by rw [ee]; simp
  have hge : g ≥ 256#u16 ↔ 256 ≤ g.val := by scalar_tac
  have q0 : (0#u32).val < q := by decide
  let f : ℕ → Fq := fun j => ((p.val[j]!).val : Fq)
  refine spec_bind (fill_loop _ (fun j v => v.val < q ∧ (v.val : Fq) =
    if 256 ≤ g.val then f (256 + j - e.val) else -f (256 + j - e.val)) _ _ _ (by simp) (by simp; omega) ?_ ?_) fun o1 h1 => ?_
  · intro j it it' x _ hj e' _ _
    simp only [vector.rotate_loop0.body, e', bind_tc_ok, hge]
    split_ifs with c
    · step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      have : i2.val = 256 + j.val - e.val := by omega
      step with read_spec as ⟨u, eu⟩
      step as ⟨y, ey⟩
      exact ⟨u, eu ▸ hp _ (by omega), by rw [eu, this], by rw [ey]⟩
    · step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      have : i2.val = 256 + j.val - e.val := by omega
      step with read_spec as ⟨u, eu⟩
      step with ring_sub_spec _ u q0 (eu ▸ hp _ (by omega)) as ⟨z, z1, z2⟩
      step as ⟨y, ey⟩
      exact ⟨z, z1, by rw [z2, eu, this]; simp [f], by rw [ey]⟩
  · intro it it' x e'
    simp [vector.rotate_loop0.body, e']
  refine spec_mono (fill_loop _ (fun j v => v.val < q ∧ (v.val : Fq) =
    if 256 ≤ g.val then -f (j - e.val) else f (j - e.val)) _ _ _ (by simp; omega) (by simp) ?_ ?_) fun r h2 => ?_
  · intro j it it' x h0 hj e' _ _
    have hj' : j.val < 256 := by simpa using hj
    simp only [vector.rotate_loop1.body, e', bind_tc_ok, hge]
    split_ifs with c
    · step as ⟨i2, e2⟩
      step with read_spec as ⟨u, eu⟩
      step with ring_sub_spec _ u q0 (eu ▸ hp _ (by omega)) as ⟨z, z1, z2⟩
      step as ⟨y, ey⟩
      exact ⟨z, z1, by rw [z2, eu, e2]; simp [f], by rw [ey]⟩
    · step as ⟨i2, e2⟩
      step with read_spec as ⟨u, eu⟩
      step as ⟨y, ey⟩
      exact ⟨u, eu ▸ hp _ (by omega), by rw [eu, e2], by rw [ey]⟩
  · intro it it' x e'
    simp [vector.rotate_loop1.body, e']
  have lo (j : ℕ) (hj : j < e.val) := h2.2 j (.inl hj) ▸ h1.1 j (by simp) hj
  have hi (j : ℕ) (hj : e.val ≤ j) (hj' : j < 256) := h2.1 j hj (by simpa using hj')
  refine ⟨within_one.2 fun j hj => ?_, funext fun k => ?_⟩
  · by_cases c : j < e.val
    exacts [(lo j c).1, (hi j (by omega) hj).1]
  · rw [rot_one _ hg _ f (modQ_one p), modQ_one, ← he]
    by_cases c : e.val ≤ k.val
    · rw [if_pos c]; exact (hi _ c k.isLt).2
    · rw [if_neg c]; exact (lo _ (by omega)).2

/-- The negative of a word, mod 2^b. -/
theorem neg_bits {b : ℕ} (hb : b ≤ 23) (u m : U32) (hm : m.val = 2 ^ b - 1) :
    (core.num.U32.wrapping_sub 0#u32 u &&& m).val < 2 ^ b ∧
      ((core.num.U32.wrapping_sub 0#u32 u &&& m).val : ZMod (2 ^ b)) = -(u.val : ZMod (2 ^ b)) := by
  rw [and_low hm, core.num.U32.wrapping_sub, UScalar.wrapping_sub_val_eq, Refine.Mldsa.size32]
  refine ⟨Nat.mod_lt _ (by positivity), ?_⟩
  have hu : u.val ≤ 4294967296 := by scalar_tac
  have z : ((4294967296 : ℕ) : ZMod (2 ^ b)) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).2 (pow_dvd_pow 2 (show b ≤ 32 by omega))
  rw [cast_low hb, Nat.cast_add, Nat.cast_sub hu, z]
  simp

@[step] theorem rotate_bits_spec (p : Words) (g : U16) (b : U32) (hb : b.val ≤ 23) (hp : Within (2 ^ b.val) 1 [p])
    (hg : g.val < 512) : vector.rotate_bits p g b ⦃ r => Within (2 ^ b.val) 1 [r] ∧
      modB b.val 1 [r] = rot (g.val : ZMod 512) (modB b.val 1 [p]) ⦄ := by
  rw [within_one] at hp
  unfold vector.rotate_bits vector.rotate_bits_loop0 vector.rotate_bits_loop1
  simp only [lift, bind_tc_ok]
  step as ⟨e, ee⟩
  have he : e.val = g.val % 256 := by rw [ee]; simp
  have hge : g ≥ 256#u16 ↔ 256 ≤ g.val := by scalar_tac
  refine mask_spec b hb _ _ fun m hm => ?_
  let f : ℕ → ZMod (2 ^ b.val) := fun j => ((p.val[j]!).val : ZMod (2 ^ b.val))
  refine spec_bind (fill_loop _ (fun j v => v.val < 2 ^ b.val ∧ (v.val : ZMod (2 ^ b.val)) =
    if 256 ≤ g.val then f (256 + j - e.val) else -f (256 + j - e.val)) _ _ _ (by simp) (by simp; omega) ?_ ?_) fun o1 h1 => ?_
  · intro j it it' x _ hj e' _ _
    simp only [vector.rotate_bits_loop0.body, e', bind_tc_ok, hge, lift]
    split_ifs with c
    · step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      have : i2.val = 256 + j.val - e.val := by omega
      step with read_spec as ⟨u, eu⟩
      step as ⟨y, ey⟩
      exact ⟨u, eu ▸ hp _ (by omega), by rw [eu, this], by rw [ey]⟩
    · step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      have : i2.val = 256 + j.val - e.val := by omega
      step with read_spec as ⟨u, eu⟩
      step as ⟨y, ey⟩
      exact ⟨_, (neg_bits hb u m hm).1, by rw [(neg_bits hb u m hm).2, eu, this], by rw [ey]⟩
  · intro it it' x e'
    simp [vector.rotate_bits_loop0.body, e']
  refine spec_mono (fill_loop _ (fun j v => v.val < 2 ^ b.val ∧ (v.val : ZMod (2 ^ b.val)) =
    if 256 ≤ g.val then -f (j - e.val) else f (j - e.val)) _ _ _ (by simp; omega) (by simp) ?_ ?_) fun r h2 => ?_
  · intro j it it' x h0 hj e' _ _
    have hj' : j.val < 256 := by simpa using hj
    simp only [vector.rotate_bits_loop1.body, e', bind_tc_ok, hge, lift]
    split_ifs with c
    · step as ⟨i2, e2⟩
      step with read_spec as ⟨u, eu⟩
      step as ⟨y, ey⟩
      exact ⟨_, (neg_bits hb u m hm).1, by rw [(neg_bits hb u m hm).2, eu, e2], by rw [ey]⟩
    · step as ⟨i2, e2⟩
      step with read_spec as ⟨u, eu⟩
      step as ⟨y, ey⟩
      exact ⟨u, eu ▸ hp _ (by omega), by rw [eu, e2], by rw [ey]⟩
  · intro it it' x e'
    simp [vector.rotate_bits_loop1.body, e']
  have lo (j : ℕ) (hj : j < e.val) := h2.2 j (.inl hj) ▸ h1.1 j (by simp) hj
  have hi (j : ℕ) (hj : e.val ≤ j) (hj' : j < 256) := h2.1 j hj (by simpa using hj')
  refine ⟨within_one.2 fun j hj => ?_, funext fun k => ?_⟩
  · by_cases c : j < e.val
    exacts [(lo j c).1, (hi j (by omega) hj).1]
  · rw [rot_one _ hg _ f (modB_one _ p), modB_one, ← he]
    by_cases c : e.val ≤ k.val
    · rw [if_pos c]; exact (hi _ c k.isLt).2
    · rw [if_neg c]; exact (lo _ (by omega)).2

/-- A word of size below 2^31 times a sign does not wrap. -/
theorem times_sign (u s : I32) (hu : u.val.natAbs < 2 ^ 31) (hs : s.val = 1 ∨ s.val = -1) :
    (core.num.I32.wrapping_mul u s).val = u.val * s.val := by
  rw [core.num.I32.wrapping_mul_val_eq]
  refine Int.bmod_eq_of_le ?_ ?_ <;> rcases hs with h | h <;> rw [h] <;> omega

@[step] theorem rotate_short_spec (p : Ints) (g : U16) (hp : Small (2 ^ 31) 1 [p]) (hg : g.val < 512) :
    vector.rotate_short p g ⦃ r => Small (2 ^ 31) 1 [r] ∧ intVec 1 [r] = rot (g.val : ZMod 512) (intVec 1 [p]) ⦄ := by
  rw [small_one] at hp
  unfold vector.rotate_short vector.rotate_short_loop0 vector.rotate_short_loop1
  simp only [lift, bind_tc_ok]
  step as ⟨e, ee⟩
  have he : e.val = g.val % 256 := by rw [ee]; simp
  have hge : g ≥ 256#u16 ↔ 256 ≤ g.val := by scalar_tac
  obtain ⟨s, es, hs⟩ : ∃ s : I32, (if g ≥ 256#u16 then ok (-1)#i32 else ok 1#i32) = ok s ∧
      s.val = if 256 ≤ g.val then -1 else 1 := by
    simp only [hge]; split_ifs
    exacts [⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩]
  have hs' : s.val = 1 ∨ s.val = -1 := by rw [hs]; split_ifs <;> simp
  rw [es, bind_tc_ok]
  let f : ℕ → ℤ := fun j => (p.val[j]!).val
  refine spec_bind (fill_loop _ (fun j v => v.val = f (256 + j - e.val) * -s.val) _ _ _ (by simp) (by simp; omega) ?_ ?_)
    fun o1 h1 => ?_
  · intro j it it' x _ hj e' _ _
    simp only [vector.rotate_short_loop0.body, e', bind_tc_ok, lift]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    have : i2.val = 256 + j.val - e.val := by omega
    step with read_spec as ⟨u, eu⟩
    step as ⟨t, et⟩
    · have : IScalar.min .I32 = -2147483648 := by simp [I32.min, I32.numBits]
      omega
    step as ⟨y, ey⟩
    exact ⟨_, by rw [times_sign u t (eu ▸ hp _ (by omega)) (by omega), eu, this, et], by rw [ey]⟩
  · intro it it' x e'
    simp [vector.rotate_short_loop0.body, e']
  refine spec_mono (fill_loop _ (fun j v => v.val = f (j - e.val) * s.val) _ _ _ (by simp; omega) (by simp) ?_ ?_)
    fun r h2 => ?_
  · intro j it it' x h0 hj e' _ _
    have hj' : j.val < 256 := by simpa using hj
    simp only [vector.rotate_short_loop1.body, e', bind_tc_ok, lift]
    step as ⟨i2, e2⟩
    step with read_spec as ⟨u, eu⟩
    step as ⟨y, ey⟩
    exact ⟨_, by rw [times_sign u s (eu ▸ hp _ (by omega)) hs', eu, e2], by rw [ey]⟩
  · intro it it' x e'
    simp [vector.rotate_short_loop1.body, e']
  have lo (j : ℕ) (hj : j < e.val) := h2.2 j (.inl hj) ▸ h1.1 j (by simp) hj
  have hi (j : ℕ) (hj : e.val ≤ j) (hj' : j < 256) := h2.1 j hj (by simpa using hj')
  refine ⟨small_one.2 fun j hj => ?_, funext fun k => ?_⟩
  · by_cases c : j < e.val
    · have := hp (256 + j - e.val) (by omega)
      rw [lo j c]; rcases hs' with h | h <;> rw [h] <;> simpa [f] using this
    · have := hp (j - e.val) (by omega)
      rw [hi j (by omega) hj]; rcases hs' with h | h <;> rw [h] <;> simpa [f] using this
  · rw [rot_one _ hg _ f (intVec_one p), intVec_one, ← he]
    by_cases c : e.val ≤ k.val
    · rw [if_pos c, hi _ c k.isLt, hs]; split_ifs <;> simp
    · rw [if_neg c, lo _ (by omega), hs]; split_ifs <;> simp

@[step] theorem add_bits_spec (s p : Words) (b : U32) (hb : b.val ≤ 23) :
    vector.add_bits s p b ⦃ r => Within (2 ^ b.val) 1 [r] ∧ modB b.val 1 [r] = modB b.val 1 [s] + modB b.val 1 [p] ⦄ := by
  unfold vector.add_bits vector.add_bits_loop
  refine mask_spec b hb _ _ fun m hm => ?_
  refine spec_mono (fill_loop _ (fun j v => v.val < 2 ^ b.val ∧ (v.val : ZMod (2 ^ b.val)) =
    (s.val[j]!).val + (p.val[j]!).val) _ _ _ (by simp) (by simp) ?_ ?_) fun r h => ?_
  · intro j it it' x _ hj e' _ h2
    have hj' : j.val < 256 := by simpa using hj
    simp only [vector.add_bits_loop.body, e', bind_tc_ok, lift]
    step with read_spec as ⟨u, eu⟩
    step with read_spec as ⟨w, ew⟩
    step as ⟨y, ey⟩
    rw [h2 _ (.inr le_rfl)] at eu
    refine ⟨_, ?_, ?_, by rw [ey]⟩
    · rw [and_low hm]; exact Nat.mod_lt _ (by positivity)
    · rw [and_low hm, core.num.U32.wrapping_add, UScalar.wrapping_add_val_eq, Refine.Mldsa.size32, cast_low hb, Nat.cast_add, eu, ew]
  · intro it it' x e'
    simp [vector.add_bits_loop.body, e']
  · refine ⟨within_one.2 fun j hj => (h.1 j (by simp) (by simpa using hj)).1, funext fun k => ?_⟩
    simp only [Pi.add_apply, modB_one]
    exact (h.1 k (by simp) k.isLt).2

@[step] theorem add_rotated_spec (s v : WordsK) (g : U16) (hs : Within q 6 s.val) (hv : Within q 6 v.val)
    (hg : g.val < 512) : vector.add_rotated s v g ⦃ r => Within q 6 r.val ∧
      modQ 6 r.val = modQ 6 s.val + rot (g.val : ZMod 512) (modQ 6 v.val) ⦄ := by
  rw [within_iff] at hs hv
  unfold vector.add_rotated vector.add_rotated_loop
  rw [K_val]
  refine spec_mono (fill_loop _ (fun i w => Within q 1 [w] ∧
    modQ 1 [w] = modQ 1 [s.val[i]!] + rot (g.val : ZMod 512) (modQ 1 [v.val[i]!])) _ _ _ (by simp) (by simp) ?_ ?_)
    fun r h => ?_
  · intro i it it' x _ hi e' _ h2
    have hi' : i.val < 6 := by simpa using hi
    simp only [vector.add_rotated_loop.body, e', bind_tc_ok]
    step as ⟨a, back, ea, eb⟩
    have ea' : a = s.val[i.val]! := by rw [ea, ← h2 _ (.inr le_rfl), getElem!_pos]
    step with read_spec as ⟨w, ew⟩
    step with rotate_spec w g (ew ▸ hv _ hi') hg as ⟨t, t1, t2⟩
    step with add_assign_spec a t (ea' ▸ hs _ hi') t1 as ⟨z, z1, z2⟩
    exact ⟨z, z1, by rw [z2, t2, ea', ew], by rw [eb]⟩
  · intro it it' x e'
    simp [vector.add_rotated_loop.body, e']
  · refine ⟨within_iff.2 fun j hj => (h.1 j (by simp) (by simpa using hj)).1, polyOf_ext fun k => ?_⟩
    simp only [polyOf_add, polyOf_rot, polyOf_modQ]
    exact (h.1 k (by simp) k.isLt).2

@[step] theorem add_rotated_bits_spec (s v : WordsK) (g : U16) (b : U32) (hb : b.val ≤ 23)
    (hv : Within (2 ^ b.val) 6 v.val) (hg : g.val < 512) : vector.add_rotated_bits s v g b ⦃ r =>
      Within (2 ^ b.val) 6 r.val ∧ modB b.val 6 r.val = modB b.val 6 s.val + rot (g.val : ZMod 512) (modB b.val 6 v.val) ⦄ := by
  rw [within_iff] at hv
  unfold vector.add_rotated_bits vector.add_rotated_bits_loop
  rw [K_val]
  refine spec_mono (fill_loop _ (fun i w => Within (2 ^ b.val) 1 [w] ∧ modB b.val 1 [w] =
    modB b.val 1 [s.val[i]!] + rot (g.val : ZMod 512) (modB b.val 1 [v.val[i]!])) _ _ _ (by simp) (by simp) ?_ ?_)
    fun r h => ?_
  · intro i it it' x _ hi e' _ h2
    have hi' : i.val < 6 := by simpa using hi
    simp only [vector.add_rotated_bits_loop.body, e', bind_tc_ok]
    step as ⟨a, back, ea, eb⟩
    have ea' : a = s.val[i.val]! := by rw [ea, ← h2 _ (.inr le_rfl), getElem!_pos]
    step with read_spec as ⟨w, ew⟩
    step with rotate_bits_spec w g b hb (ew ▸ hv _ hi') hg as ⟨t, t1, t2⟩
    step with add_bits_spec a t b hb as ⟨z, z1, z2⟩
    exact ⟨z, z1, by rw [z2, t2, ea', ew], by rw [eb]⟩
  · intro it it' x e'
    simp [vector.add_rotated_bits_loop.body, e']
  · refine ⟨within_iff.2 fun j hj => (h.1 j (by simp) (by simpa using hj)).1, polyOf_ext fun k => ?_⟩
    simp only [polyOf_add, polyOf_rot, polyOf_modB]
    exact (h.1 k (by simp) k.isLt).2

end Refine.Nilas
