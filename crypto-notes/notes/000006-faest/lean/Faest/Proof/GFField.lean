import Faest.Proof.GF
namespace Faest
open Lean.Grind

theorem clmul_bezout (a b : Nat) :
    ∃ g u v s t, g = clmul u a ^^^ clmul v b ∧ a = clmul s g ∧ b = clmul t g := by
  induction a using Nat.strongRecOn generalizing b with
  | _ a ih =>
    by_cases h : a = 0
    · subst h; exact ⟨b, 0, 1, 0, 1, by simp, by simp, by simp⟩
    · obtain ⟨q, hq⟩ := pmod_spec h b
      obtain ⟨g, u, v, s, t, h1, h2, h3⟩ :=
        ih (pmod b a) (Nat.lt_of_lt_of_le (pmod_lt h b) (Nat.log2_self_le h)) a
      have hr : pmod b a = clmul q a ^^^ b := by
        conv => rhs; rhs; rw [hq]
        rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
      refine ⟨g, clmul u q ^^^ v, u, t, clmul q t ^^^ s, ?_, h3, ?_⟩
      · rw [h1, hr, clmul_xor_right, clmul_xor_left, clmul_assoc, Nat.xor_assoc, Nat.xor_assoc,
          Nat.xor_comm (clmul u b)]
      · rw [clmul_xor_left, clmul_assoc, ← h3, ← h2]; exact hq

theorem eq_one_of_log2 {g : Nat} (h : g ≠ 0) (h' : g.log2 = 0) : g = 1 := by
  have := (Nat.log2_eq_iff h).1 h'; omega

/-- either `a` is invertible modulo `m`, or `m` has a factor of degree in `[1, deg a]` -/
theorem inv_or_factor {m a : Nat} (ha : a ≠ 0) :
    (∃ u, Cong m (clmul u a) 1) ∨ ∃ g t, m = clmul t g ∧ 1 ≤ g.log2 ∧ g.log2 ≤ a.log2 := by
  obtain ⟨g, u, v, s, t, h1, h2, h3⟩ := clmul_bezout a m
  have hg : g ≠ 0 := by rintro rfl; simp at h2; exact ha h2
  have hs : s ≠ 0 := by rintro rfl; simp at h2; exact ha h2
  by_cases h : g.log2 = 0
  · left; refine ⟨u, v, ?_⟩
    rw [← eq_one_of_log2 hg h, h1, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  · right; refine ⟨g, t, h3, by omega, ?_⟩
    rw [h2, log2_clmul hs hg]; omega

namespace GF
variable {n : Nat}

theorem toNat_ne_zero {a : GF n} (h : a ≠ 0) : a.val.toNat ≠ 0 := fun e => h (ext_toNat (by simpa using e))

theorem ofNat_cong (u : Nat) : ∃ b : GF n, Cong (modulus n) b.val.toNat u := by
  refine ⟨⟨BitVec.ofNat n (pmod u (modulus n))⟩, ?_⟩
  have := pmod_lt (modulus_ne_zero n) u
  rw [log2_modulus] at this
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt this]
  exact Cong.pmod (modulus_ne_zero n) u

theorem exists_inv [h : IsField n] {a : GF n} (ha : a ≠ 0) : ∃ b, a * b = 1 := by
  rcases inv_or_factor (m := modulus n) (toNat_ne_zero ha) with ⟨u, hu⟩ | ⟨g, t, e, h1, h2⟩
  · obtain ⟨b, hb⟩ := ofNat_cong (n := n) u
    refine ⟨b, eq_of_cong <| (mul_cong a b).trans <| (hb.mul_left _).trans <|
      (Cong.of_eq (clmul_comm _ _)).trans <| hu.trans one_cong.symm⟩
  · exfalso
    have hm := modulus_ne_zero n
    have hg : g ≠ 0 := by rintro rfl; simp at h1
    have ht : t ≠ 0 := by rintro rfl; simp at e; exact hm e
    have hl : t.log2 + g.log2 = n := by rw [← log2_clmul ht hg, ← e, log2_modulus]
    have hal : a.val.toNat.log2 < n := (Nat.log2_lt (toNat_ne_zero ha)).2 a.val.isLt
    have hg' : g < 2 ^ n := (Nat.log2_lt hg).1 (by omega)
    have ht' : t < 2 ^ n := (Nat.log2_lt ht).1 (by omega)
    have := h.noZeroDiv ⟨BitVec.ofNat n t⟩ ⟨BitVec.ofNat n g⟩ (eq_of_cong <| (mul_cong _ _).trans (by
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hg', Nat.mod_eq_of_lt ht', ← e]
      exact ⟨1, by simp⟩))
    rcases this with e | e
    · have := congrArg (fun a : GF n => a.val.toNat) e
      simp [Nat.mod_eq_of_lt ht'] at this; exact ht this
    · have := congrArg (fun a : GF n => a.val.toNat) e
      simp [Nat.mod_eq_of_lt hg'] at this; exact hg this

noncomputable def inv [IsField n] (a : GF n) : GF n :=
  if h : a = 0 then 0 else Classical.choose (exists_inv h)

theorem mul_inv' [IsField n] {a : GF n} (h : a ≠ 0) : a * inv a = 1 := by
  unfold inv; rw [dite_eq_right h]; exact Classical.choose_spec (exists_inv h)

theorem mul_left_cancel [h : IsField n] {a b c : GF n} (ha : a ≠ 0) (e : a * b = a * c) : b = c := by
  have : a * (b + c) = 0 := by rw [GF.mul_add, e, GF.add_self]
  exact add_eq_zero_iff.1 ((h.noZeroDiv _ _ this).resolve_left ha)

theorem mul_right_cancel [h : IsField n] {a b c : GF n} (ha : a ≠ 0) (e : b * a = c * a) : b = c :=
  mul_left_cancel ha (by rw [GF.mul_comm a, GF.mul_comm a, e])

theorem mul_ne_zero [h : IsField n] {a b : GF n} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 :=
  fun e => (h.noZeroDiv _ _ e).elim ha hb

theorem inv_inv' [h : IsField n] (a : GF n) : inv (inv a) = a := by
  by_cases ha : a = 0
  · subst ha; simp [inv]
  · have h1 := mul_inv' ha
    have hi : inv a ≠ 0 := by
      intro e; rw [e, GF.mul_zero] at h1; exact zero_ne_one_of_pos h.pos h1
    exact mul_left_cancel hi (by rw [mul_inv' hi, GF.mul_comm, h1])

theorem inv_one' [h : IsField n] : inv (1 : GF n) = 1 := by
  have := mul_inv' (zero_ne_one_of_pos h.pos).symm
  rwa [GF.one_mul] at this

noncomputable def zpow [IsField n] (a : GF n) : Int → GF n
  | .ofNat k => a ^ k
  | .negSucc k => inv (a ^ (k + 1))

noncomputable instance instField [h : IsField n] : Field (GF n) where
  toCommRing := instCommRing
  inv := inv
  div a b := a * inv b
  zpow := ⟨zpow⟩
  div_eq_mul_inv _ _ := rfl
  zero_ne_one := zero_ne_one_of_pos h.pos
  inv_zero := by show inv 0 = 0; simp [inv]
  mul_inv_cancel := mul_inv'
  zpow_zero _ := rfl
  zpow_succ _ _ := rfl
  zpow_neg a k := by
    match k with
    | .ofNat 0 => exact inv_one'.symm
    | .ofNat (k + 1) => rfl
    | .negSucc k => exact (inv_inv' _).symm

example [IsField n] (a b c : GF n) (h : a ≠ 0) (e : a * b = c) : b = c * a⁻¹ := by grind
example [IsField n] (a b : GF n) (h : a ≠ 0) (e : a * b = 0) : b = 0 := by grind

end GF
end Faest
