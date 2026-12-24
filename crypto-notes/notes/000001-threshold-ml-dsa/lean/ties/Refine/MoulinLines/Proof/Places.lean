import Refine.MoulinLines.Proof.Sizes
/-! # Points, classes and places of lines -/
noncomputable section
namespace Refine.MoulinLines
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Finset moulin_lines MoulinTracked.Lines MoulinTracked.Rejection Refine.Moulin
open _root_.Moulin (P Fp sign)

namespace Fits
variable {D : profile.Profile} {M : Profile} {first : Fin 3 → M.Line} (F : Fits D M first) (G : Good M first)
include F G
open layout

theorem point_spec (k y z : Usize) (hk : k.val < M.length) (hy : y.val < M.q) (hz : z.val < M.q) :
    layout.Profile.point D k y z ⦃ r => r.val = (M.q * k.val + y.val) * M.q + z.val ⦄ := by
  have h1 := (Digit.lt hk hy).trans (Nat.mul_lt_mul'' G.q G.length.2)
  have h2 := Nat.mul_lt_mul'' h1 G.q
  have := G.q
  unfold layout.Profile.point
  step with times_spec _ k F.prime rfl (by omega) as ⟨i, e⟩
  step as ⟨i1, e1⟩
  step with times_spec i1 _ (e1.trans (by rw [e])) F.prime (by omega) as ⟨i2, e2⟩
  step as ⟨r, hr⟩
  omega
omit F G in
theorem point_listed (l : M.Line) (k : Fin M.length) {a b c : ℕ} (hb : b < M.q) (hc : c < M.q)
    (h : listed M l = M.q ^ 2 * a + M.q * b + c) : M.point l k = (k, .ofNat _ (b + a * k), .ofNat _ (c + a ^ 2 * k)) := by
  have low {x y : ℕ} (hx : x < M.q) (hy : y < M.q) : M.q * x + y < M.q ^ 2 := sq M.q ▸ Digit.lt hx hy
  have hm := Nat.mod_lt (listed M l % M.q ^ 2) (Nat.pos_of_ne_zero M.q_ne)
  have e := (Digit.join M.q (listed M l)).trans h
  rw [add_assoc, add_assoc] at e
  obtain ⟨ea, e⟩ := Digit.unique (low (Digit.middle_lt M.q_ne _) hm) (low hb hc) e
  obtain ⟨eb, ec⟩ := Digit.unique hm hc e
  rw [← ea, ← eb, ← ec]; rfl
theorem meets_spec (k : Fin M.length) (a b c j : Usize) (ha : a.val < MoulinLines.directions M) (hb : b.val < M.q) (hc : c.val < M.q)
    (hj : j.val = k) : Profile.meets D a b c j ⦃ r =>
      r.val = pointNo M (k, .ofNat _ (b.val + a.val * k), .ofNat _ (c.val + a.val ^ 2 * k)) ⦄ := by
  have h0 := ha.trans G.directions
  have h1 := Nat.mul_lt_mul'' h0 (k.isLt.trans G.length.2)
  have h2 := Nat.mul_lt_mul'' h0 h0
  have h3 := Nat.mul_lt_mul'' h2 (k.isLt.trans G.length.2)
  have := G.q; have := F.prime; have hq := Nat.pos_of_ne_zero M.q_ne
  unfold Profile.meets
  step with times_spec a j rfl hj (by omega) as ⟨i, e⟩
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  step with times_spec a a rfl rfl (by omega) as ⟨i3, e3⟩
  step with times_spec i3 j e3 hj (by omega) as ⟨i4, e4⟩
  step as ⟨i5, e5⟩
  step as ⟨i6, e6⟩
  rw [e1, e, F.prime] at e2
  rw [e5, e4, F.prime, ← sq] at e6
  refine spec_mono (point_spec F G j i2 i6 (hj ▸ k.isLt) (e2 ▸ Nat.mod_lt _ hq) (e6 ▸ Nat.mod_lt _ hq)) fun r hr => ?_
  rw [hr, hj, e2, e6]; rfl
omit F G in
theorem blocks (s a b : ℕ) : a < b ∧ s * a + s ≤ s * b ∨ a = b ∧ s * a = s * b ∨ b < a ∧ s * b + s ≤ s * a := by
  rcases lt_trichotomy a b with h | rfl | h
  exacts [.inl ⟨h, Nat.mul_le_mul_left s h⟩, .inr (.inl ⟨rfl, rfl⟩), .inr (.inr ⟨h, Nat.mul_le_mul_left s h⟩)]
theorem kind_spec (a i : Usize) (hi : i.val < M.q ^ 2) :
    Profile.kind D a i ⦃ r => r.val = classAt M first (M.q ^ 2 * a.val + i.val) ⦄ := by
  have := F.one; have := F.two; have := F.skip; have := F.rest; have := (bounds G).1
  have three : profile.KINDS.val = 3 := by unfold profile.KINDS; rfl
  unfold Profile.kind classAt
  rcases blocks (M.q ^ 2) a.val D.mixed.val with ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩
  · rw [if_pos (by scalar_tac), if_pos (by omega)]; exact (spec_ok _).2 rfl
  · rw [if_neg (by scalar_tac), if_pos (by scalar_tac)]
    step with count_spec as ⟨c0, h0⟩
    split
    · rw [if_pos (by scalar_tac)]; exact (spec_ok _).2 rfl
    rw [if_neg (show ¬ M.q ^ 2 * a.val + i.val < first 1 by scalar_tac), if_pos (by scalar_tac)]
    step with count_spec as ⟨c0', h0'⟩
    step with count_spec as ⟨c1, h1⟩
    step as ⟨i4, h4⟩
    split
    · rw [if_pos (by scalar_tac)]; exact (spec_ok _).2 rfl
    rw [if_neg (show ¬ M.q ^ 2 * a.val + i.val < first 2 by scalar_tac), if_neg (by scalar_tac)]
    step with plane_spec F G as ⟨i5, h5⟩
    step with dropped_spec F G as ⟨i6, h6⟩
    step as ⟨i7, h7⟩
    split
    · rw [if_neg (by scalar_tac)]; exact (spec_ok _).2 rfl
    · rw [if_pos (by scalar_tac)]; exact (spec_ok _).2 three
  · rw [if_neg (by scalar_tac), if_neg (by scalar_tac), if_neg (by scalar_tac), if_pos (by scalar_tac), if_neg (by omega),
      if_neg (by omega), if_neg (by omega)]
    exact (spec_ok _).2 rfl
theorem place_spec (a i : Usize) (ha : a.val < MoulinLines.directions M) (hi : i.val < M.q ^ 2) : Profile.place D a i ⦃ r =>
    (∀ l, listed M l = M.q ^ 2 * a.val + i.val → r.val = l) ∧
      ((∀ l, listed M l ≠ M.q ^ 2 * a.val + i.val) → r.val = M.q ^ 2 * a.val + i.val) ⦄ := by
  have := F.one; have := F.two; have := F.skip; have := F.rest; have := (bounds G).1
  have := Nat.mul_lt_mul'' (bounds G).1 (ha.trans G.directions)
  have b := blocks (M.q ^ 2) a.val D.mixed.val
  have skipped : (if a > D.mixed then Profile.dropped D else ok 0#usize) ⦃ s =>
      s.val = if D.mixed.val < a.val then M.skip.2 else 0 ⦄ := by
    split
    · rw [if_pos (by scalar_tac)]; exact dropped_spec F G
    · rw [if_neg (by scalar_tac)]; exact (spec_ok _).2 rfl
  unfold Profile.place
  step with skipped as ⟨s, hs⟩
  step with plane_spec F G as ⟨i1, h1⟩
  step with times_spec i1 a h1 rfl (by omega) as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  step with Usize.sub_spec (x := i3) (y := s) (by split at hs <;> omega) as ⟨r, hr⟩
  refine ⟨fun l h => ?_, fun h => ?_⟩
  · unfold listed at h
    split at hs <;> split at h <;> omega
  · have k := mt (G.kept ((Digit.lt ha hi).trans_eq (mul_comm ..))).1 fun ⟨l, e⟩ => h l e
    unfold classAt at k
    split at hs <;> split_ifs at k <;> omega
end Fits
end Refine.MoulinLines
