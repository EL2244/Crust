import Ml87.Glaze.Joined.Proof.Relation.Sound
-- A copy of `Glaze.Joined.Proof.Relation.Complete` at the constants of ML-DSA-87.
/-! # A leaf with a whole direction that meets the relation has a witness -/
noncomputable section
namespace Glaze.Game.Joined.Relation
open Finset JointTest Classical

section
variable {Γ : Setting} (y : Sheet) (x : Leaf) (s : FullClaim Γ) (e : Entry) (r z : ℤ)
/-- The inner product before its cut. -/
def inner : ℤ := ∑ i, Fin.snoc (α := fun _ => ℤ) (polyMul (selfAdjoint e.κ) s.pick.2) (e.room (Γ.line s.row) s.pick.2).sqrt i * ∑ t, s.w.1.rounded i t * e.a t
/-- The bits of a witness, where `z` is the slack. -/
def bitAt (i : ℕ) : Bool :=
  if i < 17 then bitOf (2 ^ 17 - 1) (4101 ^ 2 - ∑ t, e.a t ^ 2) (i - 0)
  else if i < 80 then i - 17 = e.shell s.w
  else if i < 93 then bitOf (2 ^ 13 - 1) (r - lowEnd (e.shell s.w)) (i - 80)
  else if i < 106 then bitOf (2 ^ 13 - 1) (highEnd (e.shell s.w) - r) (i - 93)
  else if i < 123 then bitOf (2 ^ 17 - 1) (e.room (Γ.line s.row) s.pick.2 - (e.room (Γ.line s.row) s.pick.2).sqrt ^ 2) (i - 106)
  else if i < 140 then bitOf (2 ^ 17 - 1) (2 * (e.room (Γ.line s.row) s.pick.2).sqrt - (e.room (Γ.line s.row) s.pick.2 - (e.room (Γ.line s.row) s.pick.2).sqrt ^ 2)) (i - 123)
  else if i < 162 then bitOf (2 * (Γ.line s.row).N₁) (e.top (Γ.line s.row) s.w s.pick.2 + (Γ.line s.row).N₁) (i - 140)
  else if i < 182 then bitOf (2 ^ 20 - 1) (inner s e + 2 ^ 19 - 2 ^ 20 * e.top (Γ.line s.row) s.w s.pick.2) (i - 162)
  else bitOf (2 * (Γ.line s.row).slack) (z + (Γ.line s.row).slack) (i - 182)
def image (i : Fin 257) : Score := ∑ l, s.w.1.rounded i l * (e.a l : Score)
/-- The entries of a witness by their numbers. -/
def entryAt (n : ℕ) : Score :=
  if n < 128 then y.hat (Fin.ofNat _ n) else if n < 132 then y.ν (Fin.ofNat _ (n - 128)) else if n < 133 then (e.room (Γ.line s.row) s.pick.2).sqrt
  else if n < 134 then r else if n < 135 then x.entry.j'.val else if n < 264 then dualOf s.pick.2 (image s e) (n - 136)
  else if n < 268 then x.E (Fin.ofNat _ (n - 264)) else if n < 269 then image s e (Fin.last _) else if n < 270 then e.top (Γ.line s.row) s.w s.pick.2
  else if n < 271 then (if e.shell s.w < 31 then 0 else 1) else if n < 272 then x.entry.j.val else if n < 529 then x.entry.a (Fin.ofNat _ (n - 272))
  else if n < 533 then x.μ (Fin.ofNat _ (n - 529)) else if n < 603 then 0 else (bitAt s e r z (n - 603)).toNat
end

theorem laws_hold {Γ : Setting} {s : FullClaim Γ} {y : Sheet} (row : Γ.line s.row ∈ lines) {x : Leaf} {r z : ℤ} {e : Entry} (he : e = { x.entry with κ := e.κ })
    (link : s.link = linkOf s.lam x.E x.μ) (tie : s.t = y.ν + Matrix.mulVec s.Υ y.hat) (d : e.d = 1) (hat : Joined.hat e.κ = y.hat)
    (fits : e.InRange (Γ.line s.row) s.w s.pick.2) (low : r - lowEnd (e.shell s.w) ∈ Set.Ico 0 (2 ^ 13)) (high : highEnd (e.shell s.w) - r ∈ Set.Ico 0 (2 ^ 13))
    (slack : |z| ≤ (Γ.line s.row).slack) (score : s.o - x.E (Fin.ofNat _ s.n) = (e.score (Γ.line s.row) s.w s.pick.2 r + z : ℤ))
    {v : ℕ → Score} (get : ∀ n < 833, v n = entryAt y x s e r z n) (l : Law) :
    value (Γ.line s.row) ⟨s.shown, 0, 0, 0, 0, 0, 0, fun _ => false⟩ v (readBit ⟨s.shown, 0, 0, 0, 0, 0, 0, fun _ => false⟩ v) l = 0 := by
  obtain ⟨-, -, norm, room, top⟩ := fits
  have cut : e.top (Γ.line s.row) s.w s.pick.2 = (inner s e + 2 ^ 19 * e.d) / (2 ^ 20 * e.d) := rfl
  simp only [d, Set.mem_Ioc, Set.mem_Ico, abs_le, Nat.cast_one] at norm top low high slack cut
  obtain ⟨ea, ej, ej'⟩ : x.entry.a = e.a ∧ x.entry.j = e.j ∧ x.entry.j' = e.j' := by rw [he]; exact ⟨rfl, rfl, rfl⟩
  generalize hβ : readBit _ v = β
  have raw (i : ℕ) (h : i < 215) : v (603 + i) = (bitAt s e r z i).toNat := by simp (disch := omega) only [get, entryAt, if_neg, Nat.add_sub_cancel_left]
  have bit (i : ℕ) (h : i < 215) : β i = (bitAt s e r z i).toNat := by rw [← hβ, readBit, raw i h]; simp
  have block (first n : ℕ) (R X : ℤ) (a : R < 2 ^ n) (b : 0 ≤ X ∧ X ≤ R) (c : ∀ i < n, β (first + i) = (bitOf R X i).toNat := by
        intro i hi; simp (disch := omega) only [bit, bitAt, if_pos, if_neg, Nat.add_sub_cancel_left]) : weigh β first n R = X := weigh_bits a b.1 b.2 c
  have shell : e.shell s.w < 63 := Prem.shell_lt _ _
  have hot (i) (h : i < 63) : β (17 + i) = if i = e.shell s.w then 1 else 0 := by
    simp (disch := omega) only [bit, bitAt, if_pos, if_neg, Nat.add_sub_cancel_left]; split_ifs with a <;> simp [a]
  have hk (j : Fin 128) : v j = Joined.hat e.κ j := by simp (disch := omega) only [get, entryAt, if_pos, Fin.ofNat_val_eq_self, hat]
  have a (i : Fin 257) : v (272 + i) = e.a i := by simp (disch := omega) only [get, entryAt, if_pos, if_neg, Nat.add_sub_cancel_left, Fin.ofNat_val_eq_self, ea]
  have E (p : Fin 4) : v (264 + p) = x.E p := by simp (disch := omega) only [get, entryAt, if_pos, if_neg, Nat.add_sub_cancel_left, Fin.ofNat_val_eq_self]
  have f : turned v s.w.1.rounded = image s e := funext fun i => by simp only [turned, image, a]
  have dual (j : Fin 128) : v (136 + j) = dualOf s.pick.2 (image s e) j := by simp (disch := omega) only [get, entryAt, if_pos, if_neg, Nat.add_sub_cancel_left]
  have ⟨pad, rad, j', last, n₁, up, j⟩ : v 132 = (e.room (Γ.line s.row) s.pick.2).sqrt ∧ v 133 = r ∧ v 134 = x.entry.j'.val ∧ v 268 = image s e (Fin.last _) ∧
      v 269 = e.top (Γ.line s.row) s.w s.pick.2 ∧ v 270 = (if e.shell s.w < 31 then 0 else 1) ∧ v 271 = x.entry.j.val := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact get _ (by omega)
  have root := Argument.sqrt_mem room
  have b2 : (Γ.line s.row).b ^ 2 ≤ 45200 ^ 2 := pow_le_pow_left₀ (b_mem _).1 (b_mem _).2.le 2
  have room' : e.room (Γ.line s.row) s.pick.2 ≤ (Γ.line s.row).b ^ 2 := sub_le_self _ (sum_nonneg fun _ _ => sq_nonneg _)
  have root' : (e.room (Γ.line s.row) s.pick.2).sqrt ≤ 45200 := (abs_le.1 (abs_le_of_sq_le_sq (by omega) (by norm_num))).2
  have X := block 106 17 (2 ^ 17 - 1) (e.room (Γ.line s.row) s.pick.2 - (e.room (Γ.line s.row) s.pick.2).sqrt ^ 2) (by omega) (by omega)
  have N := N₁_mem (Γ.line s.row)
  have named : (e.j + s.w.2.1).val < 31 ∧ e.shell s.w = (e.j + s.w.2.1).val ∨ (e.j + s.w.2.1 = 31 ∧ ¬ e.shell s.w < 31) ∧ e.shell s.w - 31 = (e.j' + s.w.2.2).val := by
    unfold Entry.shell Game.shell
    split_ifs with c
    · exact .inl ⟨c, rfl⟩
    · exact .inr ⟨⟨ZMod.val_injective _ (by have := (e.j + s.w.2.1).val_lt; show _ = 31; omega), by omega⟩, by omega⟩
  rcases l with i | _ | _ | _ | _ | _ | (_ | _) | _ | _ | i | _ | _ | _ | _ | i | i | i <;> simp only [value, FullClaim.shown]
  · rw [raw i i.2]; exact bit_square _
  · rw [block 0 17 _ (4101 ^ 2 - ∑ t, e.a t ^ 2) (by omega) (by omega)]
    simp only [a]; push_cast; ring
  · simpa only [Pi.one_apply, one_mul, sub_eq_zero] using sum_all shell hot 1
  · simpa only [Pi.one_apply, one_mul, sub_eq_zero, up] using (sum_high shell hot 1).symm
  · rw [sum_low hot, up, j, ej]
    rcases named with ⟨c, n⟩ | ⟨⟨c, n⟩, -⟩
    · rw [n, if_pos c, if_pos c, ZMod.natCast_zmod_val, add_sub_cancel_right]; ring
    · rw [if_neg n, if_neg n, ← c, add_sub_cancel_right]; ring
  · rw [sum_high shell hot, up, j', ej']
    rcases named with ⟨c, n⟩ | ⟨⟨-, n⟩, c⟩
    · rw [n, if_pos c, if_pos c]; ring
    · rw [if_neg n, if_neg n, c, ZMod.natCast_zmod_val, add_sub_cancel_right]; ring
  · rw [sum_all shell hot, rad, block 80 13 _ (r - lowEnd (e.shell s.w)) (by omega) (by omega)]; push_cast; ring
  · rw [sum_all shell hot, rad, block 93 13 _ (highEnd (e.shell s.w) - r) (by omega) (by omega)]; push_cast; ring
  · simp only [hk, ← length_eq, pad, X]
    rw [show ∑ t, polyMul (selfAdjoint e.κ) s.pick.2 t ^ 2 = (Γ.line s.row).b ^ 2 - e.room (Γ.line s.row) s.pick.2 from (sub_sub_cancel ..).symm]
    push_cast; ring
  · rw [pad, X, block 123 17 _ (2 * (e.room (Γ.line s.row) s.pick.2).sqrt - (e.room (Γ.line s.row) s.pick.2 - (e.room (Γ.line s.row) s.pick.2).sqrt ^ 2)) (by omega) (by omega)]
    push_cast; ring
  · rw [f, dual, sub_self]
  · rw [f, last, sub_self]
  · have : (inner s e : Score) = ∑ t, (polyMul (selfAdjoint e.κ) s.pick.2 t : ℤ) * image s e t.castSucc + (e.room (Γ.line s.row) s.pick.2).sqrt * image s e (Fin.last _) := by
      rw [inner, Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, image, Int.cast_add, Int.cast_sum, Int.cast_mul]
    rw [cut_eq hk dual, pad, last, ← this, n₁, block 162 20 _ (inner s e + 2 ^ 19 - 2 ^ 20 * e.top (Γ.line s.row) s.w s.pick.2) (by omega) (by omega)]
    push_cast; ring
  · rw [n₁, block 140 22 _ (e.top (Γ.line s.row) s.w s.pick.2 + (Γ.line s.row).N₁) (by omega) (by omega)]; push_cast; ring
  · have m := millions_le _ row
    rw [show v (264 + s.n % 4) = _ from E (Fin.ofNat _ s.n), rad, n₁, block 182 33 _ (z + (Γ.line s.row).slack) (by unfold Line.slack; omega) (by omega), score, Entry.score]
    push_cast; ring
  · have : v (529 + i) = x.μ i := by simp (disch := omega) only [get, entryAt, if_pos, if_neg, Nat.add_sub_cancel_left, Fin.ofNat_val_eq_self]
    simp only [this, E, link, linkOf, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm, sub_self]
  · have : v (128 + i) = y.ν i := by simp (disch := omega) only [get, entryAt, if_pos, if_neg, Nat.add_sub_cancel_left, Fin.ofNat_val_eq_self]
    simp only [this, hk, hat, tie]
    exact sub_self _
  · simp (disch := omega) only [get, entryAt, if_pos, if_neg]; simp

/-- The second half of the claim. -/
theorem complete {Γ : Setting} (s : FullClaim Γ) (y : Sheet) (row : Γ.line s.row ∈ lines) (x : Leaf) (r : ℤ) (κ : Fin 128 → ℤ) (h : y.Proves x s r) (whole : x.entry.d = 1)
    (short : Short κ) (hat : Joined.hat κ = y.hat) : ∃ w, Witnesses Γ y x s.shown r w := by
  obtain ⟨-, -, link, tie, h⟩ := h
  obtain ⟨fits, low, high, z, slack, score⟩ := h κ short hat
  have get (n : ℕ) (h : n < 833) : entryAt y x s { x.entry with κ } r z (spot n : Spot .block).number = entryAt y x s { x.entry with κ } r z n := by rw [number_spot h]
  refine ⟨fun c => entryAt y x s { x.entry with κ } r z c.number, ⟨fun j => (get _ (by omega)).trans ?_, fun j => (get _ (by omega)).trans ?_⟩, fun ⟨c, hc⟩ => ?_,
    get 133 (by omega), (solves_iff ..).2 (laws_hold (e := { x.entry with κ }) row rfl link tie whole hat fits low high slack score get)⟩
  · simp (disch := omega) only [entryAt, if_pos, Fin.ofNat_val_eq_self]
  · simp (disch := omega) only [entryAt, if_pos, if_neg, Nat.add_sub_cancel_left, Fin.ofNat_val_eq_self]
  · unfold IsLeaf at hc
    rcases (by omega : c.number = 134 ∨ (264 ≤ c.number ∧ c.number < 268) ∨ c.number = 271 ∨ (272 ≤ c.number ∧ c.number < 529) ∨ 529 ≤ c.number ∧ c.number < 533) with a | a | a | a | a <;>
      simp (disch := omega) only [entryAt, Leaf.entries, if_pos, if_neg]

theorem lifts : Lifts := fun _ s y row T hc => ⟨sound s y T hc, complete s y row⟩

end Glaze.Game.Joined.Relation
