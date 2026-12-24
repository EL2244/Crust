import MoulinTables.Witness.Engine.Counted

/-! # Sizes and limits of the join with the engine -/
noncomputable section
namespace MoulinTables.Run.Sizes
open Common Finset Function Classical SeedEngine SeedEngine.Setting
open MoulinTables.Run.Witness MoulinTables.Run.Frame
open MoulinCores (bits)
open MoulinTables.Witness (large rows_ok)
theorem sizes (F : Frame MoulinTables.Witness.large) (m : F.most = 128) (c : F.wide.Counted 55 70 60 ∧ F.narrow.Counted 63 95 70 ∧ F.kit.Counted) :
    rows F ≤ 34000000 ∧ products F ≤ 3456 ∧ F.depth ≤ 72 := by
  obtain ⟨⟨-, ⟨w1, w2, w3⟩, w4⟩, ⟨-, ⟨n1, n2, n3⟩, n4⟩, -, ⟨t1, t2, t3⟩, t4, -, ⟨c1, c2, c3⟩, -⟩ := c
  refine ⟨?_, ?_, ?_⟩
  · have N : MoulinTables.Witness.large.N = 25 := rfl
    simp only [rows, MoulinTables.Run.Witness.Tag, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool, Fintype.card_unit, m, N]
    omega
  · have a1 : (univ.sup fun x => (F.wide.gates.form x).prods.length) ≤ 64 := Finset.sup_le fun x _ => (w3 x).1
    have a2 : (univ.sup fun x => (F.narrow.gates.form x).prods.length) ≤ 64 := Finset.sup_le fun x _ => (n3 x).1
    have a3 : (univ.sup fun x => (F.kit.toss.form x).prods.length) ≤ 128 := Finset.sup_le fun x _ => (t3 x).1
    have a4 : (univ.sup fun x => (F.kit.cells.form x).prods.length) ≤ 128 := Finset.sup_le fun x _ => (c3 x).1
    have a5 : (univ.sup fun x => (F.wide.out x).prods.length) ≤ 64 := Finset.sup_le fun x _ => (w4 x).1
    have a6 : (univ.sup fun x => (F.narrow.out x).prods.length) ≤ 64 := Finset.sup_le fun x _ => (n4 x).1
    have a7 : (univ.sup fun x => (F.kit.low x).prods.length) ≤ 128 := Finset.sup_le fun x _ => (t4 x).1
    unfold products; omega
  · unfold Frame.depth; omega
/-- 13 levels of eight, 5,900 weights a side, no bundle and at most 72 rounds before the levels meet all premises, and so does each larger number of levels.
The proof takes one slot and counted circuits, which the claim does not state. -/
theorem one_slot_sized (t : ℕ) (ht : 13 ≤ t) : ∃ F : Frame MoulinTables.Witness.large, Sized F ∧ F.top = t ∧ Fintype.card F.A = 5900 ∧ Fintype.card F.B = 5900 ∧
    IsEmpty F.Bundle ∧ F.depth ≤ 72 ∧ ∀ read, ∃ plan, Deployment.Ok (F := F) ⟨plan, read⟩ (2 ^ 256) (bits 256) ∧ ∀ o c, ((plan o).blocks c).prod = 8 ^ t := by
  let g := counted
  have s := sizes (resize (frame 0 g) t 5900) rfl ⟨circuitsCounted.1.choose_spec.2, circuitsCounted.2.1.choose_spec.2, circuitsCounted.2.2.choose_spec.2⟩
  have room : Roomy (resize (frame 0 g) t 5900) := ⟨s.1.trans (by simp), by
    calc _ ≤ 34000000 * 3456 := Nat.mul_le_mul s.1 s.2.1
      _ < 8 ^ 13 := by norm_num
      _ ≤ 8 ^ t := Nat.pow_le_pow_right (by norm_num) ht⟩
  obtain ⟨e⟩ := Plain.exists_pairs room
  have z := sized 0 g t 5900
  exact ⟨resize (frame 0 g) t 5900, z, rfl, Fintype.card_fin _, Fintype.card_fin _, inferInstanceAs (IsEmpty Empty), s.2.2, fun read => ⟨fun _ => Plain.plan e (MoulinTables.Run.Witness.bare _),
    ⟨MoulinTables.Witness.rows_ok.1, rings_ok 0, frame_ok 0 g t 5900,
    (by decide : 1 ≤ 8), fun o _ => Plain.plan_ok (frame_ok 0 g t 5900).preparers room e _ o nofun, Nat.one_le_two_pow, z.fields.1.ge, z.fields.2.1.ge, z.fields.2.2.2.ge⟩,
    fun _ _ => List.prod_replicate _ _⟩⟩
/-- Under a reading that refuses all strings each reply stops the party. -/
theorem dead_stops {p : Profile} {F : Frame p} {C C'} (plan) (P j v m e) :
    advance call (Deployment.rules (F := F) C C' ⟨plan, fun _ _ _ _ _ => none⟩).profile P j v m e = pure none := rfl
/-- The premises do not read the ways into bundles or the reading of replies: zero ways and a reading that refuses all strings meet them too. -/
theorem dead_deployment {p : Profile} {F : Frame p} (D : F.Deployment) (k ε) (h : D.Ok k ε) :
    Deployment.Ok (F := F) ⟨fun o => { D.plan o with pack := fun _ _ => default }, fun _ _ _ _ _ => none⟩ k ε :=
  ⟨h.profile, h.rings, h.frame, h.one, fun o f => let q := h.plans o f; ⟨q.panels, q.rows, q.blocks, q.folds, q.groups, q.bundles, q.fair, q.sizes⟩, h.fields⟩
theorem bits_nat (n : ℕ) : bits n = 1 / 2 ^ n := by
  unfold MoulinCores.bits; rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]
theorem b (n : ℕ) [n.AtLeastTwo] : bits (OfNat.ofNat n) = 1 / 2 ^ (OfNat.ofNat n : ℕ) := by
  rw [← bits_nat]; rfl
set_option exponentiation.threshold 1000
/-- With 2^128 of each kind of call and batches of 128, all terms outside the power stay under 2^-93. -/
theorem all_128 (p : Profile) (F : Frame p) (hN : p.N = 25) (hD : Fintype.card F.Dg = 2 ^ 512) (hM : Fintype.card F.Mac = 2 ^ 256) (hK : Fintype.card F.R.K = 2 ^ 256)
    (hL : residues F.words.check.Λ = 2 ^ 256) (hS : residues F.small.check.Λ = 2 ^ 256) : let m' : ℕ := 2 ^ 128 + 6 * 128 * 2 ^ 128
    F.error (2 ^ 256) (2 ^ 128) (2 ^ 128) ≤ bits 120 ∧ 2 * ((2 ^ 128 : ℕ) + (m' : ℕ) : ℝ) * bits 256 ≤ bits 117 ∧
    bits 120 + bits 117 + MoulinTables.floor (2 ^ 65) (2 ^ 128 + 544 * m') (33 * m') ≤ bits 93 ∧
    (((2 ^ 128 + 544 * m' : ℕ) : ℝ) + 2 ^ 18 * ((33 * m' : ℕ) + 1)) ^ 2 * bits 512 ≤ bits 190 ∧ 2 ^ 151 < (2 ^ 128 + 544 * m') + 544 * (33 * m') := by
  have far : bits Row.three.farBits = 1 / 2 ^ 160 := by
    simp only [Row.farBits]; exact b 160
  have p0 : parts 0 = 0 := by decide
  simp only [Frame.error, hN, hD, hM, hK, hL, hS, p0, MoulinTables.floor, Row.floor, far, b 217, b 299, b 333, b 490, b 93, b 120, b 117, b 512, b 190, b 256]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
/-- One read makes the written translator hand on over 2^35 known pieces of r on the row 17 of 25 with batches of 128. -/
theorem per_read : 2 ^ 35 < 128 * (MoulinTables.Witness.large.seeds * 256) := by
  rw [show MoulinTables.Witness.large.seeds = 1081574 by decide +kernel]; norm_num
/-- The floor at the cap of attempts is at least 2^-94, for all counts. -/
theorem floor_at_cap (h m : ℕ) : bits 94 ≤ MoulinTables.floor (2 ^ 65) h m := by
  have far : bits Row.three.farBits = 1 / 2 ^ 160 := by
    simp only [Row.farBits]; exact b 160
  simp only [MoulinTables.floor, Row.floor, far, b 217, b 299, b 333, b 490, b 94]
  have : (0:ℝ) ≤ (h + 2 ^ 18 * (m + 1)) * (m + 1) * (1 / 2 ^ 490) := by positivity
  have : (0:ℝ) ≤ (m + 1) * (1 / 2 ^ 333) := by positivity
  push_cast
  have e : (2:ℝ) * 2 ^ 65 * (1 / 2 ^ 160) = 1 / 2 ^ 94 := by norm_num
  have : (0:ℝ) ≤ 1 / 2 ^ 217 + 1 / 2 ^ 299 := by positivity
  linarith
/-- At the printed counts all terms outside the power are under 2^-93, and the collision part of the end term under 2^-219. -/
theorem below_one : let m' : ℕ := 2 ^ 120 + 6 * 2 ^ 120
    bits 122 + bits 126 + MoulinTables.floor (2 ^ 65) (2 ^ 128 + 544 * m') (33 * m') ≤ bits 93 ∧
    (((2 ^ 128 + 544 * m' : ℕ) : ℝ) + 2 ^ 18 * ((33 * m' : ℕ) + 1)) ^ 2 * bits 512 ≤ bits 219 := by
  have far : bits Row.three.farBits = 1 / 2 ^ 160 := by
    simp only [Row.farBits]; exact b 160
  simp only [MoulinTables.floor, Row.floor, far, b 217, b 299, b 333, b 490, b 93, b 122, b 126, b 512, b 219]
  constructor <;> norm_num

end MoulinTables.Run.Sizes
