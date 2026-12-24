import MoulinTables.Witness.Two.Engine.Counted

/-! # Sizes and limits of the join with the engine in two rounds -/
noncomputable section
namespace MoulinTables.Two.Run.Sizes
open Common Finset Function Classical SeedEngine SeedEngine.Setting
open MoulinTables.Two.Run.Witness _root_.MoulinTables.Two.Run.Frame
open MoulinCores (bits)
open MoulinTables.Two.Witness (large middle rows_ok)

theorem sizes {p : Profile} (F : Frame p) (m : F.most = 128) (c : Capped F) : rows F ≤ 34000000 ∧ products F ≤ 3264 ∧ F.depth ≤ 72 := by
  obtain ⟨⟨-, ⟨w1, w2, w3⟩, w4⟩, ⟨-, ⟨n1, n2, n3⟩, n4⟩, -, ⟨t1, t2, t3⟩, t4, -, ⟨c1, c2, c3⟩, -⟩ := c
  refine ⟨?_, ?_, ?_⟩
  · have N : p.row.lowBits ≤ 18 := by cases p.row <;> decide
    simp only [rows, Witness.Tag, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool, Fintype.card_unit, m]
    omega
  · have a1 : (univ.sup fun x => (F.wide.gates.form x).prods.length) ≤ 64 := Finset.sup_le fun x _ => (w3 x).1
    have a2 : (univ.sup fun x => (F.narrow.gates.form x).prods.length) ≤ 64 := Finset.sup_le fun x _ => (n3 x).1
    have a3 : (univ.sup fun x => (F.kit.toss.form x).prods.length) ≤ 64 := Finset.sup_le fun x _ => (t3 x).1
    have a4 : (univ.sup fun x => (F.kit.cells.form x).prods.length) ≤ 64 := Finset.sup_le fun x _ => (c3 x).1
    have a5 : (univ.sup fun x => (F.wide.out x).prods.length) ≤ 64 := Finset.sup_le fun x _ => (w4 x).1
    have a6 : (univ.sup fun x => (F.narrow.out x).prods.length) ≤ 64 := Finset.sup_le fun x _ => (n4 x).1
    have a7 : (univ.sup fun x => (F.kit.low x).prods.length) ≤ 64 := Finset.sup_le fun x _ => (t4 x).1
    unfold products; omega
  · unfold Frame.depth; omega
theorem roomy {p : Profile} {κ t : ℕ} (h : Site p κ) (Φ) (r : p.row ≠ .three) (ht : 13 ≤ t) : Roomy (resize (frame h Φ (counted r)) t 5900) :=
  have s := sizes (resize (frame h Φ (counted r)) t 5900) rfl (capped (h := r) ⟨rfl, rfl, rfl⟩)
  ⟨s.1.trans (by simp), by
    calc _ ≤ 34000000 * 3264 := Nat.mul_le_mul s.1 s.2.1
      _ < 8 ^ 13 := by norm_num
      _ ≤ 8 ^ t := Nat.pow_le_pow_right (by norm_num) ht⟩
/-- On one slot, 13 levels of eight in two rings, none in the third, 5,900 weights a side, no bundle and at most 72 rounds before the levels meet all premises with
counted circuits, and so does each larger number of levels. -/
theorem one_slot_sized (t : ℕ) (ht : 13 ≤ t) : ∀ p ∈ [large, middle], ∃ F : Frame p, Capped F ∧ Sized F 1 ∧ F.top = t ∧ Fintype.card F.A = 5900 ∧
    Fintype.card F.B = 5900 ∧ IsEmpty F.Bundle ∧ F.depth ≤ 72 ∧ ∀ read, ∃ plan, Deployment.Ok (F := F) ⟨plan, read⟩ (2 ^ 256) (bits 256) ∧
      ∀ o c, (plan o).blocks c = if c = some true then [] else List.replicate t 8 := by
  have one {p : Profile} (h : Site p 0) (r : p.row ≠ .three) : ∃ F : Frame p, Capped F ∧ Sized F 1 ∧ F.top = t ∧ Fintype.card F.A = 5900 ∧
      Fintype.card F.B = 5900 ∧ IsEmpty F.Bundle ∧ F.depth ≤ 72 ∧ ∀ read, ∃ plan, Deployment.Ok (F := F) ⟨plan, read⟩ (2 ^ 256) (bits 256) ∧
        ∀ o c, (plan o).blocks c = if c = some true then [] else List.replicate t 8 := by
    have room := roomy h ∅ r ht
    obtain ⟨e⟩ := exists_pairs room
    have c : Capped (resize (frame h ∅ (counted r)) t 5900) := capped (h := r) ⟨rfl, rfl, rfl⟩
    exact ⟨_, c, sized h ∅ _ t 5900, rfl, Fintype.card_fin _, Fintype.card_fin _, inferInstanceAs (IsEmpty Empty), (sizes _ rfl c).2.2,
      fun read => ⟨_, plain_ok h ∅ _ room e read, fun _ _ => rfl⟩⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨one (site_large _ rows_ok.1 (Nat.zero_le _)) nofun, one (site_middle _ rows_ok.2.1 (Nat.zero_le _)) nofun⟩
/-- Under a reading that refuses all strings each reply stops the party. -/
theorem dead_stops {p : Profile} {F : Frame p} {C C'} (plan) (P j v m e) :
    advance call (Deployment.rules (F := F) C C' ⟨plan, fun _ _ _ _ _ => none⟩).profile P j v m e = pure none := rfl
/-- The premises do not read the ways into bundles or the reading of replies: zero ways and a reading that refuses all strings meet them too. -/
theorem dead_deployment {p : Profile} {F : Frame p} (D : F.Deployment) (k ε) (h : D.Ok k ε) :
    Deployment.Ok (F := F) ⟨fun o => { D.plan o with pack := fun _ _ => default }, fun _ _ _ _ _ => none⟩ k ε :=
  ⟨h.profile, h.rings, h.frame, h.one, fun o f => let q := h.plans o f; ⟨q.panels, q.rows, q.blocks, q.folds, q.groups, q.bundles, q.fair⟩, h.fields⟩
theorem b (n : ℕ) [n.AtLeastTwo] : bits (OfNat.ofNat n) = 1 / 2 ^ (OfNat.ofNat n : ℕ) := by
  have e (n : ℕ) : bits n = 1 / 2 ^ n := by unfold MoulinCores.bits; rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]
  rw [← e]; rfl
set_option exponentiation.threshold 1000
/-- With `2^128` of each kind of call and batches of 128, all terms outside the power stay under `2^-117` on rows 2 and 2f, and under `2^-93` on row 2s. The collision part of
the end term is under `2^-190`, and the forger may make over `2^151` calls. -/
theorem all_128 (p : Profile) (F : Frame p) {κ} (hN : p.N ≤ 25) (z : Sized F κ) : let m' : ℕ := 2 ^ 128 + 4 * 128 * 2 ^ 128
    F.error (2 ^ 256) (2 ^ 128) (2 ^ 128) ≤ bits 121 ∧ 2 * ((2 ^ 128 : ℕ) + (m' : ℕ) : ℝ) * bits 256 ≤ 0.52 * bits 117 ∧
    (∀ r ∈ [Row.two, .twoFine], bits 121 + 0.52 * bits 117 + r.floor (2 ^ 65) (2 ^ 128 + 1088 * m') (49 * m') ≤ bits 117) ∧
    bits 121 + 0.52 * bits 117 + Row.twoSmall.floor (2 ^ 65) (2 ^ 128 + 1088 * m') (49 * m') ≤ bits 93 ∧
    (((2 ^ 128 + 1088 * m' : ℕ) : ℝ) + 2 ^ 18 * ((49 * m' : ℕ) + 1)) ^ 2 * bits 512 ≤ bits 190 ∧ 2 ^ 151 < (2 ^ 128 + 1088 * m') + 544 * (49 * m') := by
  have p0 : parts 0 = 0 := by decide
  have n : (p.N : ℝ) ≤ 25 := by exact_mod_cast hN
  simp only [Frame.error, z.hash.1, z.hash.2, z.fields.1, z.fields.2.1, z.fields.2.2, p0, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true,
    Row.floor, Row.farBits, b 160, b 526, b 700, b 217, b 299, b 333, b 490, b 93, b 121, b 117, b 512, b 190, b 256]
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · push_cast
    refine le_trans (add_le_add (add_le_add (?_ : _ ≤ 3 * ((25 + 3) * (2 ^ 128 + 2 * 2 ^ 128) + 2 ^ 128) ^ 2 / (2 : ℝ) ^ 512) le_rfl) le_rfl) (by norm_num)
    simp only [mul_zero, add_zero]
    gcongr <;> norm_num
  all_goals norm_num
/-- One read makes the written translator hand on over `2^35` known pieces of `r` on the row 17 of 25 with batches of 128. -/
theorem per_read : 2 ^ 35 < 128 * (large.seeds * 256) := by
  rw [show large.seeds = 1081574 by decide +kernel]; norm_num
/-- On row 2s the floor at the cap of attempts is at least `2^-94`, for all counts. -/
theorem floor_at_cap (h m : ℕ) : bits 94 ≤ Row.twoSmall.floor (2 ^ 65) h m := by
  simp only [Row.floor, Row.farBits, b 160, b 217, b 299, b 333, b 490, b 94]
  have : (0:ℝ) ≤ (h + 2 ^ 18 * (m + 1)) * (m + 1) * (1 / 2 ^ 490) := by positivity
  have : (0:ℝ) ≤ (m + 1) * (1 / 2 ^ 333) := by positivity
  push_cast
  have e : (2:ℝ) * 2 ^ 65 * (1 / 2 ^ 160) = 1 / 2 ^ 94 := by norm_num
  have : (0:ℝ) ≤ 1 / 2 ^ 217 + 1 / 2 ^ 299 := by positivity
  linarith

end MoulinTables.Two.Run.Sizes
