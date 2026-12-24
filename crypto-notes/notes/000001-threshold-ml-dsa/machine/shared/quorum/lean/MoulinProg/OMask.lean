import MoulinProg.OFormD
/-! Masks. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle) {U : Setup} {P : SP} {pub sec hd sx ks : Vec} {e x t : Nat}

theorem mk_and {p q : Prop} {_ : Decidable p} {_ : Decidable q} {_ : Decidable (p ∧ q)} : bit p &&& bit q = bit (p ∧ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [bit, hp, hq]
theorem mk_or {p q : Prop} {_ : Decidable p} {_ : Decidable q} : bit p ||| bit q = bit (p ∨ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [bit, hp, hq]
theorem mem_mask {b : Bytes} {z : Nat} {j : Place} : j ∈ inMask b z ↔ j.val < 128 ∧ (b.getD (z + j.val / 8) 0).testBit (j.val % 8) = true := by
  simp only [inMask, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
theorem bit_raw {m : Vec} {j : Nat} (hm : m.size = 16) (bm : Bnd m 256) (hj : j < 128) :
    j_bit.Does O [j] [m] fun r _ => r = bit ((rd m (j / 8)).testBit (j % 8) = true) := by
  have := bm (j / 8)
  have e : bit ((rd m (j / 8)).testBit (j % 8) = true) = rd m (j / 2 ^ 3) / 2 ^ (j % 2 ^ 3) % 2 ^ 1 := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    show _ = rd m (j / 8) / 2 ^ (j % 8) % 2
    generalize rd m (j / 8) / 2 ^ (j % 8) = y
    by_cases c : y % 2 = 1
    · rw [bit_pos (decide_eq_true c), c]
    · rw [bit_neg (by simpa using c)]; omega
  rw [e]
  vc_start
  vc
  all_goals first | rfl | assumption | omega
theorem bit_spec {m : Vec} {j : Place} (hm : m.size = 16 ∧ Bnd m 256) (hj : j.val < 128) :
    j_bit.Does O [j.val] [m] fun r _ => r = bit (j ∈ inMask m.toList 0) :=
  (bit_raw O hm.1 hm.2 hj).mono fun _ _ h => h.trans (bit_congr (by rw [mem_mask, Nat.zero_add, getD_toList]; exact ⟨fun x => ⟨hj, x⟩, (·.2)⟩))
theorem bit_at {m : Vec} {j : Place} (n : Nat) (e : n = j.val) (hm : m.size = 16 ∧ Bnd m 256) (hj : j.val < 128) :
    j_bit.Does O [n] [m] fun r _ => r = bit (j ∈ inMask m.toList 0) := e ▸ bit_spec O hm hj
theorem mask_slice {a : Vec} {b : Bytes} {y z : Nat} (h : Has a y b) (hz : z + 16 ≤ b.length) : inMask (slice a (y + z) 16).toList 0 = inMask b z := by
  unfold inMask
  refine List.filter_congr fun j _ => decide_eq_decide.2 (and_congr_right fun hj => ?_)
  rw [Nat.zero_add, getD_toList, rd_slice_lt (by omega), Nat.add_assoc, (has_iff.1 h).2 _ (by omega)]
/-- Holder number k. -/
theorem HCtx.holder (c : HCtx U P hd sx) {k : Nat} (hk : k < (U.par P.hd).S.length) :
    rd hd (16 + k) = (U.par P.hd).S[k].val ∧ (U.par P.hd).S[k].val < 128 := by
  have l : k < (U.par P.hd).places.length := by rw [Par.places, List.length_append]; omega
  refine ⟨(c.par.at l).trans ?_, c.ok.S_old _ (List.getElem_mem hk)⟩
  exact congrArg Fin.val (List.getElem_append_left hk)
theorem inside_spec {m : Vec} (c : HCtx U P hd sx) (hm : m.size = 16 ∧ Bnd m 256) :
    j_inside.Does O [] [hd, m] fun r _ => r = bit (inMask m.toList 0 ⊆ (U.par P.hd).S) := by
  obtain ⟨-, -, -, p7, -, -, l7, -⟩ := c.nums
  have sh := c.par.size
  have bh := c.par.bnd
  obtain ⟨sm, bm⟩ := hm
  obtain ⟨B, hB⟩ : ∃ B : Nat → Prop, B = fun z => ¬ (rd m (z / 8)).testBit (z % 8) = true := ⟨_, rfl⟩
  have e : inMask m.toList 0 ⊆ (U.par P.hd).S ↔ ∀ z, z < 128 → B z ∨ ∃ u, u < rd hd 7 ∧ rd hd (16 + u) = z := by
    subst hB
    refine ⟨fun x z hz => Classical.or_iff_not_imp_left.2 fun y => ?_, fun x j hj => ?_⟩
    · have := x (a := ⟨z, by omega⟩) (mem_mask.2 ⟨hz, by rw [Nat.zero_add, getD_toList]; exact Classical.not_not.1 y⟩)
      obtain ⟨u, hu, g⟩ := List.getElem_of_mem this
      exact ⟨u, by omega, by rw [(c.holder hu).1, g]⟩
    · rw [mem_mask, Nat.zero_add, getD_toList] at hj
      obtain ⟨u, hu, g⟩ := (x j hj.1).resolve_left (not_not_intro hj.2)
      rw [p7] at hu
      rw [(c.holder hu).1] at g
      exact Fin.ext g ▸ List.getElem_mem hu
  rw [bit_congr e]
  clear e p7 c
  vc_start; vc
  vc_for ok = bit (∀ z, z < j → B z ∨ ∃ u, u < rd hd 7 ∧ rd hd (16 + u) = z)
  · exact (bit_pos nofun).symm
  · vc_call (bit_raw O sm bm (by omega))
    vc
    vc_for hit = bit (B j ∨ ∃ u, u < k ∧ rd hd (16 + u) = j)
    · subst_vars
      by_cases g : (rd m (j / 8)).testBit (j % 8) = true <;> simp [bit, g]
    · have := bit_le (p := B j ∨ ∃ u, u < k ∧ rd hd (16 + u) = j)
      vc
      rw [hhit, inv, mk_or]
      refine bit_congr ⟨fun x => ?_, fun x => ?_⟩
      · rcases x with (x | ⟨z, x, y⟩) | x
        · exact .inl x
        · exact .inr ⟨z, by omega, y⟩
        · exact .inr ⟨_, by omega, x⟩
      · rcases x with x | ⟨z, x, y⟩
        · exact .inl (.inl x)
        · by_cases g : z = k
          · exact .inr (g ▸ y)
          · exact .inl (.inr ⟨z, by omega, y⟩)
    · vc
      rw [hok, inv, inv_0, mk_and]
      refine bit_congr ⟨fun x z hz => ?_, fun x => ⟨fun z hz => x z (by omega), x _ (by omega)⟩⟩
      by_cases g : z = j
      · exact g ▸ x.2
      · exact x.1 z (by omega)
  · vc
    with_reducible exact inv
theorem broad_spec {u a : Vec} {ms : Bytes} {L : List Place} (c : HCtx U P hd sx) (hu : u.size = 16 ∧ Bnd u 256) (ha : a.size = 16 ∧ Bnd a 256)
    (hh : rd hd 344 = (U.com P.hd.desc).t ∧ rd hd 347 = (U.com P.hd.desc).b ∧ (U.com P.hd.desc).T = 2 * (U.par P.hd).f + 1)
    (eu : ∀ j, j ∈ inMask u.toList 0 ↔ j ∈ L) (ea : inMask a.toList 0 = inMask ms 16) :
    j_broad.Does O [] [hd, u, a] fun r _ => r = bit (Wide U P.hd P.i ms L) := by
  obtain ⟨p2, -, -, p7, -, -, l7, -⟩ := c.nums
  have p3 := c.par.par.2.2.1
  have sh := c.par.size
  have bh := c.par.bnd
  have su := hu.1
  have sa := ha.1
  have hol := @HCtx.holder _ _ _ _ c
  obtain ⟨X, hX⟩ : ∃ X : Nat → List Place, X = fun k => ((U.par P.hd).S.take k).filter fun j => j = P.i ∨ j ∈ L := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : Nat → List Place, Z = fun k => (X k).filter (· ∈ inMask ms 16) := ⟨_, rfl⟩
  have e : Wide U P.hd P.i ms L ↔ ((rd hd 344 ≤ (X (rd hd 7)).length ∧ 2 * rd hd 3 < (X (rd hd 7)).length) ∧
      rd hd 7 + rd hd 347 ≤ 2 * (X (rd hd 7)).length) ∧ rd hd 344 ≤ (Z (rd hd 7)).length := by
    have g : Wide U P.hd P.i ms L ↔ (U.com P.hd.desc).need (rd hd 7) ≤ (X (rd hd 7)).length ∧ (U.com P.hd.desc).t ≤ (Z (rd hd 7)).length := by
      rw [hZ, hX]
      dsimp only
      rw [p7, List.take_length]
      exact Iff.rfl
    rw [g, Cmt.need, hh.1, hh.2.1, hh.2.2, p3]
    omega
  have st : ∀ k (hk : k < (U.par P.hd).S.length), (X (k + 1)).length = (X k).length + bit ((U.par P.hd).S[k] = P.i ∨ (U.par P.hd).S[k] ∈ L) ∧
      (Z (k + 1)).length = (Z k).length + bit (((U.par P.hd).S[k] = P.i ∨ (U.par P.hd).S[k] ∈ L) ∧ (U.par P.hd).S[k] ∈ inMask ms 16) := fun k hk => by
    rw [hZ, hX]
    dsimp only
    rw [List.take_succ_eq_append_getElem hk, List.filter_append, List.filter_append, List.length_append, List.length_append]
    generalize (U.par P.hd).S[k] = J
    by_cases g : J = P.i ∨ J ∈ L
    · rw [List.filter_cons_of_pos (by simpa using g), List.filter_nil, bit_pos g]
      by_cases g' : J ∈ inMask ms 16
      · rw [List.filter_cons_of_pos (by simpa using g'), bit_pos ⟨g, g'⟩]; exact ⟨rfl, rfl⟩
      · rw [List.filter_cons_of_neg (by simpa using g'), bit_neg fun x => g' x.2]; exact ⟨rfl, rfl⟩
    · rw [List.filter_cons_of_neg (by simpa using g), bit_neg g, bit_neg fun x => g x.1]; exact ⟨rfl, rfl⟩
  have z0 : (X 0).length = 0 ∧ (Z 0).length = 0 := by rw [hZ, hX]; exact ⟨rfl, rfl⟩
  rw [bit_congr e]
  clear e hX hZ hh c
  vc_start; vc
  vc_for c = (X k).length ∧ d = (Z k).length ∧ c ≤ k ∧ d ≤ k
  · omega
  · obtain ⟨i1, i2, i3, i4⟩ := inv
    have hk : k < (U.par P.hd).S.length := by omega
    obtain ⟨s1, s2⟩ := st k hk
    obtain ⟨j1, j2⟩ := hol hk
    generalize (U.par P.hd).S[k] = J at s1 s2 j1 j2
    vc_step 1
    have ej : j = J.val := hj.trans j1
    vc_call (bit_at O j ej hu j2)
    vc_cut x = bit (J = P.i ∨ J ∈ L)
    · vc
      subst_vars
      rw [mk_or]
      exact bit_congr (or_congr (by rw [j1, p2, Fin.val_inj]) (eu J))
    have b1 : x ≤ 1 := hcut ▸ bit_le
    vc_step 1
    vc_call (bit_at O j ej ha j2)
    have b2 : ∀ y, x &&& y ≤ 1 := fun y => Nat.le_trans Nat.and_le_left b1
    have b3 : x &&& bit (J ∈ inMask a.toList 0) = bit ((J = P.i ∨ J ∈ L) ∧ J ∈ inMask ms 16) := by rw [hcut, ea, mk_and]
    have b4 := b2 (bit (J ∈ inMask a.toList 0))
    vc
    all_goals (try subst_vars); omega
  · obtain ⟨i1, i2, i3, i4⟩ := inv
    have := bh 3
    have := bh 347
    vc
    subst_vars
    first | rfl | exact bit_congr Iff.rfl
theorem add_bit : ∀ s, s < 256 → ∀ b, b < 8 → s.testBit b = false → 2 ^ b + s < 256 ∧
    ∀ c, c < 8 → (2 ^ b + s).testBit c = (decide (c = b) || s.testBit c) := by decide +kernel
/-- Byte n of the mask of L. -/
def maskAt (L : List Place) (n : Nat) : Nat := ((L.filter (·.val / 8 = n)).map fun j => 2 ^ (j.val % 8)).sum
theorem maskAt_bits (n : Nat) : ∀ {L : List Place}, L.Nodup → maskAt L n < 256 ∧ ∀ b, b < 8 → ((maskAt L n).testBit b = true ↔ ∃ j ∈ L, j.val = 8 * n + b)
  | [], _ => ⟨(by decide : 0 < 256), fun b _ => by simp [maskAt]⟩
  | j :: L, h => by
    obtain ⟨x, y⟩ := maskAt_bits n (List.nodup_cons.1 h).2
    by_cases c : j.val / 8 = n
    · have e : maskAt (j :: L) n = 2 ^ (j.val % 8) + maskAt L n := by
        rw [maskAt, List.filter_cons_of_pos (by simpa using c)]; rfl
      have z := add_bit _ x (j.val % 8) (by omega) (Bool.eq_false_iff.2 fun g => by
        obtain ⟨k, hk, g⟩ := (y _ (by omega)).1 g
        exact (List.nodup_cons.1 h).1 ((Fin.ext (by omega) : k = j) ▸ hk))
      refine ⟨e ▸ z.1, fun b hb => ?_⟩
      rw [e, z.2 b hb, Bool.or_eq_true, decide_eq_true_eq, y b hb]
      simp only [List.mem_cons, exists_eq_or_imp]
      exact or_congr_left (by omega)
    · have e : maskAt (j :: L) n = maskAt L n := by rw [maskAt, List.filter_cons_of_neg (by simpa using c)]; rfl
      refine ⟨e ▸ x, fun b hb => ?_⟩
      rw [e, y b hb]
      simp only [List.mem_cons, exists_eq_or_imp]
      exact ⟨.inr, fun g => g.resolve_left (by omega)⟩
theorem maskAt_snoc (L : List Place) (j : Place) (n : Nat) : maskAt (L ++ [j]) n = maskAt L n + if j.val / 8 = n then 2 ^ (j.val % 8) else 0 := by
  unfold maskAt
  rw [List.filter_append, List.map_append, List.sum_append]
  split <;> simp [*]
theorem mask_back {L : List Place} (n : L.Nodup) (h : ∀ j ∈ L, j.val < 128) : (∀ b ∈ maskOf L, b < 256) ∧ ∀ j, j ∈ inMask (maskOf L) 0 ↔ j ∈ L := by
  refine ⟨fun b hb => ?_, fun j => ?_⟩
  · obtain ⟨z, -, rfl⟩ := List.mem_map.1 hb
    exact (maskAt_bits z n).1
  · have e : j.val < 128 → (maskOf L).getD (0 + j.val / 8) 0 = maskAt L (j.val / 8) := fun g => by
      have : j.val / 8 < 16 := by omega
      simp [maskOf, maskAt, tab, List.getD_eq_getElem?_getD, this]
    rw [mem_mask]
    refine ⟨fun ⟨x, y⟩ => ?_, fun x => ⟨h j x, ?_⟩⟩
    · rw [e x, (maskAt_bits _ n).2 _ (by omega)] at y
      obtain ⟨k, hk, g⟩ := y
      exact (Fin.ext (by omega) : k = j) ▸ hk
    · rw [e (h j x), (maskAt_bits _ n).2 _ (by omega)]
      exact ⟨j, x, by omega⟩
end Threshold.JPf
