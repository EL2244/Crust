import MoulinProg.SReadC
/-! Places of entries, and the tests of lists, words and tags. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
variable (O : Oracle)
open Rd

theorem cell_le {n : Nat × Nat} (h1 : n.1 < 2 ^ 26) (h2 : n.2 < 2 ^ 26) : cell n ≤ 603979785 := by
  have := lenP_le n.1; unfold cell; split <;> omega
theorem lenE_le {a : Vec} (b : Bnd a (2 ^ 26)) {j : Nat} (h : j ≤ 256) : lenE (pairAt a) j ≤ 154618824962 := by
  have : (sumN j fun k => cell (pairAt a k)) ≤ j * 603979785 := sumN_bound fun k _ => cell_le (b _) (b _)
  unfold lenE; omega
theorem lenE_succ (g : Nat → Nat × Nat) (j : Nat) : lenE g (j + 1) = lenE g j + cell (g j) := by simp only [lenE, sumN_succ]; omega
theorem lenT_succ (t : Nat → Nat) (j : Nat) : lenT t (j + 1) = lenT t j + if t j = 0 then 0 else 33 := by simp only [lenT, sumN_succ]; omega
theorem lenE_congr {g g' : Nat → Nat × Nat} {j : Nat} (h : ∀ k, k < j → g k = g' k) : lenE g j = lenE g' j :=
  congrArg (2 + ·) (sumN_same fun k hk => by rw [h k hk])
theorem places_run (ix pl : Vec) (o : Nat) (hi : ix.size = 256) (hp : pl.size = 512) (b : Bnd pl (2 ^ 26)) (ho : o < 2 ^ 50) :
    j_places.Does O [o] [ix, pl] fun r out => r = o + lenE (pairAt pl) 256 ∧ Is (out 0) 256 (bodyAt (pairAt pl) o) := by
  vc_start; vc
  vc_for x = o + lenE (pairAt pl) j ∧ Fill ix ix₀ (bodyAt (pairAt pl) o) j
  · exact ⟨by rw [hx]; rfl, Fill.start⟩
  · have l := lenE_le b (j := j) (by omega)
    have i1 := inv.1
    have l1 := lenP_le (rd pl (2 * j))
    have b1 := b (2 * j)
    vc
    · exact ⟨by rw [lenE_succ, cell, if_pos (show (pairAt pl j).1 + (pairAt pl j).2 = 0 from hc)]; omega,
        inv.2.wr (by omega) (by rw [bodyAt, if_pos (show (pairAt pl j).1 + (pairAt pl j).2 = 0 from hc)]; omega)⟩
    · vc_call (j_lenp.spec O _ (Nat.lt_trans b1 (by decide)))
      vc
      exact ⟨by rw [lenE_succ, cell, if_neg (show ¬ (pairAt pl j).1 + (pairAt pl j).2 = 0 from hc)]; simp only [pairAt] at *; omega,
        inv.2.wr (by omega) (by rw [bodyAt, if_neg (show ¬ (pairAt pl j).1 + (pairAt pl j).2 = 0 from hc)]; omega)⟩
  · vc
    exact ⟨inv.1, inv.2.is sz_ix⟩
theorem oke_run (s ix pl : Vec) (o : Nat) (g : Nat → Nat × Nat) (hi : ix.size = 256 ∧ ∀ j, j < 256 → rd ix j = bodyAt g o j)
    (hp : pl.size = 512 ∧ ∀ j, j < 256 → pairAt pl j = g j) (b : Bnd pl (2 ^ 26)) (bs : Bnd s 256) (ho : o + lenE g 256 ≤ s.size ∧ s.size < 2 ^ 40) :
    j_oke.Does O [o] [s, ix, pl] fun r _ => r = bit (SegE s o g) := by
  have room : ∀ j, j < 256 → o + lenE g (j + 1) ≤ s.size := fun j hj => Nat.le_trans (Nat.add_le_add_left (lenE_mono g hj) _) ho.1
  have sg := segE_iff bs room
  have s1 := hi.1; have s2 := hp.1; have s3 := ho.2
  have r0 : o + 2 ≤ s.size := by have := room 0 (by omega); unfold lenE at this; omega
  vc_start; vc
  vc_for n = (sumN j fun j => bit ((g j).1 + (g j).2 ≠ 0)) ∧ n ≤ j ∧
    ok = bit (∀ k, k < j → (g k).1 + (g k).2 ≠ 0 → rd s (o + lenE g k) = k ∧ SegV s (o + lenE g k + 1) (g k) 0 16291530649)
  · exact ⟨rfl, Nat.le_refl _, (bit_pos nofun).symm⟩
  · have e := hp.2 j hi_j
    have e1 : rd pl (2 * j) = (g j).1 := congrArg Prod.fst e
    have e2 : rd pl (2 * j + 1) = (g j).2 := congrArg Prod.snd e
    have x := hi.2 j hi_j
    have rm := room j hi_j
    have i2 := inv.2.1
    have b1 := b (2 * j); have b2 := b (2 * j + 1)
    rw [lenE_succ, cell] at rm
    rw [bodyAt] at x
    vc_split
    · have c : ¬ (g j).1 + (g j).2 = 0 := by omega
      rw [if_neg c] at rm x
      vc
      vc_call (okv_run O s _ _ _ _ _ ⟨by omega, by rw [e1, e2]; omega, s3⟩ (by omega) (by omega) bs (Nat.le_refl _))
      vc
      refine ⟨by rw [sumN_succ, bit_pos c]; omega, by omega, ?_⟩
      try rw [hok]
      rw [inv.2.2, h_j_okv, band, band]
      refine bit_congr ?_
      rw [forall_lt_succ', x, e1, e2, show o + lenE g j + 9 - 9 = o + lenE g j by omega, show o + lenE g j + 9 - 8 = o + lenE g j + 1 by omega]
      exact ⟨fun h => ⟨h.1.1, fun _ => ⟨h.1.2, h.2⟩⟩, fun h => ⟨⟨h.1, (h.2 c).1⟩, (h.2 c).2⟩⟩
    · have c : (g j).1 + (g j).2 = 0 := by omega
      vc
      refine ⟨by rw [sumN_succ, bit_neg fun z => z c]; exact inv.1, by omega, inv.2.2.trans (bit_congr ?_)⟩
      rw [forall_lt_succ']
      exact ⟨fun h => ⟨h, fun z => absurd c z⟩, And.left⟩
  · vc
    rw [inv.2.2, band]
    exact bit_congr (by rw [sg, le_two, inv.1])
theorem okt_run (s ix pl : Vec) (o : Nat) (t : Nat → Nat) (hi : ix.size = 256 ∧ ∀ j, j < 256 → rd ix j = tagAt t o j)
    (hp : pl.size = 256 ∧ ∀ j, j < 256 → rd pl j = t j) (bs : Bnd s 256) (ho : o + lenT t 256 ≤ s.size ∧ s.size < 2 ^ 40) :
    j_okt.Does O [o] [s, ix, pl] fun r _ => r = bit (SegT s o t) := by
  have room : ∀ j, j < 256 → o + lenT t (j + 1) ≤ s.size := fun j hj => Nat.le_trans (Nat.add_le_add_left (lenT_mono t hj) _) ho.1
  have sg := segT_iff bs room
  have s1 := hi.1; have s2 := hp.1; have s3 := ho.2
  have r0 : o + 2 ≤ s.size := by have := room 0 (by omega); unfold lenT at this; omega
  vc_start; vc
  vc_for n = (sumN j fun j => bit (t j ≠ 0)) ∧ n ≤ j ∧ ok = bit (∀ k, k < j → t k ≠ 0 → rd s (o + lenT t k) = k)
  · exact ⟨rfl, Nat.le_refl _, (bit_pos nofun).symm⟩
  · have e := hp.2 j hi_j
    have x := hi.2 j hi_j
    have rm := room j hi_j
    have i2 := inv.2.1
    rw [lenT_succ] at rm
    rw [tagAt] at x
    vc_split
    · have c : ¬ t j = 0 := by omega
      rw [if_neg c] at rm x
      vc
      refine ⟨by rw [sumN_succ, bit_pos c]; omega, by omega, ?_⟩
      try rw [hok]
      rw [inv.2.2, band]
      refine bit_congr ?_
      rw [forall_lt_succ', x, show o + lenT t j + 1 - 1 = o + lenT t j by omega]
      exact ⟨fun h => ⟨h.1, fun _ => h.2⟩, fun h => ⟨h.1, h.2 c⟩⟩
    · have c : t j = 0 := by omega
      vc
      refine ⟨by rw [sumN_succ, bit_neg fun z => z c]; exact inv.1, by omega, inv.2.2.trans (bit_congr ?_)⟩
      rw [forall_lt_succ']
      exact ⟨fun h => ⟨h, fun z => absurd c z⟩, And.left⟩
  · vc
    rw [inv.2.2, band]
    exact bit_congr (by rw [sg, le_two, inv.1])
theorem okw_run (s : Vec) (x o k n : Nat) (bs : Bnd s 256) (hk : k ≤ 3 ∧ (k = 0 → n = 0) ∧ (k = 1 → n = 64) ∧ n < 2 ^ 28)
    (ho : o = (x + if k < 2 then 1 else 5) ∧ x + lenW (k, n) ≤ s.size ∧ s.size < 2 ^ 40) :
    j_okw.Does O [o, k, n] [s] fun r _ => r = bit (SegW s x (k, n)) := by
  obtain ⟨rfl, h2, h3⟩ := ho
  have h4 := hk.2.2.2
  rw [lenW] at h2
  dsimp only at h2
  by_cases c : k < 2
  · rw [if_pos c] at h2 ⊢
    vc_start
    vc_step 1
    vc_split
    · vc
      exact bit_congr (segW_low bs c hk.2.1 hk.2.2.1 (by omega)).symm
    · omega
  · rw [if_neg c] at h2 ⊢
    by_cases d : k = 2
    · subst d
      rw [if_pos rfl] at h2
      vc_start
      vc_step 1
      vc_split
      · omega
      vc_split
      · vc
        vc_call (j_okq.spec O _ n (size_slice (by omega)) (by omega) bs.slice)
        vc
        rw [le_slice_zero (Nat.le_refl _)] at h_load32
        try rw [hok]
        rw [h_j_okq, band, h_load32.1]
        exact bit_congr (by rw [segW_two bs (by omega) (by omega), segQ_slice (by omega), and_assoc]; rfl)
      · omega
    · have d3 : k = 3 := by omega
      subst d3
      rw [if_neg d] at h2
      vc_start
      vc_step 1
      vc_split
      · omega
      vc_split
      · omega
      vc
      vc_call (j_lenp.spec O n (by omega))
      subst h_j_lenp
      vc_call (j_okp.spec O _ n 0 _ (size_slice (by omega)) (by omega) bs.slice (Nat.le_refl _))
      vc
      rw [le_slice_zero (Nat.le_refl _)] at h_load32
      try rw [hok]
      rw [h_j_okp, band, h_load32.1]
      exact bit_congr (by rw [segW_three bs (by omega) (by omega), segP_slice (by omega), and_assoc]; rfl)
theorem tail_run (ix pl : Vec) (o : Nat) (g : Nat → Nat × Nat) (hi : ix.size = 256 ∧ ∀ j, j < 256 → rd ix j = bodyAt g o j)
    (hp : pl.size = 512 ∧ ∀ j, j < 256 → pairAt pl j = g j) (b : Bnd pl (2 ^ 26)) (ho : o + lenE g 256 < 2 ^ 40) :
    j_tail.Does O [] [ix, pl] fun r _ => r = o + lenE g 256 := by
  have e := hp.2 255 (by omega)
  have e1 : rd pl 510 = (g 255).1 := congrArg Prod.fst e
  have e2 : rd pl 511 = (g 255).2 := congrArg Prod.snd e
  have x := hi.2 255 (by omega)
  have s1 := hi.1; have s2 := hp.1
  have l := lenE_succ g 255
  have l1 := lenP_le (g 255).1
  have key : rd ix 255 + lenP (g 255).1 + 3 * (g 255).2 = o + lenE g 256 := by
    rw [x, bodyAt, show 256 = 255 + 1 from rfl, l, cell]
    split <;> omega
  vc_start
  vc_call (j_lenp.spec O _ (Nat.lt_trans (b 510) (by decide)))
  rw [e1] at h_j_lenp
  vc
  omega
/-- The pairs from place c of pl on are g. -/
def Cols (pl : Vec) (c : Nat) (g : Nat → Nat × Nat) : Prop :=
  c + 512 ≤ pl.size ∧ Bnd pl (2 ^ 26) ∧ ∀ j, j < 256 → (rd pl (c + 2 * j), rd pl (c + 2 * j + 1)) = g j
theorem Cols.pair {pl : Vec} {c : Nat} {g : Nat → Nat × Nat} (h : Cols pl c g) :
    (Lang.slice pl c 512).size = 512 ∧ ∀ j, j < 256 → pairAt (Lang.slice pl c 512) j = g j :=
  ⟨size_slice h.1, fun j hj => by rw [pairAt, rd_slice_lt (by omega), rd_slice_lt (by omega), ← Nat.add_assoc]; exact h.2.2 j hj⟩
theorem Cols.le {pl : Vec} {c : Nat} {g : Nat → Nat × Nat} (h : Cols pl c g) : lenE g 256 ≤ 154618824962 := by
  rw [← lenE_congr h.pair.2]; exact lenE_le h.2.1.slice (Nat.le_refl _)
theorem rows {ix : Vec} {a : Nat} {f : Nat → Nat} (h : a + 256 ≤ ix.size) (e : ∀ j, j < 256 → rd ix (a + j) = f j) :
    (slice ix a 256).size = 256 ∧ ∀ j, j < 256 → rd (slice ix a 256) j = f j := ⟨size_slice h, fun j hj => by rw [rd_slice_lt hj]; exact e j hj⟩
theorem places_at {pl : Vec} {c : Nat} {g : Nat → Nat × Nat} (h : Cols pl c g) (y : Nat) (hy : y < 2 ^ 50) (ix : Vec) (hi : ix.size = 256) (o : Nat)
    (e : o = y) : j_places.Does O [o] [ix, slice pl c 512] fun r out => r = y + lenE g 256 ∧ Is (out 0) 256 (bodyAt g y) := by
  subst e
  refine (places_run O ix _ o hi h.pair.1 h.2.1.slice hy).mono fun r out H => ⟨by rw [H.1, lenE_congr h.pair.2], H.2.congr fun j hj => ?_⟩
  rw [bodyAt, bodyAt, h.pair.2 j hj, lenE_congr fun k hk => h.pair.2 k (by omega)]
end Threshold.JPf
