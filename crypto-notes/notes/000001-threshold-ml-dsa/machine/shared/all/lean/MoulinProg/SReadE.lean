import MoulinProg.SReadD
/-! The places of the parts of a reply. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
variable (O : Oracle)
open Rd

/-- A plan, read by numbers. -/
structure Nums (p : Plan) (pl : Vec) : Prop where
  size : pl.size = 2320
  bnd : Bnd pl (2 ^ 26)
  head : rd pl 0 = p.sum.1 ∧ rd pl 1 = p.sum.2 ∧ rd pl 2 = bit (p.roots = true) ∧ rd pl 3 = p.word.1 ∧ rd pl 4 = p.word.2 ∧ rd pl 5 = p.gS ∧
    rd pl 6 = p.gW.1 ∧ rd pl 7 = p.gW.2 ∧ rd pl 8 = p.key ∧ rd pl 9 = p.rc
  ent : Cols pl 16 (onN p.ent)
  plain : Cols pl 528 (onN p.plain)
  kept : Cols pl 1040 (onN p.kept)
  sym : Cols pl 1552 (onN p.sym)
  tag : ∀ j, j < 256 → rd pl (2064 + j) = flag p j
  word : p.word.1 ≤ 3 ∧ (p.word.1 = 0 → p.word.2 = 0) ∧ (p.word.1 = 1 → p.word.2 = 64)
theorem nums {p : Plan} {a : Vec} (h : IsPlan p a) (b : Bnd a (2 ^ 26)) : Nums p a := by
  obtain ⟨⟨e0, e1, e2, e3, e4, e5⟩, ⟨s1, s2, s3, s4⟩, -, w⟩ := h
  have col : ∀ c c' (f : Place → Nat × Nat), c + 512 ≤ 2320 → c' = c + 1 → (∀ j : Place, (rd a (c + 2 * j), rd a (c' + 2 * j)) = f j) →
      Cols a c (onN f) := fun c c' f h1 h2 h3 => ⟨by omega, b, fun j hj => by
    have := h3 (pl j)
    rwa [pl_val hj, h2, Nat.add_right_comm] at this⟩
  exact ⟨e0, b, ⟨congrArg Prod.fst e1, congrArg Prod.snd e1, s1, congrArg Prod.fst e2, congrArg Prod.snd e2, e3, congrArg Prod.fst e4,
    congrArg Prod.snd e4, s2, s3⟩, col _ _ _ (by decide) rfl fun j => (s4 j).1, col _ _ _ (by decide) rfl fun j => (e5 j).1,
    col _ _ _ (by decide) rfl fun j => (e5 j).2, col _ _ _ (by decide) rfl fun j => (s4 j).2.1,
    fun j hj => by have := (s4 (pl j)).2.2; rwa [pl_val hj] at this, w⟩
/-- The ends of the parts rise and stay small. -/
theorem Nums.ends {p : Plan} {a : Vec} (h : Nums p a) : o1 p < 2 ^ 39 ∧ o2 p < 2 ^ 39 ∧ o3 p < 2 ^ 39 ∧ o4 p < 2 ^ 39 ∧ o5 p < 2 ^ 39 ∧
    o6 p < 7 * 10 ^ 11 ∧ o7 p < 7 * 10 ^ 11 ∧ o8 p < 7 * 10 ^ 11 ∧ ∀ j, j ≤ 256 → lenT (flag p) j ≤ 2 + j * 33 := by
  obtain ⟨a0, a1, -, -, a4, a5, a6, a7, -, -⟩ := h.head
  have b0 := h.bnd 0; have b1 := h.bnd 1; have b4 := h.bnd 4; have b5 := h.bnd 5; have b6 := h.bnd 6; have b7 := h.bnd 7
  have c0 := lenP_le p.sum.1; have c4 := lenP_le p.word.2; have c5 := lenP_le p.gS; have c6 := lenP_le p.gW.1
  have d1 := h.ent.le; have d2 := h.plain.le; have d3 := h.kept.le; have d4 := h.sym.le
  have w : lenW p.word ≤ 2 ^ 32 := by unfold lenW; split; omega; split <;> omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun j _ => Nat.add_le_add_left (sumN_bound fun k _ => by split <;> omega) 2⟩ <;>
    simp only [o8, o7, o6, o5, o4, o3, o2, o1] <;> omega
theorem built {a b1 b2 b3 b4 : Vec} (h : a.size = 1288) (h1 : b1.size = 256) (h2 : b2.size = 256) (h3 : b3.size = 256) (h4 : b4.size = 256)
    (v1 v2 v3 v4 : Nat) (A : Vec)
    (e : A = wr (wr (splice (splice (splice (wr (wr (splice (wr a 0 8) 8 b1) 1 v1) 4 v4) 264 b2) 520 b3) 776 b4) 2 v2) 3 v3) :
    (rd A 0 = 8 ∧ rd A 1 = v1 ∧ rd A 2 = v2 ∧ rd A 3 = v3 ∧ rd A 4 = v4) ∧
      ∀ j, j < 256 → rd A (8 + j) = rd b1 j ∧ rd A (264 + j) = rd b2 j ∧ rd A (520 + j) = rd b3 j ∧ rd A (776 + j) = rd b4 j := by
  subst e
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, fun j hj => ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [rd_wr_ne (by omega), rd_wr_ne (by omega), rd_splice_out (by omega), rd_splice_out (by omega),
      rd_splice_out (by omega), rd_wr_ne (by omega), rd_wr_ne (by omega), rd_splice_out (by omega),
      rd_wr_same (by omega)]
  · rw [rd_wr_ne (by omega), rd_wr_ne (by omega), rd_splice_out (by omega), rd_splice_out (by omega),
      rd_splice_out (by omega), rd_wr_ne (by omega), rd_wr_same (by simp only [size_wr, size_splice]; omega)]
  · rw [rd_wr_ne (by omega), rd_wr_same (by simp only [size_wr, size_splice]; omega)]
  · rw [rd_wr_same (by simp only [size_wr, size_splice]; omega)]
  · rw [rd_wr_ne (by omega), rd_wr_ne (by omega), rd_splice_out (by omega), rd_splice_out (by omega),
      rd_splice_out (by omega), rd_wr_same (by simp only [size_wr, size_splice]; omega)]
  · rw [rd_wr_ne (by omega), rd_wr_ne (by omega), rd_splice_out (by omega), rd_splice_out (by omega),
      rd_splice_out (by omega), rd_wr_ne (by omega), rd_wr_ne (by omega), rd_splice_add (by omega) (by simp only [size_wr, size_splice]; omega)]
  · rw [rd_wr_ne (by omega), rd_wr_ne (by omega), rd_splice_out (by omega), rd_splice_out (by omega),
      rd_splice_add (by omega) (by simp only [size_wr, size_splice]; omega)]
  · rw [rd_wr_ne (by omega), rd_wr_ne (by omega), rd_splice_out (by omega), rd_splice_add (by omega) (by simp only [size_wr, size_splice]; omega)]
  · rw [rd_wr_ne (by omega), rd_wr_ne (by omega), rd_splice_add (by omega) (by simp only [size_wr, size_splice]; omega)]
theorem offsets_at (p : Plan) (ix pl : Vec) (hi : ix.size = 1288) (h : Nums p pl) : j_offsets.Does O [] [ix, pl] fun _ out => Offs p (out 0) := by
  obtain ⟨a0, a1, -, a3, a4, a5, a6, a7, a8, a9⟩ := h.head
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ := h.ends
  have sz := h.size; have bp := h.bnd
  have d1 : o1 p = 8 + lenP p.sum.1 + 3 * p.sum.2 := rfl
  have d3 : o3 p = o2 p + lenW p.word := rfl
  have d7 : o7 p = o6 p + (8 + lenP p.gS) := rfl
  have d8 : o8 p = o7 p + (8 + lenP p.gW.1 + 3 * p.gW.2) := rfl
  vc_start
  vc_step 1
  vc_call (j_lenp.spec O _ (Nat.lt_trans (bp 0) (by decide)))
  rw [a0] at h_j_lenp
  vc_call (places_at O h.ent (o1 p) (by omega))
  have p1 := h_j_places.2
  have x1 : x = o2 p := h_j_places.1
  clear h_j_places
  vc_cut x = o3 p ∧ ix = wr ix₀ 1 (o2 p + if p.word.1 < 2 then 1 else 5)
  · unfold lenW at d3
    vc_split
    · vc
      rw [if_pos (by omega)] at d3 ⊢
      exact ⟨by omega, by rw [x1]⟩
    · rw [if_neg (by omega)] at d3 ⊢
      vc_split
      · vc
        rw [if_pos (by omega)] at d3
        exact ⟨by omega, by rw [x1]⟩
      · rw [if_neg (by omega)] at d3
        vc_step 1
        vc_call (j_lenp.spec O _ (Nat.lt_trans (bp 4) (by decide)))
        rw [a4] at h_j_lenp
        vc
        exact ⟨by omega, by rw [x1]⟩
  obtain ⟨x2, rfl⟩ := hcut
  vc_step 1
  vc_call (places_at O h.plain (o3 p) (by omega))
  have p2 := h_j_places.2
  have x3 : x = o4 p := h_j_places.1
  clear h_j_places
  vc_call (places_at O h.kept (o4 p) (by omega))
  have p3 := h_j_places.2
  have x4 : x = o5 p := h_j_places.1
  clear h_j_places
  vc_call (places_at O h.sym (o5 p) (by omega))
  have p4 := h_j_places.2
  have x5 : x = o6 p := h_j_places.1
  clear h_j_places
  vc_step 1
  vc_call (j_lenp.spec O _ (Nat.lt_trans (bp 5) (by decide)))
  rw [a5] at h_j_lenp
  have c5 := lenP_le p.gS
  vc_step 2
  vc_call (j_lenp.spec O _ (Nat.lt_trans (bp 6) (by decide)))
  rw [a6] at h_j_lenp
  have c6 := lenP_le p.gW.1
  vc
  vc_for x = o8 p + lenT (flag p) j ∧ (∀ k, k < 1032 → rd ix k = rd ix₀ k) ∧ ∀ k, k < j → rd ix (1032 + k) = tagAt (flag p) (o8 p) k
  · exact ⟨by unfold lenT sumN; omega, fun _ _ => rfl, nofun⟩
  · have t := h.tag j hi_j
    have l := n9 j (by omega)
    have i1 := inv.1
    vc
    · refine ⟨by rw [lenT_succ, if_pos (by omega)]; omega, fun k hk => by rw [rd_wr_ne (by omega)]; exact inv.2.1 k hk, forall_lt_succ'.2
        ⟨fun k hk => by rw [rd_wr_ne (by omega)]; exact inv.2.2 k hk, by rw [rd_wr_same (by omega), tagAt, if_pos (by omega)]; omega⟩⟩
    · refine ⟨by rw [lenT_succ, if_neg (by omega)]; omega, fun k hk => by rw [rd_wr_ne (by omega)]; exact inv.2.1 k hk, forall_lt_succ'.2
        ⟨fun k hk => by rw [rd_wr_ne (by omega)]; exact inv.2.2 k hk, by rw [rd_wr_same (by omega), tagAt, if_neg (by omega)]; omega⟩⟩
  · have l := n9 256 (by omega)
    have i1 : x = o9 p := inv.1
    have i0 := inv.1
    vc
    have s1 := p1.1; have s2 := p2.1; have s3 := p3.1; have s4 := p4.1
    have low : ∀ k, k < 5 ∨ (8 ≤ k ∧ k < 1032) ∨ 1032 ≤ k → rd (wr (wr (wr ix 5 x) 6 (x + rd pl 8)) 7 (x + rd pl 8 + 64 * rd pl 9)) k = rd ix k :=
      fun k hk => by rw [rd_wr_ne (by omega), rd_wr_ne (by omega), rd_wr_ne (by omega)]
    obtain ⟨⟨u0, u1, u2, u3, u4⟩, u⟩ := built hi s1 s2 s3 s4 (o2 p + if p.word.1 < 2 then 1 else 5) (x_4 + 8) (x_5 + 8) x_1 _ rfl
    have lw : ∀ k, k < 5 ∨ (8 ≤ k ∧ k < 1032) → _ = _ := fun k hk => (low k (by omega)).trans (inv.2.1 k (by omega))
    refine ⟨by rw [size_wr, size_wr, size_wr, sz_ix], ⟨(lw 0 (by omega)).trans u0, (lw 1 (by omega)).trans u1, ((lw 2 (by omega)).trans u2).trans (by omega),
      ((lw 3 (by omega)).trans u3).trans (by omega), ((lw 4 (by omega)).trans u4).trans x2, ?_, ?_, ?_⟩, fun j hj =>
      ⟨((lw _ (by omega)).trans (u j hj).1).trans (p1.2 j hj), ((lw _ (by omega)).trans (u j hj).2.1).trans (p2.2 j hj),
        ((lw _ (by omega)).trans (u j hj).2.2.1).trans (p3.2 j hj), ((lw _ (by omega)).trans (u j hj).2.2.2).trans (p4.2 j hj),
        (low _ (by omega)).trans (inv.2.2 j hj)⟩⟩
    · rw [rd_wr_ne (by omega), rd_wr_ne (by omega), rd_wr_same (by omega), i1]
    · rw [rd_wr_ne (by omega), rd_wr_same (by rw [size_wr]; omega), i1, a8]
    · rw [rd_wr_same (by rw [size_wr, size_wr]; omega), i1, a8, a9]
end Threshold.JPf
