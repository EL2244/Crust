import CoordinatorProg.LineKit
import CoordinatorProg.LineLensA
/-! The table of lengths, and values of these lengths. -/
namespace Threshold.JPf.Ln
open E2E hiding Vec Head PartySlot
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Out Threshold.Moulin.Out.L Threshold.Num Threshold.JCode Threshold.Code Classical
variable (O : Oracle) {c : Lot} {i : Place}
open Pk

structure IsLens (c : Lot) (n : Nat) (i : Place) (L : Vec) : Prop where
  size : L.size = 10
  parts : c.parts n i = tab 4 fun k => (rd L (2 * k), rd L (2 * k + 1))
  keys : rd L 8 = (c.form n i).keys ∧ rd L 9 = (c.form n i).to.length
  le : rd L 0 ≤ 160000 ∧ rd L 1 = 0 ∧ rd L 2 ≤ 3840 ∧ rd L 3 ≤ 65536 ∧ rd L 4 ≤ 40 ∧ rd L 5 ≤ 153600 ∧ rd L 6 ≤ 5400000 ∧ rd L 7 ≤ 155000 ∧
    rd L 8 ≤ 8 ∧ rd L 9 ≤ 128
theorem lens_spec {L hd h0 : Vec} {m : Nat} (f : Fine c) (h : Params c.R i hd) (k : Params c.R (c.R.S.headD 0) h0) (hz : L = Lang.zeros 10)
    (e : rd hd 9 = m ∧ rd h0 9 = m ∧ word hd 280 = 0) (hm : 2 ≤ m ∧ m ≤ 20) (hs : 18 < m → i ∈ c.R.S) :
    l_lens.Does O [] [L, hd, h0] fun _ out => IsLens c m i (out 0) := by
  have pk := f.ok.2.1
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := fc_form f h.me hm.1 hm.2 hs
  obtain ⟨d1, d2⟩ := fc_deal f h.me
  obtain ⟨e1, e2, e3, e4, e5, e6, -⟩ := task_eq pk f.ok.1
  obtain ⟨-, t1, t2, -⟩ := Pk.task_le c.R.task e6
  obtain ⟨q1, q2, -⟩ := pos_iff pk f.ok.1 h.me
  obtain ⟨-, p2, p3, -, -, -, p7, p8, p10⟩ := h.par
  have l : c.R.places.length = c.R.S.length + c.R.N.length := List.length_append
  rw [e5, ← p7, ← p10] at q1
  rw [← p3, ← p10] at q2
  have q3 : i ∉ c.R.D ↔ 2 * rd hd 3 < rd hd 10 := by rw [q2]; omega
  simp only [q3] at f1
  simp only [q1, q2, ← p7] at f6 f7 f8 f9 d1 d2
  obtain ⟨r1, r2, r3⟩ := e
  have sh := h.size; have bh := h.bnd; have sk := k.size; have il := i.isLt
  subst hz
  vc_start
  vc_step 2
  vc_call bare_spec O f k ⟨r2, hm⟩ rfl
  obtain ⟨⟨a1, a2, -⟩, ⟨-, -, -, a3⟩, bp, -⟩ := h_l_bare
  replace a3 := (a3 i).1
  vc_call pdims_spec O pk f.ok.1 h rfl (by omega)
  have z1 : rd z 30 = nF c.R.task := rd_of_toList h_j_pdims.eq
  have z2 : rd z 55 = nG c.R.task := rd_of_toList h_j_pdims.eq
  have z3 : rd z 32 = _ ∧ rd z 33 = _ ∧ rd z 34 = _ := h_j_pdims.get.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have bz := h_j_pdims.bnd
  rw [← z1, ← z3.1, ← z3.2.1] at d1
  rw [← z2, ← z3.2.2] at d2
  rw [← z1, ← z2, ← z3.1, ← z3.2.1, ← z3.2.2] at f7
  rw [← a2] at f1 f2
  rw [← a3, ← p2] at f3
  have f63 : rd hd 3 ≤ 63 := by have := h_j_pdims.le; omega
  vc_cut g < 2 ^ 21 ∧ (m ≠ 2 → g = if m ≤ 11 then c.R.task.cnt m else 0)
  · vc_split
    · vc_call pcnt_spec O h_j_pdims (by omega) (by omega)
      vc
      exact ⟨h_j_pcnt.2, fun _ => by rw [if_pos (by omega)]; exact h_j_pcnt.1⟩
    · vc
      exact ⟨by omega, fun _ => by rw [if_neg (by omega)]⟩
  have u1 : (if rd hd 10 < rd hd 7 then rd z 33 else 0) ≤ rd z 30 - rd z 32 ∧ rd z 32 ≤ rd z 30 := by omega
  have u2 : (if rd hd 10 < rd hd 7 then rd z 34 else 0) ≤ rd z 55 := by omega
  have u3 : (if rd hd 10 < rd hd 7 then 1 else 0) ≤ rd hd 7 := by split <;> omega
  vc
  rw [f3] at f4 f5
  refine ⟨by simp, ?_, ?_, ?_⟩
  · show [_, _, _, _] = [_, _, _, _]
    rw [f1, f3, f6, f7]
    simp [rd_wr]
    refine ⟨by split <;> rfl, ?_⟩
    split
    · rfl
    · next ne => exact (hcut.2 ne).symm
  · rw [f8, f9]; simp [rd_wr]
  · simp [rd_wr]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (repeat' split) <;> first | omega | (rw [if_neg (by assumption)] at f4 f5; first | exact f4 | exact f5)
theorem IsLens.sum {L : Vec} {n : Nat} (h : IsLens c n i L) : c.size n i = lenP (rd L 0) + lenP (rd L 2) + lenP (rd L 4) + lenP (rd L 6) +
    3 * (rd L 1 + rd L 3 + rd L 5 + rd L 7) + 64 * rd L 8 + 32 * rd L 9 ∧ c.size n i ≤ 27000000 := by
  have e : c.size n i = lenP (rd L 0) + lenP (rd L 2) + lenP (rd L 4) + lenP (rd L 6) +
      3 * (rd L 1 + rd L 3 + rd L 5 + rd L 7) + 64 * rd L 8 + 32 * rd L 9 := by
    rw [Lot.size, h.parts, ← h.keys.1, ← h.keys.2]
    simp [tab, List.range_succ]
    omega
  have := h.le
  exact ⟨e, by rw [e]; unfold lenP; omega⟩
theorem size_spec {L : Vec} {n : Nat} (h : IsLens c n i L) : l_size.Does O [] [L] fun r _ => r = c.size n i := by
  obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9⟩ := h.le
  have s := h.size
  obtain ⟨e, b⟩ := h.sum
  vc_start
  vc_call j_lenp.spec O _ (by omega)
  vc_call j_lenp.spec O _ (by omega)
  vc_call j_lenp.spec O _ (by omega)
  vc_call j_lenp.spec O _ (by omega)
  vc
  omega

/-- The number of bytes of vectors with the lengths M. -/
def fcLen (M : List (Nat × Nat)) : Nat := (M.map fun x => lenP x.1 + 3 * x.2).sum
def ValsAt (s : Vec) (x : Nat) (M : List (Nat × Nat)) : Prop :=
  ∃ vs : List E2E.Vec, vs.map (fun v => (v.p.length, v.q.length)) = M ∧ Has s x (vs.flatMap body)
theorem fc_flat (vs : List E2E.Vec) : (vs.flatMap body).length = fcLen (vs.map fun v => (v.p.length, v.q.length)) := by
  induction vs with
  | nil => rfl
  | cons v l ih => rw [List.flatMap_cons, List.length_append, ih, length_body]; rfl
theorem valsAt_snoc {s : Vec} {x a b : Nat} {M : List (Nat × Nat)} : ValsAt s x (M ++ [(a, b)]) ↔
    (ValsAt s x M ∧ Rd.SegP s (x + fcLen M) a 0 16291530649) ∧ Rd.SegQ s (x + fcLen M + lenP a) b := by
  constructor
  · rintro ⟨vs, e, h⟩
    obtain ⟨l, m, rfl, rfl, e1⟩ := List.map_eq_append_iff.1 e
    obtain ⟨v, rfl, e2⟩ := List.map_eq_singleton_iff.1 e1
    cases e2
    rw [List.flatMap_append, List.flatMap_singleton, has_append, body, has_append, fc_flat, length_encP] at h
    exact ⟨⟨⟨l, rfl, h.1⟩, v.p, rfl, h.2.1, fun y _ => ⟨Nat.zero_le _, valP_lt y⟩⟩, v.q, rfl, h.2.2⟩
  · rintro ⟨⟨⟨l, rfl, h⟩, p, rfl, h1, -⟩, q, rfl, h2⟩
    refine ⟨l ++ [⟨p, q⟩], by simp, ?_⟩
    rw [List.flatMap_append, List.flatMap_singleton, has_append, body, has_append, fc_flat, length_encP]
    exact ⟨h, h1, h2⟩
/-- b stands in s at x and is long enough. -/
theorem valsAt_iff {s : Vec} {x : Nat} {M : List (Nat × Nat)} {b : Bytes} (h : Has s x b) (l : fcLen M ≤ b.length) : ValsAt s x M ↔ L.Vals M b := by
  refine exists_congr fun vs => and_congr_right fun e => ?_
  have n := fc_flat vs
  rw [e] at n
  constructor
  · intro k
    refine List.prefix_of_prefix_length_le (l₃ := s.toList.drop x) ?_ ?_ (by omega)
    · rw [← k.2]; exact List.take_prefix ..
    · rw [← h.2]; exact List.take_prefix ..
  · rintro ⟨t, rfl⟩
    exact (has_append.1 h).1
theorem vals_spec {s L : Vec} {n y : Nat} (h : IsLens c n i L) (bs : Bnd s 256) (hy : y + fcLen (c.parts n i) ≤ s.size) (hy' : y < 2 ^ 30) :
    l_vals.Does O [y] [s, L] fun r _ => r = bit (ValsAt s y (c.parts n i)) := by
  have sl := h.size
  have bl : ∀ k, k < 4 → rd L (2 * k) ≤ 5400000 ∧ rd L (2 * k + 1) ≤ 5400000 := fun k hk => by
    have := h.le
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> simp only [Nat.reduceMul, Nat.reduceAdd, Nat.mul_zero, Nat.zero_add] <;> omega
  rw [h.parts] at hy ⊢
  obtain ⟨M, hM⟩ : ∃ M : Nat → List (Nat × Nat), M = fun k => tab k fun k => (rd L (2 * k), rd L (2 * k + 1)) := ⟨_, rfl⟩
  have nx : ∀ k, M (k + 1) = M k ++ [(rd L (2 * k), rd L (2 * k + 1))] := fun k => by rw [hM]; simp [tab, List.range_succ]
  have nl : ∀ k, fcLen (M (k + 1)) = fcLen (M k) + lenP (rd L (2 * k)) + 3 * rd L (2 * k + 1) := fun k => by rw [nx]; simp [fcLen]; omega
  have mono : ∀ k, k < 4 → fcLen (M (k + 1)) ≤ fcLen (M 4) := fun k hk => by
    have := nl 1; have := nl 2; have := nl 3
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> simp only [Nat.reduceAdd] at * <;> omega
  rw [show (tab 4 fun k => (rd L (2 * k), rd L (2 * k + 1))) = M 4 by rw [hM]] at hy ⊢
  have m0 : M 0 = [] := by rw [hM]; rfl
  obtain ⟨Y, hY⟩ : ∃ Y, Y = y := ⟨_, rfl⟩
  vc_start
  vc
  vc_for x = Y + fcLen (M k) ∧ x ≤ Y + 50000000 * k ∧ ok = bit (ValsAt s Y (M k))
  · rw [m0]
    exact ⟨hY.symm, by omega, (bit_pos ⟨[], rfl, by simp; omega, rfl⟩).symm⟩
  · obtain ⟨i1, i2, i3⟩ := inv
    obtain ⟨b1, b2⟩ := bl k hi_k
    have := nl k; have := mono k hi_k
    have := Rd.lenP_le (rd L (2 * k))
    vc_call j_lenp.spec O _ (by omega)
    vc_call j_okp.spec O _ _ _ _ (by rw [size_slice (by omega)]; omega) (by omega) bs.slice (Nat.le_refl _)
    vc_call j_okq.spec O _ _ (size_slice (by omega)) (by omega) bs.slice
    subst h_j_lenp
    have : ok ≤ 1 := by rw [i3]; unfold bit; split <;> omega
    vc
    refine ⟨by omega, by omega, ?_⟩
    rw [hok, i3, h_j_okp, h_j_okq, band, band, nx]
    refine bit_congr ?_
    rw [valsAt_snoc, Rd.segP_slice (by omega), Rd.segQ_slice (by omega), i1]
  · vc
    exact hY ▸ inv.2.2
end Threshold.JPf.Ln
