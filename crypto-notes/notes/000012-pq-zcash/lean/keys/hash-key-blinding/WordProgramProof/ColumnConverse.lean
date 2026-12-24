import WordProgramProof.ColumnChecks
/-! Converse of qry_ok: a column that passes the verifier's checks passes the text's. -/
open Finset Classical Polynomial
namespace TowerProofs.SlotPrograms
open ReferenceVerifier GeneratorTree Cx Sh
variable {Msg Cell : Type} [Fintype Cell] {C : Cx Msg Cell} {π : FamilyFormats.Par} {s : Sh} {P : Prog}
attribute [local irreducible] SM PX Q.apl in
theorem qry_of (o : s.ok P = true) {x} {c : CT} {hd sw w : LV} {fg fy pl u} {j : Fin s.t} {X : Fin (C0 π s x).n} {col : List TowerField.K} {a : Cl Q} (lu : c.u.length = s.LR) (hx : ∀ i < 4, C.D (g hd i) = KeccakPrograms.e (x i)) (hp : C.D pl = KeccakPrograms.e u)
    (hX : X.1 = KeccakPrograms.I (j, 16 * (j % 4), s.d) u 0) (hw : C.dl w = (col.take 20).map KeccakPrograms.e) (ha : a.1 = (F0 π s P x).co (c.v C))
    (z : (C0 π s x).Ag (fun e => (C.D (prs2 sw (2 * e)), C.D (prs2 sw (2 * e + 1))), cmb XP (s.K0 + s.r) fun i => C.D (fg i)) X col ∧ (C0 π s x).Yg a (fun i => C.D (fy i)) X col) :
    ∀ t ∈ s.qT s.PX hd (Prog.rwT s c ++ [fr c.be 1]) ((List.range (s.r + 1)).map fun e => zc (prs2 sw (2 * e)) (prs2 sw (2 * e + 1)) (s.w + 1)) (tb (s.K0 + s.r) fg) (tb s.K0 fy) pl w j, C.D t = 0 := by
  obtain ⟨⟨-, a0, a7, -, -, -, a8, a1, a2, a3, a4, a5, -⟩, -⟩ := Sh.el o
  have two := CharTwo.two_eq_zero (R := Q)
  have X2 : X.1 < 2 ^ 16 := X.2.trans_le a5
  simp only [qT, List.forall_mem_cons, List.forall_mem_map, List.mem_range, D_add]
  generalize hf : (List.range 7).map _ = xf
  have b := bt_eq (C := C) (f := xf) (F := (List.range' 0 7).map fun k => (1, om cbQ (X / 2 ^ k))) (by
    rw [← hf, List.range_eq_range', List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    exact fun k m => congrArg ([1, ·]) (hX ▸ D_px a4 ((Nat.mul_lt_mul_of_pos_right j.2 (Nat.two_pow_pos _)).trans_le a5) (by simpa using m) hp)) 7
  have lf : xf.length = 7 := by simp [← hf]
  obtain ⟨l1, b1⟩ := b 0 4 (by omega) (by omega); obtain ⟨-, b2⟩ := b 4 7 (by omega) (by omega)
  replace b1 := fun i l => (show C.D (g (bt xf 0 4) i) = _ from b1 i l).trans (ten_prod (fun k => om cbQ (X / 2 ^ k)) 4 0 i)
  replace b2 := fun i l => (show C.D (g (bt xf 4 7) i) = _ from b2 i l).trans (ten_prod (fun k => om cbQ (X / 2 ^ k)) 3 4 i)
  have e : ∀ i < 16, ∀ a < 8, C.D (g (bt xf 0 4) i) * C.D (g (bt xf 4 7) a) = (XP (a * 16 + i)).eval (om cbQ X) := fun i l a m => by
    rw [b1 i l, b2 a m, XP_om cantorQ 7 _ (by omega) _ (by omega), prod_range_add _ 4 3, mul_comm a]
    congr 1 <;> refine prod_congr rfl fun k m => ?_ <;> rw [Nat.testBit_two_pow_mul_add (i := 4) _ l]
    · rw [if_pos (mem_range.mp m), zero_add]
    · rw [if_neg (show ¬ 4 + k < 4 by omega), Nat.add_sub_cancel_left]
  have U : ∀ i < s.w + 3, C.D (g ((List.range (s.w + 3)).map (uT w)) i) = (C0 π s x).dU col i := fun i l => by
    rw [g_map _ l, uT, D_sT]; exact sum_congr rfl fun k _ => (den_view ..).trans (congrArg (Q.apl _ · _) ((D_prs2 ..).trans (by rw [hw])))
  obtain ⟨⟨z3, z2⟩, z1⟩ := z
  rw [D_ip2 e (by omega), D_ip2 e (by omega), U _ (by omega), U _ (by omega), ← and_assoc, and_comm, and_comm (b := _ = 0)]
  refine ⟨fun i l => ?_, ?_, ?_⟩
  · rw [CharTwo.add_eq_zero, hx i l, D_g, hw, ← z3 i l]; exact (KeccakPrograms.ge _ i).trans (by rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega)]; rfl)
  · rw [D_ipk _ _ (s.r + 1) (by simp), List.map_map, sum_congr rfl (g := fun k => ∑ i ∈ range (s.w + 2), C.D (prs2 sw (2 * k)) * C.D (prs2 sw (2 * k + 1)) ^ i * (XP k).eval (om cbQ X) * (C0 π s x).dU col i) fun k m => ?_, sum_comm]
    · change eval (om cbQ X) _ = (C0 π s x).dU col (s.w + 2) + ∑ i : Fin (s.w + 2), (∑ k : Fin (s.r + 1), C.D (prs2 sw (2 * k)) * C.D (prs2 sw (2 * k + 1)) ^ i.1 * (XP k).eval (om cbQ X)) * (C0 π s x).dU col i at z2
      simp only [sum_range, ← sum_mul]
      rw [add_assoc, CharTwo.add_eq_zero]; exact z2.trans (add_comm ..)
    · have m := mem_range.mp m
      have y := e k (by omega) 0 (by omega)
      rw [show C.D (g (bt xf 4 7) 0) = 1 from (b2 0 (by omega)).trans (by simp), mul_one, zero_mul, zero_add] at y
      rw [g_map _ m, y, Function.comp, D_ipk _ _ (s.w + 2) (by rw [(D_zc (C := C) ..).1]; omega), mul_sum]
      exact sum_congr rfl fun i l => by have l := mem_range.mp l; rw [U i (by omega), (D_zc ..).2 i (by omega)]; ring
  · have q := D_eqs (C := C) (r := c.u) (a := 0) (n := s.LR) (by omega) (by rw [LR, if_neg (by omega)]; have := (Nat.log2_lt (n := s.w - 1) (k := 3) (by omega)).2 (by omega); omega)
    have wl := Sh.w_le a0
    have lr : (Prog.rwT s c).length = s.w := by simp [Prog.rwT, tn, q.1, wl]
    rw [D_ipk _ _ (s.w + 1) (by simp [lr]), sum_range_succ, show g (_ ++ _) s.w = fr c.be 1 from lr ▸ g_app _ _ 0, U _ (by omega), D_fr,
      sum_congr rfl (g := fun i => C.D c.be * (eqT (C.dl c.u) i * (C0 π s x).dU col i)) fun i m => ?_, ← mul_sum]
    · change eval (om cbQ X) _ = ∑ i : Fin ((F0 π s P x).w + 2), a.1 i * (C0 π s x).dU col i at z1
      rw [ha, Fr.co_sum] at z1; simp only [CT.v, F0, C0] at z1 ⊢
      rw [add_assoc, CharTwo.add_eq_zero, z1]; ring
    · have m := mem_range.mp m
      rw [g_left _ (lr ▸ m), U i (by omega), ← mul_assoc, show C.dl c.u = sl (C.dl c.u) 0 s.LR by simp [sl, ← lu, dl], ← q.2 i (by omega)]; congr 1
      simp [Prog.rwT, tn, g, m, List.getD_eq_getElem?_getD, q.1, show i < 2 ^ s.LR by omega]
end TowerProofs.SlotPrograms
