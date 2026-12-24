import WordProgramProof.RoundBounds
import WordProgramProof.TableValues
import TowerProofs.NlSealedDecoders
/-! Values of the checks of one column. -/
open Finset Classical Polynomial
namespace TowerProofs.SlotPrograms
open ReferenceVerifier GeneratorTree Cx Sh
variable {Msg Cell : Type} [Fintype Cell] {C : Cx Msg Cell} {π : FamilyFormats.Par} {s : Sh} {P : Prog}
theorem g_app (a b : LV) (i) : g (a ++ b) (a.length + i) = g b i := by simp [g, List.getD, List.getElem?_append_right]
theorem g_left {a : LV} (b) {i} (h : i < a.length) : g (a ++ b) i = g a i := by simp [g, List.getD, List.getElem?_append_left h]
theorem ten_prod (v : ℕ → Q) : ∀ n o c, TowerProofs.ten ((List.range' o n).map fun k => (1, v k)) c = ∏ b ∈ range n, if c.testBit b then v (o + b) else 1
  | 0, _, _ => rfl
  | n + 1, o, c => by
    rw [List.range'_succ, List.map_cons, TowerProofs.ten, ten_prod v n, prod_range_succ', mul_comm]
    simp only [Nat.testBit_succ, Nat.testBit_zero, add_assoc, add_comm 1]; congr 1
    rcases Nat.mod_two_eq_zero_or_one c with h | h <;> simp [h]
theorem D_px {j k u pl} (d : s.d ≤ 16) (n : j * 2 ^ s.d < 2 ^ 16) (l : k < 7) (e : C.D pl = KeccakPrograms.e u) :
    C.D ((if k < s.d then .view (s.PX.getD (7 * (j % 4) + k) #[]) pl else 0) + .con (s0.om (j * 2 ^ s.d / 2 ^ k))) = om cbQ (KeccakPrograms.I (j, 16 * (j % 4), s.d) u 0 / 2 ^ k) := by
  rw [D_add, D_con, om_eq rfl ((Nat.div_le_self ..).trans_lt n), KeccakPrograms.I, Nat.xor_div_two_pow, om_xor, add_comm, mul_comm j]; congr 1
  simp only [om, Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow, mul_zero, add_zero, Nat.sub_zero, BitVec.testBit_toNat]
  split
  · have q : 7 * (j % 4) + k < 28 := by omega
    rw [show C.D (.view _ pl) = _ from den_view .., KL.apl_eq, show den _ _ pl = _ from e, ← sum_filter, sum_congr rfl (g := fun i => if (i / 16 = j % 4 ∧ i % 16 < s.d ∧ k ≤ i % 16) ∧ u.getLsbD i then cbQ (i % 16 - k) else 0) fun i m => ?_, ← sum_filter]
    · refine sum_nbij' (· % 16 - k) (16 * (j % 4) + k + ·) ?_ ?_ ?_ ?_ ?_ <;> simp only [mem_filter, mem_range, Bool.and_eq_true, decide_eq_true_eq] <;> intro i m
      · exact ⟨by omega, by omega, by convert m.2.2 using 2; omega⟩
      · exact ⟨by omega, by omega, by convert m.2.2 using 2; omega⟩
      exacts [by omega, by omega, trivial]
    · have m := mem_range.mp m
      simp only [PX, mat, Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range, q, m, if_true, Option.map_some, Option.getD_some, show (7 * (j % 4) + k) / 7 = j % 4 by omega, show (7 * (j % 4) + k) % 7 = k by omega, KeccakPrograms.e, KL.q2_bit]
      split
      · rw [if_pos (by omega)]; cases u.getLsbD i <;> simp [toK, *]
      · simp [*]
  · exact (sum_eq_zero fun i _ => if_neg (by simp; omega)).symm
theorem D_zc (φ ψ) : ∀ n, (zc φ ψ n).length = n + 1 ∧ ∀ i ≤ n, C.D (g (zc φ ψ n) i) = C.D φ * C.D ψ ^ i
  | 0 => ⟨rfl, fun i l => by obtain rfl := Nat.le_zero.1 l; simp [zc, g]⟩
  | n + 1 => by
    obtain ⟨a, b⟩ := D_zc φ ψ n
    rw [zc, List.range_succ, List.foldl_append, ← zc]
    refine ⟨by simp [a], fun i l => ?_⟩
    obtain l | rfl := l.lt_or_eq
    · exact (congrArg _ (g_left _ (by omega))).trans (b i (by omega))
    · have := Nat.log2_self_le (Nat.succ_ne_zero n); have := Nat.two_pow_pos (n + 1).log2
      rw [List.foldl_cons, List.foldl_nil, show g (_ ++ _) (n + 1) = _ from a ▸ g_app _ _ 0, show ∀ t, g [t] 0 = t from fun _ => rfl, D_mul, D_fr, b _ (by omega), mul_assoc, ← pow_add, Nat.sub_add_cancel ‹_›]
theorem D_ip2 {l h : LV} {x : Q} (e : ∀ i < 16, ∀ a < 8, C.D (g l i) * C.D (g h a) = (XP (a * 16 + i)).eval x) {n} (k : n ≤ 128) (f) : C.D (ip2 l h (tb n f) n) = (cmb XP n fun i => C.D (f i)).eval x := by
  simp only [ip2, D_sT, D_mul, cmb, eval_finsetSum, eval_mul, eval_C, mul_comm (C.D (f _))]
  rw [← sum_tr (show n ≤ (n + 15) / 16 * 16 by omega), sum_grid]
  refine sum_congr rfl fun a m => (sum_mul ..).trans (sum_congr rfl fun i u => ?_)
  rw [← e i (mem_range.mp u) a (by have := mem_range.mp m; omega), ga_tb', mul_comm 16, apply_ite C.D, D_0]; ring
attribute [local irreducible] SM PX Q.apl in
theorem qry_ok (o : s.ok P = true) {x} {c : CT} {hd sw w : LV} {fg fy pl u} {j : Fin s.t} {X : Fin (C0 π s x).n} {col : List TowerField.K} {a : Cl Q} (lu : c.u.length = s.LR) (hx : ∀ i < 4, C.D (g hd i) = KeccakPrograms.e (x i)) (hp : C.D pl = KeccakPrograms.e u)
    (hX : X.1 = KeccakPrograms.I (j, 16 * (j % 4), s.d) u 0) (hw : C.dl w = (col.take 20).map KeccakPrograms.e) (ha : a.1 = (F0 π s P x).co (c.v C))
    (z : ∀ t ∈ s.qT s.PX hd (Prog.rwT s c ++ [fr c.be 1]) ((List.range (s.r + 1)).map fun e => zc (prs2 sw (2 * e)) (prs2 sw (2 * e + 1)) (s.w + 1)) (tb (s.K0 + s.r) fg) (tb s.K0 fy) pl w j, C.D t = 0) :
    (C0 π s x).Ag (fun e => (C.D (prs2 sw (2 * e)), C.D (prs2 sw (2 * e + 1))), cmb XP (s.K0 + s.r) fun i => C.D (fg i)) X col ∧ (C0 π s x).Yg a (fun i => C.D (fy i)) X col := by
  obtain ⟨⟨-, a0, a7, -, -, -, a8, a1, a2, a3, a4, a5, -⟩, -⟩ := Sh.el o
  have two := CharTwo.two_eq_zero (R := Q)
  have X2 : X.1 < 2 ^ 16 := X.2.trans_le a5
  simp only [qT, List.forall_mem_cons, List.forall_mem_map, List.mem_range, D_add] at z
  generalize hf : (List.range 7).map _ = xf at z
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
  obtain ⟨z1, z2, z3⟩ := z
  rw [D_ip2 e (by omega), U _ (by omega)] at z1 z2
  refine ⟨⟨fun i l => ?_, ?_⟩, ?_⟩
  · have := CharTwo.add_eq_zero.1 (z3 i l)
    rw [hx i l, D_g, hw] at this
    have := congrArg KeccakPrograms.lo ((KeccakPrograms.ge _ i).symm.trans this)
    rwa [KeccakPrograms.lo_e, KeccakPrograms.lo_e, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega)] at this
  · rw [D_ipk _ _ (s.r + 1) (by simp), List.map_map, sum_congr rfl (g := fun k => ∑ i ∈ range (s.w + 2), C.D (prs2 sw (2 * k)) * C.D (prs2 sw (2 * k + 1)) ^ i * (XP k).eval (om cbQ X) * (C0 π s x).dU col i) fun k m => ?_, sum_comm] at z2
    · show eval (om cbQ X) _ = (C0 π s x).dU col (s.w + 2) + ∑ i : Fin (s.w + 2), (∑ k : Fin (s.r + 1), C.D (prs2 sw (2 * k)) * C.D (prs2 sw (2 * k + 1)) ^ i.1 * (XP k).eval (om cbQ X)) * (C0 π s x).dU col i
      simp only [sum_range, ← sum_mul] at z2
      rw [add_assoc, CharTwo.add_eq_zero] at z2; exact z2.trans (add_comm ..)
    · have m := mem_range.mp m
      have y := e k (by omega) 0 (by omega)
      rw [show C.D (g (bt xf 4 7) 0) = 1 from (b2 0 (by omega)).trans (by simp), mul_one, zero_mul, zero_add] at y
      rw [g_map _ m, y, Function.comp, D_ipk _ _ (s.w + 2) (by rw [(D_zc (C := C) ..).1]; omega), mul_sum]
      exact sum_congr rfl fun i l => by have l := mem_range.mp l; rw [U i (by omega), (D_zc ..).2 i (by omega)]; ring
  · have q := D_eqs (C := C) (r := c.u) (a := 0) (n := s.LR) (by omega) (by rw [LR, if_neg (by omega)]; have := (Nat.log2_lt (n := s.w - 1) (k := 3) (by omega)).2 (by omega); omega)
    have wl := Sh.w_le a0
    have lr : (Prog.rwT s c).length = s.w := by simp [Prog.rwT, tn, q.1, wl]
    rw [D_ipk _ _ (s.w + 1) (by simp [lr]), sum_range_succ, show g (_ ++ _) s.w = fr c.be 1 from lr ▸ g_app _ _ 0, U _ (by omega), D_fr,
      sum_congr rfl (g := fun i => C.D c.be * (eqT (C.dl c.u) i * (C0 π s x).dU col i)) fun i m => ?_, ← mul_sum] at z1
    · show eval (om cbQ X) _ = ∑ i : Fin ((F0 π s P x).w + 2), a.1 i * (C0 π s x).dU col i
      rw [ha, Fr.co_sum]; simp only [CT.v, F0, C0] at z1 ⊢
      rw [add_assoc, CharTwo.add_eq_zero] at z1; rw [z1]; ring
    · have m := mem_range.mp m
      rw [g_left _ (lr ▸ m), U i (by omega), ← mul_assoc, show C.dl c.u = sl (C.dl c.u) 0 s.LR by simp [sl, ← lu, dl], ← q.2 i (by omega)]; congr 1
      simp [Prog.rwT, tn, g, m, List.getD_eq_getElem?_getD, q.1, show i < 2 ^ s.LR by omega]
#print axioms qry_ok
end TowerProofs.SlotPrograms
