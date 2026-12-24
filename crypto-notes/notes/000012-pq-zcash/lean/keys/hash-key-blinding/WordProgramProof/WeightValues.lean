import WordProgramProof.WordProgramInstance
import WordProgramProof.TableValues
import WordProgramProof.WeightForms
/-! Values of the tables of weights, and of the public part. -/
open Finset Classical
namespace TowerProofs.SlotPrograms
open ReferenceVerifier Cx
variable {Msg Cell : Type} [Fintype Cell] {C : Cx Msg Cell} {π : FamilyFormats.Par} {s : Sh} {P : Prog}
theorem D_ite (c : Prop) [Decidable c] (a b) : C.D (if c then a else b) = if c then C.D a else C.D b := apply_ite ..
theorem D_tn1 (x) {b : LV} {m i} (h : b.length = m) (l : i < m) : C.D (g (tn [x] b) i) = C.D x * C.D (g b i) := by rw [D_tn _ h (by omega), Nat.div_eq_of_lt l, Nat.mod_eq_of_lt l]; rfl
theorem eq6 {r : LV} (h : 6 ≤ r.length) {l} (m : l < 64) : C.D (g (eqs r 3 3) (l / 8)) * C.D (g (eqs r 0 3) (l % 8)) = eqT ((C.dl r).take 6) l := by
  have n : ((C.dl r).take 3).length = 3 := by simp [dl]; omega
  rw [(D_eqs (by omega) (by omega)).2 _ (by omega), (D_eqs (by omega) (by omega)).2 _ (by omega), show 6 = 3 + 3 from rfl, List.take_add, eqT_app _ _ _ (by rw [n, List.length_take_of_le (by simp [dl]; omega)]; exact m), n, mul_comm]; rfl
theorem D_gT {z : LV} (h : z.length = 6) (th x) : ∀ a < 3, ∀ l < 64, C.D (ga (gT z th) (64 * a + l)) = (F0 π s P x).gW (C.dl z) (C.D th) a l := fun a u l m => by
  have n := (D_eqs (C := C) (r := z) (a := 0) (n := 3) (by omega) (by omega)).1
  have t : ∀ y, C.D (g (tn (eqs z 3 3) (tn [y] (eqs z 0 3))) l) = C.D y * eqT (C.dl z) l := fun y => by
    rw [D_tn _ (show _ = 8 by rw [tn_len, n]; rfl) (by omega), D_tn1 _ n (by omega), mul_left_comm, eq6 h.ge m, List.take_of_length_le (by simp [dl, h])]
  rw [gT, ga_tb (by omega), Fr.gW]
  obtain rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  · rw [if_pos (by omega), if_pos rfl, Nat.mul_zero, Nat.zero_add, mul_comm]; exact congrArg (Q.of (2 ^ l) * ·) (t th)
  · rw [if_neg (by omega), if_pos (by omega), if_neg one_ne_zero, if_pos rfl, Nat.add_sub_cancel_left, t]; simp
  · rw [if_neg (by omega), if_neg (by omega), if_neg two_ne_zero, if_neg (by omega), Nat.add_sub_cancel_left, mul_comm]
    refine congrArg (Q.of (2 ^ l) * ·) ((den_mul ..).trans ((mul_comm ..).trans ((eq6 (C := C) h.ge (l := 63) (by omega)).trans ?_)))
    match z, h with | [_, _, _, _, _, _], _ => simp [dl, eqT]
theorem D_kT {G} {w : ℕ → ℕ → Q} (h : ∀ a < 3, ∀ l < 64, C.D (ga G (64 * a + l)) = w a l) (k) {l} (m : l < 64) : C.D (ga (P.kT G) (64 * k + l)) = P.kern w k l := by
  rw [Prog.kT, ga_tb', Prog.kern]; split
  · rw [D_sm, List.map_map, show (64 * k + l) / 64 = k by omega, show (64 * k + l) % 64 = l by omega]
    refine congrArg _ (List.map_congr_left fun p _ => ?_)
    simp only [Function.comp, Pc.kT, Pc.kern, D_ite, den_add, den_0, D_sT, h 2 (by omega) _ (Nat.mod_lt _ (by omega))]
    rw [sum_congr rfl fun a u => by rw [h a (mem_range.1 u) _ (Nat.mod_lt _ (by omega))]]
  · rw [List.getD_eq_default _ _ (by omega)]; rfl
theorem D_eq3 (r : LV) (a f) {i} (h : i < 8) : C.D (g (eq3 (mo3 r a) f) i) = eqT [C.D (g r a), C.D (g r (a + 1)), C.D (g r (a + 2))] i ^ 2 ^ f := by
  have : C.D (g (eq3 (mo3 r a) f) i) = (∑ j ∈ range 8, if i &&& j = i then C.D (g (mo3 r a) j) else 0) ^ 2 ^ f := by
    rw [sum_pow_char_pow, show g (eq3 (mo3 r a) f) i = sT 8 fun j => if i &&& j = i then fr (g (mo3 r a) j) f else 0 by simp [eq3, g, h], D_sT]
    exact sum_congr rfl fun j _ => by split <;> simp
  rw [this]; congr 1
  simp only [mo3]; generalize g r a = x, g r (a + 1) = y, g r (a + 2) = z
  interval_cases i <;> simp [sum_range_succ, g, eqT, CharTwo.sub_eq_add] <;> ring
theorem D_eT {r : LV} (h : r.length = 9) (f) {c} (m : c < 512) : C.D (ga (eT r f) c) = eqT (C.dl r) c ^ 2 ^ f := by
  have n : ∀ a, (eq3 (mo3 r a) f).length = 8 := fun _ => by simp [eq3]
  rw [eT, ga_arr, D_tn _ (show _ = 64 by rw [tn_len, n, n]) (by omega), D_tn _ (n _) (by omega), D_eq3 _ _ _ (by omega), D_eq3 _ _ _ (by omega), D_eq3 _ _ _ (by omega), ← mul_pow, ← mul_pow]
  match r, h with
  | [a, b, d, e, i, j, k, l, o], _ =>
    rw [show C.dl [a, b, d, e, i, j, k, l, o] = ([C.D a, C.D b, C.D d] ++ [C.D e, C.D i, C.D j]) ++ [C.D k, C.D l, C.D o] from rfl, eqT_app _ _ _ (by simpa using m), eqT_app _ _ _ (by simp; omega), mul_comm, mul_comm (eqT _ (_ / 8))]; rfl
theorem rows_sum (h : P.rows.length ≤ 512) (F : List (ℕ × ℕ) → ℕ → Q) (z : ∀ c, F [] c = 0) : (P.rows.zipIdx.map fun x => F x.1 x.2).sum = ∑ c ∈ range 512, F (P.row c) c := by
  rw [← sum_range_add_sum_Ico _ h, sum_eq_zero (s := Ico _ _) fun c m => by rw [Prog.row, List.getD_eq_default _ _ (mem_Ico.1 m).1, z], add_zero, ← List.toFinset_range, List.sum_toFinset _ List.nodup_range]
  exact congrArg _ (List.ext_getElem (by simp) fun i a _ => by simp at a; simp [Prog.row, a])
theorem D_bm {l} (m : l < 64) {t} {y : W} (h : C.D t = KeccakPrograms.e y) : C.D (.view (BM.getD l #[]) t) = bK (y.getLsbD l) := by
  rw [show BM.getD l #[] = mat fun i => if i = l then 1 else 0 by simp [BM, m], D, den_view, KL.apl_eq, sum_eq_single_of_mem l (mem_range.2 (by omega)) fun i u n => by simp [mat, mem_range.1 u, n]]
  rw [show den C.tv C.ρ t = _ from h, KeccakPrograms.e, KL.q2_bit, if_pos m]; simp [mat, show l < 128 by omega, toK, bK]
theorem v1 (o : P.ok = true) (k : s.ok P = true) : V1 π s P C := fun x rho z u th a b c => by
  simp only [Prog.ok, Sh.ok, Bool.and_eq_true, decide_eq_true_eq] at o k
  rw [Prog.pubT, D_sm, List.map_map, Prog.pubK]
  refine (rows_sum o.1.2 (fun r i => C.D (sm (r.map _) * ga _ i)) fun _ => by simp).trans (sum_congr rfl fun i m => ?_)
  rw [D, den_mul, mul_comm, ← D, ← D, D_eT a 0 (mem_range.1 m), pow_zero, pow_one, D_sm, List.map_map]
  refine congrArg _ (congrArg _ (List.map_congr_left fun t _ => ?_))
  simp only [Function.comp, D_ite, D_sT, den_0]; split; swap; rfl
  refine sum_congr rfl fun l m => ?_
  have m := mem_range.1 m
  rw [Prog.env, if_neg (show ¬ t.1 < P.NW by omega)]; split
  · rw [D, den_mul, ← D, ← D, D_kT (D_gT b th x) _ m, D_bm m (c _ (by omega))]; rfl
  · rw [D_kT (D_gT (π := π) (s := s) (P := P) b th x) _ m, nat_bit _ m, bK]; split <;> simp
#print axioms v1
end TowerProofs.SlotPrograms
