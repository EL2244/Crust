import WordProgramProof.ProverSimulatorDefs
/-! Honest messages keep the verifier's running value true: after phase 6 it equals the expected sum (sv_hon). -/
open Finset Classical Polynomial
namespace TowerProofs.SlotPrograms
open PT
variable {K Msg Cell Qq S : Type} [Field K]
theorem gd_vec {n i} (f : ℕ → K) (h : i < n) : gd (vec n f) i = f i := by simp [gd, vec, h]
def fv (st : List K → K → List K → K → K) (M : List K → List K) : List K → K → List K → K
  | _, s, [] => s
  | rs, s, r :: l => fv st M (rs ++ [r]) (st rs s (M rs) r) l
theorem fv_inv {st M} (I : ℕ → List K → K → Prop) (h : ∀ n rs s r, I (n + 1) rs s → I n (rs ++ [r]) (st rs s (M rs) r)) : ∀ l rs s, I l.length rs s → I 0 (rs ++ l) (fv st M rs s l)
  | [], _, _, i => by simpa [fv] using i
  | r :: l, rs, s, i => by simpa [fv] using fv_inv I h l _ _ (h _ rs s r i)
theorem Prog.of_holds {P : Prog} {b : ℕ → ℕ → K} {u} (h : P.Holds (wds b) u) (c l) : P.opK 0 b u c l * P.opK 1 b u c l = P.opK 2 b u c l := by
  rw [opK, opK, opK, ← bK_and, ← BitVec.getLsbD_and, row]
  by_cases x : c < P.rows.length
  · rw [List.getD_eq_getElem _ _ x, h _ (List.getElem_mem x)]
  · rw [List.getD_eq_default _ _ (by omega)]; simp [op, xor]
variable [CharP K 2] {M : List K → List K}
theorem plain_c (J) (A B : ℕ → ℕ → K) (p : ℕ → K) (R : K) {l : List K} {n s} (ln : l.length = n) (hM : ∀ rs, ∀ i < 2, gd (M rs) i = plM J A B n rs i + p (2 * rs.length + i)) (e : s = ∑ j ∈ range J, ip n (A j) (B j) + R) :
    fv (stP gd) M [] s l = ∑ j ∈ range J, mle l (A j) * mle l (B j) + (l.prod * R + pdot (pw l) p) := by
  have := fv_inv (st := stP gd) (M := M) (fun k rs s => rs.length + k = n ∧ s = ∑ j ∈ range J, ip k (folds rs (A j)) (folds rs (B j)) + (rs.prod * R + pdot (pw rs) p)) (fun k rs s r ⟨u, i⟩ => ⟨by simp; omega, ?_⟩) l [] s ⟨by simpa, by simpa [pw, pdot, dot, ln] using e⟩
  · simpa [ip, mle] using this.2
  have z : ∀ a b c d : K, (a + r * (b - a)) * (c + r * (d - c)) = a * c + r * (a * c + b * d) + (r + r ^ 2) * ((a + b) * (c + d)) := fun a b c d => by
    linear_combination (-(2 * r * a * c) - r * b * d - r ^ 2 * (a * d + b * c)) * CharTwo.two_eq_zero (R := K)
  simp only [stP, i, hM _ _ two_pos, hM _ _ one_lt_two, plM, show n - rs.length - 1 = k by omega, folds_snoc, pw_snoc, pdot_add, pdot_map, pdot2, List.prod_append, List.prod_singleton, List.length_map, pw_len, ip, sum_pow, fold, z,
    if_true, one_ne_zero, if_false, sum_add_distrib, ← mul_sum]
  ring
theorem eq_c {N} (x : ℕ → K) (A B D : ℕ → ℕ → K) (p : ℕ → K) {ta l : List K} (ln : l.length = ta.length) (hM : ∀ rs, ∀ i < 2, gd (M rs) i = eqM N x A B D ta rs i + p (2 * rs.length + i)) (e : ∀ l c, A l c * B l c = D l c) :
    fv (stE gd ta) M [] 0 l = ∑ j ∈ range N, x j * (mle l (A j) * mle l (B j) + mle l (D j)) + pdot (ew ta l) p := by
  have := fv_inv (st := stE gd ta) (M := M) (fun k rs s => rs.length + k = ta.length ∧ s = ip k (eqT (ta.drop rs.length)) (fun c => ∑ l ∈ range N, x l * (folds rs (A l) c * folds rs (B l) c + folds rs (D l) c)) + pdot (ew ta rs) p)
    (fun k rs s r ⟨u, i⟩ => ⟨by simp; omega, ?_⟩) l [] 0 ⟨by simpa, by simp [ew, pdot, dot, ip, e, CharTwo.add_self_eq_zero]⟩
  · simpa [ip, mle, ln, eqT] using this.2
  have v : rs.length < ta.length := by omega
  rw [List.drop_eq_getElem_cons v] at i
  simp only [stE, i, hM _ _ two_pos, hM _ _ one_lt_two, eqM, show ta.length - rs.length - 1 = k by omega, folds_snoc, ew_snoc, pdot_add, pdot2, ew_len, List.getD_eq_getElem _ _ v, List.length_append, List.length_singleton,
    ip, sum_pow, eqT, Nat.mul_mod_right, Nat.mul_add_mod, if_true, Nat.mul_div_cancel_left _ two_pos, show ∀ i, (2 * i + 1) / 2 = i from fun i => by omega, Nat.one_mod, one_ne_zero, if_false]
  generalize ta[rs.length] = t
  rw [show ∀ a b c d e f g h : K, a + b + c * (d + e) + f * (g + h) = a + c * d + f * g + (b + (c * e + f * h)) from by intros; ring, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine congrArg (· + _) (sum_congr rfl fun c _ => ?_)
  simp only [mul_sum, ← sum_add_distrib, fold]
  refine sum_congr rfl fun j _ => ?_
  generalize folds rs (A j) (2 * c) = a, folds rs (A j) (2 * c + 1) = a', folds rs (B j) (2 * c) = b, folds rs (B j) (2 * c + 1) = b', folds rs (D j) (2 * c) = d, folds rs (D j) (2 * c + 1) = d'
  linear_combination (eqT (ta.drop (rs.length + 1)) c * x j * (t * (a * b + a * b' + a' * b + a' * b' + d') + r * (2 * a * b + d) + r ^ 2 * (a * b' + a' * b))) * CharTwo.two_eq_zero (R := K)
theorem sw_c (a p p' : ℕ → K) (R : K) {l : List K} {s} (hp : ∀ b < l.length, p' b = p b ^ 2 ^ 2 ^ b) (hM : ∀ rs, gd (M rs) 0 = swM a rs + p rs.length) (e : s = ∑ k ∈ range 128, a k + R) :
    fv (stS gd) M [] s l = ∑ k ∈ range 128, cs l k (a k) + R + (∑ b ∈ range l.length, p b + pdot l p') := by
  have := fv_inv (st := stS gd) (M := M) (fun k rs s => rs.length + k = l.length ∧ s = ∑ k ∈ range 128, cs rs k (a k) + R + (∑ b ∈ range rs.length, p b + pdot rs p')) (fun k rs s r ⟨u, i⟩ => ⟨by simp; omega, ?_⟩) l [] s ⟨by simp, by simpa [cs, pdot, dot] using e⟩
  · simpa using this.2
  have t : ∑ k ∈ range 128, cs (rs ++ [r]) k (a k) = ∑ k ∈ range 128, cs rs k (a k) + swM a rs + r * swM a rs ^ 2 ^ 2 ^ rs.length := by
    rw [swM, sum_pow_char_pow, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun k _ => by rw [cs_snoc]; split <;> simp [CharTwo.add_self_eq_zero]
  rw [stS, i, hM, t, pdot_add, List.length_append, List.length_singleton, sum_range_succ (n := rs.length), add_pow_char_pow, ← hp _ (by omega), show ∀ q, pdot [r] q = r * q 0 from fun q => by simp [pdot, dot]]
  simp only [add_zero]; ring
namespace Fr
variable (F : Fr K Msg Cell) {C : PC K Qq Msg Cell S} (M : Ms C) (c : Co K) (d : Hd K)
def Len : Prop := c.ta.length = 9 ∧ c.rho.length = 9 ∧ c.s.length = 6 ∧ c.r.length = 7 ∧ c.sg.length = 7 ∧ c.u.length = F.LR
def put : Co K := { c with ab := M.m 3 (c.cut 2 c.s) 0, bb := M.m 3 (c.cut 2 c.s) 1 }
def mm (n k : ℕ) (rs : List K) : List K := vec n (M.m k (c.cut k rs))
/-- the running value after phase 6 -/
def sv : K := fv (stP gd) (mm M c 2 6) [] (fv (stS gd) (mm M c 1 5) [] (fv (stP gd) (mm M c 2 4) [] (fv (stP gd) (mm M c 2 2) [] (fv (stE gd c.ta) (mm M c 2 1) [] 0 c.rho) c.s +
  c.ab * (c.bb + c.th) + c.th ^ 2 * c.bb + F.P.pubK (eqT c.rho) (F.gW c.s c.th) F.u) c.r) c.sg) c.u
def pd (i : ℕ) : K := d.D (F.NS - 1 - (F.L + i))
/-- the words meet the rows, the table holds them, the derived pads are derived -/
structure Val : Prop where
  rel : F.P.Holds (wds fun j => bitT F.τ (d.W j)) F.u
  w : ∀ j < F.P.NW / 2, d.D j = d.W j
  pc : F.pd d 46 = F.pd d 44 * F.pd d 45
  pq : ∀ b < 7, F.pd d (54 + b) = F.pd d (47 + b) ^ 2 ^ 2 ^ b
variable {F c d} (h : F.HO C) (v : F.Val d)
include h v
theorem sv_hon (ln : F.Len c) (e : put (F.hon C d) c = c) : F.sv (F.hon C d) c = ∑ x ∈ range F.m, (F.a c x * F.ws d.D c x + F.e c x * F.rowP d.D d.r x) := by
  obtain ⟨n0, n1, n2, n3, n4⟩ := h.num
  obtain ⟨l0, la, lb, lr, ld, lo⟩ := ln
  have two := CharTwo.two_eq_zero (R := K)
  have ea : c.ab = mle c.s (fun l => F.xp l * mle c.rho (F.O d.W 0 l)) + F.pd d 44 := (congrArg Co.ab e).symm
  have eb : c.bb = mle c.s (fun l => mle c.rho (F.O d.W 1 l)) + F.pd d 45 := (congrArg Co.bb e).symm
  have L : ∑ x ∈ range 512, eqT c.rho x * ∑ i ∈ range 3, ∑ l ∈ range 64, F.gW c.s c.th i l * F.O d.W i l x =
      c.th * mle c.s (fun l => F.xp l * mle c.rho (F.O d.W 0 l)) + c.th ^ 2 * mle c.s (fun l => mle c.rho (F.O d.W 1 l)) + c.s.prod * ∑ l ∈ range 64, F.xp l * mle c.rho (F.O d.W 2 l) := by
    simp only [mle_eq, ip, la, lb, sum_range_succ (n := 2), sum_range_succ (n := 1), sum_range_one, mul_sum, ← sum_add_distrib, gW, Nat.reducePow]
    rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by simp; ring
  have lin := L.symm.trans (Prog.lin h.P _ _ (fun j => bit_bit h.fr F.τ (d.W j)) F.u)
  have m0 : 0 < F.m := by unfold Fr.L at n2; omega
  have ns : F.NS = F.w * F.m + F.m := Nat.succ_mul ..
  have ly : (F.y c).length ≤ F.NS := by simp [y, ew_len, pw_len, la, lb, lr, ld]; unfold Fr.L at n4; omega
  have y0 : ∀ n < F.L, (F.y c).getD n 0 = 0 := fun n l => by rw [y, List.getD_append _ _ _ _ (by simpa [Fr.L] using l)]; simp [show n < 1 + 2 * F.LR from l]
  rw [sv, plain_c (M := mm (F.hon C d) c 2 6) F.m (fun x i => if i < F.w then F.A c (i * F.m + x) else 0) (fun x i => if i < F.w then d.D (i * F.m + x) else 0) (fun i => d.r (1 + i)) (∑ x ∈ range F.m, (F.y c).getD (F.m - 1 - x) 0 * F.rowP d.D d.r x) lo
    (fun rs i l => (gd_vec _ l).trans (by rw [add_comm _ i]; rfl))]
  · have k : pdot (pw c.u) (fun i => d.r (1 + i)) = ∑ x ∈ range F.m, (0 :: pw c.u).getD (F.m - 1 - x) 0 * F.rowP d.D d.r x := by
      rw [← pdot_rev (by rw [List.length_cons, pw_len]; unfold Fr.L at n2; omega), ← List.singleton_append, pdot_add]
      simp only [pdot, dot, pw_len, List.length_singleton, sum_range_one, List.getD_cons_zero, zero_mul, zero_add]
      refine sum_congr rfl fun i l => ?_
      have := mem_range.1 l; unfold Fr.L at n2
      rw [rowP, show F.m - 1 - (F.m - 1 - (1 + i)) = 1 + i by omega, if_pos (by unfold Fr.L; omega)]
    simp only [k, mle_eq, ip, lo, sum_tr n1]
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by rw [Fr.e, add_mul, mul_assoc]; rfl
  rw [sw_c (M := mm (F.hon C d) c 1 5) (fun k => ck F.τ c.r k * ∑ j ∈ range (F.P.NW / 2), F.mu c j * fi k (d.W j)) (fun i => F.pd d (47 + i)) (fun i => F.pd d (54 + i))
    (c.r.prod * (c.s.prod * pdot (ew c.ta c.rho) (F.pd d) + pdot (pw c.s) (fun i => F.pd d (18 + i)) + ((c.bb + c.th) * F.pd d 44 + (c.ab + c.th ^ 2) * F.pd d 45 + F.pd d 46)) + pdot (pw c.r) fun i => F.pd d (30 + i))
    (ld ▸ v.pq) fun rs => (gd_vec _ one_pos).trans (by rw [← zero_add (47 + _)]; rfl)]
  · have k := pdot_rev ly d.D
    rw [ns, sum_range_add] at k
    have k1 : ∑ x ∈ range F.m, (ip F.LR (fun i => if i < F.w then F.A c (i * F.m + x) else 0) fun i => if i < F.w then d.D (i * F.m + x) else 0) = ∑ j ∈ range (F.w * F.m), F.A c j * d.D j := by
      rw [sum_grid, sum_comm]; exact sum_congr rfl fun x l => (sum_tr n1 _ _).trans (sum_congr rfl fun i u => by rw [if_pos (mem_range.mp u)])
    have k2 : ∑ x ∈ range F.m, (F.y c).getD (F.m - 1 - x) 0 * F.rowP d.D d.r x = ∑ x ∈ range F.m, (F.y c).getD (F.w * F.m + F.m - 1 - (F.w * F.m + x)) 0 * d.D (F.w * F.m + x) :=
      sum_congr rfl fun x l => by rw [show F.w * F.m + F.m - 1 - (F.w * F.m + x) = F.m - 1 - x by omega, rowP]; split; exacts [by rw [y0 _ ‹_›, zero_mul, zero_mul], rfl]
    rw [k1, k2]; simp only [A, add_mul, sum_add_distrib, ns]
    rw [add_assoc, add_assoc (∑ j ∈ range (F.w * F.m), _), ← k, ← ns]; refine congrArg₂ (· + ·) ?_ ?_
    · simp only [mul_comm _ (d.D _), sum_tr n3.le, cs_mul, ld]; simp only [mul_sum (range 128)]; rw [sum_comm]
      refine sum_congr rfl fun k l => ?_
      have l := mem_range.mp l
      rw [Nat.mod_eq_of_lt (show k < 2 ^ 7 from l), sum_pow_char_pow, mul_sum]
      exact sum_congr rfl fun j m => by rw [mul_pow, fi, ← pow_mul, ← pow_add, Nat.sub_add_cancel l.le, h.fr, v.w j (mem_range.1 m)]; ring
    · have hp : ∀ i, d.D (F.NS - 1 - (1 + 2 * F.LR + i)) = F.pd d i := fun _ => rfl
      simp only [y, pdot_add, pdot_map, List.length_append, List.length_map, List.length_replicate, ew_len, pw_len, la, lb, lr, ld, hp, List.length_cons, List.length_nil, ← add_assoc, Nat.reduceAdd, Nat.reduceMul]
      simp [pdot, dot, sum_range_succ]; ring
  rw [plain_c (M := mm (F.hon C d) c 2 4) (F.P.NW / 2) (F.P.lamK (eqT c.rho) (F.gW c.s c.th)) (fun j => bitT F.τ (d.W j)) (fun i => F.pd d (30 + i))
    (c.s.prod * pdot (ew c.ta c.rho) (F.pd d) + pdot (pw c.s) (fun i => F.pd d (18 + i)) + ((c.bb + c.th) * F.pd d 44 + (c.ab + c.th ^ 2) * F.pd d 45 + F.pd d 46)) lr fun rs i l => (gd_vec _ l).trans (by rw [← add_assoc, add_comm _ i]; rfl)]
  · refine congrArg (· + _) ?_; simp only [mle_bit (lr.trans n0.symm), mul_sum]; rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [mu]; ring
  rw [plain_c (M := mm (F.hon C d) c 2 2) 1 (fun _ l => F.xp l * mle c.rho (F.O d.W 0 l)) (fun _ l => mle c.rho (F.O d.W 1 l)) (fun i => F.pd d (18 + i)) (∑ l ∈ range 64, F.xp l * mle c.rho (F.O d.W 2 l) + pdot (ew c.ta c.rho) (F.pd d)) lb
    fun rs i l => (gd_vec _ l).trans (by rw [← add_assoc, add_comm _ i]; rfl)]
  · rw [sum_range_one, v.pc]; simp only [ip, Nat.reducePow]
    generalize mle c.s (fun l => F.xp l * mle c.rho (F.O d.W 0 l)) = α, mle c.s (fun l => mle c.rho (F.O d.W 1 l)) = β at *
    rw [ea, eb]
    linear_combination lin + (α * β + F.P.pubK (eqT c.rho) (F.gW c.s c.th) F.u - F.pd d 44 * F.pd d 45) * two
  rw [eq_c (M := mm (F.hon C d) c 2 1) (N := 64) F.xp (F.O d.W 0) (F.O d.W 1) (F.O d.W 2) (F.pd d) (la.trans l0.symm) (fun rs i l => (gd_vec _ l).trans (by rw [add_comm _ i]; rfl)) fun l c => Prog.of_holds v.rel c l]
  simp [ip, mul_add, sum_add_distrib, mul_assoc, add_assoc]
end Fr
end TowerProofs.SlotPrograms
