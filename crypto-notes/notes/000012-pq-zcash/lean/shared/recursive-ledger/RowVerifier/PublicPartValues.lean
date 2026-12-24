import RowVerifier.RoundPadValues
/-! Values of the public part and of mu. -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace CompiledCircuits.BlakeRowVerifier.Emb
open TowerField Leaf TowerProofs TowerProofs.SlotPrograms
variable {F : Type} [Field F] [CharP F 2] (e : Emb F) (ρ : Env) (ch : Tm → Bool) (c : Par)
theorem filt_sum (p : ℕ → Bool) (f : ℕ → F) (n) : (((List.range n).filter p).map f).sum = ∑ i ∈ range n, f i * bK (p i) := by
  induction n with | zero => rfl | succ n ih => rw [List.range_succ, List.filter_append, List.map_append, List.sum_append, ih, sum_range_succ]; cases h : p n <;> simp [h, bK]
theorem pub_half {gA gB pq G} (h : e.Tb ρ gA gB pq G) (x : K) (r : ℕ) (a M : K) (k : ∀ l < 64, M.getLsbD l = Nat.testBit 0xffffffff00000000 ((l + r) % 64) ∧ (M.getLsbD l → kmF a (p2 l) = p2 (((l + r) % 64 + 63) % 64))) :
    e.φ a * e.φ (x &&& M) * e.v ρ pq = ∑ l ∈ range 64, (pubP r).kern G l * bK (x.getLsbD l) := by
  rw [e.φ_sum (x &&& M), mul_sum, sum_mul]; refine sum_congr rfl fun l m => ?_
  have k := k l (mem_range.1 m); have lt := Nat.mod_lt ((l + r) % 64 + 63) (show 0 < 64 by omega)
  have u : Nat.testBit 0xffffffffffffffff (((l + r) % 64 + 63) % 64) = true := by rw [show 0xffffffffffffffff = 2 ^ 64 - 1 from rfl, Nat.testBit_two_pow_sub_one]; exact decide_eq_true lt
  simp only [Pc.kern, pubP, ← k.1, u, sum_range_succ, sum_range_zero, ← (h _ lt).2.2, BitVec.getLsbD_and, show Nat.testBit 8 0 = false ∧ Nat.testBit 8 1 = false ∧ Nat.testBit 8 2 = false ∧ Nat.testBit 8 3 = true by decide]
  cases z : M.getLsbD l
  · simp [bK]
  · rw [← k.2 z, ← kmul_fast, e.mul]; simp; ring
theorem v_pu {gA gB pq G} (h : e.Tb ρ gA gB pq G) (n : c.P.NP = 4) (u) (U : ℕ → K) (hu : ∀ i < 4, U i = (w u i).v ρ) (r) (o : r.all c.pubOk = true) : e.v ρ (pu ch c gA gB pq u r) =
    (r.map fun t => if c.P.NW ≤ t.1 then ∑ l ∈ range 64, c.P.kern G t.2 l * bK ((c.P.env (fun _ => 0) U t.1).getLsbD l) else 0).sum := by
  rw [pu, v_ad, l]; induction r with
  | nil => rfl
  | cons t r ih =>
    rw [List.all_cons, Bool.and_eq_true] at o; rw [List.filterMap_cons, List.map_cons, List.sum_cons, ← ih o.2, SlotPrograms.Prog.env, n]
    by_cases a : t.1 < c.P.NW; · simp only [a, if_true, if_neg (Nat.not_le.2 a), zero_add]
    by_cases b : t.1 < c.P.NW + 4 <;> simp only [a, b, if_true, if_false, if_pos (Nat.le_of_not_lt a), List.map_cons, List.sum_cons] <;> congr 1
    · have o := o.1; simp only [Par.pubOk, a, Nat.not_le.2 b, false_or, decide_eq_true_eq] at o
      rw [v_mu, v_eq, tZ, zero_mul, add_zero, tS, hu _ (by omega), show ∀ a m, e.t ρ (AND a m) = e.φ (a.v ρ &&& m) from fun _ _ => rfl]; simp only [SlotPrograms.Prog.kern]
      rcases o with o | o <;> simp only [o, List.map, List.sum_cons, List.sum_nil, add_zero] <;> exact e.pub_half ρ h _ _ _ _ (by decide +kernel)
    · simp only [v_ad, l, List.map_cons, List.sum_cons, v_cm, k0, φ_xor, List.map_map, filt_sum, sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun i m => ?_; rw [← e.v_kern ρ c h, BitVec.getLsbD_ofNat, decide_eq_true (mem_range.1 m), Bool.true_and]; simp only [Function.comp]; ring
theorem cut_get {α} (n) : ∀ f (l : List α) a, a < f → (cut n f l).getD a [] = (l.drop (n * a)).take n
  | f + 1, [], _, _ => by simp [cut]
  | f + 1, x :: l, 0, _ => by simp [cut]
  | f + 1, x :: l, a + 1, h => by rw [cut, List.getD_cons_succ, cut_get n f _ a (by omega), List.drop_drop, Nat.mul_succ, Nat.add_comm]
theorem g_map {α} (f : α → E) (d : α) (z : e.v ρ (f d) = 0) (l : List α) (i) : e.v ρ (g (l.map f) i) = e.v ρ (f (l.getD i d)) := by
  simp only [g, List.getD_eq_getElem?_getD, List.getElem?_map]; cases l[i]? <;> simp [z]
theorem eq9 {r : List E} (h : r.length = 9) {a x} (p : a < 8) (q : x < 64) : e.v ρ (g (eq ch (r.drop 6)) a) * e.v ρ (g (eq6 ch (r.take 6)) x) = eqT (e.l ρ r) (a * 64 + x) := by
  rw [v_eqs, e.v_eq6 ρ ch (by simp [h]) (by omega) q]
  conv_rhs => rw [← List.take_append_drop 6 r, l, List.map_append, eqT_app _ _ _ (by simp [h]; omega)]
  simp only [List.length_map, List.length_take, h, l]; rw [show (a * 64 + x) % 2 ^ min 6 9 = x by simp; omega, show (a * 64 + x) / 2 ^ min 6 9 = a by simp; omega, mul_comm]
theorem v_pub {gA gB pq G} (h : e.Tb ρ gA gB pq G) (n : c.P.NP = 4) (u) (U : ℕ → K) (hu : ∀ i < 4, U i = (w u i).v ρ) (o : c.P.rows.all (·.all c.pubOk) = true) {r : List E} (k : r.length = 9) :
    e.ps ρ ((eq ch (r.drop 6)).zip ((cut 64 8 c.P.rows).map fun z => dot ch ((eq6 ch (r.take 6)).zip (z.map (pu ch c gA gB pq u))))) = c.P.pubK (eqT (e.l ρ r)) G U := by
  rw [ps_zip, eq_len, SlotPrograms.Prog.pubK, show 512 = 8 * 64 from rfl, sum_grid, List.length_drop, k]; refine sum_congr rfl fun a m => ?_
  have m : a < 8 := mem_range.1 m
  rw [e.g_map ρ _ [] (by simp [v_dot, ps]), cut_get _ _ _ _ m, v_dot, v0, add_zero, ps_zip, eq6_len ch (by simp [k]), mul_sum]; refine sum_congr rfl fun x j => ?_
  have j : x < 64 := mem_range.1 j
  have z : ((c.P.rows.drop (64 * a)).take 64).getD x [] = c.P.row (a * 64 + x) := by simp [SlotPrograms.Prog.row, List.getElem?_take, j, mul_comm]
  rw [← mul_assoc, e.eq9 ρ ch k m j, e.g_map ρ _ [] (by simp [pu, v_ad, l]), z, e.v_pu ρ ch c h n u U hu]
  rw [SlotPrograms.Prog.row, List.getD_eq_getElem?_getD]; cases y : c.P.rows[a * 64 + x]?; rfl; exact List.all_eq_true.1 o _ (List.mem_of_getElem? y)
theorem rows_sum {P : SlotPrograms.Prog} (h : P.rows.length ≤ 512) (f : List (ℕ × ℕ) → ℕ → F) (z : ∀ c, f [] c = 0) : (P.rows.zipIdx.map fun x => f x.1 x.2).sum = ∑ c ∈ range 512, f (P.row c) c := by
  rw [← sum_range_add_sum_Ico _ h, sum_eq_zero (s := Ico _ _) fun c m => by rw [SlotPrograms.Prog.row, List.getD_eq_default _ _ (mem_Ico.1 m).1, z], add_zero, ← List.toFinset_range, List.sum_toFinset _ List.nodup_range]
  exact congrArg _ (List.ext_getElem (by simp) fun i a _ => by simp at a; simp [SlotPrograms.Prog.row, a])
theorem dot_by {α} (a : ℕ → E) (b : ℕ × List α → E) (f : α → F) (h : ∀ x, e.v ρ (b x) = (x.2.map f).sum) (z) : e.v ρ (dot ch ((by_ z).map fun x => (a x.1, b x))) = (z.map fun x => e.v ρ (a x.1) * f x.2).sum := by
  rw [v_dot, v0, add_zero, ps, List.map_map, ← by_sum fun k x => e.v ρ (a k) * f x]; exact congrArg _ (List.map_congr_left fun x _ => by simp only [Function.comp, h, List.sum_map_mul_left])
theorem two_get {α} (f k : α → E) : ∀ (l : List α) i, (l.flatMap fun x => [f x, k x])[i]? = l[i / 2]?.map fun x => if i % 2 = 0 then f x else k x
  | [], _ => by simp
  | _ :: _, 0 => by simp
  | _ :: _, 1 => by simp
  | x :: l, i + 2 => by simp [two_get f k l i]
theorem v_muT {Msg Cell} (A : Fr F Msg Cell) (d : Co F) (p : A.P = c.P) (am : A.m = c.s.m) (o : c.P.ok = true) (m : 0 < c.s.m ∧ c.s.m ≤ 64) {ka rh xi r6 r} (hr : d.r = r ++ [e.v ρ r6]) (n : r.length = 6) (n9 : rh.length = 9) (n6 : 6 ≤ xi.length)
    (e9 : d.rho = e.l ρ rh) (hk : ∀ k, e.v ρ (g ka k) = c.P.kap (A.gW d.s d.th) r k) : e.v ρ (muT ch c ka (eq6 ch (rh.take 6)) (eq ch (rh.drop 6)) xi r6) = A.muE d (e.l ρ xi) := by
  simp only [SlotPrograms.Prog.ok, Bool.and_eq_true, decide_eq_true_eq] at o
  unfold muT; extract_lets x y h k z
  have hy : ∀ i, e.v ρ (y.getD (i % k) E0) = eqT ((e.l ρ xi).take 6) (i / 2 % c.s.m) * if i % 2 = 0 then 1 - e.v ρ r6 else e.v ρ r6 := fun i => by
    have lx : x.length = c.s.m := by simp only [x]; rw [eq6_len ch (by simp [n6])]; omega
    have j := Nat.mod_lt (i / 2) m.1; have a := e.v_eq6 ρ ch (r := xi.take 6) (by simp [n6]) j (by omega); have b := e.v_tn ρ ch [r6] x (n := 999) (i := i / 2 % c.s.m) lx m.1 (by omega)
    have t : (tn ch [r6] x).length = c.s.m := by rw [tn_len, lx]; simp; omega
    rw [Nat.div_eq_of_lt j, Nat.mod_mod, a, l, List.map_take, ← l] at b; rw [l, List.map_take, ← l] at a
    simp only [y, k, g, Array.getD_eq_getD_getElem?, List.getElem?_toArray, two_get, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod, List.getD_eq_getElem?_getD] at a b ⊢
    rw [List.getElem?_eq_getElem (by simp [lx, t, j]), List.getElem_zip]; rw [List.getElem?_eq_getElem (l := x) (j.trans_eq lx.symm)] at a; rw [List.getElem?_eq_getElem (j.trans_eq t.symm)] at b
    simp only [Option.map_some, Option.getD_some, List.getElem?_cons_zero] at a b ⊢; split
    · rw [v_ad2, b]; erw [a]; rw [CharTwo.sub_eq_add]; ring
    · rw [b, mul_comm]
  rw [e.dot_by ρ ch _ _ _ fun a => e.dot_by ρ ch _ _ _ (fun b => e.dot_by ρ ch _ _ _ (fun k => e.dot_by ρ _ _ _ _ (fun x => e.v_ad ρ x.2) k.2) b.2) a.2]
  simp only [z, List.flatMap_def, List.map_flatten, List.sum_flatten, Function.comp_def, List.map_map, Fr.muE, Fr.mu, hr, SlotPrograms.Prog.mu_eq _ _ _ n, p, am, mul_sum]
  rw [sum_comm, rows_sum o.1.2 (fun r i => ((r.filter (·.1 < c.P.NW)).map fun t => e.v ρ (g (eq ch (rh.drop 6)) (i / 64)) * (e.v ρ (g h (t.1 / k)) * (e.v ρ (g ka t.2) * (e.v ρ (g (eq6 ch (rh.take 6)) (i % 64)) * e.v ρ (y.getD (t.1 % k) E0))))).sum) fun _ => rfl]; refine sum_congr rfl fun i j => ?_
  have j := mem_range.1 j; have q := e.eq9 ρ ch n9 (a := i / 64) (x := i % 64) (by omega) (by omega); rw [show i / 64 * 64 + i % 64 = i by omega] at q
  induction c.P.row i with
  | nil => simp
  | cons t z ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, sum_add_distrib, ← ih]; simp only [List.filter_cons, mul_ite, mul_zero, sum_ite_eq, mem_range, decide_eq_true_eq]
    by_cases a : t.1 < c.P.NW
    · rw [if_pos a, if_pos (by omega), List.map_cons, List.sum_cons]; congr 1
      rw [hy, e9, ← q]; simp only [hk, h, v_eqs, k, ← Nat.div_div_eq_div_mul, l, List.map_drop]; split <;> ring
    · rw [if_neg a, if_neg (by omega), zero_add]
end CompiledCircuits.BlakeRowVerifier.Emb
