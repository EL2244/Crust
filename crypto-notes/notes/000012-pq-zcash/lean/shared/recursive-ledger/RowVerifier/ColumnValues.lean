import RowVerifier.FieldConstants
/-! Values of the places and of the joined test of a column. -/
open Finset Classical Polynomial
set_option linter.unusedSectionVars false
namespace CompiledCircuits.BlakeRowVerifier
open TowerField Leaf TowerProofs TowerProofs.SlotPrograms
open RowChecker (bitK)
/-- the d bits of place j in the words ps -/
def pos (d : ℕ) (ps : ℕ → K) (j : ℕ) : Fin (2 ^ d) := ⟨Nat.ofBits fun i : Fin d => (ps (j / 4)).getLsbD (16 * (j % 4) + i), Nat.ofBits_lt_two_pow _⟩
theorem xt_shl (a : K) : ∀ n, (∀ i, 64 ≤ i + n → a.getLsbD i = false) → xt^[n] a = a <<< n
  | 0, _ => by simp
  | n + 1, h => by
    rw [Function.iterate_succ_apply', xt_shl a n fun i l => h i (by omega), xt, BitVec.getLsbD_shiftLeft, h (63 - n) (by omega), BitVec.shiftLeft_add]; simp
theorem k256 (a : K) : kmul a 256 = xt^[8] a := by unfold kmul; simp [go]
theorem vAND (ρ a k) : (AND a k).v ρ = a.v ρ &&& k := by rw [AND, v_out]; rfl
theorem w_R (n f i) : w (R n f) i = if i < n then f i else Z := by split <;> simp [w, R, *]
theorem add_xor {d n} (j) (h : n < 2 ^ d) : n + 2 ^ d * j = j * 2 ^ d ^^^ n := Nat.eq_of_testBit_eq fun i => by
  rw [add_comm, Nat.testBit_two_pow_mul_add _ h, Nat.testBit_xor, Nat.testBit_mul_two_pow]; split
  · rw [decide_eq_false (by omega)]; simp
  · rw [Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right two_pos (by omega)))]; simp; omega
theorem hi_bit {d n i} (h : n < 2 ^ d) (l : d ≤ i) : n.testBit i = false := Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right two_pos l))
namespace Emb
variable {F Msg Cell : Type} [Field F] [CharP F 2] (e : Emb F) (ρ : Env) (ch : Tm → Bool) {c : Par}
theorem φ_inj {a b} (h : e.φ a = e.φ b) : a = b := BitVec.xor_eq_zero_iff.1 (e.φ_zero (by rw [e.xor, h, CharTwo.add_self_eq_zero]))
theorem φ_bit (b) : e.φ (bitK b) = bK b := by cases b; exacts [e.φ0, e.one]
include e in
theorem posB_v (d : c.s.d ≤ 8) (ps j) {i} (l : i < c.s.d) : (w (posB c ps j) i).v ρ = bitK ((pos c.s.d (fun k => (w ps k).v ρ) j).1.testBit i) := by
  have m : ∀ d ≤ 8, ∀ p < 64, (BitVec.ofNat 64 ((2 ^ d - 1) * 0x1000100010001)).getLsbD p = decide (p % 16 < d) := by decide +kernel
  replace m := m _ d
  simp only [posB, w_R, l, if_true, v_out, pos, Nat.testBit_ofBits_lt _ _ l]
  generalize BitVec.ofNat 64 _ = k at *
  have x : ∀ a b, (X [AND a k, S 256 (AND b k)]).v ρ = a.v ρ &&& k ^^^ (b.v ρ &&& k) <<< 8 := fun a b => e.φ_inj (by
    rw [← xt_shl _ _ fun i l => ?_, ← k256, e.xor, e.mul, ← vAND, ← vAND, mul_comm]; exact (e.tX ρ _).trans (by simp only [List.map, List.sum_cons, List.sum_nil, tS, add_zero]; rfl)
    by_cases u : i < 64; rw [BitVec.getLsbD_and, m i u, decide_eq_false (by omega), Bool.and_false]; exact BitVec.getLsbD_of_ge _ _ (by omega))
  have p : 16 * (j % 4) + 8 * (j / 4 % 2) + i < 64 := by omega
  simp only [sem, List.map_cons, List.map_nil, List.getD_cons_zero, x, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range p, Option.map_some, Option.getD_some, List.getElem?_cons_zero]
  congr 1
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, BitVec.getLsbD_and, m _ p, m _ (by omega)]
  rcases Nat.mod_two_eq_zero_or_one (j / 4) with h | h
  · rw [show j / 8 * 2 = j / 4 by omega, h, decide_eq_true (show _ % 16 < _ by omega)]
    by_cases z : j % 4 = 0
    · rw [decide_eq_true (show _ < 8 by omega)]; simp
    · rw [decide_eq_false (show ¬ (_ - 8) % 16 < _ by omega)]; simp
  · rw [show j / 8 * 2 + 1 = j / 4 by omega, decide_eq_true p, h, decide_eq_false (show ¬ _ % 16 < _ by omega), decide_eq_false (show ¬ _ < 8 by omega), show _ - 8 = 16 * (j % 4) + i by omega, decide_eq_true (by omega)]; simp
theorem om_xor (f : ℕ → F) (a b) : TowerProofs.om f (a ^^^ b) = TowerProofs.om f a + TowerProofs.om f b := by
  simp only [TowerProofs.om, ← sum_add_distrib, Nat.testBit_xor]; exact sum_congr rfl fun i _ => by cases a.testBit i <;> cases b.testBit i <;> simp [CharTwo.add_self_eq_zero]
theorem om_low (f : ℕ → F) {n m} (h : ∀ i, m ≤ i → n.testBit i = false) (k : m ≤ 32) : TowerProofs.om f n = ∑ b ∈ range m, f b * bK (n.testBit b) := by
  rw [TowerProofs.om, ← sum_subset (range_mono k) fun i _ o => if_neg (by rw [h i (by simpa using o)]; simp)]
  exact sum_congr rfl fun b _ => by cases n.testBit b <;> simp [bK]
theorem φ_om {a} (h : a < 2 ^ 16) : e.φ (BlakeRowVerifier.om a) = TowerProofs.om e.cb a := by
  rw [om_low _ (fun _ => hi_bit h) (by omega), BlakeRowVerifier.om]; generalize 16 = n
  induction n with
  | zero => exact e.φ0
  | succ n ih => rw [List.range_succ, List.foldl_append, sum_range_succ, ← ih]; cases u : a.testBit n <;> simp [u, bK, e.xor, cb]
theorem te_v {n} (p : 0 < n) (v : List E) : (te ch v n).length = min n (2 ^ v.length) ∧ ∀ i < min n (2 ^ v.length), e.v ρ (g (te ch v n) i) = ∏ b ∈ range v.length, if i.testBit b then e.v ρ (g v b) else 1 := by
  induction v using List.reverseRecOn with
  | nil => exact ⟨by simp [te]; omega, fun i l => by obtain rfl : i = 0 := by simp at l; omega
                                                     simp [te, g]⟩
  | append_singleton v a ih =>
    obtain ⟨x, y⟩ := ih
    rw [te, List.foldl_append, ← te, List.length_append (bs := [a]), List.length_singleton, pow_succ]; generalize te ch v n = T at *
    refine ⟨by simp [x]; omega, fun i l => ?_⟩
    rw [prod_range_succ, prod_congr rfl fun b m => show _ = if i.testBit b then e.v ρ (g v b) else 1 by rw [g, List.getD_append _ _ _ _ (mem_range.1 m)]; rfl, show g (v ++ [a]) v.length = a by simp [g], List.foldl_cons, List.foldl_nil]
    by_cases u : i < 2 ^ v.length
    · rw [g, List.getD_append _ _ _ _ (by omega), Nat.testBit_lt_two_pow u, ← y i (by omega)]; simp [g]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 u)
      have q : k < 2 ^ v.length := by omega
      rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow q, prod_congr rfl fun b m => by rw [Nat.testBit_two_pow_add_gt (mem_range.1 m)], ← y k (by omega), g, List.getD_append_right _ _ _ _ (by omega),
        show 2 ^ v.length + k - T.length = k by omega, mul_comm, Bool.not_false, if_pos rfl, ← v_mu e ρ ch]
      simp [g, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (show k < n - T.length by omega), List.getElem?_eq_getElem (show k < T.length by omega)]
theorem ps_app (a b) : e.ps ρ (a ++ b) = e.ps ρ a + e.ps ρ b := by simp [ps]
theorem ps_R (n) (f : ℕ → E × E) : e.ps ρ (R n f) = ∑ i ∈ range n, e.v ρ (f i).1 * e.v ρ (f i).2 := by rw [← sum_R, ps, R, R, List.map_map]; rfl
theorem scan_v (a x) (n) : ∀ i ≤ n, e.v ρ (g ((List.range n).scanl (fun z _ => mu ch x z) a) i) = e.v ρ a * e.v ρ x ^ i := fun i l => by
  rw [g, scan_get _ _ _ _ _ (by simpa), List.take_range, min_eq_left l]; clear l
  induction i with
  | zero => simp
  | succ i ih => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, v_mu, ih]; ring
theorem g_es : ∀ (l : List Tm) i, 2 * i + 1 < l.length → g (es l) i = (w l (2 * i), w l (2 * i + 1))
  | _ :: _ :: _, 0, _ => rfl
  | _ :: _ :: l, i + 1, h => g_es l i (by simp at h; omega)
variable [Fintype F] (o : c.ok = true) {b : List Tm} {j : Fin c.s.t} {n : Fin (2 ^ c.s.d)} (hb : ∀ i < c.s.d, (w b i).v ρ = bitK (n.1.testBit i))
include o hb
include e in
/-- the tag of the call at height l above place (j, n) -/
theorem ix_v {l} (h : l ≤ c.s.d) : (ix c b j l).v ρ = (TG (if l = 0 then 2 else 3) l ((n + 2 ^ c.s.d * j) / 2 ^ l)).v ρ := e.φ_inj (by
  have d := (Par.el o).1
  have q : n.1 / 2 ^ l < 2 ^ (c.s.d - l) := Nat.div_lt_of_lt_mul (by rw [← pow_add, Nat.add_sub_cancel' h]; exact n.2)
  refine (e.tX ρ _).trans ?_
  simp only [TG]; generalize _ + l = T
  rw [List.map_cons, List.sum_cons, R, List.map_map, ← R, sum_R, tC, show ∀ a, (C a).v ρ = a from fun _ => rfl, show T * 2 ^ 32 + (n + 2 ^ c.s.d * j) / 2 ^ l = (T * 2 ^ 32 + j * 2 ^ (c.s.d - l)) ^^^ n / 2 ^ l from ?_, BitVec.ofNat_xor, e.xor,
    φ_bits e (.ofNat 64 (n / _)), ← sum_subset (range_mono (show c.s.d - l ≤ 64 by omega)) fun i _ u => by rw [BitVec.getLsbD_ofNat, hi_bit q (by simpa using u)]; simp [bK]]
  · refine congrArg _ (sum_congr rfl fun i m => ?_)
    have m := mem_range.1 m
    rw [Function.comp, tS, t, hb _ (by omega), φ_bit, BitVec.getLsbD_ofNat, Nat.testBit_div_two_pow, decide_eq_true (by omega), Bool.true_and, add_comm]
  · have a : 2 ^ c.s.d = 2 ^ l * 2 ^ (c.s.d - l) := by rw [← pow_add, Nat.add_sub_cancel' h]
    have a2 : 2 ^ 32 = 2 ^ (32 - (c.s.d - l)) * 2 ^ (c.s.d - l) := by rw [← pow_add]; congr 1; omega
    rw [show 2 ^ c.s.d * j.1 = 2 ^ l * (2 ^ (c.s.d - l) * j) by rw [← mul_assoc, ← a], Nat.add_mul_div_left _ _ (by positivity), a2, ← mul_assoc, ← add_mul, ← add_xor _ q]; ring)
theorem colT_v (Yg rw cl : List E) (z : ℕ → List E) (mm) (lY : Yg.length ≤ c.K1) : let p := TowerProofs.om e.cb (n + 2 ^ c.s.d * j)
    e.v ρ (colT ch c Yg rw (R (c.s.r + 1) z) mm b j cl) = ∑ i ∈ range c.K1, e.v ρ (g Yg i) * (XP i).eval p +
      ∑ i ∈ range (c.s.w + 2), (∑ k ∈ range (c.s.r + 1), (XP k).eval p * e.v ρ (g (z k) i) + e.v ρ (g rw i)) * e.v ρ (g cl i) + e.v ρ mm * e.v ρ (g cl (c.s.w + 2)) := by
  intro p
  have d := (Par.el o).1; have N := Par.N o; have K : 0 < c.K1 ∧ c.K1 ≤ 128 := by unfold Par.K1 Sh.K0 at *; omega
  have j2 : j.1 * 2 ^ c.s.d < 2 ^ 13 := (Nat.mul_lt_mul_of_pos_right j.2 (by positivity)).trans_le N
  have n2 : n.1 < 2 ^ 8 := n.2.trans_le (Nat.pow_le_pow_right two_pos (by omega))
  unfold colT; generalize hf : R 7 _ = xf
  have lf : xf.length = 7 := by simp [← hf, R]
  have f : ∀ q < 7, e.v ρ (g xf q) = TowerProofs.om e.cb ((n + 2 ^ c.s.d * j) / 2 ^ q) := fun q l => by
    rw [← hf, g_R, if_pos l, v_eq, tZ, zero_mul, add_zero, tX, List.map_cons, List.sum_cons, tC, φ_om _ ((Nat.div_le_self ..).trans_lt (by omega)), R, List.map_map, ← R, sum_R, add_xor _ n.2, Nat.xor_div_two_pow, om_xor,
      om_low (n := n / _) (m := c.s.d - q) _ (fun i u => by rw [Nat.testBit_div_two_pow, hi_bit n.2 (by omega)]) (by omega)]
    refine congrArg _ (sum_congr rfl fun i m => ?_)
    have m := mem_range.1 m
    rw [Function.comp, tS, t, hb _ (by omega), φ_bit, Nat.testBit_div_two_pow, add_comm]; rfl
  obtain ⟨l1, b1⟩ := e.te_v ρ ch (n := 8) (by omega) (xf.take 3); obtain ⟨l2, b2⟩ := e.te_v ρ ch (n := (c.K1 + 7) / 8) (by omega) (xf.drop 3)
  simp only [List.length_take, List.length_drop, lf, show min 3 7 = 3 from rfl, Nat.reduceSub, Nat.reducePow, min_self, min_eq_left (show (c.K1 + 7) / 8 ≤ 16 by omega)] at l1 b1 l2 b2
  dsimp only; generalize te ch (xf.take 3) 8 = xl at *; generalize te ch (xf.drop 3) _ = xh at *
  have x : ∀ i < 8, ∀ a < (c.K1 + 7) / 8, e.v ρ (g xl i) * e.v ρ (g xh a) = (XP (a * 8 + i)).eval p := fun i l a m => by
    rw [b1 i l, b2 a m, XP_om e.cantor 7 _ (by omega) _ (by rw [mul_comm]; omega), prod_range_add _ 3 4, mul_comm a]
    congr 1 <;> refine prod_congr rfl fun k m => ?_ <;> rw [Nat.testBit_two_pow_mul_add (i := 3) _ l] <;> have m := mem_range.1 m
    · rw [if_pos m, ← f k (by omega)]; simp [g, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt m]
    · rw [if_neg (show ¬ 3 + k < 3 by omega), Nat.add_sub_cancel_left, ← f _ (by omega)]; simp [g, List.getD_eq_getElem?_getD]
  rw [v_dot, ps_app, ps_app, ip8, ps_R, ps_R, v0, add_zero, l2]
  congr 1; congr 1
  · rw [sum_subset (range_mono (show c.K1 ≤ (c.K1 + 7) / 8 * 8 by omega)) fun i _ u => by rw [g, List.getD_eq_default _ _ (lY.trans (by simpa using u)), v0, zero_mul], sum_grid]
    refine sum_congr rfl fun a m => ?_
    rw [v_dot, ps_zip, l1, v0, add_zero, mul_sum]; refine sum_congr rfl fun i u => ?_
    rw [← x i (mem_range.1 u) a (mem_range.1 m), show g (sl Yg (8 * a) 8) i = g Yg (a * 8 + i) by simp [g, sl, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (mem_range.1 u), mul_comm]]; ring
  · refine sum_congr rfl fun i _ => ?_
    rw [v_dot, show ((xl.zip (R _ z)).map fun x => (x.1, g x.2 i)) = xl.zip (R (c.s.r + 1) fun k => g (z k) i) by simp [R, List.zip_map_right, Function.comp_def], ps_zip, l1,
      ← sum_subset (range_mono (show c.s.r + 1 ≤ 8 by omega)) fun k _ u => by rw [g_R, if_neg (by simpa using u), v0, mul_zero]]
    congr 2; refine sum_congr rfl fun k m => ?_
    have m := mem_range.1 m; have y := x k (by omega) 0 (by omega)
    rw [b2 0 (by omega)] at y; rw [g_R, if_pos m]; simpa using .inl (by simpa using y)
  · simp [ps]
/-- the test of column j, as row states it, is Jn at place (j, n); lab = the label's words -/
theorem col_jn (x) (dK : Msg → ℕ → F) (seed qch) (G Y rw sd : List E) (mm) (lab cl : List Tm) (lY : Y.length ≤ c.s.K0) (l4 : lab.length = 4) (lc : cl.length = 2 * c.s.w + 6) (hx : ∀ i < 4, (w lab i).v ρ = x i) (pad : List K)
    (z : ∀ t ∈ zE (colT ch c (R c.K1 fun i => dot ch [(mm, g G i)] (g Y i)) rw (R (c.s.r + 1) fun k => (List.range (c.s.w + 1)).scanl (fun z _ => mu ch (g sd (2 * k + 1)) z) (mu ch mm (g sd (2 * k)))) mm b j (es cl)), t.v ρ = 0) :
    (e.C3 (Cell := Cell) c x dK seed qch).Jn (fun k => (e.v ρ (g sd (2 * k)), e.v ρ (g sd (2 * k + 1)))) (fun i => e.v ρ (g G i)) (fun i => e.v ρ (g Y i)) (fun i => e.v ρ (g rw i)) (e.v ρ mm) (finProdFinEquiv (j, n))
      ((lab ++ cl).map (·.v ρ) ++ pad) := by
  have h := e.colT_v ρ ch o (j := j) hb (R c.K1 fun i => dot ch [(mm, g G i)] (g Y i)) rw (es cl) (fun k => (List.range (c.s.w + 1)).scanl (fun z _ => mu ch (g sd (2 * k + 1)) z) (mu ch mm (g sd (2 * k)))) mm (by simp [R])
  rw [Emb.v, z _ (.head _), z _ (.tail _ (.head _)), k0, φ0] at h
  have u : ∀ i < 2 * c.s.w + 10, ((lab ++ cl).map (·.v ρ) ++ pad).getD i 0 = (w (lab ++ cl) i).v ρ := fun i l => by
    have : i < (lab ++ cl).length := by simp; omega
    rw [List.getD_append _ _ _ _ (by simpa using this)]; simp only [w, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem this]; rfl
  have U : ∀ i < c.s.w + 3, (e.C3 (Cell := Cell) c x dK seed qch).dU ((lab ++ cl).map (·.v ρ) ++ pad) i = e.v ρ (g (es cl) i) := fun i l => by
    simp only [C3]; rw [u _ (by omega), u _ (by omega), g_es _ _ (by omega), w, w, List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega), l4, show 4 + 2 * i - 4 = 2 * i by omega, show 5 + 2 * i - 4 = 2 * i + 1 by omega]; rfl
  refine ⟨fun i l => by rw [u i (by omega), w, List.getD_append _ _ _ _ (by omega)]; exact hx i l, ?_⟩
  generalize (e.C3 (Cell := Cell) c x dK seed qch).dU _ = D at U ⊢; clear z u
  dsimp only at h
  show eval (TowerProofs.om e.cb (n + 2 ^ c.s.d * j)) (cmb XP c.s.K0 _) + ∑ i : Fin (c.s.w + 2), e.v ρ (g rw i) * D i + _ * (eval (TowerProofs.om e.cb (n + 2 ^ c.s.d * j)) (cmb XP c.K1 _) + D (c.s.w + 2) +
    ∑ i : Fin (c.s.w + 2), (∑ k : Fin (c.s.r + 1), e.v ρ (g sd (2 * k)) * e.v ρ (g sd (2 * k + 1)) ^ i.1 * (XP k).eval (TowerProofs.om e.cb (n + 2 ^ c.s.d * j))) * D i) = 0
  generalize TowerProofs.om e.cb _ = p at h ⊢
  rw [sum_congr (s₁ := range c.K1) rfl (g := fun i => e.v ρ mm * (e.v ρ (g G i) * (XP i).eval p) + e.v ρ (g Y i) * (XP i).eval p) fun i m => by rw [g_R, if_pos (mem_range.1 m), v_dot]; simp only [ps, List.map, List.sum_cons, List.sum_nil]; ring,
    ← U _ (by omega), sum_congr (s₁ := range (c.s.w + 2)) rfl (g := fun i => e.v ρ mm * ((∑ k : Fin (c.s.r + 1), e.v ρ (g sd (2 * k)) * e.v ρ (g sd (2 * k + 1)) ^ i * (XP k).eval p) * D i) + e.v ρ (g rw i) * D i) fun i m => by
      rw [← U i (by have := mem_range.1 m; omega), add_mul, ← mul_assoc, mul_sum, sum_range]; congr 2
      exact sum_congr rfl fun k _ => by rw [scan_v _ _ _ _ _ _ _ (Nat.le_of_lt_succ (mem_range.1 m)), v_mu]; ring,
    sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_range (n := c.s.w + 2), sum_range (n := c.s.w + 2)] at h
  simp only [cmb, eval_finsetSum, eval_mul, eval_C]
  rw [sum_subset (range_mono (show c.s.K0 ≤ c.K1 from Nat.le_add_right ..)) fun i _ u => by rw [g, List.getD_eq_default _ _ (lY.trans (by simpa using u)), v0, zero_mul], h]; ring
#print axioms col_jn
#print axioms posB_v
#print axioms ix_v
end Emb
end CompiledCircuits.BlakeRowVerifier
