import RecursiveVerifier.ProductWeightTable
import LedgerRules.SpanNarrowBlocks
import RecursiveVerifier.CappedGames
import RecursiveVerifier.ClosedPads
/-! The evaluators compute the table that the files define; the closed tests give the premises of the step. -/
open Finset Classical
set_option linter.deprecated false
namespace RecursiveVerifier.ProductDecider
open TowerProofs TowerProofs.HiddenFolds TowerField CompiledCircuits
open LedgerRules.BackendDecider hiding V om el ch add rd sq par Out run sum prod
noncomputable def φ (x : F) : FF := iF x.t
theorem φ_add (x y) : φ (x + y) = φ x + φ y := iF_add x.t y.t
theorem φ_mul (x y) : φ (x * y) = φ x * φ y := by rw [φ, F.t_mul, iF_mul]; rfl
theorem φ_0 : φ 0 = 0 := iF_zero
theorem φ_kf (a) : φ (kf a) = ek a.toBitVec := RowChecker.iF_kT _
theorem φ_1 : φ 1 = 1 := (φ_kf 1).trans ek_1
theorem φ_sum (f) : ∀ n, φ (LedgerRules.BackendDecider.sum n f) = ∑ i ∈ range n, φ (f i)
  | 0 => φ_0
  | n + 1 => by rw [sum_range_succ, ← φ_sum f n, ← φ_add, LedgerRules.BackendDecider.sum, Nat.fold_succ]; rfl
theorem φ_prod (f) : ∀ n, φ (LedgerRules.BackendDecider.prod n f) = ∏ i ∈ range n, φ (f i)
  | 0 => φ_1
  | n + 1 => by rw [prod_range_succ, ← φ_prod f n, ← φ_mul, LedgerRules.BackendDecider.prod, Nat.fold_succ]; rfl
theorem φ_if (a x) : φ (if a = 0 then 0 else a * x) = φ a * φ x := by split; simp [*, φ_0]; exact φ_mul _ _
theorem φ_hi {t : Fs} {i} (h : t.size ≤ i) : φ t[i]! = 0 := by rw [getElem!_neg t i (by omega)]; exact φ_0
theorem φ_tab (n) (f : ℕ → F) (i) : φ ((Array.range n).map f)[i]! = trunc n (fun i => φ (f i)) i := by
  unfold trunc; split; rw [getElem!_pos _ i (by simpa)]; simp
  exact φ_hi (by simp; omega)
/-- an array as a list of field elements -/
noncomputable def ls (r : Fs) : List FF := r.toList.map φ
theorem ls_len (r) : (ls r).length = r.size := by simp [ls]
theorem ls_ext (r : Fs) (a b) : ls (r.extract a b) = ((ls r).drop a).take (b - a) := by simp [ls, List.map_take, List.map_drop]
theorem ls_get (r : Fs) (i) : (ls r).getD i 0 = φ r[i]! := by
  by_cases h : i < r.size; simp [ls, h]
  rw [φ_hi (by omega), List.getD_eq_default _ _ (by rw [ls_len]; omega)]
theorem φ_eq (r : Fs) (i) : φ (eq r)[i]! = eqT (ls r) i := by
  obtain ⟨l⟩ := r; rw [eq, ls, ← Array.foldl_toList]; dsimp only
  suffices ∀ t, t = l.foldl (fun t y => t.zipWith (· + ·) (t.map (· * y)) ++ t.map (· * y)) (#[1] : Fs) → t.size = 2 ^ l.length ∧ ∀ i, φ t[i]! = eqT (l.map φ) i from (this _ rfl).2 i
  induction l using List.reverseRecOn with
  | nil => rintro _ rfl; exact ⟨rfl, fun i => by cases i; exacts [φ_1, φ_0]⟩
  | append_singleton l y ih =>
    rw [List.foldl_append]; obtain ⟨a, b⟩ := ih _ rfl; generalize List.foldl _ _ l = t at a b
    rintro _ rfl; refine ⟨by simp [a, pow_succ, mul_two], fun i => ?_⟩
    have e := fun i h j => eqT_add (l.map φ) [φ y] (i := i) (List.length_map _) h j
    rw [List.map_append, List.map_singleton, List.foldl_cons, List.foldl_nil]
    by_cases c : i < 2 ^ l.length
    · have := e i c 0; rw [mul_zero, add_zero] at this
      rw [this, ← b, getElem!_pos _ i (by simp; omega), getElem!_pos t i (by omega), Array.getElem_append_left (by simp; omega)]
      simp [φ_add, φ_mul, eqT, CharTwo.sub_eq_add, mul_add]
    by_cases d : i < 2 ^ l.length + 2 ^ l.length
    · have := e (i - 2 ^ l.length) (by omega) 1; rw [mul_one, Nat.sub_add_cancel (by omega)] at this
      rw [this, ← b, getElem!_pos _ i (by simp; omega), getElem!_pos t _ (by omega), Array.getElem_append_right (by simp; omega)]
      simp [φ_mul, eqT, a]
    · rw [φ_hi (by simp; omega), eqT_hi _ _ (by simp [pow_succ]; omega)]
theorem φ_gv (eb ew y) : φ (gv (grid eb ew) eb ew y) = φ eb[y / 256]! * φ ew[y % 256]! := by
  rw [← φ_mul, gv]; split; swap; rfl
  next h => rw [grid] at h ⊢; rw [φ_tab, trunc, if_pos (by simpa using h.2.2), if_pos ⟨h.1, h.2.1⟩]
theorem φ_row (n o f) : ∀ l : Lc, (∀ e ∈ l, e.1 + o < 2 ^ n) → φ (rowv f o l) = ip n (mgL o l) fun y => φ (f y)
  | [], _ => by simp [ip, mgL, rowv, φ_0]
  | e :: l, h => by
    rw [rowv, φ_add, φ_row n o f l fun _ m => h _ (.tail _ m)]; simp only [ip, mgL, add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq', mem_range, h e (.head _), if_true]; congr 1
    rw [show iF e.2 = φ (fT e.2) from rfl]; split; rw [‹fT _ = _›, φ_1, one_mul]; exact φ_mul _ _
theorem φ_fold (n) (T : Fs) (f : ℕ → FF) : ∀ (l : List ℕ) s, (∀ c ∈ l, c < 2 ^ n ∧ φ T[c]! = f c) → φ (l.foldl (fun s j => s + T[j]!) s) = φ s + ip n (fun y => bF (mbL l y)) f
  | [], _, _ => by simp [ip, mbL, bF]
  | c :: l, s, h => by
    rw [List.foldl_cons, φ_fold n T f l _ fun _ m => h _ (.tail _ m), φ_add, add_assoc]; simp only [ip, mbL, bF_xor, add_mul, sum_add_distrib]; congr 2
    simp [bF.eq_1 (decide _), h c (.head _)]
variable (k : ByteArray) (C : ℕ → ByteArray)
/-- rows of the block matrices and of a circuit file, as lists -/
def kr (q r : ℕ) : List ℕ := if q < 6 ∧ r < 16384 then kl k (ko k)[q]! (pm q r) else []
def Gm (b : ByteArray) (q r : ℕ) : Lc := if q < 32 then matC b (offs b) (2 ^ min (CompiledCircuits.wd b 4) 13) q r else []
/-- The table of the registry -/
noncomputable def Mt (u x : ℕ) : ℕ → FF := if u < 32 then fun y => bF (mbL (kr k u x) y) else mgL (256 * CompiledCircuits.wd (C (u / 32)) 1) (Gm (C (u / 32)) (u % 32) x)
variable {k C} {b : ByteArray} {zb nb : ℕ}
theorem Mt_blk (s : Shp) (q) (h : q < 3) : Mt k C q = (s.fr fun q r => mbL (kr k q r)).Mb q := funext fun _ => if_pos (by omega)
theorem Mt_id {i q} (p : 0 < i) (h : q < 32) : Mt k C (q + 32 * i) = fun r => mgL (256 * CompiledCircuits.wd (C i) 1) (Gm (C i) q r) := funext fun _ => by rw [Mt, if_neg (by omega), (dm h i).1, (dm h i).2]
theorem hk (h : kOk k = true) (q r) : ∀ c ∈ kr k q r, c < 16384 := fun c m => by
  unfold kr at m; split at m; swap; cases m
  simp only [kOk, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  obtain ⟨i, a, rfl⟩ := List.mem_map.1 m; exact h q (by omega) _ (by unfold pm; split <;> omega) i a
theorem Gm_nil {q r} (h : nrow b (offs b) q ≤ r) : Gm b q r = [] := by unfold Gm matC; unfold nrow at h; split; swap; rfl; dsimp only; rw [if_neg (by omega), if_neg (by omega)]
theorem hG (h : cOk b zb nb = true) : CompiledCircuits.wd b 1 = zb ∧ (∀ q r, 2 ^ (nb + 2) ≤ r → Gm b q r = []) ∧ ∀ q r, ∀ e ∈ Gm b q r, e.1 + 256 * zb < 2 ^ (nb + 8) := by
  simp only [cOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  refine ⟨h.1, fun q r l => ?_, fun q r e m => ?_⟩ <;> by_cases c : q < 32
  · exact Gm_nil ((h.2 q c).1.trans l)
  · exact if_neg c
  · exact (h.2 q c).2 r (not_le.1 fun l => by rw [Gm_nil l] at m; cases m) e (by rwa [Gm, if_pos c] at m)
  · rw [Gm, if_neg c] at m; cases m
theorem valC_eq {n} (h : ∀ q r, ∀ e ∈ Gm b q r, e.1 + 256 * CompiledCircuits.wd b 1 < 2 ^ n) (g es er f) :
    φ (valC g b es er f) = ∑ q ∈ range 32, φ (es q) * ∑ x ∈ range (2 ^ g), φ er[x]! * ip n (mgL (256 * CompiledCircuits.wd b 1) (Gm b q x)) fun y => φ (f y) := by
  simp only [valC, φ_sum, φ_if, φ_mul]; refine sum_congr rfl fun q m => congrArg _ ?_
  rw [← sum_subset (range_mono (min_le_right (nrow b (offs b) q) (2 ^ g))) fun x a c => by rw [Gm_nil (by simp at a c; omega)]; simp [ip, mgL]]
  exact sum_congr rfl fun x _ => by rw [← φ_row _ _ _ _ (h q x), Gm, if_pos (mem_range.1 m)]
theorem valK_eq (h : kOk k = true) {g n} (l : 14 ≤ g ∧ 14 ≤ n) (er eb ew es) :
    φ (valK k er eb ew es) = ∑ q ∈ range 32, φ es[q]! * ∑ x ∈ range (2 ^ g), φ er[x]! * ip n (fun y => bF (mbL (kr k q x) y)) fun y => φ eb[y / 256]! * φ ew[y % 256]! := by
  have p : ∀ {m}, 14 ≤ m → 16384 ≤ 2 ^ m := fun a => Nat.pow_le_pow_right two_pos a
  simp only [valK, φ_sum, φ_if, φ_mul]
  rw [← sum_subset (range_mono (show 6 ≤ 32 by omega)) fun q _ c => by simp [kr, mt mem_range.2 c, ip, mbL, bF]]
  refine sum_congr rfl fun q m => congrArg _ ?_
  rw [← sum_subset (range_mono (p l.1)) fun x _ c => by simp [kr, mt mem_range.2 c, ip, mbL, bF]]
  refine sum_congr rfl fun x a => congrArg _ ?_
  have e : kr k q x = _ := if_pos ⟨mem_range.1 m, mem_range.1 a⟩
  rw [krow_eq, ← e, φ_fold n _ _ _ _ fun c u => ⟨(hk h _ _ c u).trans_le (p l.2), by rw [LedgerRules.BackendDecider.bits, φ_tab, trunc, if_pos (hk h _ _ c u), φ_mul]⟩, φ_0, zero_add]
theorem ip4 (g b s) (A B D E : ℕ → FF) (M) : ip (g + b + 8 + s) (t4 g b fun x y z u => A x * B y * D z * E u) (Mx g b M) = ∑ u ∈ range (2 ^ s), E u * ∑ x ∈ range (2 ^ g), A x * ip (b + 8) (M u x) fun y => B (y / 256) * D (y % 256) := by
  refine (t4_sum g b s fun x y z u => A x * B y * D z * E u * M u x (z + 256 * y)).trans (sum_congr rfl fun u _ => ?_)
  simp only [ip, pow_add, mul_comm (2 ^ b), sum_split, mul_sum]
  rw [sum_comm, sum_comm (s := range (2 ^ g))]; refine sum_congr rfl fun y _ => sum_comm.trans (sum_congr rfl fun x _ => sum_congr rfl fun z m => ?_)
  rw [show 2 ^ 8 = 256 from rfl] at m ⊢; rw [(dm (mem_range.1 m) y).1, (dm (mem_range.1 m) y).2]; ring
variable (h : kOk k = true) {g c ib : ℕ} (l : 14 ≤ g ∧ 6 ≤ c) (hC : ∀ i, 0 < i → i < 2 ^ ib → ∃ zb nb, nb ≤ c ∧ cOk (C i) zb nb = true)
include h l hC
theorem val_eq (er eb ew es) : φ (val k C g ib er eb ew es) = ip (g + c + 8 + (5 + ib)) (t4 g c fun x y z u => φ er[x]! * φ eb[y]! * φ ew[z]! * φ es[u]!) (Mx g c (Mt k C)) := by
  have p := Nat.two_pow_pos ib
  rw [ip4, pow_add, sum_split, ← Nat.sub_add_cancel p, sum_range_succ', add_comm, val, φ_add, φ_sum, valK_eq h (g := g) (n := c + 8) ⟨l.1, by omega⟩]
  refine congrArg₂ _ (sum_congr rfl fun q m => by simp only [mul_zero, add_zero, Mt, show q < 32 from mem_range.1 m, if_true]) (sum_congr rfl fun i m => ?_)
  obtain ⟨z, n, a, o⟩ := hC (i + 1) (by omega) (by have := mem_range.1 m; omega); have o := hG o
  rw [valC_eq (n := c + 8) fun q r e u => o.1 ▸ (o.2.2 q r e u).trans_le (Nat.pow_le_pow_right two_pos (by omega))]
  exact sum_congr rfl fun q m => by rw [show 2 ^ 5 = 32 from rfl, Mt_id (by omega) (mem_range.1 m)]; simp only [φ_gv]
/-- The decider: the value is the table at the point -/
theorem decider_ok {A} (d : decider k C g c ib A = true) : let n := g + c + 8 + (5 + ib); φ A[n]! = mle ((List.range n).map fun i => φ A[i]!) (Mx g c (Mt k C)) := by
  intro n; simp only [decider, Bool.and_eq_true, decide_eq_true_eq] at d
  have e : (List.range n).map (fun i => φ A[i]!) = (ls A).take n := List.ext_getElem (by simp [ls_len, d.1, n]) fun i a b => by
    rw [List.getElem_map, List.getElem_range, ← ls_get, List.getElem_take, List.getD_eq_getElem]
  have s := ls_len A
  rw [d.2, val_eq h l hC, e, mle_eq, show ((ls A).take n).length = n by simp; omega]
  refine sum_congr rfl fun i _ => congrArg (· * _) ?_
  have t : ∀ (r : List FF) j i, j ≤ r.length → eqT r i = eqT (r.take j) (i % 2 ^ j) * eqT (r.drop j) (i / 2 ^ j) := fun r j i a => by rw [← eqT_cut r a (Nat.mod_lt _ (by positivity)), Nat.mod_add_div]
  rw [t _ g i (by simp; omega), t (List.drop g _) c _ (by simp; omega), t (List.drop c _) 8 _ (by simp; omega)]
  simp only [t4, φ_eq, ls_ext, List.drop_take, List.take_take, List.drop_drop, List.drop_zero, mul_assoc, Nat.add_sub_cancel_left, Nat.sub_zero, show min g n = g by omega, show min c (n - g) = c by omega,
    show min 8 (n - g - c) = 8 by omega, show n - g - c - 8 = 5 + ib by omega]
omit h l hC
theorem φ_om {j} (a : j < 64) : φ (LedgerRules.BackendDecider.om j) = ptE j := by
  have e : ∀ n, ek ((List.range n).foldl (fun s i => if j.testBit i then s ^^^ cbK i else s) 0#64) = ∑ i ∈ range n, if j.testBit i then ek (cbK i) else 0 := fun n => by
    induction n with | zero => exact ek_0 | succ n i => rw [List.range_succ, List.foldl_append, sum_range_succ, ← i, List.foldl_cons, List.foldl_nil]; split; exacts [ek_xor _ _, (add_zero _).symm]
  rw [ptE, TowerProofs.om, ← e, ← (by decide +kernel : ∀ j < 64, (LedgerRules.BackendDecider.om j).a.toBitVec = (List.range 32).foldl (fun s i => if j.testBit i then s ^^^ cbK i else s) 0#64) j a]; exact φ_kf _
theorem φ_lag (s : Shp) (mb u) {i} (a : i < 64) : φ (LedgerRules.BackendDecider.prod 64 fun j => if j = i then 1 else u + LedgerRules.BackendDecider.om j) = (s.fr mb).lag (φ u) i := by
  have d := om_der cantor 6 (by omega) i (by omega); rw [if_pos (by omega)] at d
  rw [φ_prod, Fr.lag, prod_mul_distrib, prod_inv_distrib, show ∏ j ∈ (range 64).erase i, (ptE j + ptE i) = 1 from Eq.trans ?_ d, inv_one, mul_one] <;> rw [← filter_ne', prod_filter] <;> refine prod_congr rfl fun j m => ?_
  · by_cases e : j = i; simp [e, φ_1]; rw [if_neg e, if_pos e, φ_add, φ_om (mem_range.1 m)]
  · by_cases e : j = i; simp [e]; rw [if_neg e, if_pos e, add_comm]; rfl
include h in
theorem v1_eq (s : Shp) (u a t) {w v : Fs} (lw : w.size = 8) (lv : v.size = 64) : φ (v1n k u a t w v) = (s.fr fun q r => mbL (kr k q r)).v1 (φ u) (φ a) (ls t) (ls w) fun i => φ v[i]! := by
  rw [Fr.v1, ← Fr.w1_ip (g := 14) (b := 6) (s := 5) (Mt := Mt k fun _ => .empty) (by omega) (Mt_blk s) _ _ (by rwa [ls_len]), Fr.w1,
    ip4 14 6 5 (fun x => trunc 64 _ (x / 2 ^ 8) * eqT _ (x % 2 ^ 8)) (trunc 64 _) (eqT _) fun q => List.getD _ q 0, v1n, valK_eq h (g := 14) (n := 6 + 8) (by omega)]
  refine sum_congr rfl fun q m => congrArg₂ _ (by rw [← ls_get]; simp [ls, φ_mul, φ_1, sq]) (sum_congr rfl fun x c => congrArg₂ _ ?_ (congrArg₂ _ (if_pos (mem_range.1 m)).symm (funext fun y => ?_)))
  · have c : x < 16384 := mem_range.1 c
    rw [LedgerRules.BackendDecider.bits, φ_tab, trunc, if_pos c, φ_mul, φ_eq, ls_ext, lagv, φ_tab, trunc, trunc, if_pos (by omega), if_pos (by omega), φ_lag s _ _ (by omega)]; rfl
  · rw [φ_eq, trunc]; split; rfl; rw [φ_hi (by omega)]
theorem v2_eq (o : cOk b zb nb = true) (N : Fr FF Cl) (e : ∀ q < 32, N.Mg q = fun r => mgL (256 * zb) (Gm b q r)) {μ a} {cf t Q : Fs} (lq : Q.size = nb + 8) (hc : ∀ q < 32, φ cf[q]! = N.cf μ a (ls t) q) :
    φ (v2n b cf t Q) = N.v2 μ a (ls t) (ls Q) := by
  have o := hG o; have s := ls_len Q
  rw [v2n, valC_eq (n := nb + 8) fun q r e u => o.1 ▸ o.2.2 q r e u, Fr.v2]
  refine sum_congr rfl fun q m => congrArg₂ _ (hc q (mem_range.1 m)) ?_
  rw [← sum_eqT (n := t.size - 6) (by simp [ls_len]), e q (mem_range.1 m), o.1]
  refine sum_congr rfl fun x _ => congrArg₂ _ (by rw [φ_eq, ls_ext, List.take_of_length_le (by simp [ls_len])]) ?_
  rw [mle_eq, s, lq]; refine sum_congr rfl fun y _ => ?_
  simp only [φ_gv, φ_eq, ls_ext]
  rw [List.take_of_length_le (by simp; omega), mul_comm (eqT _ _), List.drop_zero, Nat.sub_zero, ← eqT_cut (k := 8) (i := y % 256) _ (by omega) (by omega), mul_comm, show y % 256 + 2 ^ 8 * (y / 256) = y by omega]
/-- the rows on words are the compiled circuit's glue, true BLAKE3 calls or adders in every block, and the public words -/
theorem rows_end {s : Shp} {x v} (e : blkEq k = true) (o : cOk b s.zb s.nb = true) (r : RowsW s (kr k) (Gm b) x v) :
    (∀ j < 8, v (168 + j) = x.getD j 0) ∧ (∀ j, j + s.zb < 2 ^ s.nb → Leaf.BK Leaf.RealLg (RowChecker.blk v j)) ∧ (glueC b).Sat v := by
  refine ⟨r.1, fun j a => blk_bk e fun y u => by simpa only [kr, pm, u, Nat.reduceLT, and_self, if_true] using r.2.1 j a y u, ?_⟩
  have all : ∀ y, fmul (lcv v (Gm b 0 y)) (lcv v (Gm b 1 y)) = lcv v (Gm b 2 y) ∧ lcv v (Gm b 3 y) = T.zero ∧ dotv v ((List.range 8).map fun i => (Gm b (16 + i) y, Gm b (24 + i) y)) = lcv v (Gm b 8 y) := fun y => by
    by_cases l : y < 2 ^ (s.nb + 2); exact r.2.2 y l
    simp only [(hG o).2.1 _ y (not_lt.1 l), lcv]
    exact ⟨iF_inj (by rw [iF_mul, iF_zero, mul_zero]), trivial, iF_inj (by simp [iF_dotv, lcv, iF_zero])⟩
  simp only [glueC, Glue.Sat, List.forall_mem_map]
  exact ⟨fun y _ => (all y).1, fun y _ => (all y).2.1, fun y _ => (all y).2.2⟩
/-- The step on the compiled circuits: F y x = the compiled circuit that the statement x names at shape y -/
theorem step_files (h : kOk k = true) (dm i) {r} (hr : r < 256) (key) (F : Fin 3 → List K → ByteArray) (o : ∀ y x, cOk (F y x) (sp y).zb (sp y).nb = true) {Q : ℕ} (q : Q ≤ 2 ^ 131) :
    (Tag.bun (Tag.xo r)).ideal.Rare (¬ (lay dm i hr key).Know (fun y => (sp y).VL (kr k) fun x => Gm (F y x)) (fun y => (sp y).Dec (kr k) fun x => Gm (F y x)) ·) ∅ Q (BlakeCipher.ρ * (Q * (1 / 2 ^ 132) + 1 / 2 * Q ^ 2 / 2 ^ 256)) :=
  step_r dm i hr key _ (hk h) (fun y x => (hG (o y x)).2.2) q
theorem cOk_empty : cOk .empty 0 0 = true := by decide +kernel
/-- true claims of a fold, in the terms of the child's verifier: its accumulator decides, v1 and v2 are the values inside VL -/
theorem claims_true (f : Tag.Fo) (s : Shp) {g c ib m d j} (e : f.pt = g + c + 8 + (5 + ib)) (l : 14 ≤ g ∧ s.nb + 2 ≤ g ∧ 6 ≤ c ∧ s.nb ≤ c) {id} (i : (m.getD (f.cw * j + 4) 0).toNat % 256 = id) (p : 0 < id ∧ id < 2 ^ ib)
    (o : cOk (C id) s.zb s.nb = true) : let N := s.fr fun q r => mbL (kr k q r); let n := s.nb + 8
    (∀ i < 3, f.vv m d (3 * j + i) = ip f.pt (f.ww N g c m d (3 * j + i)) (Mx g c (Mt k C))) → Tag.Fo.A d j f.pt = mle ((List.range f.pt).map (Tag.Fo.A d j)) (Mx g c (Mt k C)) ∧
    f.E m j 0 = N.v1 (f.E m j 3) (f.E m j (4 + n)) (f.L m j 4 n) (f.L m j (5 + n) 8) (fun c => f.E m j (13 + n + c)) ∧
    f.E m j 1 = ({ N with Mg := fun q r => mgL (256 * s.zb) (Gm (C id) q r) } : Fr FF Cl).v2 (f.E m j 2) (f.E m j (4 + n)) (f.L m j 4 n) (f.L m j (77 + n) n) := fun h => by
  have a := f.claims _ g c m d e ⟨l.1, l.2.1, l.2.2.1, l.2.2.2, by omega⟩ (Mt_blk s) h
  simp only [i, Nat.add_sub_cancel_left] at a
  refine ⟨a.1, a.2.1, (a.2.2 p.2).trans ?_⟩
  rw [Fr.v2_eq]; exact congrArg _ (funext fun y => sum_congr rfl fun q m => by rw [Mt_id p.1 (mem_range.1 m), (hG o).1]; rfl)
#print axioms claims_true
#print axioms step_files
#print axioms decider_ok
#print axioms v1_eq
#print axioms v2_eq
#print axioms rows_end
end RecursiveVerifier.ProductDecider
