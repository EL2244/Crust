import ShortChild.OpeningRoundsPoints
/-! Shape test and values of the child's opening. -/
set_option linter.unusedSimpArgs false
namespace CompiledCircuits.ShortChildVerifier.ShortOpeningTests
open TowerField SignatureRow SignatureCalls TowerProofs Finset IndexedVerifierText CellExtract IP
open TowerProofs.HiddenFolds (ek ek_xor ek_mul ek_0 ek_1 ptE cbK chE fF fA val xw dec0 dec3 wdE σ TF)
open TowerProofs.CellExtract (Cell)
open HiddenVerifierText (On)
variable (S : Sh) (t : Text) (μ : K)
/-- where point p is read: the index under the mask -/
def rpS (u : HiddenFolds.Sh) (p : ℕ) : ℕ := (p % 2 ^ u.d &&& (μ ^^^ .ofNat 64 (2 ^ u.d - 2 ^ t.jm)).toNat) + 2 ^ u.d * (p / 2 ^ u.d)
variable {S t μ} {ρ : Env} {α : Type} {φ : α → Prop}
theorem cb_eq : ∀ i < 33, CB[i]! = cbK i := by decide +kernel
theorem pad_ek (n w i) : ek ((pad n w).getD i 0) = trunc n (wdE w) i := by
  unfold trunc wdE pad; split
  · congr 1; simp only [List.getD_eq_getElem?_getD, List.getElem?_take, *, if_true, List.getElem?_append, List.getElem?_replicate]; split; rfl; rw [List.getElem?_eq_none (by omega)]; split <;> rfl
  · rw [List.getD_eq_default _ _ (by simp; omega), ← ek_0]; rfl
def Col (ρ : Env) (n : ℕ) (u : List F) (w : List K) : Prop := ∃ c : List ℕ, u = c.map wF ∧ c.map ρ.v = pad n w
def qT (l : ℕ) (r0 cr : List F) (g : F) (us : List (List F)) (c : F) : F := let p := sumd (pows us.length g) (us.map fun u => dt cr (if l = 0 then u else trip u))
  if l = 0 then ml (r0[0]! + kF (cs CB[32]!)) (p + bar (sumd (pows us.length (bar g)) (us.map (dt (ten ml (r0.tail.map bar) (S.w 0)) ·)))) (c + p) else c + p
variable (ρ S) in
def Vq (l : ℕ) (dec : List K → ℕ → FF) (rs : List FF) (r0 cr : List F) : Prop := ∀ g us c n (w : Fin n → List K), us.length = n → (∀ j : Fin n, Col ρ (S.w l) us[j.1]! (w j)) →
  ev ρ (qT (S := S) l r0 cr g us c) = ev ρ c + ∑ j : Fin n, ev ρ g ^ (j.1 + 2) * fF rs (dec (w j)) 0
theorem ev_sp (g) (us : List (List F)) (f : List F → F) : ev ρ (sumd (pows us.length g) (us.map f)) = ∑ j : Fin us.length, ev ρ g ^ (j.1 + 2) * ev ρ (f us[j.1]!) := by
  rw [ev_sumd, (ev_pows (ρ := ρ) _ _).1, sum_range]; exact sum_congr rfl fun j _ => by rw [(ev_pows _ _).2 _ j.2]; simp
theorem ev_tt {y u : List F} {n} (a : 0 < n) (b : n ≤ 2 ^ y.length) : ev ρ (dt (ten ml y n) u) = ∑ i ∈ range n, TowerProofs.ten (mon (y.map (ev ρ))) i * ev ρ u[i]! := by
  have := ev_ten (ρ := ρ) y n a; rw [min_eq_left b] at this
  rw [ev_dtn _ _ _ n (by omega), ev_0, zero_add]; exact sum_congr rfl fun i m => by rw [this.2 i (mem_range.1 m)]
theorem vq1 {l n r0} {y : List F} (e : S.w (l + 1) = 3 * n) (a : 0 < n) (b : n ≤ 2 ^ y.length) : Vq S ρ (l + 1) (dec3 n) (y.map (ev ρ)) r0 (ten ml y.reverse n) := by
  rintro g us c _ w rfl h
  simp only [qT, Nat.succ_ne_zero, if_false, ev_add, ev_sp]; refine congrArg _ (sum_congr rfl fun j _ => congrArg _ ?_)
  obtain ⟨x, p, q⟩ := h j
  rw [ev_tt a (by simpa), HiddenFolds.fF_eq, List.length_map, ← sum_subset (range_mono b) fun i _ m => by rw [dec3, sum_eq_zero fun _ _ => by rw [trunc, if_neg (by simp at m; omega), mul_zero], mul_zero], List.map_reverse]
  exact sum_congr rfl fun i _ => by rw [p, ev_trip, q, e, dE3, iF_ek]; simp only [pad_ek, dec3, sum_range_succ, sum_range_zero, zero_add, add_zero]; ring
theorem vq0 {x} {y : List F} (a : 0 < S.nr 0) (b : S.nr 0 ≤ 2 ^ y.length) : Vq S ρ 0 (dec0 (S.nr 0)) ((y ++ [x]).map (ev ρ)) (x :: y.reverse) (ten ml y.reverse (S.nr 0)) := by
  rintro g us c _ w rfl h
  have e : S.w 0 = S.nr 0 := Nat.mul_one _
  have u : ∀ (j : Fin us.length) i, ev ρ (us[j.1]!)[i]! = trunc (S.nr 0) (wdE (w j)) i := fun j i => by obtain ⟨x, p, q⟩ := h j; rw [← pad_ek, ← e, ← q, p]; by_cases c : i < x.length <;> simp [c, ek_0, wF]; rfl
  have f : ∀ j i, HiddenFolds.φ (trunc (S.nr 0) (wdE (w j)) i) = barF (trunc (S.nr 0) (wdE (w j)) i) := fun j i => by rw [← pad_ek, bar_ek]
  have k : ∀ i, TowerProofs.ten (mon ((y.reverse.map bar).map (ev ρ))) i = barF (TowerProofs.ten (mon (y.reverse.map (ev ρ))) i) := fun i => by
    simp only [HiddenFolds.ten_mon, map_prod, List.length_map, apply_ite barF, map_one, ← ev_get, ev_map (f := bar) (by simp), ev_bar]
  have := HiddenFolds.bar_sum (univ ×ˢ range (S.nr 0)) barF bar_bar (fun p : Fin us.length × ℕ => ev ρ g ^ (p.1.1 + 2) * TowerProofs.ten (mon (y.reverse.map (ev ρ))) p.2) (fun p => trunc (S.nr 0) (wdE (w p.1)) p.2) (ev ρ x) (ek (cbK 32))
  simp only [sum_product, mul_assoc, ← mul_sum, map_mul, map_pow] at this
  simp only [qT, if_true, ev_ml, ev_add, ev_bar, ev_sp, e, List.tail_cons, ev_tt a (show _ ≤ 2 ^ y.reverse.length by simpa), ev_tt a (show _ ≤ 2 ^ (y.reverse.map bar).length by simpa), u, k, ev_kF, cb_eq 32 (by omega), List.getElem!_cons_zero]
  rw [add_comm, add_assoc]; refine congrArg _ (this.symm.trans (sum_congr rfl fun j _ => congrArg _ ?_))
  rw [List.map_append, List.map_singleton, HiddenFolds.fF_two, List.length_map, List.map_reverse]
  simp only [dec0, Nat.mul_mod_right, if_true, Nat.mul_add_mod, Nat.reduceMod, one_ne_zero, if_false, Nat.mul_div_cancel_left _ two_pos, show ∀ i, (2 * i + 1) / 2 = i from fun i => by omega, f]
  exact sum_subset (range_mono b) fun i _ m => by rw [trunc, if_neg (by simpa using m)]; simp
def zT (r : List F) (x : Lv × ℕ) : F := prod x.1.gam (it (S.m x.2) (fun x => ml x x x) x.1.zt) r
def aT (r : List F) (y : Lv × ℕ) : F := let n := S.m y.2; let x := (ptsT S.lv[y.2]!.2.2.1 y.1).map (sub n); sumd ((pows y.1.q.length y.1.gam).zipWith (prod · · (r.take (n - 1))) x) (x.map (·[n - 1]! + r[n - 1]!))
theorem rev_get {y e : List F} {b} (h : b < y.length) : ev ρ (y.reverse ++ e)[b]! = (y.map (ev ρ)).reverse.getD b 0 := by rw [get_app rfl, if_pos (by simpa), ev_get, List.map_reverse]
theorem ev_zT {v l} {y e : List F} (a : S.m l = y.length) (b : 0 < y.length) : ev ρ (zT (S := S) (y.reverse ++ e) (v, l)) = ev ρ v.gam * val (y.map (ev ρ)) (xw (ev ρ v.zt)) := by
  obtain ⟨n, h⟩ := Nat.exists_eq_succ_of_ne_zero b.ne'
  rw [zT, ev_prod, HiddenFolds.val_xw, a, List.length_map, h, it_eq, len_R, min_eq_left (by simp; omega)]
  exact congrArg _ (prod_congr rfl fun i m => by have m := mem_range.1 m; rw [get_R _ m, ev_iter (g := σ) (fun _ => ev_ml ..), rev_get (by omega)])
theorem ev_aT {v : Lv} {l n} {y e : List F} (a : S.m l = y.length) (b : 0 < y.length) (q : v.q.length = n) {x : Fin n → FF} (h : ∀ j : Fin n, ev ρ (ptsT S.lv[l]!.2.2.1 v)[j.1]! = x j ∧ InK ρ (ptsT S.lv[l]!.2.2.1 v)[j.1]!) :
    ev ρ (aT (S := S) (y.reverse ++ e) (v, l)) = ∑ j : Fin n, ev ρ v.gam ^ (j.1 + 2) * ∏ b ∈ range (y.map (ev ρ)).length, (σ^[b] (x j) + (y.map (ev ρ)).reverse.getD b 0) := by
  obtain ⟨m, k⟩ := Nat.exists_eq_succ_of_ne_zero b.ne'
  have p := ev_pows (ρ := ρ) n v.gam; have g : (ptsT S.lv[l]!.2.2.1 v).length = n := by simp [ptsT, q]
  simp only [aT, a, k, q, Nat.succ_sub_one, ev_sumd, List.length_zipWith, List.length_map, p.1, g, min_self, sum_range]
  generalize ptsT .. = P at h g
  refine sum_congr rfl fun j _ => ?_
  have s := fun b => (ev_sub (h j).2 b).1; rw [(h j).1, getElem!_pos P _ (by omega)] at s
  rw [getElem!_pos (List.zipWith ..) _ (by simp [p.1, g]), getElem!_pos (List.map ..) _ (by simp [g]), ← p.2 _ j.2, getElem!_pos (pows ..) _ (by simp [p.1]), prod_range_succ, ← mul_assoc]
  simp only [List.getElem_zipWith, List.getElem_map, ev_prod, ev_add, sub, it_eq, len_R, get_R _ m.lt_succ_self, s, rev_get (show m < y.length by omega), List.length_take, List.length_append, List.length_reverse, show min (m + 1) (min m (y.length + e.length)) = m by omega]
  exact congrArg (_ * · * _) (prod_congr rfl fun i u => by have u := mem_range.1 u; rw [get_R _ (by omega), s, ← rev_get (e := e) (by omega)]; simp [List.getElem?_take, u])
theorem okQ_num {u l x} (o : okQ S t u l x) : S.lv[l]!.2.2.1 = u.d ∧ S.m l = u.m ∧ 0 < u.m ∧ (x.ix.flatMap (·.qs)).length = u.t := by
  simp only [okQ, Bool.and_eq_true, decide_eq_true_eq] at o
  refine ⟨o.1.2.2.2.2.1, by omega, by omega, Eq.trans ?_ o.1.2.2.2.2.2.2.2.2.2.2.2.2⟩
  simp only [qx, List.length_flatMap, List.length_map, List.length_zipIdx]; rw [← List.zipIdx_map_fst 0 x.ix, List.map_map, List.zipIdx_map_fst]; rfl
theorem lvT_eq (r0 s v l) : lvT S r0 s (v, l) = (srndT v.rs (qT (S := S) l r0 s.2 v.gam (v.q.map (·.u)) (if l + 1 < S.lv.length then ml v.gam (trip v.w)[0]! s.1 else s.1)), ten ml (coins v.rs).reverse (S.nr (l + 1))) := by
  simp only [lvT, qT, List.map_map, List.length_map, Function.comp_def]
theorem ek_sq (n a) : ek (SignatureRow.sq n a) = ek a ^ 2 ^ n := by induction n with | zero => simp [SignatureRow.sq, Nat.repeat] | succ n ih => rw [pow_succ, pow_mul, ← ih, _root_.sq, ← ek_mul]; rfl
theorem cf_pow (z o i j : ℕ) (h : ∀ b < 3, o + b < 6 ∧ 2 ^ (o + 3) ∣ 64 - i + j) : ek ((List.range 3).foldl (fun a b => if z.testBit b then kmul a (SignatureRow.sq (64 - i) CB[2 ^ (o + b)]!) else a) 1) ^ 2 ^ j = ∏ b ∈ range 3, if z.testBit b then ek (cbK (2 ^ (o + b))) else 1 := by
  have : ∀ n ≤ 3, ek ((List.range n).foldl (fun a b => if z.testBit b then kmul a (SignatureRow.sq (64 - i) CB[2 ^ (o + b)]!) else a) 1) ^ 2 ^ j = ∏ b ∈ range n, if z.testBit b then ek (cbK (2 ^ (o + b))) else 1 := fun n => by
    induction n with
    | zero => exact fun _ => (congrArg (· ^ _) ek_1).trans (one_pow _)
    | succ n ih =>
      intro u; rw [List.range_succ, List.foldl_append, prod_range_succ, ← ih (by omega), List.foldl_cons, List.foldl_nil]; split; swap; exact (mul_one _).symm
      obtain ⟨a, k, e⟩ := h n u; have p : 2 ^ (o + n) ≤ 2 ^ 5 := Nat.pow_le_pow_right two_pos (by omega); have q : 2 ^ (o + n) < 2 ^ (o + 3) := Nat.pow_lt_pow_right one_lt_two (by omega)
      rw [ek_mul, mul_pow, ek_sq, cb_eq _ (by omega), ← pow_mul, ← pow_add, e, mem_fix.1 (fix_mul k ((HiddenFolds.cb_pow q.le p).trans (by rw [if_neg q.ne, add_zero]; rfl)))]
  exact this 3 le_rfl
theorem TF_cut : ∀ z < 4, ∀ w < 8, TF (w + 8 * z) = (∏ b ∈ range 3, if z.testBit b then ek (cbK (2 ^ (3 + b))) else 1) * ∏ b ∈ range 3, if w.testBit b then ek (cbK (2 ^ (0 + b))) else 1 := fun z a w b => by
  rw [HiddenFolds.TF_eq, add_comm w, show 8 = 2 ^ 3 from rfl]; simp only [prod_range_succ, prod_range_zero, Nat.testBit_two_pow_mul_add _ (show w < 2 ^ 3 from b), Nat.testBit_lt_two_pow (show z < 2 ^ 2 from a), Nat.reduceLT, Nat.reduceSub, Nat.reduceAdd, lt_irrefl, if_true, if_false, Bool.false_eq_true]; ring
theorem ev_ring (s : List F) (g) : let cf := fun (z o j : Nat) => (List.range 3).foldl (fun a b => if z.testBit b then kmul a (SignatureRow.sq (64 - j) CB[2 ^ (o + b)]!) else a) 1
    ev ρ ((List.range 32).foldr (fun j c => dt [c, sumF (R 4 fun z => sk (cf z 3 j) (R 32 fun i => mat (sumF (R 8 fun z => sk (cf z 0 (i % 8)) s[i / 8 * 8 + z]!)))[8 * z + j % 8]!)] [c, g]) 0) =
    ∑ j ∈ range 32, ev ρ g ^ 2 ^ j * ∑ z ∈ range 32, TF z * ev ρ s[z]! ^ 2 ^ j := by
  intro cf
  have : ∀ (y : ℕ → F) (l : List ℕ), ev ρ (l.foldr (fun j c => dt [c, y j] [c, g]) 0) = l.foldr (fun j c => c * c + ev ρ (y j) * ev ρ g) 0 := fun y l => by induction l <;> simp [ev_dt, *]
  rw [this, HiddenFolds.horner]; refine sum_congr rfl fun j m => congrArg _ ?_
  have m := mem_range.1 m
  rw [ev_sumF, map_R, sum_R, fr_sum, show 32 = 8 * 4 from rfl, sum_split]; refine sum_congr rfl fun z u => ?_
  have u := mem_range.1 u
  rw [ev_sk, get_R _ (by omega), ev_mat, ev_sumF, map_R, sum_R, mul_pow, fr_sum, mul_sum, cf_pow _ _ _ _ fun b _ => by omega]; refine sum_congr rfl fun w v => ?_
  rw [ev_sk, mul_pow, cf_pow _ _ _ _ fun b _ => by omega, TF_cut z u w (mem_range.1 v), mul_assoc, show (8 * z + j % 8) / 8 * 8 + w = w + 8 * z by omega]
theorem ev_conj {u r : List F} (g) {n} (a : u.length = n + 1) (b : r.length = n + 1) : ev ρ (sumF ((cut 8 (it 32 (·.map fun e => e * e) ((u ++ [g]).map mat))).map fun x => dt (x.map fun y => prod y.getLast! y.tail r.tail) (x.map (·[0]! + r[0]!)))) =
    ∑ j ∈ range 32, ev ρ g ^ 2 ^ j * ∏ b ∈ range (n + 1), (ev ρ u[b]! ^ 2 ^ j + ev ρ r[b]!) := by
  have c : ∀ (f h : List F → F) (L : List (List (List F))), ((L.map fun x => dt (x.map f) (x.map h)).map (ev ρ)).sum = (L.flatten.map fun y => ev ρ (f y) * ev ρ (h y)).sum := fun f h L => by
    induction L <;> simp [ev_dt, List.zip_map', Function.comp_def, *]
  rw [ev_sumF, c, cut_flat (by omega), it_eq, map_R, sum_R]; refine sum_congr rfl fun j _ => ?_
  have : ∀ j (y : List F), ((·.map fun e => e * e)^[j] y).length = y.length ∧ ∀ b : ℕ, ev ρ ((·.map fun e : F => e * e)^[j] y)[b]! = ev ρ y[b]! ^ 2 ^ j := fun j y => by
    induction j with | zero => simp | succ j ih => rw [Function.iterate_succ_apply']; exact ⟨by simp [ih.1], fun b => by rw [ev_map (by simp), ev_mul, ih.2, pow_succ 2, pow_mul, _root_.sq]⟩
  obtain ⟨l, e⟩ := this j ((u ++ [g]).map mat); generalize _^[j] _ = y at l e
  simp only [ev_map (f := mat) (by simp), ev_mat, get_app a, List.length_map, List.length_append, a, List.length_singleton] at l e
  have t : ∀ (y : List F) (b : ℕ), y.tail[b]! = y[b + 1]! := fun y b => by simp
  rw [ev_prod, ev_add, prod_range_succ', show y.getLast! = y[n + 1]! by simp [List.getLast!_eq_getLast?_getD, List.getLast?_eq_getElem?, l], e, e, List.length_tail, List.length_tail, l, b, mul_assoc]
  simp only [lt_irrefl, if_false, Nat.sub_self, List.getElem!_cons_zero, Nat.zero_lt_succ, if_true, Nat.add_sub_cancel, min_eq_right n.le_succ, t, e]
  rw [prod_congr rfl fun b m => by rw [if_pos (by simpa using m)]]
theorem ev_val (s p : List F) (h : 5 ≤ p.length) : ev ρ (dt (eqf (sl p 3 2) 1) ((cut 8 s).map (dt ((eqf (p.take 3) 1).map mat) ·))) = ∑ z ∈ range 32, eqT ((p.take 5).map (ev ρ)) z * ev ρ s[z]! := by
  have a := ev_eqf (ρ := ρ) (sl p 3 2) 1; have b := ev_eqf (ρ := ρ) (p.take 3) 1
  rw [show (sl p 3 2).length = 2 by simp [sl]; omega] at a; rw [List.length_take_of_le (by omega)] at b
  rw [ev_dtn _ _ _ 4 (by omega), ev_0, zero_add, show 32 = 2 ^ 3 * 4 from rfl, sum_split, show 5 = 3 + 2 from rfl, List.take_add, List.map_append]; refine sum_congr rfl fun j m => ?_
  rw [a.2 j (mem_range.1 m), ev_get (List.map ..), List.map_map, List.map_congr_left (g := ev ρ ∘ (dt · ((eqf (p.take 3) 1).map mat))) fun x _ => by simp only [Function.comp, ev_dtn _ x _ _ (min_le_right _ _), ev_dtn x _ _ _ (min_le_left _ _), mul_comm],
    ← List.map_map, ← ev_get, ev_cut (by omega), mul_sum]
  exact sum_congr rfl fun i u => by rw [eqT_add _ _ (by simp; omega) (mem_range.1 u), ev_map (by simp), ev_mat, b.2 i (mem_range.1 u), sl]; ring
end CompiledCircuits.ShortChildVerifier.ShortOpeningTests
