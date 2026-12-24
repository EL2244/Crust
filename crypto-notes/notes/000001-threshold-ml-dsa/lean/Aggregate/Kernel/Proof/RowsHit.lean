import Aggregate.Kernel.Proof.RowsSum

namespace Aggregate.Iop.Fidelity.Kernel

open Aggregate.Iop.Fields Aggregate.Iop.Fidelity.Tie

variable (D : Dat) (mul : ℕ → ℕ → ℕ)

theorem valAt_lt (i : ℕ) : valAt D i < 2 ^ 256 :=
  Nat.lt_of_le_of_lt Nat.and_le_right (by norm_num)

variable {D mul}

theorem prodAt_eq (hm : ∀ p q : Q, mul (pack p) (pack q) = pack (p * q)) (h0 : valAt D 0 = 1) (k v : ℕ) :
    prodAt D mul k v < 2 ^ 256 ∧ el (prodAt D mul k v) = el (valAt D k) * el (valAt D v) := by
  have e1 : el 1 = 1 := (el_pack 1).trans emb_one
  simp only [prodAt, Bool.cond_eq_ite, Nat.beq_eq]
  split_ifs with hk hv
  · rw [hk, h0, e1, one_mul]; exact ⟨valAt_lt D v, rfl⟩
  · rw [hv, h0, e1, mul_one]; exact ⟨valAt_lt D k, rfl⟩
  · rw [← pack_ofN' (valAt_lt D k), ← pack_ofN' (valAt_lt D v), hm, el_pack, el_pack, el_pack, emb_mul]
    exact ⟨pack_lt' _, rfl⟩

theorem lane_rowGo (hm : ∀ p q : Q, mul (pack p) (pack q) = pack (p * q)) (h0 : valAt D 0 = 1)
    (k n m c : ℕ) : laneEl (rowGo D mul k n m) c = ((rowList n m).map fun e =>
      if e.1 = c then el (valAt D k) * el (valAt D e.2) else 0).sum := by
  induction n generalizing m with
  | zero => exact lane_zero c
  | succ n ih =>
    simp only [rowGo, lit_at, rowList, List.map_cons, List.sum_cons, Nat.xor_eq, Nat.shiftLeft_eq',
      Nat.mul_eq, Nat.land_eq, Nat.shiftRight_eq, lane_xor, ih]
    rw [lane_shift (prodAt_eq hm h0 _ _).1, (prodAt_eq hm h0 _ _).2]

theorem rowList_lt (n m : ℕ) : ∀ e ∈ rowList n m, e.1 < 64 := by
  induction n generalizing m with
  | zero => simp [rowList]
  | succ n ih =>
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact Nat.lt_of_le_of_lt Nat.and_le_right (by norm_num)
    · exact ih _ e he

noncomputable def Full.at (f : Full) (j x y : ℕ) : E4 :=
  ((List.range f.len).map fun i => (f.ents.map fun e =>
    if e.1 / 4096 = j ∧ 2 ^ f.rb * (f.r0 + f.sr * i) + e.1 / 64 % 64 = x ∧
      64 * (f.c0 + f.sc * i) + e.1 % 64 = y then el f.coef * el e.2 else 0).sum).sum

theorem sum_flat {α β : Type} (l : List α) (f : α → List β) (g : β → E4) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem mats_full (L : Terms) (j : Fin 4) (x y : ℕ) :
    mats L 0 j x y = ((fullOf L).map fun f => f.at j x y).sum := by
  have v : ∀ i, el (pack (L.value valQ i)) = L.value val4 i := fun i => by
    rw [el_pack]; exact emb_of4 _ _ _ _
  rw [mats, sum_filter]
  simp only [Terms.entries, sum_flat, fullOf, List.map_map, Function.comp_def, Full.at, Terms.block,
    Terms.moved, v, decide_eq_true_eq]

variable (D mul)

noncomputable def pair (sh y : ℕ) (t : Tm) (i : ℕ) : E4 :=
  gives D mul sh y ⟨tplAt D t.tpl, t.coef, t.c0 + t.sc * i⟩

noncomputable def reach (R sh y : ℕ) (t : Tm) : E4 :=
  ((List.range t.len).map fun i => if t.r0 + t.sr * i = R then pair D mul sh y t i else 0).sum

variable {D mul}

theorem sum_range_one (n a : ℕ) (f : ℕ → E4) (h : ∀ i < n, i ≠ a → f i = 0) :
    ((List.range n).map f).sum = if a < n then f a else 0 := by
  rw [show ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i from rfl]
  split_ifs with ha
  · exact Finset.sum_eq_single a (fun i hi => h i (Finset.mem_range.1 hi)) (by simp [ha])
  · exact Finset.sum_eq_zero fun i hi => h i (Finset.mem_range.1 hi) (by have := Finset.mem_range.1 hi; omega)

theorem full_reach (hm : ∀ p q : Q, mul (pack p) (pack q) = pack (p * q)) (h0 : valAt D 0 = 1)
    (t : Tm) {j r : ℕ} (hj : j < 4) (hr : r < 32) (R y : ℕ) :
    Full.at ⟨t.r0, t.sr, t.c0, t.sc, t.len, valAt D t.coef, 5, entsOf D (tplAt D t.tpl)⟩ j (32 * R + r) y =
      reach D mul R (16 * (64 * j + r)) y t := by
  simp only [Full.at, reach]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  have lt : ∀ id, ∀ e ∈ rowEnts D id, e.1 < 64 := fun id e he => by
    unfold rowEnts at he
    split_ifs at he
    · cases he
    · exact rowList_lt _ _ e he
  simp only [entsOf, sum_flat, List.map_map, Function.comp_def]
  rw [sum_range_one 4 j, if_pos hj, sum_range_one 32 r, if_pos hr]
  · simp only [pair, gives, blockEl, rowOf, lit_at, lane_rowGo hm h0, Nat.land_eq, Nat.shiftRight_eq]
    by_cases hz : f16 (tplAt D t.tpl) (16 * (64 * j + r)) = 0
    · simp [rowEnts, hz]
    · have := lt (f16 (tplAt D t.tpl) (16 * (64 * j + r)))
      rw [if_neg hz]
      simp only [rowEnts, if_neg hz] at this ⊢
      split_ifs with h1 h2
      · refine congrArg _ (List.map_congr_left fun e he => if_congr ?_ rfl rfl)
        have := this e he
        omega
      all_goals
        refine List.sum_eq_zero fun z hz => ?_
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 hz
        have := this e he
        exact if_neg (by omega)
  · intro r' hr' hne
    refine List.sum_eq_zero fun z hz => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hz
    have := lt _ e he
    exact if_neg (by omega)
  · intro j' _ hne
    refine List.sum_eq_zero fun z hz => ?_
    obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hz
    have := List.mem_range.1 hr'
    refine List.sum_eq_zero fun z hz => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hz
    have := lt _ e he
    exact if_neg (by omega)

theorem reach_zero {R sh y : ℕ} {t : Tm} (h : ∀ i < t.len, t.r0 + t.sr * i ≠ R) :
    reach D mul R sh y t = 0 :=
  List.sum_eq_zero fun z hz => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hz
    exact if_neg (h i (List.mem_range.1 hi))

theorem hitAll_sum (sh y : ℕ) (t : Tm) (rest : List Hit) (n : ℕ) :
    ((hitAll D t rest n).map (gives D mul sh y)).sum =
      ((List.range n).map (pair D mul sh y t)).sum + (rest.map (gives D mul sh y)).sum := by
  induction n with
  | zero => simp [hitAll]
  | succ n ih =>
    simp only [hitAll, hit, lit_at, List.map_cons, List.sum_cons, ih, List.range_succ, List.map_append,
      List.sum_append, List.map_nil, List.sum_nil, pair, Nat.add_eq, Nat.mul_eq]
    ring

theorem hitsGo_sum (R sh y : ℕ) (l : List Tm) :
    ((hitsGo D R l).map (gives D mul sh y)).sum = (l.map (reach D mul R sh y)).sum := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    simp only [hitsGo, lit_at, Bool.cond_eq_ite, Nat.blt_eq, Nat.beq_eq, List.map_cons, List.sum_cons,
      Nat.sub_eq, show ∀ a b : ℕ, a.div b = a / b from fun _ _ => rfl,
      show ∀ a b : ℕ, a.mod b = a % b from fun _ _ => rfl]
    have uniq : ∀ i, t.sr ≠ 0 → t.r0 + t.sr * i = R → (R - t.r0) / t.sr = i ∧ (R - t.r0) % t.sr = 0 :=
      fun i h0 h => by
        rw [← h, Nat.add_sub_cancel_left]
        exact ⟨Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero h0), Nat.mul_mod_right _ _⟩
    split_ifs with h1 h2 h3 h4 h5
    · rw [ih, reach_zero fun i _ => by omega, zero_add]
    · rw [hitAll_sum, ih, reach]
      simp [h2, h3]
    · rw [ih, reach_zero fun i _ => by rw [h2]; omega, zero_add]
    · have e : t.r0 + t.sr * ((R - t.r0) / t.sr) = R := by
        have := Nat.div_add_mod (R - t.r0) t.sr
        omega
      rw [reach, sum_range_one _ ((R - t.r0) / t.sr) _ fun i _ hi => if_neg fun h => hi (uniq i h2 h).1.symm,
        if_pos h4, if_pos e, ← ih]
      rfl
    · rw [ih, reach_zero fun i _ h => h5 (uniq i h2 h).2, zero_add]
    · rw [ih, reach_zero fun i hi h => h4 ((uniq i h2 h).1 ▸ hi), zero_add]

theorem decTerms_append (rest : List Tm) (k n : ℕ) : decTerms rest k n = decTerms [] k n ++ rest := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp only [decTerms, lit_at, List.cons_append, ← ih]

theorem last_ge {t : Tm} {i : ℕ} (h : i < t.len) : t.sr * i ≤ t.sr * t.len.pred :=
  Nat.mul_le_mul_left _ (Nat.le_pred_of_lt h)

theorem keep_sum {R lo hi : ℕ} (h1 : lo ≤ R) (h2 : R < hi) (sh y : ℕ) (l : List Tm) :
    ((keep lo hi l).map (reach D mul R sh y)).sum = (l.map (reach D mul R sh y)).sum := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    simp only [keep, Tm.meets, Bool.cond_eq_ite, Nat.blt_eq, Nat.add_eq, Nat.mul_eq]
    by_cases a : t.r0 < hi
    · by_cases b : lo ≤ t.r0 + t.sr * t.len.pred
      · simp [a, b, ih, -Nat.pred_eq_sub_one]
      · rw [List.map_cons, List.sum_cons, reach_zero fun i hi' => by have := last_ge hi'; omega]
        simp [a, b, ih, -Nat.pred_eq_sub_one]
    · rw [List.map_cons, List.sum_cons, reach_zero fun i _ => by omega]
      simp [a, ih]

theorem ranged_n {w : ℕ} {x z : TT} {s b : ℕ} (h : (TT.n w x z).ranged s b = true) :
    3 ≤ s ∧ (∀ t ∈ termsOf w [], b * 2 ^ s ≤ t.r0 ∧ t.r0 + t.sr * t.len.pred < (b + 1) * 2 ^ s) ∧
      x.ranged (s - 1) (2 * b) = true ∧ z.ranged (s - 1) (2 * b + 1) = true := by
  simp only [TT.ranged, lit_at, Bool.and_eq_true, List.all_eq_true, Nat.ble_eq, Nat.blt_eq,
    Nat.shiftLeft_eq', Nat.shiftLeft_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem outside {R sh y : ℕ} : ∀ {t : TT} {s b : ℕ}, t.ranged s b = true → R / 2 ^ s ≠ b →
    (t.all.map (reach D mul R sh y)).sum = 0
  | .e, _, _, _, _ => rfl
  | .n w x z, s, b, h, hb => by
    obtain ⟨h3, ht, hx, hz⟩ := ranged_n h
    have half : R / 2 ^ s = R / 2 ^ (s - 1) / 2 := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ, Nat.sub_add_cancel (by omega)]
    simp only [TT.all, List.map_append, List.sum_append]
    rw [outside hx (by omega), outside hz (by omega), add_zero, add_zero]
    refine List.sum_eq_zero fun v hv => ?_
    obtain ⟨t, ht', rfl⟩ := List.mem_map.1 hv
    refine reach_zero fun i hi e => hb ?_
    have := last_ge hi
    obtain ⟨a, c⟩ := ht t ht'
    exact Nat.div_eq_of_lt_le (by omega) (by omega)

def TT.under : TT → List Tm
  | .e => []
  | .n _ x z => x.all ++ z.all

theorem all_eq (t : TT) : t.all = termsOf t.here [] ++ t.under := by cases t <;> rfl

theorem cand_sum (hk : D.terms.ranged (D.deep + 3) 0 = true) (R sh y : ℕ) (d : ℕ) (hd : d ≤ D.deep)
    (b : ℕ) (hb : R / 2 ^ (D.deep + 3 - d) = b) (h0 : R < 2 ^ (D.deep + 3)) :
    (cand D d b).2.ranged (D.deep + 3 - d) b = true ∧
      (D.terms.all.map (reach D mul R sh y)).sum = ((cand D d b).1.map (reach D mul R sh y)).sum +
        ((cand D d b).2.under.map (reach D mul R sh y)).sum := by
  induction d generalizing b with
  | zero =>
    obtain rfl : b = 0 := by rw [← hb]; exact Nat.div_eq_of_lt h0
    exact ⟨hk, by rw [all_eq]; simp [cand]⟩
  | succ d ih =>
    have es : D.deep + 3 - (d + 1) = D.deep + 2 - d := by omega
    have half : R / 2 ^ (D.deep + 3 - d) = b / 2 := by
      rw [← hb, Nat.div_div_eq_div_mul, ← pow_succ]; congr 2; omega
    obtain ⟨hr, hs⟩ := ih (by omega) (b / 2) half
    rw [es] at hb ⊢
    have lo : b * 2 ^ (D.deep + 2 - d) ≤ R := hb ▸ Nat.div_mul_le_self _ _
    have hi : R < (b + 1) * 2 ^ (D.deep + 2 - d) := by
      rw [← hb]; exact (Nat.div_lt_iff_lt_mul (by positivity)).1 (Nat.lt_succ_self _)
    have step : ∀ t : TT, cand D (d + 1) b = (termsOf ((cand D d (b / 2)).2.kid (b % 2)).here
        (keep (b * 2 ^ (D.deep + 2 - d)) ((b + 1) * 2 ^ (D.deep + 2 - d)) (cand D d (b / 2)).1),
        (cand D d (b / 2)).2.kid (b % 2)) := fun _ => by
      simp only [cand, lit_at, Nat.shiftRight_eq, Nat.shiftRight_one, Nat.land_eq, Nat.and_one_is_mod,
        Nat.shiftLeft_eq', Nat.shiftLeft_eq, Nat.add_eq, Nat.sub_eq]
      cases (cand D d (b / 2)).2.kid (b % 2) <;> rfl
    rw [step .e, hs]
    have join : ∀ (k : TT) (l : List Tm), ((termsOf k.here l).map (reach D mul R sh y)).sum +
        (k.under.map (reach D mul R sh y)).sum =
        (l.map (reach D mul R sh y)).sum + (k.all.map (reach D mul R sh y)).sum := fun k l => by
      rw [all_eq, termsOf, decTerms_append]
      simp only [termsOf, List.map_append, List.sum_append]; ring
    dsimp only
    rw [join, keep_sum lo hi]
    generalize (cand D d (b / 2)).2 = t at hr
    cases t with
    | e => exact ⟨rfl, rfl⟩
    | n w x z =>
      obtain ⟨_, _, hx, hz⟩ := ranged_n hr
      rw [show D.deep + 3 - d - 1 = D.deep + 2 - d by omega] at hx hz
      simp only [TT.kid, TT.under, List.map_append, List.sum_append, Bool.cond_eq_ite, Nat.beq_eq]
      split_ifs with h2
      · rw [outside hz (by omega), add_zero]
        exact ⟨by rwa [show 2 * (b / 2) = b by omega] at hx, rfl⟩
      · rw [outside hx (by omega), zero_add]
        exact ⟨by rwa [show 2 * (b / 2) + 1 = b by omega] at hz, rfl⟩

theorem hits_sum (hk : D.terms.ranged (D.deep + 3) 0 = true) {R : ℕ} (h0 : R < 2 ^ (D.deep + 3))
    (sh y : ℕ) : ((hits D R).map (gives D mul sh y)).sum = (D.terms.all.map (reach D mul R sh y)).sum := by
  obtain ⟨hr, hs⟩ := cand_sum (mul := mul) hk R sh y D.deep le_rfl (R / 8)
    (by rw [Nat.add_sub_cancel_left]; rfl) h0
  rw [hs, hits, lit_at, hitsGo_sum, Nat.shiftRight_eq, Nat.shiftRight_eq_div_pow]
  rw [Nat.add_sub_cancel_left] at hr
  have : (cand D D.deep (R / 8)).2.under = [] := by
    generalize (cand D D.deep (R / 8)).2 = t at hr
    cases t with
    | e => rfl
    | n w x z =>
      obtain ⟨_, _, hx, hz⟩ := ranged_n hr
      cases x with
      | n => exact absurd (ranged_n hx).1 (by norm_num)
      | e => cases z with
        | n => exact absurd (ranged_n hz).1 (by norm_num)
        | e => rfl
  rw [this]; simp

theorem sorted_perm (l : List Full) : (sorted l).Perm l := by
  refine ((List.mergeSort_perm _ _).map Prod.snd).trans (List.Perm.of_eq ?_)
  rw [List.map_map]; exact List.map_id' l

theorem mats_hits (hm : ∀ p q : Q, mul (pack p) (pack q) = pack (p * q)) (h0 : valAt D 0 = 1)
    (hk : D.terms.ranged (D.deep + 3) 0 = true) {L : Terms} (ha : sorted (fullOf L) = sorted D.full)
    (j : Fin 4) {R r : ℕ} (hR : R < 2 ^ (D.deep + 3)) (hr : r < 32) (y : ℕ) :
    mats L 0 j (32 * R + r) y = ((hits D R).map (gives D mul (16 * (64 * j + r)) y)).sum := by
  have p : (fullOf L).Perm D.full := (sorted_perm _).symm.trans (ha ▸ sorted_perm _)
  rw [mats_full, (p.map _).sum_eq, hits_sum hk hR, Dat.full, List.map_map]
  exact congrArg _ (List.map_congr_left fun t _ => full_reach hm h0 t j.2 hr R y)

end Aggregate.Iop.Fidelity.Kernel
