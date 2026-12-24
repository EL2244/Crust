import Refine.GlazeSamples.Statement.Check4
import Refine.GlazeSamples.Proof.Values.Text
/-! # The witness meets all constraints -/
noncomputable section
namespace Refine.GlazeSamples.Score.Meeting
open Finset Classical
open Glaze (F roundedUp)
open GlazeJoined (adjoined residues low high)
open GlazeLasting.Merged (Leaf)
open Val

theorem down_dot : ∀ (ws : List ℤ) (v : ℤ), ws.getLast? = some 1 → (List.zipWith (· * ·) ws (down ws v)).sum = v
  | [], _, h => by cases h
  | [w], v, h => by obtain rfl : w = 1 := Option.some.inj h; simp [down]
  | w :: x :: rest, v, h => by rw [down, List.zipWith_cons_cons, List.sum_cons, down_dot (x :: rest) _ h]; ring
theorem down_small : ∀ (ws : List ℤ) (v : ℤ), (∀ a ∈ (down ws v).getLast?, 0 ≤ a ∧ a ≤ 3) → ∀ a ∈ down ws v, 0 ≤ a ∧ a ≤ 3
  | [], _, h, a, m => h a (by simpa [down, eq_comm] using m)
  | [_], _, h, a, m => h a (by simpa [down, eq_comm] using m)
  | w :: x :: rest, v, h, a, m => by
    rw [down] at h m
    rcases List.mem_cons.1 m with rfl | m
    · have := List.countP_le_length (p := fun t : ℕ => decide (3 * (x :: rest).sum + t * w < v)) (l := List.range 3); simp only [List.length_range] at this; omega
    · exact down_small _ _ (fun b hb => h b (by rw [List.getLast?_cons, hb]; rfl)) a m
theorem limbs_small {r : Range} {v : ℤ} (h : r.Holds v) : ∀ a ∈ r.limbs v, 0 ≤ a ∧ a ≤ 3 := fun a m =>
  down_small _ _ (fun b hb => by
    rw [Range.Holds, Range.limbs, List.getElem!_eq_getElem?_getD, ← List.head?_eq_getElem?, List.head?_reverse, hb] at h; exact h) a (List.mem_reverse.1 m)
theorem zip_sum (a b : List ℤ) (h : a.length = b.length) : ∑ i ∈ range a.length, a[i]! * b[i]! = (List.zipWith (· * ·) a b).sum := by
  induction a generalizing b with
  | nil => simp
  | cons x a ih => cases b with
    | nil => cases h
    | cons y b => rw [List.length_cons, sum_range_succ', List.zipWith_cons_cons, List.sum_cons, ← ih b (Nat.succ.inj h), add_comm]; rfl
theorem limbs_dot {r : Range} (f : Fine r) (h : r.weights.head? = some 1) (v : ℤ) :
    r.least + ∑ i ∈ range r.weights.length, r.weights[i]! * (r.limbs v)[i]! = v ∨ r.least + ∑ i ∈ range r.weights.length, r.weights[i]! * (r.limbs v)[i]! = v - r.free := by
  rw [zip_sum _ _ (limbs_len f v).symm, ← List.sum_reverse, List.reverse_zipWith (limbs_len f v).symm, Range.limbs, List.reverse_reverse, down_dot _ _ (by rwa [List.getLast?_reverse])]
  split <;> omega
theorem heads {s : ℤ} (h : 2 ^ 28 ≤ s ∧ s < 2 ^ 32) : ∀ r ∈ ranges s, r.weights.head? = some 1 := by
  obtain ⟨n, hn, h1, h2⟩ := slack_cases h
  intro r m
  simp only [ranges, List.mem_cons, List.not_mem_nil, or_false] at m
  rw [withBit_eq _ h1 h2, withBit_eq (n := 1) _ (by norm_num) (by norm_num)] at m
  rcases hn with rfl | rfl <;> rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
theorem flat_get {α} (f : α → List ℤ) : ∀ (l : List α) (k : ℕ) (h : k < l.length) (i : ℕ), i < (f l[k]).length →
    (l.flatMap f)[((l.take k).map (f · |>.length)).sum + i]! = (f l[k])[i]!
  | a :: l, 0, _, i, hi => by simp [List.getElem?_append_left (show i < (f a).length from hi)]
  | a :: l, k + 1, h, i, hi => by
    have := flat_get f l k (by simpa using h) i hi
    simp only [List.getElem!_eq_getElem?_getD] at this ⊢
    rw [List.flatMap_cons, List.take_succ_cons, List.map_cons, List.sum_cons, add_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact this
theorem product_cast (s : Input) (x : List ℤ) (k : ℕ → F) (hx : ∀ t < 128, ((x[t]! : ℤ) : F) = k (257 + t)) (t : ℕ) (ht : t < 256) :
    (((Mldsa.intProduct (adjoined x) s.c)[t] : ℤ) : F) = kc s k t := by
  have adj (i : ℕ) (hi : i < 256) : (((adjoined x)[i]! : ℤ) : F) = adjoint k i := by
    rw [getElem!_pos _ i hi, adjoined, Vector.getElem_ofFn, adjoint]; dsimp only; split_ifs
    · exact hx _ ‹_›
    · simp
    · rw [Int.cast_neg, hx _ (by omega)]
  rw [Glaze.intProduct_get _ _ t ht, kc, Int.cast_sum]
  refine sum_nbij' (fun e => if e ≤ t then t - e else t + 256 - e) (fun e => if e ≤ t then t - e else t + 256 - e) ?_ ?_ ?_ ?_ ?_ <;> intro e he <;> rw [mem_range] at he
  iterate 2 rw [mem_range]; split <;> omega
  iterate 2 split_ifs <;> omega
  unfold Mldsa.shifted
  by_cases q : e ≤ t
  · simp only [q, if_true, if_pos (show t - e ≤ t by omega), show t - (t - e) = e by omega, Int.cast_mul, adj _ (show t - e < 256 by omega), mul_comm]
  · simp only [q, if_false, if_neg (show ¬ t + 256 - e ≤ t by omega), show 256 + t - (t + 256 - e) = e by omega, Int.cast_mul, Int.cast_neg,
      adj _ (show t + 256 - e < 256 by omega), mul_comm, mul_neg]

/-- The sum over the products of bits gives the value of the table. -/
theorem mobius : ∀ j < 32, ∀ t < 32, ∑ u ∈ range 32, (if t &&& u = t ∧ u &&& j = u then (-1 : ℤ) ^ ((List.range 5).countP (u ^^^ t).testBit) else 0) = if t = j then 1 else 0 := by
  decide +kernel
theorem table (T : ℕ → ℤ) (j : ℕ) (hj : j < 32) (m : ℕ → F) (hm : ∀ u < 32, m u = if u &&& j = u then 1 else 0) : ∑ u ∈ range 32, (onBits T u : F) * m u = T j := by
  have : ∑ u ∈ range 32, onBits T u * (if u &&& j = u then 1 else 0) = T j := by
    simp only [onBits, sum_filter, sum_mul]
    rw [sum_comm, sum_congr rfl (g := fun t => (if t = j then 1 else 0) * T t) fun t ht => ?_]
    · simp [hj]
    · rw [← mobius j hj t (mem_range.1 ht), sum_mul]; exact sum_congr rfl fun u _ => by by_cases a : t &&& u = t <;> by_cases b : u &&& j = u <;> simp [a, b]
  rw [← this, Int.cast_sum]; exact sum_congr rfl fun u hu => by rw [hm u (mem_range.1 hu)]; split <;> simp
def bit (j i : ℕ) : ℕ := (j.testBit i).toNat
theorem monomials : ∀ j < 32, ∀ u < 32, let pair (i u : ℕ) := [1, bit j i, bit j (i + 1), bit j i * bit j (i + 1)].getD (u % 4) 0; let one (i : ℕ) := if u.testBit i then bit j i else 1
    pair 0 u * one 2 * one 3 * one 4 = (if u &&& j = u then 1 else 0) ∧ pair 0 u * pair 2 (u / 4) * one 4 = if u &&& j = u then 1 else 0 := by decide +kernel
theorem two_cast {W : ℕ → F} {b p : ℕ} {x y : ℕ} (h0 : W b = x) (h1 : W (b + 1) = y) (hp : W p = W b * W (b + 1)) (u : ℕ) : two W 1 b p u = ([1, x, y, x * y].getD (u % 4) 0 : ℕ) := by
  have : u % 4 < 4 := Nat.mod_lt _ (by decide)
  unfold two; generalize u % 4 = n at this; interval_cases n <;> simp [hp, h0, h1]
theorem one_cast {W : ℕ → F} {b : ℕ} {x : ℕ} (h : W b = x) (i u : ℕ) : one W 1 b i u = ((if u.testBit i then x else 1 : ℕ) : F) := by unfold one; split <;> simp [h]
theorem sq_cast (l : List ℤ) (W : ℕ → F) (a : ℕ) (h : ∀ i < l.length, W (a + i) = (l[i]! : ℤ)) : squares W a l.length = (Glaze.sq l : ℤ) := by
  rw [GlazeJoined.Prover.sq_sum, Int.cast_sum]; exact sum_congr rfl fun i hi => by rw [h i (mem_range.1 hi), Int.cast_pow]

attribute [local irreducible] squares kc turned value onJ onJ' fit Finset.sum in
theorem witnessed : Witnessed := by
  intro s O G κ x r w v y e tk sh1 sh2 lκ la ly he hw
  rw [witness_eq] at hw
  split at hw <;> cases hw
  obtain ⟨⟨⟨j1, j2⟩, -, -⟩, rg, link⟩ : Meets s O κ x r := ‹_›
  have sl := tk.2.2.2.2.2.2.2.2
  set P := (ranges s.row.slack).zip (vals s O κ x r)
  set flat := P.flatMap fun p => p.1.limbs p.2
  have lg : (gs s κ x r).length = 6 := by simp [gs, (roots_facts _ _).1]
  have ll : (leafValues κ x).length = 400 := by simp [leafValues, residues, bits, la, lκ]
  set tail : List F := residues (gs s κ x r) ++ [if firstOf s x = 31 then (1 : F) else 0] ++ [385, 390, 392].map (fun b => (leafValues κ x)[b]! * (leafValues κ x)[b + 1]!) ++
    residues [r, rest s κ % 2]
  have lt : tail.length = 12 := by simp [tail, residues, lg]
  have fr : front s κ x r = leafValues κ x ++ .replicate 60 0 ++ tail := by simp only [front, tail, List.append_assoc]
  have t1 : (front s κ x r ++ residues flat).take 400 = leafValues κ x := by rw [fr, List.append_assoc, List.append_assoc, List.take_left' ll]
  have t2 : (front s κ x r ++ residues flat).drop 460 = tail ++ residues flat := by rw [fr, List.append_assoc, List.drop_left' (by simp [ll, -List.reduceReplicate])]
  rw [t1, t2]
  have ly' : (residues (y ++ [e])).length = 60 := by simp [residues, ly]
  generalize hW : (fun p : ℕ => (leafValues κ x ++ residues (y ++ [e]) ++ (tail ++ residues flat))[p]!) = W
  have w1 (p : ℕ) (h : p < 400) : W p = (leafValues κ x)[p]! := by
    simp only [← hW, List.getElem!_eq_getElem?_getD]; rw [List.append_assoc, List.getElem?_append_left (by omega)]
  have w2 (p : ℕ) (h : p < 60) : W (400 + p) = ((y ++ [e])[p]! : ℤ) := by
    simp only [← hW, List.getElem!_eq_getElem?_getD]
    rw [List.getElem?_append_left (by simp [ll, ly']; omega), List.getElem?_append_right (by omega), ll, Nat.add_sub_cancel_left, residues, List.getElem?_map,
      List.getElem?_eq_getElem (by simp; omega)]; rfl
  have w3 (p : ℕ) (h : p < 12) : W (460 + p) = tail[p]! := by
    simp only [← hW, List.getElem!_eq_getElem?_getD]
    rw [List.getElem?_append_right (by simp [ll, ly']), List.length_append, ll, ly', Nat.add_sub_cancel_left, List.getElem?_append_left (by omega)]
  have w4 (p : ℕ) : W (472 + p) = (flat[p]! : ℤ) := by
    simp only [← hW, List.getElem!_eq_getElem?_getD]
    rw [List.getElem?_append_right (by simp [ll, ly']; omega), List.length_append, ll, ly', List.getElem?_append_right (by omega), lt, show 472 + p - (400 + 60) - 12 = p by omega,
      residues, List.getElem?_map]
    cases flat[p]? <;> simp; rfl
  have res (l : List ℤ) (i : ℕ) (h : i < l.length) : (residues l)[i]? = some ((l[i]! : ℤ) : F) := by simp [residues, h]
  have wa (i : ℕ) (h : i < 257) : W (0 + i) = (x.a[i]! : ℤ) := by
    rw [zero_add, w1 i (by omega), leafValues, List.getElem!_eq_getElem?_getD]; simp only [List.append_assoc]
    rw [List.getElem?_append_left (by simp [residues]; omega), res _ _ (by omega)]; rfl
  have wk (i : ℕ) (h : i < 128) : W (257 + i) = (κ[i]! : ℤ) := by
    rw [w1 _ (by omega), leafValues, List.getElem!_eq_getElem?_getD]; simp only [List.append_assoc]
    rw [List.getElem?_append_right (by simp [residues]; omega), List.getElem?_append_left (by simp [residues]; omega), show 257 + i - (residues x.a).length = i by simp [residues, la],
      res _ _ (by omega)]; rfl
  have wr (i : ℕ) : (leafValues κ x)[385 + i]! = (bits x.j.1 ++ bits x.j.2 ++ [x.e] ++ List.ofFn x.mu)[i]! := by
    simp only [leafValues, List.getElem!_eq_getElem?_getD, List.append_assoc]
    rw [← List.append_assoc, List.getElem?_append_right (by simp [residues]; omega), show 385 + i - (residues x.a ++ residues κ).length = i by simp [residues, la, lκ]]
  have b1 (i : ℕ) (h : i < 5) : W (385 + i) = bit x.j.1 i := by rw [w1 _ (by omega), wr]; interval_cases i <;> rfl
  have b2 (i : ℕ) (h : i < 5) : W (390 + i) = bit x.j.2 i := by rw [w1 _ (by omega), show 390 + i = 385 + (5 + i) by omega, wr]; interval_cases i <;> rfl
  have we : W 395 = x.e := by rw [w1 _ (by omega), show 395 = 385 + 10 from rfl, wr]; rfl
  have wm (i : Fin 4) : W (396 + i) = x.mu i := by rw [w1 _ (by omega), show 396 + i.val = 385 + (11 + i.val) by omega, wr]; fin_cases i <;> rfl
  have wg (i : ℕ) (h : i < 6) : W (460 + i) = ((gs s κ x r)[i]! : ℤ) := by
    rw [w3 i (by omega), List.getElem!_eq_getElem?_getD]; simp only [tail, List.append_assoc]
    rw [List.getElem?_append_left (by simp [residues]; omega), res _ _ (by omega)]; rfl
  have wt (i : ℕ) (h : i < 6) : W (466 + i) = ([if firstOf s x = 31 then (1 : F) else 0, W 385 * W 386, W 390 * W 391, W 392 * W 393, (r : F), ((rest s κ % 2 : ℤ) : F)])[i]! := by
    rw [show 466 + i = 460 + (6 + i) by omega, w3 _ (by omega), w1 385 (by omega), w1 386 (by omega), w1 390 (by omega), w1 391 (by omega), w1 392 (by omega), w1 393 (by omega)]
    simp only [tail, List.getElem!_eq_getElem?_getD, List.append_assoc]
    rw [List.getElem?_append_right (by simp [residues]; omega), show 6 + i - (residues (gs s κ x r)).length = i by simp [residues, lg]]; rfl
  have wtop : W 466 = if firstOf s x = 31 then 1 else 0 := wt 0 (by decide)
  have p0 : W 467 = W 385 * W 386 := wt 1 (by decide); have p1 : W 468 = W 390 * W 391 := wt 2 (by decide); have p2 : W 469 = W 392 * W 393 := wt 3 (by decide)
  have wrad : W 470 = r := wt 4 (by decide); have wbeta : W 471 = (rest s κ % 2 : ℤ) := wt 5 (by decide)
  have val (k : ℕ) (h : k < (ranges s.row.slack).length) : value s W 1 k = ((vals s O κ x r)[k]! : ℤ) ∨ value s W 1 k = ((vals s O κ x r)[k]! - (ranges s.row.slack)[k].free : ℤ) := by
    have lV : k < (vals s O κ x r).length := by rw [ranges_len] at h; simpa only [vals, List.length_cons, List.length_nil] using h
    have lP : k < P.length := by simp only [P, List.length_zip]; omega
    have fk := fine sl _ (List.getElem_mem h)
    have eP : P[k] = ((ranges s.row.slack)[k]'h, (vals s O κ x r)[k]!) := by rw [getElem!_pos _ k lV]; simp only [P, List.getElem_zip]
    have off : ((P.take k).map fun p => (p.1.limbs p.2).length).sum + 472 = first s.row.slack k := by
      rw [first, add_comm, List.map_congr_left (g := fun p => p.1.weights.length) fun p hp => limbs_len (fine sl _ (List.of_mem_zip (List.mem_of_mem_take hp)).1) _]
      congr 2; rw [List.map_take, List.map_take]; rfl
    have : value s W 1 k = ((((ranges s.row.slack)[k]'h).least + ∑ i ∈ range ((ranges s.row.slack)[k]'h).weights.length,
        ((ranges s.row.slack)[k]'h).weights[i]! * (((ranges s.row.slack)[k]'h).limbs (vals s O κ x r)[k]!)[i]! : ℤ) : F) := by
      rw [value, List.getElem?_eq_getElem h, Option.getD_some, mul_one, Int.cast_add, Int.cast_sum]
      congr 1; refine sum_congr rfl fun i hi => ?_
      have := flat_get (fun p : Range × ℤ => p.1.limbs p.2) P k lP i (by rw [eP]; dsimp only; rw [limbs_len fk]; exact mem_range.1 hi)
      rw [← off, add_comm _ 472, add_assoc, w4, this, eP, Int.cast_mul]
    rw [this]; exact (limbs_dot fk (heads sl _ (List.getElem_mem _)) _).imp (congrArg _) (congrArg _)
  have plain (k : ℕ) (h : k < (ranges s.row.slack).length) (z : (ranges s.row.slack)[k].free = 0) : value s W 1 k = ((vals s O κ x r)[k]! : ℤ) := (val k h).elim id fun t => by rw [t, z, sub_zero]
  have fits (k : ℕ) (h : k < (ranges s.row.slack).length) (t : F) (e : t = ((vals s O κ x r)[k]! : ℤ) - value s W 1 k) : fit s 1 k t = 0 := by
    rw [fit, List.getElem?_eq_getElem h, Option.getD_some, e]
    rcases val k h with q | q <;> rw [q] <;> push_cast <;> ring
  have onj (T) : onJ s W 1 T = T (firstOf s x) := by
    unfold onJ; refine table _ _ j1 _ fun u hu => ?_
    rw [two_cast (b := 385) (b1 0 (by decide)) (b1 1 (by decide)) p0, one_cast (b := 387) (b1 2 (by decide)), one_cast (b := 388) (b1 3 (by decide)),
      one_cast (b := 389) (b1 4 (by decide))]
    have := (monomials _ j1 u hu).1; exact_mod_cast congrArg (Nat.cast (R := F)) this
  have onj' (T) : onJ' s W 1 T = T (31 + (x.j.2 + s.shifts.2) % 32) := by
    unfold onJ'; refine table _ _ j2 _ fun u hu => ?_
    rw [two_cast (b := 390) (b2 0 (by decide)) (b2 1 (by decide)) p1, two_cast (b := 392) (b2 2 (by decide)) (b2 3 (by decide)) p2, one_cast (b := 394) (b2 4 (by decide))]
    have := (monomials _ j2 u hu).2; exact_mod_cast congrArg (Nat.cast (R := F)) this
  have lk : (kcT s κ).length = 256 := by simp [kcT]
  have kcs (t : ℕ) (h : t < 256) : kc s W t = ((kcT s κ)[t]! : ℤ) := by
    rw [← product_cast s κ W (fun t ht => (wk t ht).symm) t h, getElem!_pos _ t (by omega)]; simp only [kcT, Vector.getElem_toList]
  have v0 := plain 0 (by simp [ranges_len]) rfl; have v2 := plain 2 (by simp [ranges_len]) rfl; have v3 := plain 3 (by simp [ranges_len]) rfl; have v4 := plain 4 (by simp [ranges_len]) rfl; have v5 := plain 5 (by simp [ranges_len]) rfl
  have v6 := plain 6 (by simp [ranges_len]) rfl; have v7 := plain 7 (by simp [ranges_len]) rfl; have v8 := plain 8 (by simp [ranges_len]) rfl; have v9 := plain 9 (by simp [ranges_len]) rfl
  simp only [vals, List.getElem!_cons_zero, List.getElem!_cons_succ] at v0 v2 v3 v4 v5 v6 v7 v8 v9
  have pad : value s W 1 4 + value s W 1 5 + W 471 = ((room s κ).sqrt : ℤ) := by rw [v4, v5, wbeta]; push_cast; ring
  have cut (M : List ℤ) : ∑ t ∈ range 256, kc s W t * turned W M t + (value s W 1 4 + value s W 1 5 + W 471) * turned W M 256 = (form M (kcT s κ ++ [(room s κ).sqrt]) x.a : ℤ) := by
    have tn (t) : turned W M t = (∑ i ∈ range 257, M[257 * t + i]! * x.a[i]! : ℤ) := by
      rw [turned, Int.cast_sum]; exact sum_congr rfl fun i hi => by rw [Int.cast_mul, ← wa i (mem_range.1 hi), zero_add]
    rw [form, sum_range_succ _ 256, Int.cast_add, Int.cast_sum, pad, tn, Int.cast_mul]
    refine congrArg₂ (· + ·) ?_ ?_
    · exact sum_congr rfl fun t ht => by rw [kcs t (mem_range.1 ht), tn, Int.cast_mul]; simp [List.getElem?_append_left (lk ▸ mem_range.1 ht)]
    · simp [← lk]
  have sa : squares W 0 257 = (Glaze.sq x.a : ℤ) := la ▸ sq_cast x.a W 0 fun i hi => wa i (la ▸ hi)
  have sk : squares W 257 128 = (Glaze.sq κ : ℤ) := lκ ▸ sq_cast κ W 257 fun i hi => wk i (lκ ▸ hi)
  obtain ⟨r1, r2, -⟩ := roots_facts 2 (leftA x); obtain ⟨r3, r4, -⟩ := roots_facts 3 (leftK s κ); obtain ⟨r5, r6, -⟩ := roots_facts 1 (leftR s x r)
  have g1 : squares W 460 2 = (Glaze.sq (roots 2 (leftA x)).1 : ℤ) := r1 ▸ sq_cast _ W 460 fun i hi => by
    rw [wg i (by omega)]; simp [gs, List.getElem?_append_left hi]
  have g2 : squares W 462 3 = (Glaze.sq (roots 3 (leftK s κ)).1 : ℤ) := r3 ▸ sq_cast _ W 462 fun i hi => by
    rw [show 462 + i = 460 + (2 + i) by omega, wg _ (by omega), gs]; simp only [List.getElem!_eq_getElem?_getD]
    rw [List.getElem?_append_left (by rw [List.length_append]; omega), List.getElem?_append_right (by omega), r1, Nat.add_sub_cancel_left]
  have g3 : W 465 ^ 2 = (Glaze.sq (roots 1 (leftR s x r)).1 : ℤ) := by rw [wg 5 (by decide)]; simp [gs, roots, Glaze.sq]
  have ends (E : List ℕ) : (((if firstOf s x = 31 then 0 else E[firstOf s x]! : ℤ) : ℤ) : F) + W 466 * ((E[31 + (x.j.2 + s.shifts.2) % 32]! : ℤ) : F) = ((E[shellOf s x]! : ℤ) : F) := by
    rw [wtop, shellOf]; split <;> simp
  intro c hc
  simp only [constraints, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false, List.mem_ofFn, List.mem_range'_1, List.mem_range] at hc
  clear t1 t2 fr hW
  rcases hc with (((((⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) | rfl) | ⟨p, hp, rfl⟩) | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨i, rfl⟩) | ⟨j, hj, rfl⟩
  · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hp.1
    have : 0 ≤ flat[q]! ∧ flat[q]! ≤ 3 := by
      by_cases h : q < flat.length
      · obtain ⟨a, ha, m⟩ := List.mem_flatMap.1 (List.getElem_mem h); rw [getElem!_pos flat q h]; exact limbs_small (rg a ha) _ m
      · rw [getElem!_neg flat q h]; decide
    rw [w4]; obtain ⟨a, b⟩ := this; interval_cases flat[q]! <;> simp
  · have two (n : ℕ) (h : n ≤ 1) : (n : F) * (n - 1) * 1 ^ 2 = 0 := by interval_cases n <;> simp
    rcases hp with hp | rfl
    · by_cases h : p < 390
      · rw [show p = 385 + (p - 385) by omega, b1 _ (by omega)]; exact two _ (Bool.toNat_le _)
      · rw [show p = 390 + (p - 390) by omega, b2 _ (by omega)]; exact two _ (Bool.toNat_le _)
    · rw [wbeta]; rcases Int.emod_two_eq_zero_or_one (rest s κ) with h | h <;> simp [h]
  · rw [w2 59 (by decide)]; rcases he with rfl | rfl <;> simp [← ly]
  · rcases hp with rfl | rfl | rfl <;> simp [p0, p1, p2]
  · rw [onj, wtop]; split <;> simp
  · have := ends low; rw [onj, onj', v2, wrad]; push_cast at *; linear_combination -this
  · have := ends high; have q := congrArg (Int.cast (R := F)) r6; rw [onj, onj', v3, wrad, g3]; unfold leftR at *; push_cast at *; linear_combination this - q
  · have q := congrArg (Int.cast (R := F)) r2; rw [sa, g1, v0]; unfold leftA at *; push_cast at *; linear_combination q
  · refine fits 1 (by simp [ranges_len]) _ ?_
    have q := congrArg (Int.cast (R := F)) r4; rw [sk, g2, wk 0 (by decide)]; simp only [vals, List.getElem!_cons_zero, List.getElem!_cons_succ]
    unfold leftK at *; generalize s.row.b ^ 2 / s.row.tau = t at *; push_cast at *; linear_combination -q
  · have q : ∑ t ∈ range 256, kc s W t ^ 2 = (Glaze.sq (kcT s κ) : ℤ) := by
      rw [GlazeJoined.Prover.sq_sum, lk, Int.cast_sum]; exact sum_congr rfl fun t ht => by rw [kcs t (mem_range.1 ht), Int.cast_pow]
    have d := congrArg (Int.cast (R := F)) (show 2 * (rest s κ / 2) + rest s κ % 2 = s.row.b ^ 2 - Glaze.sq (kcT s κ) - (room s κ).sqrt ^ 2 from Int.mul_ediv_add_emod ..)
    rw [q, pad, v4, wbeta]; generalize rest s κ / 2 = a, rest s κ % 2 = b at *; push_cast at *; linear_combination d
  · rw [cut, v6, v7]; unfold f1; push_cast; ring
  · rw [cut, v8, v9, v7]; unfold both; push_cast; ring
  · refine fits 10 (by simp [ranges_len]) _ ?_
    simp only [vals, List.getElem!_cons_zero, List.getElem!_cons_succ]
    rw [v6, v8, wrad, we, slackT, ZMod.coe_valMinAbs, inK]; push_cast; simp only [Algebra.algebraMap_self, RingHom.id_apply]; ring
  · rw [wm, we, inK, inK]; simp only [Algebra.algebraMap_self, RingHom.id_apply]; linear_combination link i
  · have xs (i : ℕ) (h : i < 391) : W (if i < 385 then i else i + 75) = ((x.a ++ κ ++ gs s κ x r)[i]! : ℤ) := by
      simp only [List.getElem!_eq_getElem?_getD]
      split
      · rw [List.getElem?_append_left (by simp; omega)]
        by_cases q : i < 257
        · rw [List.getElem?_append_left (by omega), ← List.getElem!_eq_getElem?_getD, ← wa i q, zero_add]
        · rw [List.getElem?_append_right (by omega), ← List.getElem!_eq_getElem?_getD, ← wk _ (by omega)]; exact congrArg W (by omega)
      · rw [List.getElem?_append_right (by simp; omega), ← List.getElem!_eq_getElem?_getD, ← wg _ (by simp; omega)]; exact congrArg W (by simp; omega)
    rw [w2 j (by omega), w2 59 (by decide), sum_congr rfl fun i hi => by rw [xs i (mem_range.1 hi)], getElem!_pos (List.map _ _) j (by simpa using hj), List.getElem_map, List.getElem_range,
      times, getElem!_pos (List.map _ _) j (by simpa using hj), List.getElem_map, List.getElem_range]
    simp [List.getElem?_append_left (ly ▸ hj), ← ly]
theorem bounded : Bounded := by
  intro s O κ x r w v ⟨_, _, _, _, b0, b1, tau, _, sl⟩ hw
  rw [witness_eq] at hw
  split at hw <;> cases hw
  obtain ⟨-, h, -⟩ : Meets s O κ x r := ‹_›
  have a := holds_least (fine sl _ (List.getElem_mem (n := 0) (by simp [ranges_len]))) (h (_, (roots 2 (leftA x)).2) (by simp [ranges, vals]))
  have k := holds_least (fine sl _ (List.getElem_mem (n := 1) (by simp [ranges_len]))) (h (_, (roots 3 (leftK s κ)).2) (by simp [ranges, vals]))
  have l := holds_least (fine sl _ (List.getElem_mem (n := 2) (by simp [ranges_len]))) (h (_, r - low[shellOf s x]!) (by simp [ranges, vals]))
  have u := holds_least (fine sl _ (List.getElem_mem (n := 3) (by simp [ranges_len]))) (h (_, (roots 1 (leftR s x r)).2) (by simp [ranges, vals]))
  have a1 := (roots_facts 2 (leftA x)).2.1; have k1 := (roots_facts 3 (leftK s κ)).2.1; have q1 := (roots_facts 1 (leftR s x r)).2.1
  have t : ∀ i < 63, high[i]! ≤ low[i]! + 5478 := by unfold low high glaze.tables.LOW glaze.tables.HIGH; decide +kernel
  have t := t _ (shell_lt s x)
  have z : κ[0]! ^ 2 ≤ Glaze.sq κ := by
    cases κ with
    | nil => simp [Glaze.sq]
    | cons y l => have := List.sum_nonneg (l := l.map (· ^ 2)) fun v m => by obtain ⟨w, -, rfl⟩ := List.mem_map.1 m; positivity
                  simpa [Glaze.sq] using this
  have bb : s.row.b ^ 2 ≤ 45200 ^ 2 := by nlinarith
  change 0 ≤ _ at a k l u
  simp only [gs, sq_append]
  have ta : s.row.b ^ 2 / s.row.tau ≤ 45200 ^ 2 / 49 := by rcases tau with e | e <;> rw [e] <;> omega
  have e1 : leftA x = 4101 ^ 2 - Glaze.sq x.a := by unfold leftA; rfl
  have e2 : leftK s κ = s.row.b ^ 2 / s.row.tau - (2 * Glaze.sq κ - κ[0]! ^ 2) := rfl
  have e3 : leftR s x r = high[shellOf s x]! - r := rfl
  omega

end Refine.GlazeSamples.Score.Meeting
