import Refine.Yedoma.Proof.Lines.Folds
import ExactSeeds.Proof.LinesNonce
/-! # One ripple for leaders -/
namespace Refine.Yedoma
open _root_.ExactSeeds.Lines _root_.ExactSeeds.Proof
variable {σ W S α β : Type} {G : Gates σ W S} {V : Reading σ W S} {u u' : V.World} {n : ℕ} {t : List W}

theorem sum_listed (l : List α) (d : α) (F : α → ℕ) : (l.map F).sum = ∑ i ∈ Finset.range l.length, F (l.getD i d) := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    rw [List.map_append, List.sum_append, ih, List.length_append, List.length_singleton, Finset.sum_range_succ]
    congr 1
    · exact Finset.sum_congr rfl fun i hi => by rw [List.getD_append _ _ _ _ (Finset.mem_range.1 hi)]
    · simp [List.getD_eq_getElem?_getD]
theorem carried_congr {s s' : ℕ → ℕ × ℕ} {width top i} (h : ∀ j < i, s j = s' j) : carried s width top i = carried s' width top i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [carried, ih fun j hj => h j (by omega), h i (by omega)]
/-- The vectors and the ones of a column. -/
def columnShape (x : List (Member W)) : ℕ × ℕ := ((Gates.live x).length, Gates.ones x)
theorem shape_append (x y : List (Member W)) : columnShape (x ++ y) = columnShape x + columnShape y := by simp [columnShape, Gates.live, Gates.ones]
theorem shape_live {x : List (Member W)} (h : ∀ a ∈ x, IsVector a) : columnShape x = (x.length, 0) := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    obtain ⟨w, rfl⟩ := h a (by simp)
    rw [← List.singleton_append, shape_append, ih fun b m => h b (by simp [m])]
    simp [columnShape, Gates.live, Gates.ones, add_comm]
theorem column_getD (all : List (Word W)) {a b j : ℕ} (h : j < b - a) : (columns all a b).getD j [] = all.filterMap (·.digits[a + j]?) := by
  rw [columns, List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map, List.getElem_range', one_mul]
theorem shape_column {words : List (List W)} {top j : ℕ} (h : ∀ x ∈ words, j < x.length) :
    columnShape ((words.map fun x => (⟨x.map .Is, top⟩ : Word W)).filterMap (·.digits[j]?)) = (words.length, 0) := by
  induction words with
  | nil => rfl
  | cons x words ih =>
    have := h x (by simp)
    rw [List.map_cons, List.filterMap_cons_some (b := .Is x[j]) (by simp [this]), ← List.singleton_append, shape_append,
      ih fun y m => h y (by simp [m])]
    simp [columnShape, Gates.live, Gates.ones, add_comm]
theorem weight_join (x y : List (Member W)) (l : ℕ) : V.weight (x ++ y) l = V.weight x l + V.weight y l := by simp [Reading.weight]
/-- Column j of the second addition. -/
theorem rest_getD {all : List (Word W)} {cut j : ℕ} {upper others more : List (Member W)} (hc : 13 < cut) (hc' : cut ≤ 21)
    (hu : 21 - cut ≤ upper.length) (hj : j < 21) :
    (((columns all 0 cut ++ (upper.take (21 - cut)).map ([·])).modify 0 (· ++ others)).modify 13 (· ++ more)).getD j [] =
      (if j < cut then all.filterMap (·.digits[j]?) else [upper[j - cut]!]) ++ (if j = 0 then others else []) ++ if j = 13 then more else [] := by
  have len : (columns all 0 cut).length = cut := by simp [columns]
  have e : (columns all 0 cut ++ (upper.take (21 - cut)).map ([·]))[j]? =
      some (if j < cut then all.filterMap (·.digits[j]?) else [upper[j - cut]!]) := by
    split
    · next c => rw [List.getElem?_append_left (by omega)]; simp [columns, c]
    · rw [List.getElem?_append_right (by omega), len]
      simp [show j - cut < 21 - cut by omega, show j - cut < upper.length by omega]
  rw [List.getD_eq_getElem?_getD, List.getElem?_modify, List.getElem?_modify, e]
  by_cases a : j = 0
  · subst a; simp
  · by_cases b : j = 13
    · subst b; simp
    · simp [a, b, Ne.symm a, Ne.symm b]
def restShape (f cut j : ℕ) : ℕ × ℕ := (if j < cut then (f + 1, 0) else (1, 0)) + (if j = 0 then (f, 0) else 0) + if j = 13 then (f, 1) else 0
theorem ripple_facts {f : ℕ} (h1 : 1 ≤ f) (h3 : f ≤ 3) : let cut := if f < 3 then 18 else 17
    carried (fun _ => (f + 1, 0)) (23 - cut) .Spilled (23 - cut) = (f, 0) ∧ (f + 1) * (2 ^ cut + 8191) + 8192 + f ≤ 2 ^ 20 ∧
    (restShape f cut 20).1 + (carried (restShape f cut) 21 .Whole 20).1 + (carried (restShape f cut) 21 .Whole 21).2 % 2 ≤ 2 := by
  interval_cases f <;> decide +kernel

theorem ripple_sum {f cut : ℕ} (h1 : 17 ≤ cut) (h2 : cut ≤ 18) (x : ℕ → ℕ) (R : ℕ) (a b : ℕ → ℕ) :
    (∑ j ∈ Finset.range 21, ((if j < cut then ∑ w ∈ Finset.range (f + 1), (bit (x w) j).val else (bit R (j - cut)).val) +
      (if j = 0 then ∑ j ∈ Finset.range f, a j else 0) + if j = 13 then ∑ j ∈ Finset.range f, b j + 1 else 0) * 2 ^ j) % 2 ^ 21 =
    (∑ w ∈ Finset.range (f + 1), x w % 2 ^ cut + 2 ^ cut * R + ∑ j ∈ Finset.range f, (2 ^ 13 * b j + a j) + 2 ^ 13) % 2 ^ 21 := by
  have e1 : ∑ j ∈ Finset.range 21, (if j < cut then ∑ w ∈ Finset.range (f + 1), (bit (x w) j).val else (bit R (j - cut)).val) * 2 ^ j =
      ∑ w ∈ Finset.range (f + 1), x w % 2 ^ cut + 2 ^ cut * (R % 2 ^ (21 - cut)) := by
    rw [show 21 = cut + (21 - cut) by omega, Finset.sum_range_add, Nat.add_sub_cancel_left, ← num_bit, num, Finset.mul_sum]
    congr 1
    · rw [Finset.sum_congr rfl fun j hj => by rw [if_pos (Finset.mem_range.1 hj), Finset.sum_mul], Finset.sum_comm]
      exact Finset.sum_congr rfl fun w _ => num_bit cut (x w)
    · exact Finset.sum_congr rfl fun j _ => by rw [if_neg (by omega), Nat.add_sub_cancel_left]; ring
  simp only [add_mul, Finset.sum_add_distrib]
  rw [e1]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_range, ← Finset.mul_sum]
  rw [if_pos (by omega), if_pos (by omega)]
  generalize ∑ w ∈ Finset.range (f + 1), x w % 2 ^ cut = A
  generalize ∑ j ∈ Finset.range f, a j = B
  generalize ∑ j ∈ Finset.range f, b j = D
  interval_cases cut <;> omega

theorem Units.ripple' (C : Units G V n) {f words} (h : V.Words u (.leaders f) n 23 words) :
    V.Gives 8100 u (G.ripple f (words.map fun x => ⟨x.map .Is, 2 ^ 23 - 1⟩)) fun r u' =>
      r.1.length = 21 ∧ V.Fits u' n r.1 ∧ r.2.length = 3 ∧ V.Fits u' n r.2 ∧ V.Each u' n fun l => ∃ x y : ℕ → Bit,
        (∀ i < 3, V.digitsAt r.2 l i = x (20 + i)) ∧ (∀ i < 21, V.digitsAt r.1 l i = y i) ∧
          NonceFits (8192 + f) (∑ w ∈ Finset.range (f + 1), V.entered 23 words w l : ℕ) (topDigits x (y 20)) y := by
  have hf : 1 ≤ f ∧ f ≤ 3 := by have := known_cases h.1; simp at this; omega
  have hl : words.length = f + 1 := h.2.2.1
  obtain ⟨f1, f2, f3⟩ := ripple_facts hf.1 hf.2
  unfold Gates.ripple
  dsimp only at *
  generalize hc : (if f < 3 then 18 else 17) = cut at *
  have hc : 17 ≤ cut ∧ cut ≤ 18 := by split at hc <;> omega
  generalize ha : (words.map fun x => (⟨x.map .Is, 2 ^ 23 - 1⟩ : Word W)) = all
  have al : all.length = f + 1 := by simp [← ha, hl]
  have fit : ∀ x ∈ all, V.Fits u n x.digits := fun x m => by
    subst ha; obtain ⟨y, m', rfl⟩ := List.mem_map.1 m; exact (h.2.2.2 y m').fits
  have sh {j} (hj : j < 23) : columnShape (all.filterMap (·.digits[j]?)) = (f + 1, 0) := by
    rw [← ha, shape_column fun x m => (h.2.2.2 x m).1 ▸ hj, hl]
  have s1 (j) (hj : j < 23 - cut) : shapeOf (columns all cut 23) j = (f + 1, 0) := by
    show columnShape _ = _
    rw [column_getD _ hj, sh (by omega)]
  refine C.bind (Proof.add_units C u _ (23 - cut) .Spilled 4 (by omega)
    (fun x m => ⟨(columns_fit fit _ _ x m).2.trans (by omega), (columns_fit fit _ _ x m).1⟩) nofun) (by omega) ?_
  rintro ⟨upper, spilled⟩ u₁ l₁ ⟨ul, uf, sf, live, ⟨up, e1, e2, e3⟩, v₁⟩
  rw [carried_congr s1, f1] at e1 e3
  dsimp only at e1 e3 ul uf sf live v₁ ⊢
  rw [Nat.zero_div, List.replicate_zero, List.append_nil] at e3
  subst e3
  refine C.needs ⟨ul, e1, f2⟩ (C.bind (C.mapM (k := 1) (fun i a u => V.Val u n a (fun l => 1 + V.digitsAt spilled l i) ∧ IsVector a)
    (fun _ _ _ _ _ l h => ⟨l.val h.1, h.2⟩) fun i hi u' l => ?_) (by omega) fun others u₂ l₂ ho => ?_)
  · refine (Proof.no_holds C ((l.fits sf).one (List.getElem_mem hi))).imp fun a _ _ h => ⟨⟨h.1, ?_⟩, h.2.2 (e2 _ (List.getElem_mem hi))⟩
    simpa [Reading.digitsAt, hi] using h.2.1
  have col {j} (hj : j < 21) := rest_getD (all := all) (cut := cut) (upper := upper) (others := others) (more := spilled ++ [.One])
    (by omega) (by omega) (by omega) hj
  simp only [List.append_assoc]
  have rl : (((columns all 0 cut ++ (upper.take (21 - cut)).map ([·])).modify 0 (· ++ others)).modify 13 (· ++ (spilled ++ [.One]))).length = 21 := by
    simp [columns]; omega
  generalize List.modify _ 13 _ = rest at col rl
  have ol : ∀ a ∈ others, IsVector a := fun a m => by obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m; exact (ho.2 i hi).2
  have s2 (j) (hj : j < 21) : shapeOf rest j = restShape f cut j := by
    show columnShape _ = _
    rw [col hj, shape_append, shape_append, restShape]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · split
      · exact sh (by omega)
      · exact shape_live fun a m => List.mem_singleton.1 m ▸ live _ (by omega) (by rw [s1 _ (by omega)]; omega)
    · split
      · rw [shape_live ol, ho.1, e1]
      · rfl
    · split
      · rw [shape_append, shape_live e2, e1]; rfl
      · rfl
  have of : V.Fits u₂ n others := fun w m => by
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem m; exact Reading.fits_is.1 (e ▸ (ho.2 i hi).1.1)
  refine C.bind (Proof.add_units C u₂ rest 21 .Whole 8 (by omega) (fun x m => ?_) fun _ _ => ?_) (by omega) fun r u₃ l₃ hr =>
    C.pure ⟨hr.1, hr.2.1, by simp; omega, (l₃.fits (l₂.fits uf)).sub fun a => List.mem_of_mem_drop, fun a l hl' => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem m
    have c := (columns_fit fit j (j + 1) (all.filterMap (·.digits[j]?)) (by simp [columns]))
    rw [← List.getD_eq_getElem _ [] hj, col (by omega)]
    refine ⟨?_, Reading.fits_append.2 ⟨Reading.fits_append.2 ⟨?_, ?_⟩, ?_⟩⟩
    · have := c.2
      have := ho.1
      split_ifs <;> simp <;> omega
    · split; exacts [l₂.fits (l₁.fits c.1), (l₂.fits uf).get _]
    · split; exacts [of, Reading.fits_nil]
    · split; exacts [Reading.fits_append.2 ⟨l₂.fits sf, Reading.fits_one⟩, Reading.fits_nil]
  · rw [s2 _ (by omega), carried_congr (i := 21 - 1) fun j hj => s2 j (by omega), carried_congr (i := 21) s2]; exact f3
  have a₂ := l₃.agrees a
  have a₁ := l₂.agrees a₂
  have dig (w : ℕ) (hw : w < f + 1) : V.digitsAt (all.getD w ⟨[], 0⟩).digits l = bit (V.entered 23 words w l) := by
    have := (h.word (i := w) (by omega)).1.2 (l₁.agrees a₁) l hl'
    rwa [← ha, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map]
  have small (w : ℕ) : V.entered 23 words w l < 2 ^ 23 := num_lt _ _
  have p1 : 2 ^ 23 = 2 ^ cut * 2 ^ (23 - cut) := by rw [← pow_add]; congr 1; omega
  have v := (v₁ a₁ l hl').2 rfl
  have vs : ∑ w ∈ Finset.range (f + 1), (num (23 - cut) fun i => V.digitsAt (all.getD w ⟨[], 0⟩).digits l (cut + i)) =
      ∑ w ∈ Finset.range (f + 1), V.entered 23 words w l / 2 ^ cut := Finset.sum_congr rfl fun w hw => by
    rw [dig w (Finset.mem_range.1 hw), show (fun i => bit _ (cut + i)) = _ from funext fun i => (bit_div _ cut i).symm, num_bit,
      Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (p1 ▸ small w))]
  rw [total_columns, sum_listed _ ⟨[], 0⟩, al, vs, Reading.weight, sum_listed _ .Zero, e1] at v
  have hR : V.number upper l < 2 ^ (23 - cut) := by rw [Reading.number_eq, ul]; exact num_lt _ _
  have one := (oneRipple f cut (V.number upper l) (fun d => V.entered 23 words d l) (fun j => V.digitsAt spilled l j) (by omega) hR
    (by rw [Fin.sum_univ_eq_sum_range (fun d => V.entered 23 words d l / 2 ^ cut), Fin.sum_univ_eq_sum_range
      (fun j => (V.digitsAt spilled l j).val)]; exact v.symm) (le_of_eq_of_le (by ring) f2)).2
  rw [Fin.sum_univ_eq_sum_range (fun d => V.entered 23 words d l)] at one
  refine ⟨_, _, fun i hi => ?_, fun i hi => ?_, one⟩
  · rw [show 20 + i = cut + (20 - cut + i) by omega, ← bit_div, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _), ← Reading.digits_eq]
    simp [Reading.digitsAt, List.getD_eq_getElem?_getD]
  · rw [Reading.digits_eq, (hr.2.2.2.2.2 a l hl').1, ← bit_mod_of_lt (_ + 2 ^ 13) hi]
    refine congrFun (congrArg bit ?_) i
    rw [total_eq (g := fun j => (if j < cut then ∑ w ∈ Finset.range (f + 1), (bit (V.entered 23 words w l) j).val else
      (bit (V.number upper l) (j - cut)).val) + (if j = 0 then ∑ j ∈ Finset.range f, (1 + V.digitsAt spilled l j).val else 0) +
        if j = 13 then ∑ j ∈ Finset.range f, (V.digitsAt spilled l j).val + 1 else 0) fun j hj => ?_]
    · rw [Fin.sum_univ_eq_sum_range (fun d => V.entered 23 words d l % 2 ^ cut), Fin.sum_univ_eq_sum_range
        (fun j => 2 ^ 13 * (V.digitsAt spilled l j).val + (1 + V.digitsAt spilled l j).val)]
      exact ripple_sum hc.1 hc.2 _ _ _ _
    · rw [col hj, weight_join, weight_join]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
      · split
        · rw [weight_column, sum_listed _ ⟨[], 0⟩, al]
          exact Finset.sum_congr rfl fun w hw => by rw [dig w (Finset.mem_range.1 hw)]
        · rw [← Reading.digits_eq]; simp [Reading.weight, Reading.digitsAt, List.getD_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, default]
      · split
        · rw [Reading.weight, sum_listed _ .Zero, ho.1, e1]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj : j < others.length := by have := ho.1; simp at hj; omega
          rw [List.getD_eq_getElem _ _ hj, (ho.2 j hj).1.2 a₂ l hl']
        · rfl
      · split
        · rw [weight_join, Reading.weight, sum_listed _ .Zero, e1]; rfl
        · rfl
end Refine.Yedoma
