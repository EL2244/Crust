import Refine.NunatakCores.Proof.Circuit.Values.Carry
/-! # The chain of additions on values -/
noncomputable section
namespace Refine.NunatakCores.Proof.Values
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Classical
variable {C B P : Type}

theorem summed_append (v : B → Bit) (a b : List (List B)) : summed v (a ++ b) = summed v a + 2 ^ a.length * summed v b := by
  simp [summed, Nat.ofDigits_append]
theorem summed_zip (v : B → Bit) : ∀ a b : List (List B), a.length = b.length → summed v (List.zipWith (· ++ ·) a b) = summed v a + summed v b
  | [], [], _ => rfl
  | x :: a, y :: b, h => by
    rw [List.zipWith_cons_cons, summed_cons, summed_cons, summed_cons, pop_append, summed_zip v a b (by simpa using h)]; ring
theorem weight_append {α : Type} (a b : List (List α)) : weight (a ++ b) = weight a + weight b := by simp [weight]
theorem weight_zip {α : Type} : ∀ a b : List (List α), a.length = b.length → weight (List.zipWith (· ++ ·) a b) = weight a + weight b
  | [], [], _ => rfl
  | x :: a, y :: b, h => by
    have := weight_zip a b (by simpa using h)
    simp only [weight, List.zipWith_cons_cons, List.map_cons, List.sum_cons, List.length_append] at *; omega
theorem le_weight {α : Type} {l : List (List α)} {a : List α} (h : a ∈ l) : a.length ≤ weight l :=
  List.single_le_sum (by simp) _ (List.mem_map_of_mem h)
theorem weight_eq {α : Type} {k : ℕ} : ∀ l : List (List α), (∀ a ∈ l, a.length = k) → weight l = l.length * k
  | [], _ => by simp [weight]
  | a :: l, h => by
    have := weight_eq l fun b hb => h b (by simp [hb])
    simp only [weight, List.map_cons, List.sum_cons, List.length_cons, h a (by simp)] at *; rw [this]; ring
theorem dig_sum {α : Type} (g : α → ℕ → ℕ) (n : ℕ) : ∀ l : List α, dig (fun i => (l.map (g · i)).sum) n = (l.map fun t => dig (g t) n).sum
  | [] => by induction n with
    | zero => rfl
    | succ n ih => simpa [dig_succ] using ih
  | a :: l => by simp only [List.map_cons, List.sum_cons, dig_add, dig_sum g n l]

/-- Lists of numbers that agree modulo m. -/
def Cong (m : ℤ) (x y : List ℤ) : Prop := x.length = y.length ∧ ∀ i : ℕ, x[i]! ≡ y[i]! [ZMOD m]
theorem Cong.snoc {m x y a b} (h : Cong m x y) (e : a ≡ b [ZMOD m]) : Cong m (x ++ [a]) (y ++ [b]) := by
  refine ⟨by simp [h.1], fun i => ?_⟩
  have := h.2 i
  rcases lt_trichotomy i x.length with c | c | c
  · simpa [List.getElem?_append_left c, List.getElem?_append_left (h.1 ▸ c)] using this
  · have c' := c.trans h.1
    subst c; simpa [List.getElem?_append_right c'.ge, ← c'] using e
  · have c' : y.length < i := h.1 ▸ c
    rw [getElem!_neg _ _ (by simp; omega), getElem!_neg _ _ (by simp; omega)]
theorem Cong.addUp {m x y} (h : Cong m x y) : ∀ a, addUp x a ≡ addUp y a [ZMOD m]
  | [] => .refl _
  | t :: a => by
    have := h.addUp a
    simp only [NunatakCores.addUp, List.map_cons, List.sum_cons] at *
    refine .add ?_ this
    split
    exacts [(h.2 _).neg.sub_right _, h.2 _]

theorem pop_of {v : B → Bit} {f : ℤ → ℕ} {Q : ℤ → Prop} {terms : List ℤ} {l : List B}
    (h : List.Forall₂ (fun t b => (v b).val = f t ∧ Q t) terms l) : pop v l = (terms.map f).sum ∧ ∀ t ∈ terms, Q t := by
  induction h with
  | nil => simp [pop]
  | cons h _ ih => simp only [pop, List.map_cons, List.sum_cons] at *; exact ⟨by rw [h.1, ih.1], by simpa [h.2] using ih.2⟩

variable {G : circuit.Gates C B P} {Good : C → Prop} {v : B → Bit} {u : P → Bit} (L : Lawful G Good v u)
include L

theorem columns_ok {words : List (List B)} {terms : List ℤ} {cols c c'} (e : Gate.columns G words terms c = ok (cols, c')) (g : Good c') :
    Good c ∧ ∀ n, (∀ w ∈ words, w.length = n) → cols.length = n ∧ weight cols = n * terms.length ∧
      (summed v cols : ℤ) ≡ addUp (words.map (numeral v ·)) terms [ZMOD 2 ^ n] := by
  unfold Gate.columns at e
  obtain ⟨w0, c1, e1, k⟩ := run_bind_ok e
  obtain ⟨h0, rfl⟩ := item_ok e1
  let f (t : ℤ) (i : ℕ) : ℕ := (if t < 0 then 1 + bitAt v words[t.natAbs]! i else bitAt v words[t.natAbs]! i).val
  obtain ⟨g0, all⟩ := mapM_ok Good (fun i (l : List B) => l.length = terms.length ∧ pop v l = (terms.map (f · i)).sum ∧
    ∀ t ∈ terms, t.natAbs < words.length) _ (fun i _ c l c' e g => by
      obtain ⟨g0, all⟩ := mapM_ok Good (fun t b => (v b).val = f t i ∧ t.natAbs < words.length) _ (fun t _ c b c' e g => by
        obtain ⟨w, c1, e1, k⟩ := run_bind_ok e
        obtain ⟨d, c2, e2, k'⟩ := run_bind_ok k
        obtain ⟨hw, rfl⟩ := item_ok e1
        obtain ⟨hd, rfl⟩ := item_ok e2
        obtain ⟨lw, rfl⟩ := List.getElem?_eq_some_iff.1 hw
        split at k'
        · rename_i ht
          obtain ⟨a, b⟩ := L.not _ _ _ _ k' g
          exact ⟨a, by simp [f, ht, b, lw, bitAt, hd], lw⟩
        · rename_i ht
          obtain ⟨rfl, rfl⟩ := pure_ok k'
          exact ⟨g, by simp [f, ht, lw, bitAt, hd], lw⟩) _ _ _ e g
      exact ⟨g0, all.length_eq.symm, pop_of all⟩) _ _ _ k g
  refine ⟨g0, fun n hn => ?_⟩
  obtain rfl := hn w0 (List.mem_of_getElem? h0)
  have len : cols.length = w0.length := by simpa using all.length_eq.symm
  have each := List.forall₂_iff_get.1 all
  refine ⟨len, len ▸ weight_eq cols fun a ha => ?_, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    exact (each.2 i (by simp; omega) hi).1
  rcases Nat.eq_zero_or_pos w0.length with z | z
  · rw [z]; exact Int.modEq_one
  have names := (each.2 0 (by simpa using z) (by omega)).2.2
  have : summed v cols = (terms.map fun t => dig (f t) w0.length).sum := by
    rw [← dig_sum]; unfold summed dig; congr 1
    apply List.ext_getElem (by simp [len])
    intro i h1 h2
    simpa [pop] using (each.2 i (by simpa using h2) (by simpa using h1)).2.1
  rw [this]
  clear this all each k e
  induction terms with
  | nil => rfl
  | cons t terms ih =>
    have lt := names t (by simp)
    have ih := ih fun t ht => names t (by simp [ht])
    simp only [addUp, List.map_cons, List.sum_cons, Nat.cast_add] at *
    refine .add ?_ ih
    have l : words[t.natAbs].length = w0.length := hn _ (List.getElem_mem lt)
    have x := numeral_dig v words[t.natAbs]
    have y := dig_not (bitAt v words[t.natAbs]) w0.length
    rw [l] at x
    simp only [f, getElem!_pos words t.natAbs lt, getElem!_pos (words.map _) t.natAbs (by simpa using lt), List.getElem_map, x]
    split
    · refine (Int.modEq_iff_dvd.2 ⟨-1, ?_⟩)
      have := congrArg (Nat.cast : ℕ → ℤ) y
      push_cast at this; linarith
    · rfl

theorem lines_ok {a : Adds} {words : List (List B)} {more : List (List (List B))} {out n c c'}
    (ha : weight a.inner + weight a.lines < 2 ^ 16) (hn : n < 2 ^ 8) (hw : ∀ w ∈ words, w.length = n)
    (hm : ∀ m ∈ more, m.length ≤ n ∧ weight m < 2 ^ 16) (e : Gate.lines G a words more c = ok (out, c')) (g : Good c') :
    Good c ∧ out.length = a.lines.length ∧ ∀ r < out.length, out[r]!.length = n ∧
      (numeral v out[r]! : ℤ) = (a.out (words.map (numeral v ·)) r + 2 ^ (n - more[r]!.length) * summed v more[r]!) % 2 ^ n := by
  unfold Gate.lines at e
  obtain ⟨all, c1, e1, k⟩ := run_bind_ok e
  have small {t : List ℤ} (h : t.length < 2 ^ 16) : n * t.length < 2 ^ 24 := by
    calc n * t.length ≤ 2 ^ 8 * t.length := Nat.mul_le_mul_right _ hn.le
      _ < _ := by omega
  obtain ⟨g1, second⟩ := mapM_ok Good (fun (x : List ℤ × ℕ) (o : List B) => (∀ w ∈ all, w.length = n) → o.length = n ∧
    (numeral v o : ℤ) = (addUp (all.map (numeral v ·)) x.1 + 2 ^ (n - more[x.2]!.length) * summed v more[x.2]!) % 2 ^ n) _
    (fun x hx c o c' e g => by
      obtain ⟨cols, c1, e1, k⟩ := run_bind_ok e
      obtain ⟨m, c2, e2, k'⟩ := run_bind_ok k
      obtain ⟨h2, rfl⟩ := item_ok e2
      obtain ⟨g1, b1, b2⟩ := add_ok L k' g
      obtain ⟨g0, d⟩ := columns_ok L e1 g1
      refine ⟨g0, fun hall => ?_⟩
      obtain ⟨d1, d2, d3⟩ := d n hall
      obtain ⟨lm, rfl⟩ := List.getElem?_eq_some_iff.1 h2
      obtain ⟨m1, m2⟩ := hm _ (List.getElem_mem lm)
      have t1 := small ((le_weight (List.fst_mem_of_mem_zipIdx hx)).trans_lt (by omega))
      have l1 : (cols.drop (cols.length - more[x.2].length)).length = more[x.2].length := by simp; omega
      have l2 : (cols.take (cols.length - more[x.2].length)).length = n - more[x.2].length := by simp; omega
      have l3 : (cols.take (cols.length - more[x.2].length) ++
          List.zipWith (· ++ ·) (cols.drop (cols.length - more[x.2].length)) more[x.2]).length = n := by simp; omega
      have s := summed_append v (cols.take (cols.length - more[x.2].length)) (cols.drop (cols.length - more[x.2].length))
      have w := weight_append (cols.take (cols.length - more[x.2].length)) (cols.drop (cols.length - more[x.2].length))
      rw [List.take_append_drop] at s w
      rw [b2 (by rw [weight_append, weight_zip _ _ l1]; omega), l3, summed_append, summed_zip v _ _ l1, mul_add, ← add_assoc, ← s, l2,
        getElem!_pos more _ lm]
      refine ⟨b1.trans l3, ?_⟩
      push_cast
      exact d3.add_right _) _ _ _ k g
  obtain ⟨g0, first⟩ := foldlM_ok Good (fun (pre : List (List ℤ)) (x : List (List B)) => (∀ w ∈ x, w.length = n) ∧
    Cong (2 ^ n) (x.map (numeral v ·)) (pre.foldl (fun w a => w ++ [addUp w a]) (words.map (numeral v ·)))) _
    (fun pre t post x c x' c' el e g => by
      obtain ⟨cols, c1, e1, k⟩ := run_bind_ok e
      obtain ⟨o, c2, e2, k'⟩ := run_bind_ok k
      obtain ⟨rfl, rfl⟩ := pure_ok k'
      obtain ⟨g1, b1, b2⟩ := add_ok L e2 g
      obtain ⟨g0, d⟩ := columns_ok L e1 g1
      refine ⟨g0, fun ⟨h1, h2⟩ => ?_⟩
      obtain ⟨d1, d2, d3⟩ := d n h1
      have t1 := small ((le_weight (l := a.inner) (a := t) (by simp [el])).trans_lt (by omega))
      refine ⟨fun w hw => (List.mem_append.1 hw).elim (h1 w) fun h => by rw [List.mem_singleton.1 h, b1, d1], ?_⟩
      rw [List.foldl_append, List.map_append]
      refine h2.snoc ?_
      beta_reduce
      rw [b2 (by omega), d1]
      push_cast
      exact (Int.mod_modEq ..).trans (d3.trans (h2.addUp t))) e1 g1
  obtain ⟨f1, f2⟩ := first ⟨hw, rfl, fun _ => .refl _⟩
  have len : out.length = a.lines.length := by simpa using second.length_eq.symm
  refine ⟨g0, len, fun r hr => ?_⟩
  obtain ⟨x, y⟩ := (List.forall₂_iff_get.1 second).2 r (by simp; omega) hr f1
  simp only [List.get_eq_getElem, List.getElem_zipIdx, zero_add] at x y
  rw [getElem!_pos out r hr]
  refine ⟨x, y.trans ?_⟩
  rw [Adds.out, getElem!_pos a.lines r (len ▸ hr)]
  exact (f2.addUp _).add_right _

end Refine.NunatakCores.Proof.Values
