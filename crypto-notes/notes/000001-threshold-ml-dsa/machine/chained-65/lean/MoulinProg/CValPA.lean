import MoulinProg.CValBase
/-! The check of a packed batch in the terms of rows. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Packed.Example (trueFold)
noncomputable section
def segP (T : Index.Task) : List (Nat × Nat) :=
  [(2 * T.R, 1), (T.b, 9), (T.b, 4), (T.b + 356 * T.G, 1), (T.b, 10), (T.b + 346 * T.G, 1), (64 * T.G, 8), (766 * T.G, 1), (28 * T.G, 64), (82 * T.G, 1),
    (2 * T.G, 0), (246 * T.G, 2)]
/-- The first row at place i: the products, then the pair of the linear terms and the c pairs of the mixed relations. -/
def rowP (R : Par) (i : Place) (cs : List Common) (a : Nat → FP) : RowD :=
  let L := R.lay cs; let T := R.task
  { n := 2 * T.R + 25 * T.b + 4346 * T.G, nt := T.c + 1, w0 := 0, m := T.M2
    ι := fun t => (segRows (segP T) 0).getD t 0
    u := fun t => ((prods1 L a).getD t (0, 0)).1
    v := fun t => ((prods1 L a).getD t (0, 0)).2
    tx := fun r => if r = 0 then lsum (List.range T.nrel) fun k => L.γ ^ (k + 1) * XP.emb (evA a (L.relOf k).2)
      else -L.γ ^ (T.n4 + 1) * lsum (List.range (11 * T.K)) fun u => L.γ ^ (T.c * u) * XP.emb (evA a (Packed.Layout.mxA T (T.c * u + (r - 1))))
    ty := fun r => if r = 0 then 1 else (L.P.log (Par.upE a) (Par.upE a)).ups L.γ L.ς (r - 1) (XP.emb (ptP i)) }
def rowQ (R : Par) (cs : List Common) (b : Nat → FP) : RowD :=
  let L := R.lay cs; let T := R.task
  { n := 7128 * T.K, nt := 0, w0 := T.nrel, m := 242
    ι := fun t => (segRows [(648 * T.K, 11)] 0).getD t 0
    u := fun t => ((prods2 L b).getD t (0, 0)).1
    v := fun t => ((prods2 L b).getD t (0, 0)).2
    tx := fun _ => 0, ty := fun _ => 0 }
end
theorem c_task_eq {R : Par} (h : R.Ok) (k : R.pk) :
    R.task.m = R.places.length ∧ R.task.f = R.f ∧ R.task.κ = R.kap ∧ R.task.k = R.K / 4 ∧ R.task.w = R.S.length := by
  have := (h.K_ok k.1).1
  have p := h.P_ok k
  unfold Par.task
  rw [dif_pos ⟨h.f_pos, p.1, p.2.1, h.S_len, by omega⟩]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem c_sorted128 : ∀ (l : List Place) (b : Nat), l.Pairwise (· < ·) → (∀ i ∈ l, b ≤ i.val ∧ i.val < 128) → l.length ≤ 128 - b
  | [], _, _, _ => Nat.zero_le _
  | a :: l, b, hp, hb => by
    have p := List.pairwise_cons.1 hp
    have := c_sorted128 l (a.val + 1) p.2 fun i hi => ⟨p.1 i hi, (hb i (List.mem_cons_of_mem _ hi)).2⟩
    have := hb a List.mem_cons_self
    simp only [List.length_cons]; omega
theorem c_m_le {R : Par} (h : R.Ok) (k : R.pk) : R.task.m ≤ 128 := by
  rw [(c_task_eq h k).1]
  exact c_sorted128 _ 0 (h.P_ok k).2.2.1 fun i hi => ⟨Nat.zero_le _, (List.mem_append.1 hi).elim (h.S_old i) ((h.P_ok k).2.2.2 i)⟩
theorem rep_get {β : Type} (l : List β) (p d : Nat) (z : β) : (l ++ List.replicate p z).getD d z = l.getD d z := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
  split
  · rfl
  · rw [List.getElem?_eq_none (l := l) (by omega), List.getElem?_replicate]; split <;> rfl
theorem app_get {β : Type} (l l' : List β) (d : Nat) (z : β) : (l ++ l').getD d z = if d < l.length then l.getD d z else l'.getD (d - l.length) z := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
  split <;> rfl
theorem far_get {β : Type} {l : List β} {d : Nat} (h : l.length ≤ d) (z : β) : l.getD d z = z := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; rfl
/-- A list of groups of 11, filled after each 22 groups to m entries. -/
theorem pad_get {β : Type} (H : Nat → List β) (z : β) {m : Nat} (hm : 242 ≤ m) (hH : ∀ t, (H t).length = 11) (n : Nat) :
    ((List.range n).flatMap fun t => H t ++ List.replicate (if t % 22 = 21 then m - 242 else 0) z).length = m * (n / 22) + 11 * (n % 22) ∧
    ((List.range n).flatMap H).length = 11 * n ∧ ∀ j e, e < m →
      ((List.range n).flatMap fun t => H t ++ List.replicate (if t % 22 = 21 then m - 242 else 0) z).getD (m * j + e) z =
        if e < 242 then ((List.range n).flatMap H).getD (242 * j + e) z else z := by
  induction n with
  | zero => exact ⟨rfl, rfl, fun j e _ => by simp⟩
  | succ n ih =>
    obtain ⟨l1, l2, ih⟩ := ih
    have h := hH n
    simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    generalize (List.range n).flatMap (fun t => H t ++ List.replicate (if t % 22 = 21 then m - 242 else 0) z) = A at l1 ih ⊢
    generalize (List.range n).flatMap H = B at l2 ih ⊢
    refine ⟨?_, by rw [List.length_append]; omega, fun j e he => ?_⟩
    · rw [List.length_append, List.length_append, List.length_replicate, l1, h]
      split
      · rw [show (n + 1) / 22 = n / 22 + 1 by omega, Nat.mul_succ]; omega
      · rw [show (n + 1) / 22 = n / 22 by omega]; omega
    · rw [app_get, rep_get, app_get, ih j e he]
      rcases Nat.lt_trichotomy j (n / 22) with c | c | c
      · have := Nat.mul_le_mul_left m (show j + 1 ≤ n / 22 from c)
        rw [Nat.mul_succ] at this
        rw [if_pos (by omega)]
        split
        · rw [if_pos (by omega)]
        · rfl
      · rw [← c] at l1
        by_cases c1 : e < 11 * (n % 22)
        · rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega)]
        · rw [if_neg (by omega)]
          split
          · rw [if_neg (by omega)]; congr 1; omega
          · exact far_get (by omega) z
      · have := Nat.mul_le_mul_left m (show n / 22 + 1 ≤ j from c)
        rw [Nat.mul_succ] at this
        rw [if_neg (by omega), far_get (by omega)]
        split
        · rw [if_neg (by omega), far_get (by omega)]
        · rfl
theorem range_split {α : Type} (n m : Nat) (f : Nat → α) : (List.range (n + m)).map f = (List.range n).map f ++ (List.range m).map fun x => f (n + x) := by
  rw [List.range_add, List.map_append, List.map_map]; rfl
theorem range_const {n c : Nat} {f : Nat → Nat} (h : ∀ x, x < n → f x = c) : (List.range n).map f = List.replicate n c := by
  rw [List.map_congr_left fun x hx => h x (List.mem_range.1 hx), List.map_const', List.length_range]
theorem segP_length (T : Index.Task) : (segRows (segP T) 0).length = 2 * T.R + 25 * T.b + 4346 * T.G := by
  rw [segRows_length, segP]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
theorem c_lsum_range_add {F : Type} [Lean.Grind.CommRing F] (n m : Nat) (f : Nat → F) :
    lsum (List.range (n + m)) f = lsum (List.range n) f + lsum (List.range m) fun x => f (n + x) := by
  rw [List.range_add, lsum_append, lsum_map]
section
open Packed Packed.Lay Packed.Real Index Index.Task
theorem c_nums (T : Index.Task) : T.n4 = 2 * T.R + 3 * T.b + 356 * T.G ∧ Packed.Layout.nA T = 2 * T.R + 4 * T.b + 515 * T.G ∧
    Packed.Layout.nB T = 2 * T.R + 5 * T.b + 1642 * T.G ∧ T.nrel = 2 * T.R + 5 * T.b + 1890 * T.G := by
  obtain ⟨n1, n2, n3, -⟩ := Packed.Layout.nums T
  have z4 : T.zr 4 = 3 * T.b + 356 * T.G := rfl
  have pm : PM T = 3 * T.b + 1642 * T.G := rfl
  have nA : Packed.Layout.nA T = T.n4 + T.b + 159 * T.G := rfl
  omega
variable {T : Index.Task} (L : Packed.Layout FP EP Place T)
theorem len_plain (sp : RelSpec FP) (ex) : (Packed.Layout.plain T sp ex).1.length = np sp := by
  simp [Packed.Layout.plain, Packed.Layout.prodsOf, np]
theorem rel_1 {k : Nat} (h1 : 2 * T.R ≤ k) (h2 : k < 2 * T.R + 3 * T.b + 356 * T.G) : L.relOf k = L.masked (k - 2 * T.R) := by
  obtain ⟨n1, n2, n3, -⟩ := c_nums T
  rw [Packed.Layout.relOf, if_neg (by omega), if_pos (by omega)]
theorem rel_2 {k : Nat} (h1 : 2 * T.R + 3 * T.b + 356 * T.G ≤ k) (h2 : k < 2 * T.R + 4 * T.b + 356 * T.G) : L.relOf k = Packed.Layout.plain T (L.mxd (k - T.n4)) [] := by
  obtain ⟨n1, n2, n3, -⟩ := c_nums T
  rw [Packed.Layout.relOf, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
theorem rel_3 {k : Nat} (h1 : 2 * T.R + 4 * T.b + 356 * T.G ≤ k) (h2 : k < 2 * T.R + 4 * T.b + 515 * T.G) : L.relOf k = L.masked (k - 2 * T.R - T.b) := by
  obtain ⟨n1, n2, n3, -⟩ := c_nums T
  rw [Packed.Layout.relOf, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
theorem rel_4 {k : Nat} (h1 : 2 * T.R + 4 * T.b + 515 * T.G ≤ k) (h2 : k < 2 * T.R + 5 * T.b + 515 * T.G) : L.relOf k = Packed.Layout.plain T (L.non (k - Packed.Layout.nA T)) [] := by
  obtain ⟨n1, n2, n3, -⟩ := c_nums T
  rw [Packed.Layout.relOf, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
theorem rel_5 {k : Nat} (h1 : 2 * T.R + 5 * T.b + 515 * T.G ≤ k) (h2 : k < 2 * T.R + 5 * T.b + 1642 * T.G) : L.relOf k = L.masked (k - 2 * T.R - 2 * T.b) := by
  obtain ⟨n1, n2, n3, -⟩ := c_nums T
  rw [Packed.Layout.relOf, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
theorem rel_6 {k : Nat} (h1 : 2 * T.R + 5 * T.b + 1642 * T.G ≤ k) : L.relOf k = Packed.Layout.plain T (L.fin (k - Packed.Layout.nB T)) [] := by
  obtain ⟨n1, n2, n3, -⟩ := c_nums T
  rw [Packed.Layout.relOf, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
variable (e1 : L.msk = fun i => at' T (rm T i) (jOf T i))
include e1
theorem len_masked (n : Nat) {i : Nat} (hi : i < PM T) (h : rm T i = n) :
    (L.masked i).1.length = npAt T n (T.R + i - T.st n + if n = 5 ∨ n = 6 then T.b else 0) := by
  rw [Packed.Layout.masked, len_plain, e1, np_at (rm_range i).1 (jOf_ok hi).1, jOf, h]
theorem len_m4 {i : Nat} (h2 : i < 3 * T.b + 356 * T.G) : (L.masked i).1.length = if i < T.b then 9 else if i < 2 * T.b then 4 else 1 := by
  obtain ⟨s4, s5, s6, s7, s8, s9, s10, -⟩ := T.st_vals
  rw [len_masked L e1 4 (by unfold PM; omega) (by rw [rm, if_pos (by omega)]), if_neg (show ¬ (4 = 5 ∨ 4 = 6) by decide)]
  rw [npAt, if_pos rfl, show T.R + i - T.st 4 + 0 = i by omega]
theorem len_m5 {i : Nat} (h1 : 3 * T.b + 356 * T.G ≤ i) (h2 : i < 3 * T.b + 515 * T.G) : (L.masked i).1.length = 1 := by
  obtain ⟨s4, s5, s6, s7, s8, s9, s10, -⟩ := T.st_vals
  rw [len_masked L e1 5 (by unfold PM; omega) (by rw [rm, if_neg (by omega), if_pos (by omega)]), if_pos (show 5 = 5 ∨ 5 = 6 by decide)]
  rw [npAt, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
theorem len_m6 {i : Nat} (h1 : 3 * T.b + 515 * T.G ≤ i) (h2 : i < 3 * T.b + 702 * T.G) : (L.masked i).1.length = 1 := by
  obtain ⟨s4, s5, s6, s7, s8, s9, s10, -⟩ := T.st_vals
  rw [len_masked L e1 6 (by unfold PM; omega) (by rw [rm, if_neg (by omega), if_neg (by omega), if_pos (by omega)]), if_pos (show 6 = 5 ∨ 6 = 6 by decide)]
  rw [npAt, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
theorem len_m7 {i : Nat} (h1 : 3 * T.b + 702 * T.G ≤ i) (h2 : i < 3 * T.b + 1532 * T.G) : (L.masked i).1.length = if i < 3 * T.b + 766 * T.G then 8 else 1 := by
  obtain ⟨s4, s5, s6, s7, s8, s9, s10, -⟩ := T.st_vals
  rw [len_masked L e1 7 (by unfold PM; omega) (by rw [rm, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]), if_neg (show ¬ (7 = 5 ∨ 7 = 6) by decide)]
  by_cases c : i < 3 * T.b + 766 * T.G
  · rw [if_pos c, npAt, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  · rw [if_neg c, npAt, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
theorem len_m8 {i : Nat} (h1 : 3 * T.b + 1532 * T.G ≤ i) (h2 : i < 3 * T.b + 1598 * T.G) : (L.masked i).1.length = if i < 3 * T.b + 1560 * T.G then 64 else 1 := by
  obtain ⟨s4, s5, s6, s7, s8, s9, s10, -⟩ := T.st_vals
  rw [len_masked L e1 8 (by unfold PM; omega) (by rw [rm, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]), if_neg (show ¬ (8 = 5 ∨ 8 = 6) by decide)]
  by_cases c : i < 3 * T.b + 1560 * T.G
  · rw [if_pos c, npAt, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  · rw [if_neg c, npAt, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
theorem len_m9 {i : Nat} (h1 : 3 * T.b + 1598 * T.G ≤ i) (h2 : i < 3 * T.b + 1628 * T.G) : (L.masked i).1.length = 1 := by
  obtain ⟨s4, s5, s6, s7, s8, s9, s10, -⟩ := T.st_vals
  rw [len_masked L e1 9 (by unfold PM; omega) (by rw [rm, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]), if_neg (show ¬ (9 = 5 ∨ 9 = 6) by decide)]
  rw [npAt, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
theorem len_m10 {i : Nat} (h1 : 3 * T.b + 1628 * T.G ≤ i) (h2 : i < 3 * T.b + 1642 * T.G) : (L.masked i).1.length = 1 := by
  obtain ⟨s4, s5, s6, s7, s8, s9, s10, -⟩ := T.st_vals
  rw [len_masked L e1 10 (by unfold PM; omega) (by rw [rm, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]), if_neg (show ¬ (10 = 5 ∨ 10 = 6) by decide)]
  rw [npAt, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
theorem shape_of (e2 : L.mxd = at' T 5) (e3 : L.non = at' T 6) (e4 : L.fin = at' T 11) :
    (List.range T.nrel).map (fun k => (L.relOf k).1.length) = (segP T).flatMap fun x : Nat × Nat => List.replicate x.1 x.2 := by
  obtain ⟨n1, n2, n3, n4⟩ := c_nums T
  have c5 : T.cnt 5 = T.b + 159 * T.G := rfl
  have c6 : T.cnt 6 = T.b + 187 * T.G := rfl
  have c11 : T.cnt 11 = 248 * T.G := rfl
  rw [show T.nrel = 2 * T.R + T.b + T.b + (T.b + 356 * T.G) + T.b + (T.b + 346 * T.G) + 64 * T.G + 766 * T.G + 28 * T.G +
      82 * T.G + 2 * T.G + 246 * T.G by omega, range_split, range_split, range_split, range_split, range_split, range_split, range_split, range_split, range_split, range_split, range_split,
    range_const (c := 1) fun x hx => by unfold Packed.Layout.relOf; rw [if_pos hx]; split <;> rfl,
    range_const (c := 9) fun x hx => by rw [rel_1 L (by omega) (by omega), len_m4 L e1 (by omega), if_pos (by omega)],
    range_const (c := 4) fun x hx => by rw [rel_1 L (by omega) (by omega), len_m4 L e1 (by omega), if_neg (by omega), if_pos (by omega)],
    range_const (c := 1) fun x hx => by rw [rel_1 L (by omega) (by omega), len_m4 L e1 (by omega), if_neg (by omega), if_neg (by omega)],
    range_const (c := 10) fun x hx => by rw [rel_2 L (by omega) (by omega), len_plain, e2, np_at (by omega) (by omega), npAt, if_neg (by omega), if_pos (by omega)],
    range_const (c := 1) fun x hx => by
      by_cases c1 : x < 159 * T.G
      · rw [rel_3 L (by omega) (by omega), len_m5 L e1 (by omega) (by omega)]
      by_cases c2 : x < 159 * T.G + T.b
      · rw [rel_4 L (by omega) (by omega), len_plain, e3, np_at (by omega) (by omega), npAt, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      · rw [rel_5 L (by omega) (by omega), len_m6 L e1 (by omega) (by omega)],
    range_const (c := 8) fun x hx => by rw [rel_5 L (by omega) (by omega), len_m7 L e1 (by omega) (by omega), if_pos (by omega)],
    range_const (c := 1) fun x hx => by rw [rel_5 L (by omega) (by omega), len_m7 L e1 (by omega) (by omega), if_neg (by omega)],
    range_const (c := 64) fun x hx => by rw [rel_5 L (by omega) (by omega), len_m8 L e1 (by omega) (by omega), if_pos (by omega)],
    range_const (c := 1) fun x hx => by
      by_cases c1 : x < 38 * T.G
      · rw [rel_5 L (by omega) (by omega), len_m8 L e1 (by omega) (by omega), if_neg (by omega)]
      by_cases c2 : x < 68 * T.G
      · rw [rel_5 L (by omega) (by omega), len_m9 L e1 (by omega) (by omega)]
      · rw [rel_5 L (by omega) (by omega), len_m10 L e1 (by omega) (by omega)],
    range_const (c := 0) fun x hx => by rw [rel_6 L (by omega), len_plain, e4, np_at (by omega) (by omega), npAt, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl, if_pos (by omega)],
    range_const (c := 2) fun x hx => by rw [rel_6 L (by omega), len_plain, e4, np_at (by omega) (by omega), npAt, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl, if_neg (by omega)]]
  simp only [segP, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
end
theorem ups_congr (L L' : Packed.Log EP) (h1 : L.sl = L'.sl) (h2 : L.κ = L'.κ) (h3 : L.lg = L'.lg) (h4 : L.c0 = L'.c0) (h5 : L.c = L'.c)
    (γ ς : EP) (r : Nat) : L.ups γ ς r = L'.ups γ ς r := by
  unfold Packed.Log.ups Packed.Log.upsEnt
  rw [h1, h2, h3, h4, h5]
theorem c_app {α : Type} {a a' b b' : List α} (h : a = a') (h' : b = b') : a ++ b = a' ++ b' := h ▸ h' ▸ rfl
section
variable {T : Index.Task} (L : Packed.Layout FP EP Place T) (hX : L.Xe = XP) (a b : Nat → FP) (x : EP)
include hX
theorem em_gen (φ : Packed.Aff FP) : (L.em φ).fn (Par.upE a) x = XP.emb (evA a φ) := by
  rw [evA, Packed.Aff.fn, Packed.Aff.fn, XP.hom.add, XP.hom.lsum, Packed.Layout.em, hX, lsum_map]
  exact congrArg (· + _) (lsum_congr fun p _ => (XP.hom.mul _ _).symm)
theorem elt_gen (o : Nat) : (L.elt fun k => o + k).fn (Par.upE a) x = eltAt XP a o := by
  rw [Packed.Aff.fn, Packed.Layout.elt, hX, lsum_map, Lean.Grind.Semiring.add_zero]
  exact lsum_congr fun p _ => Lean.Grind.CommSemiring.mul_comm _ _
theorem iel_gen (e : Nat) : (L.elt (Packed.Layout.iel T e)).fn (Par.upE a) x = eltAt XP a (Packed.Lay.oE T + 8 * e) := by
  rw [show Packed.Layout.iel T e = fun k => Packed.Lay.oE T + 8 * e + k from funext fun k => (Nat.add_assoc ..).symm]; exact elt_gen L hX a x _
theorem first_map (γ ς : EP) : ((L.P.log (Par.upE a) (Par.upE b)).first γ ς).map (Packed.ev x) =
    (numbered (fun k => (L.relOf k).1) T.nrel).map (fun p => (γ ^ p.1 * XP.emb (evA a p.2.1), XP.emb (evA a p.2.2))) ++
    (lsum (List.range T.nrel) (fun k => γ ^ (k + 1) * XP.emb (evA a (L.relOf k).2)), 1) :: (List.range T.c).map fun r =>
      (-γ ^ (T.n4 + 1) * lsum (List.range (11 * T.K)) fun u => γ ^ (T.c * u) * XP.emb (evA a (Packed.Layout.mxA T (T.c * u + r))),
        (L.P.log (Par.upE a) (Par.upE a)).ups γ ς r x) := by
  have pr : ∀ k, (L.P.log (Par.upE a) (Par.upE b)).prods k = (L.relOf k).1.map fun p => ((L.em p.1).fn (Par.upE a), (L.em p.2).fn (Par.upE a)) :=
    fun k => List.map_map
  have mx : ∀ p, p < T.b → (L.P.log (Par.upE a) (Par.upE b)).mixed p x = XP.emb (evA a (Packed.Layout.mxA T p)) := fun p hp => by
    show (if p < T.b then L.em (Packed.Layout.mxA T p) else Packed.Layout.zr0).fn _ _ = _
    rw [if_pos hp]; exact em_gen L hX a x _
  rw [numbered_map, Packed.Log.first, List.append_assoc, List.map_append, List.map_flatMap, List.singleton_append, List.map_cons, List.map_map]
  refine c_app (flatMap_congr' fun k _ => ?_) ?_
  · rw [pr, List.map_map, List.map_map]
    exact List.map_congr_left fun p _ => Prod.ext (congrArg (γ ^ (k + 1) * ·) (em_gen L hX a x p.1)) (em_gen L hX a x p.2)
  · refine List.cons_eq_cons.2 ⟨Prod.ext (lsum_congr fun k _ => congrArg (γ ^ (k + 1) * ·) (em_gen L hX a x (L.relOf k).2)) rfl, ?_⟩
    refine List.map_congr_left fun r hr => Prod.ext (congrArg (-γ ^ (T.n4 + 1) * ·) (lsum_congr fun u hu => congrArg (γ ^ (T.c * u) * ·) ?_))
      (congrFun (ups_congr (L.P.log (Par.upE a) (Par.upE b)) (L.P.log (Par.upE a) (Par.upE a)) rfl rfl rfl rfl rfl γ ς r) x)
    exact mx _ (T.b_eqc ▸ Index.divmod_lt (List.mem_range.1 hr) (List.mem_range.1 hu))
theorem second_map (γ : EP) : ((L.P.log (Par.upE a) (Par.upE b)).second γ).map (Packed.ev x) =
    (numbered L.uprods (648 * T.K)).map fun p => (γ ^ (T.nrel + p.1) * XP.emb (evA b p.2.1), XP.emb (evA b p.2.2)) := by
  have pr : ∀ k, (L.P.log (Par.upE a) (Par.upE b)).prods' k = (L.uprods k).map fun p => ((L.em p.1).fn (Par.upE b), (L.em p.2).fn (Par.upE b)) :=
    fun k => List.map_map
  rw [numbered_map, Packed.Log.second, List.map_flatMap]
  refine flatMap_congr' fun k _ => ?_
  rw [pr, List.map_map, List.map_map]
  exact List.map_congr_left fun p _ => Prod.ext (congrArg (γ ^ (T.nrel + (k + 1)) * ·) (em_gen L hX b x p.1)) (em_gen L hX b x p.2)
theorem target_gen (γ ς : EP) (n : Nat) (hn : n = 2 * T.R + 5 * T.b + 1642 * T.G) : (L.P.log (Par.upE a) (Par.upE b)).target γ ς x =
    lsum (List.range (648 * T.K)) (fun t => γ ^ (n + 248 * T.G + t + 1) * XP.emb (b (Packed.Lay.oU T + t) + L.us t)) +
    lsum (List.range T.κ) fun g => (lsum (List.range T.b) (fun p => γ ^ (n - T.b - 1127 * T.G + p + 1) * XP.emb (evA b (L.ncA p g))) +
      lsum (List.range (248 * T.G)) fun j => γ ^ (n + j + 1) * XP.emb (evA b (L.tdA j g))) * ς ^ (g + 1) := by
  have nu := Packed.Layout.nums T
  have pm : Packed.Lay.PM T = 3 * T.b + 1642 * T.G := rfl
  have z4 : T.zr 4 = 3 * T.b + 356 * T.G := rfl
  have nB : Packed.Layout.nB T = n := by omega
  have nA : Packed.Layout.nA T = n - T.b - 1127 * T.G := by unfold Packed.Layout.nA; omega
  have nr : T.nrel = n + 248 * T.G := by omega
  have up : ∀ t, t < 648 * T.K → (L.P.up t).fn (Par.upE b) x = XP.emb (b (Packed.Lay.oU T + t) + L.us t) := fun t ht => by
    show (if t < 648 * T.K then L.em ⟨[(1, Packed.Lay.oU T + t)], L.us t⟩ else Packed.Layout.zr0).fn _ _ = _
    rw [if_pos ht, em_gen L hX]
    simp only [evA, Packed.Aff.fn, lsum_cons, lsum_nil]
    exact congrArg XP.emb (by grind)
  have nc : ∀ p g, p < T.b → g < T.κ → (L.P.nc p g).fn (Par.upE b) x = XP.emb (evA b (L.ncA p g)) := fun p g h1 h2 => by
    show (if p < T.b ∧ g < T.κ then L.em (L.ncA p g) else Packed.Layout.zr0).fn _ _ = _
    rw [if_pos ⟨h1, h2⟩, em_gen L hX]
  have td : ∀ p g, p < 248 * T.G → g < T.κ → (L.P.td p g).fn (Par.upE b) x = XP.emb (evA b (L.tdA p g)) := fun p g h1 h2 => by
    show (if p < 248 * T.G ∧ g < T.κ then L.em (L.tdA p g) else Packed.Layout.zr0).fn _ _ = _
    rw [if_pos ⟨h1, h2⟩, em_gen L hX]
  have pw : ∀ (m p : Nat) (y : EP), γ ^ m * (γ ^ (p + 1) * y) = γ ^ (m + p + 1) * y := fun m p y => by
    rw [Nat.add_assoc, Lean.Grind.Semiring.pow_add γ m, Lean.Grind.Semiring.mul_assoc]
  show lsum (List.range (648 * T.K)) (fun t => γ ^ (T.nrel + (t + 1)) * (L.P.up t).fn (Par.upE b) x) + lsum (List.range T.κ) (fun g => ς ^ (g + 1) *
    (γ ^ Packed.Layout.nA T * lsum (List.range (T.c * (11 * T.K))) (fun p => γ ^ (p + 1) * (L.P.nc p g).fn (Par.upE b) x) +
      γ ^ Packed.Layout.nB T * lsum (List.range (248 * T.G)) fun j => γ ^ (j + 1) * (L.P.td j g).fn (Par.upE b) x)) = _
  rw [← T.b_eqc, nA, nB, nr, lsum_congr fun t ht => by rw [up t (List.mem_range.1 ht), ← Nat.add_assoc]]
  refine congrArg (_ + ·) (lsum_congr fun g hg => ?_)
  rw [← lsum_mul_left, ← lsum_mul_left, Lean.Grind.CommSemiring.mul_comm,
    lsum_congr (l := List.range T.b) fun p hp => by rw [nc p g (List.mem_range.1 hp) (List.mem_range.1 hg), pw],
    lsum_congr (l := List.range (248 * T.G)) fun p hp => by rw [td p g (List.mem_range.1 hp) (List.mem_range.1 hg), pw]]
theorem masks_gen : (∀ j, j < 2 * T.M1 - 2 → (L.P.h1 (j + 1)).fn (Par.upE a) x = eltAt XP a (Packed.Lay.oE T + 8 * (4 + j))) ∧
    ∀ j, j < 2 * T.M2 → (L.P.h2 (if j = 0 then 0 else j + 1)).fn (Par.upE a) x = eltAt XP a (Packed.Lay.oE T + 8 * (2 * T.M1 + 4 + j)) := by
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · show (if 1 ≤ j + 1 ∧ j + 1 < 2 * T.M1 - 1 then L.elt (Packed.Layout.iel T (3 + (j + 1))) else Packed.Layout.zr0).fn _ _ = _
    rw [if_pos ⟨by omega, by omega⟩, iel_gen L hX, show 3 + (j + 1) = 4 + j by omega]
  · generalize he : (if j = 0 then 0 else j + 1) = e
    have h : e ≠ 1 ∧ e < 2 * T.M2 + 1 ∧ Packed.Layout.e2 T e = 2 * T.M1 + 4 + j := by
      unfold Packed.Layout.e2; split at he <;> subst he
      · simp only [if_true]; omega
      · rw [if_neg (by omega)]; omega
    show (if e ≠ 1 ∧ e < 2 * T.M2 + 1 then L.elt (Packed.Layout.iel T (Packed.Layout.e2 T e)) else Packed.Layout.zr0).fn _ _ = _
    rw [if_pos ⟨h.1, h.2.1⟩, iel_gen L hX, h.2.2]
end
/-- A row from a list of numbered products and a tail. -/
theorem row_eq {α : Type} (D : RowD) (γ : EP) (N : List (Nat × α)) (G : α → FP × FP) (tl : List (EP × EP)) (hn : N.length = D.n)
    (hι : ∀ t, D.ι t = (N.map (·.1)).getD t 0) (hu : ∀ t, D.u t = ((N.map fun p => G p.2).getD t (0, 0)).1)
    (hv : ∀ t, D.v t = ((N.map fun p => G p.2).getD t (0, 0)).2) (ht : tl = (List.range D.nt).map fun r => (D.tx r, D.ty r)) (t : Nat) :
    (N.map (fun p => (γ ^ (D.w0 + p.1) * XP.emb (G p.2).1, XP.emb (G p.2).2)) ++ tl).getD t (0, 0) = (D.x γ t, D.y t) := by
  have r := row_get N (fun i (y : FP × FP) => (γ ^ (D.w0 + i) * XP.emb y.1, XP.emb y.2)) G t (0, 0) (0, 0)
  rw [RowD.x, RowD.y, ht]
  by_cases c : t < D.n
  · rw [if_pos (hn ▸ c)] at r
    rw [if_pos c, if_pos c, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [List.length_map]; omega),
      ← List.getD_eq_getElem?_getD, r, hι, hu, hv]
  · rw [if_neg c, if_neg c, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [List.length_map]; omega), List.length_map, hn,
      List.getElem?_map]
    by_cases c' : t < D.n + D.nt
    · rw [if_pos c', if_pos c', List.getElem?_range (by omega)]; rfl
    · rw [if_neg c', if_neg c', List.getElem?_eq_none (by rw [List.length_range]; omega)]; rfl
end Threshold.JPf
