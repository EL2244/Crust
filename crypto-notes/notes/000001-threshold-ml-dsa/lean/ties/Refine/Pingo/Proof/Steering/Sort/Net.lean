import Mathlib.Tactic
/-! # Batcher's network, by the zero-one rule -/
namespace Refine.Pingo.Bt

/-- One comparator, with lo at the first place and hi at the second. -/
def act (lo hi : ℕ → ℕ → ℕ) (L : List ℕ) (c : ℕ × ℕ) : List ℕ :=
  (L.set c.1 (lo (L.getD c.1 0) (L.getD c.2 0))).set c.2 (hi (L.getD c.1 0) (L.getD c.2 0))
def run (L : List ℕ) (net : List (ℕ × ℕ)) : List ℕ := net.foldl (act min max) L
def inner (p k i n : ℕ) : List (ℕ × ℕ) := ((List.range' i n).filter fun i => i / (2 * p) = (i + k) / (2 * p)).map fun i => (i, i + k)
def level (p k : ℕ) : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | n + 1, j => if j + k < 128 then inner p k j k ++ level p k n (j + 2 * k) else []
def levels (p : ℕ) : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | n + 1, k => if 1 ≤ k then level p k 128 (k % p) ++ levels p n (k / 2) else []
/-- Neighbours in one block of size p stand in order. -/
def Blocks (p : ℕ) (L : List ℕ) : Prop := ∀ x, x + 1 < 128 → x / p = (x + 1) / p → L.getD x 0 ≤ L.getD (x + 1) 0

theorem act_length (lo hi L c) : (act lo hi L c).length = L.length := by simp [act]
theorem act_get (lo hi) (L : List ℕ) (c : ℕ × ℕ) (h1 : c.1 < c.2) (h2 : c.2 < L.length) (x : ℕ) : (act lo hi L c).getD x 0 =
    if x = c.2 then hi (L.getD c.1 0) (L.getD c.2 0) else if x = c.1 then lo (L.getD c.1 0) (L.getD c.2 0) else L.getD x 0 := by
  simp only [act, List.getD_eq_getElem?_getD, List.getElem?_set, List.length_set]
  split_ifs <;> first | rfl | omega
theorem act_perm (L : List ℕ) (c : ℕ × ℕ) (h1 : c.1 < c.2) (h2 : c.2 < L.length) : (act min max L c).Perm L := by
  have h0 : c.1 < L.length := by omega
  simp only [act, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0, List.getElem?_eq_getElem h2, Option.getD_some]
  rcases le_total L[c.1] L[c.2] with h | h
  · rw [min_eq_left h, max_eq_right h, List.set_getElem_self, List.set_getElem_self]
  · rw [min_eq_right h, max_eq_left h]; exact List.set_set_perm h0 h2

/-- Numbers of w bits side by side. -/
def pack (w : ℕ) (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => pack w g n ||| g n <<< (w * n)
theorem shift_bit {w d i x c : ℕ} (hd : d < 2 ^ w) (hc : c < w) : (d <<< (w * i)).testBit (w * x + c) = (decide (x = i) && d.testBit c) := by
  rw [Nat.testBit_shiftLeft]
  rcases lt_trichotomy x i with h | rfl | h
  · have : w * (x + 1) ≤ w * i := Nat.mul_le_mul_left _ h
    rw [decide_eq_false (by rw [mul_add] at this; omega), decide_eq_false h.ne]; simp
  · simp
  · have : w * (i + 1) ≤ w * x := Nat.mul_le_mul_left _ h
    rw [Nat.testBit_lt_two_pow (hd.trans_le (Nat.pow_le_pow_right (by norm_num) (by rw [mul_add] at this; omega))), decide_eq_false h.ne']; simp
theorem pack_bit {w : ℕ} {g : ℕ → ℕ} {x c : ℕ} (hc : c < w) (n : ℕ) (hg : ∀ y < n, g y < 2 ^ w) :
    (pack w g n).testBit (w * x + c) = (decide (x < n) && (g x).testBit c) := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack, Nat.testBit_or, ih fun y hy => hg y (by omega), shift_bit (hg n (by omega)) hc]
    rcases lt_trichotomy x n with h | rfl | h
    · simp [h, h.ne, h.le]
    · simp
    · simp [h.ne', h.not_gt, show ¬ x < n + 1 by omega]
theorem pack_lt {w : ℕ} {g : ℕ → ℕ} (n : ℕ) (hg : ∀ y < n, g y < 2 ^ w) : pack w g n < 2 ^ (w * n) := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    refine Nat.or_lt_two_pow ((ih fun y hy => hg y (by omega)).trans_le (Nat.pow_le_pow_right (by norm_num) (by nlinarith))) ?_
    rw [Nat.shiftLeft_eq, mul_add, mul_one, add_comm, pow_add]
    exact Nat.mul_lt_mul_of_pos_right (hg n (by omega)) (by positivity)
def get (w N x : ℕ) : ℕ := (N >>> (w * x)) % 2 ^ w
theorem get_bit {w c : ℕ} (hc : c < w) (N x : ℕ) : (get w N x).testBit c = N.testBit (w * x + c) := by
  simp [get, Nat.testBit_mod_two_pow, hc]
/-- A comparator on all cases at once. -/
def swap (w N : ℕ) (c : ℕ × ℕ) : ℕ := let d := get w N c.1 ^^^ (get w N c.1 &&& get w N c.2)
  N ^^^ d <<< (w * c.1) ^^^ d <<< (w * c.2)
theorem swap_bit {w c : ℕ} (hc : c < w) (N : ℕ) (a : ℕ × ℕ) (h : a.1 < a.2) (x : ℕ) : (swap w N a).testBit (w * x + c) =
    if x = a.2 then N.testBit (w * a.1 + c) || N.testBit (w * a.2 + c) else
      if x = a.1 then N.testBit (w * a.1 + c) && N.testBit (w * a.2 + c) else N.testBit (w * x + c) := by
  have g (y) : get w N y < 2 ^ w := Nat.mod_lt _ (by positivity)
  have d := Nat.xor_lt_two_pow (g a.1) (Nat.and_lt_two_pow (get w N a.1) (g a.2))
  simp only [swap, Nat.testBit_xor, shift_bit d hc, Nat.testBit_and, get_bit hc]
  split_ifs with e1 e2
  · subst e1; simp only [h.ne', decide_false, decide_true]; cases N.testBit (w * a.1 + c) <;> cases N.testBit (w * a.2 + c) <;> rfl
  · subst e2; simp only [h.ne, decide_false, decide_true]; cases N.testBit (w * a.1 + c) <;> cases N.testBit (w * a.2 + c) <;> rfl
  · simp [e1, e2]
/-- The value of n first. -/
def now {α : Type} (n : ℕ) (k : ℕ → α) : α := match n with | 0 => k 0 | n + 1 => k (n + 1)
theorem now_eq {α : Type} (n : ℕ) (k : ℕ → α) : now n k = k n := by cases n <;> rfl
def sim (w : ℕ) (k : ℕ → Bool) : List (ℕ × ℕ) → ℕ → Bool
  | [], N => k N
  | c :: r, N => now c.1 fun i => now c.2 fun j => now (swap w N (i, j)) (sim w k r)
theorem sim_eq (w k) : ∀ r N, sim w k r N = k (r.foldl (swap w) N)
  | [], _ => rfl
  | c :: r, N => by simp only [sim, now_eq, sim_eq w k r, List.foldl_cons]
/-- Bit t (p + 1) + u at the place o of a block: two sorted halves of zeros and ones, which turn to one at t and at u. -/
def first (p o : ℕ) : ℕ := if o < p then 2 ^ ((p + 1) * (o + 1)) - 1 else pack (p + 1) (fun _ => 2 ^ (o - p + 1) - 1) (p + 1)
def Merges (p : ℕ) : Bool := now ((p + 1) * (p + 1)) fun w =>
  (levels p 8 p).all (fun c => c.1 < c.2 && c.2 < 128 && c.1 / (2 * p) == c.2 / (2 * p)) &&
  now (pack w (fun x => first p (x % (2 * p))) 128) (sim w (fun N => (List.range 127).all fun x =>
    x / (2 * p) != (x + 1) / (2 * p) || get w N x ||| get w N (x + 1) == get w N (x + 1)) (levels p 8 p))
theorem merges : ∀ e < 7, Merges (2 ^ e) = true := by decide +kernel
theorem first_lt {p o : ℕ} (h : o < 2 * p) : first p o < 2 ^ ((p + 1) * (p + 1)) := by
  unfold first
  split_ifs with c
  · exact (Nat.sub_lt (by positivity) one_pos).trans_le (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ (by omega)))
  · exact pack_lt _ fun _ _ => (Nat.sub_lt (by positivity) one_pos).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
theorem first_bit {p o t u : ℕ} (h : o < 2 * p) (ht : t ≤ p) (hu : u ≤ p) :
    (first p o).testBit ((p + 1) * t + u) = if o < p then decide (t ≤ o) else decide (u ≤ o - p) := by
  unfold first
  split_ifs with c
  · rw [Nat.testBit_two_pow_sub_one, decide_eq_decide]
    constructor
    · intro e; by_contra n
      have : (p + 1) * (o + 1) ≤ (p + 1) * t := Nat.mul_le_mul_left _ (by omega)
      omega
    · intro e
      have : (p + 1) * t ≤ (p + 1) * o := Nat.mul_le_mul_left _ e
      rw [mul_add (p + 1) o]; omega
  · rw [pack_bit (by omega) _ fun _ _ => (Nat.sub_lt (by positivity) one_pos).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)),
      Nat.testBit_two_pow_sub_one]
    simp [ht]

theorem agree (q B v w c : ℕ) (hc : c < w) (net : List (ℕ × ℕ)) (h : ∀ c ∈ net, c.1 < c.2 ∧ c.2 < 128 ∧ c.1 / q = c.2 / q) :
    ∀ (L : List ℕ) (N : ℕ), L.length = 128 → (∀ x < 128, x / q = B → N.testBit (w * x + c) = decide (v ≤ L.getD x 0)) →
      ∀ x < 128, x / q = B → (net.foldl (swap w) N).testBit (w * x + c) = decide (v ≤ (run L net).getD x 0) := by
  induction net with
  | nil => exact fun L W _ h => h
  | cons a net ih =>
    intro L W hL h0
    obtain ⟨a1, a2, a3⟩ := h a (by simp)
    refine ih (fun c hc => h c (by simp [hc])) (act min max L a) _ (by rw [act_length, hL]) fun x hx hB => ?_
    rw [act_get _ _ _ _ a1 (by omega), swap_bit hc _ _ a1]
    split_ifs with e1 e2
    · rw [h0 _ (by omega) (by rw [a3, ← e1, hB]), h0 _ a2 (e1 ▸ hB)]; simp
    · rw [h0 _ (by omega) (e2 ▸ hB), h0 _ a2 (by rw [← a3, ← e2, hB])]; simp
    · exact h0 x hx hB
theorem run_perm (net : List (ℕ × ℕ)) (h : ∀ c ∈ net, c.1 < c.2 ∧ c.2 < 128) : ∀ L : List ℕ, L.length = 128 → (run L net).Perm L := by
  induction net with
  | nil => exact fun _ _ => .refl _
  | cons a net ih =>
    intro L hL
    obtain ⟨a1, a2⟩ := h a (by simp)
    exact (ih (fun c hc => h c (by simp [hc])) (act min max L a) (by rw [act_length, hL])).trans (act_perm L a a1 (by omega))
theorem turns (f : ℕ → ℕ) (p v : ℕ) (h : ∀ o, o + 1 < p → f o ≤ f (o + 1)) : ∃ t ≤ p, ∀ o < p, (t ≤ o ↔ v ≤ f o) := by
  induction p with
  | zero => exact ⟨0, le_rfl, nofun⟩
  | succ p ih =>
    obtain ⟨t, ht, h1⟩ := ih fun o ho => h o (by omega)
    by_cases c : v ≤ f p
    · exact ⟨t, by omega, fun o ho => by
        rcases Nat.lt_succ_iff_lt_or_eq.1 ho with ho | rfl
        exacts [h1 o ho, iff_of_true ht c]⟩
    · refine ⟨p + 1, le_rfl, fun o ho => iff_of_false (by omega) fun hv => c ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 ho with ho | rfl
      · obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by omega⟩
        have := (h1 n (by omega)).1 (((h1 o ho).2 hv).trans (by omega))
        exact this.trans (h n (by omega))
      · exact hv

/-- One stage joins sorted blocks in pairs. -/
theorem stage (e : ℕ) (he : e < 7) (L : List ℕ) (hL : L.length = 128) (h : Blocks (2 ^ e) L) :
    Blocks (2 * 2 ^ e) (run L (levels (2 ^ e) 8 (2 ^ e))) ∧ (run L (levels (2 ^ e) 8 (2 ^ e))).Perm L := by
  have m := merges e he
  have hp : 0 < 2 ^ e := by positivity
  have dv : ∃ n, 128 = 2 * 2 ^ e * n := ⟨2 ^ (6 - e), by interval_cases e <;> rfl⟩
  generalize 2 ^ e = p at *
  simp only [Merges, now_eq, sim_eq, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.or_eq_true, bne_iff_ne, List.mem_range] at m
  obtain ⟨m1, m2⟩ := m
  refine ⟨fun x hx hB => ?_, run_perm _ (fun c hc => (m1 c hc).1) L hL⟩
  obtain ⟨n, hn⟩ := dv
  set B := x / (2 * p) with hB0
  have top : 2 * p * B + 2 * p ≤ 128 := by
    have : B < n := (Nat.div_lt_iff_lt_mul (by omega)).2 (by rw [mul_comm n]; omega)
    rw [hn, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ this
  have half (s : ℕ) (hs : s < 2) (o : ℕ) (ho : o + 1 < p) : L.getD (2 * p * B + s * p + o) 0 ≤ L.getD (2 * p * B + s * p + (o + 1)) 0 := by
    have : s * p ≤ p := by nlinarith
    have e (o : ℕ) (ho : o < p) : (2 * p * B + s * p + o) / p = 2 * B + s := by
      rw [show 2 * p * B + s * p + o = o + p * (2 * B + s) by ring, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt ho, zero_add]
    exact h _ (by omega) (by rw [e o (by omega), add_assoc _ o, e (o + 1) ho])
  let v := (run L (levels p 8 p)).getD x 0
  obtain ⟨t, ht, h1⟩ := turns _ p v (half 0 (by omega))
  obtain ⟨u, hu, h2⟩ := turns _ p v (half 1 (by omega))
  have hc : (p + 1) * t + u < (p + 1) * (p + 1) := by nlinarith
  have a := agree (2 * p) B v _ _ hc _ (fun c hc => ⟨(m1 c hc).1.1, (m1 c hc).1.2, (m1 c hc).2⟩) L
    (pack ((p + 1) * (p + 1)) (fun x => first p (x % (2 * p))) 128) hL fun y hy hyB => by
      have lt (y : ℕ) : y % (2 * p) < 2 * p := Nat.mod_lt _ (by omega)
      have ey : y = 2 * p * B + y % (2 * p) := by rw [← hyB, Nat.div_add_mod]
      rw [pack_bit hc _ fun y _ => first_lt (lt y), first_bit (lt y) ht hu, decide_eq_true hy, Bool.true_and]
      have := lt y
      generalize y % (2 * p) = o at *
      split_ifs with c
      · rw [decide_eq_decide, h1 o c, ey]; simp
      · rw [decide_eq_decide, h2 (o - p) (by omega), ey, show 2 * p * B + 1 * p + (o - p) = 2 * p * B + o by omega]
  have b := congrArg (Nat.testBit · ((p + 1) * t + u)) ((m2 x (by omega)).resolve_left (not_not.2 hB))
  simp only [Nat.testBit_or, get_bit hc] at b
  rw [a x (by omega) rfl, a (x + 1) hx hB.symm] at b
  simpa [v] using b

end Refine.Pingo.Bt
