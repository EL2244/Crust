import Model.LC.CoinA
/-! Monomials, indicators and comparisons, for any values of the results. -/
namespace MM.Index
open Lean.Grind MM CF
open Sig.Circ (numN drop numN_succ numN_lt numN_split numN_congr testBit_numN)
open Lighter (row44p above)
attribute [local instance] Semiring.natCast Ring.intCast
variable {F : Type} [Field F]

def All (n X : Nat) (b : Nat → Bool) : Prop := ∀ k, k < n → X.testBit k = true → b k = true
instance (n X : Nat) (b : Nat → Bool) : Decidable (All n X b) := inferInstanceAs (Decidable (∀ k, k < n → _))
/-- m X is the product of the bits b in the set X. -/
def Mono (ev : Ref → F) (n : Nat) (m : Nat → CF) (b : Nat → Bool) : Prop := ∀ X, X < 2 ^ n → evalC ev (m X) = if All n X b then 1 else 0
def Holds (ev : Ref → F) (n t : Nat) (l : List Prd) : Prop := ∀ k p, l[k]? = some p → ev ⟨n, t + k⟩ = evalC ev p.1 * evalC ev p.2
def val (ev : Ref → F) (l : List Prd) : F := l.foldr (fun s a => evalC ev s.1 + evalC ev s.2 * a) 0
variable {ev : Ref → F}

theorem all_zero (X : Nat) (b : Nat → Bool) : All 0 X b ↔ True := ⟨fun _ => trivial, fun _ _ h => absurd h (by omega)⟩
theorem all_succ (n X : Nat) (b : Nat → Bool) : All (n + 1) X b ↔ All n X b ∧ (X.testBit n = true → b n = true) :=
  ⟨fun h => ⟨fun k hk => h k (by omega), h n (by omega)⟩, fun h k hk => by
    by_cases c : k = n
    · exact c ▸ h.2
    · exact h.1 k (by omega)⟩
theorem all_nil (n : Nat) (b : Nat → Bool) : All n 0 b := fun k _ h => by simp at h
theorem all_split (a c X : Nat) {b b' : Nat → Bool} (h : ∀ k, b' k = b (a + k)) :
    All (a + c) X b ↔ All a (X % 2 ^ a) b ∧ All c (X / 2 ^ a) b' := by
  refine ⟨fun H => ⟨fun k hk e => H k (by omega) ?_, fun k hk e => ?_⟩, fun H k hk e => ?_⟩
  · rw [Nat.testBit_mod_two_pow, Bool.and_eq_true] at e; exact e.2
  · rw [Nat.testBit_div_two_pow] at e
    rw [h]; exact H _ (by omega) (by rw [Nat.add_comm]; exact e)
  · by_cases x : k < a
    · exact H.1 k x (by rw [Nat.testBit_mod_two_pow, e, decide_eq_true x]; rfl)
    · have := H.2 (k - a) (by omega) (by rw [Nat.testBit_div_two_pow, show k - a + a = k by omega]; exact e)
      rwa [h, show a + (k - a) = k by omega] at this

theorem get_grid {α : Type} (f : Nat → Nat → α) (w : Nat) : ∀ n, ((List.range n).flatMap fun x => (List.range w).map (f x)).length = w * n ∧
    ∀ x y, x < n → y < w → ((List.range n).flatMap fun x => (List.range w).map (f x))[w * x + y]? = some (f x y)
  | 0 => ⟨rfl, fun _ _ h => absurd h (by omega)⟩
  | n + 1 => by
    obtain ⟨l, g⟩ := get_grid f w n
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine ⟨by rw [List.length_append, l, List.length_map, List.length_range, Nat.mul_succ], fun x y hx hy => ?_⟩
    by_cases c : x < n
    · rw [List.getElem?_append_left (by rw [l]; exact divmod_lt hy c), g x y c hy]
    · obtain rfl : x = n := by omega
      rw [List.getElem?_append_right (by omega), l, Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_range hy]; rfl

theorem Mono.join {a c n j : Nat} {lo hi : Nat → CF} {b b' : Nat → Bool} (hl : Mono ev a lo b) (hh : Mono ev c hi b')
    (hb : ∀ k, b' k = b (a + k)) {h w : Nat} (e1 : h = 2 ^ a) (e2 : w + 1 = 2 ^ c) (H : Holds ev n j (joinP lo hi h w)) :
    Mono ev (a + c) (joined lo hi h w n j) b := fun X hX => by
  subst e1
  have p := Nat.two_pow_pos a
  have m : X % 2 ^ a < 2 ^ a := Nat.mod_lt _ p
  have d : X / 2 ^ a < 2 ^ c := Nat.div_lt_of_lt_mul (by rwa [← Nat.pow_add])
  have s := all_split a c X hb
  unfold joined
  generalize X % 2 ^ a = x at *
  generalize X / 2 ^ a = y at *
  split
  · rename_i z; subst z; rw [hl x m]; simp only [s, all_nil, and_true]
  split
  · rename_i z; subst z; rw [hh y d]; simp only [s, all_nil, true_and]
  · have := H _ _ ((get_grid (fun x y => (lo (x + 1), hi (y + 1))) w (2 ^ a - 1)).2 (x - 1) (y - 1) (by omega) (by omega))
    simp only [show x - 1 + 1 = x by omega, show y - 1 + 1 = y by omega] at this
    rw [evalC_ref, Nat.add_assoc, this, hl x m, hh y d]
    simp only [s]
    by_cases u : All a x b <;> by_cases v : All c y b' <;> simp only [u, v, if_true, if_false, and_self, and_true, and_false] <;> grind

theorem mono_two {b0 b1 π : CF} {b : Nat → Bool} (h0 : evalC ev b0 = if b 0 then 1 else 0) (h1 : evalC ev b1 = if b 1 then 1 else 0)
    (h : evalC ev π = evalC ev b1 * evalC ev b0) : Mono ev 2 (mon2 b0 b1 π) b := fun X hX => by
  have : X = 0 ∨ X = 1 ∨ X = 2 ∨ X = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> simp +decide only [mon2, if_true, if_false, all_succ, all_zero, h, h0, h1, evalC_cst, Ring.intCast_one] <;>
    cases b 0 <;> cases b 1 <;> simp <;> grind

theorem and_iff {n j : Nat} (hj : j < 2 ^ n) (B : Nat) : B &&& j = j ↔ All n j B.testBit := by
  refine ⟨fun h b _ e => by rw [← h, Nat.testBit_and, Bool.and_eq_true] at e; exact e.1, fun h => Nat.eq_of_testBit_eq fun b => ?_⟩
  rw [Nat.testBit_and]
  cases e : j.testBit b
  · simp
  · by_cases c : b < n
    · rw [h b c e]; rfl
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hj (Nat.pow_le_pow_right (by omega) (by omega)))] at e; cases e
theorem pop_succ (n B : Nat) : pop (n + 1) B = pop n B + if B.testBit n then 1 else 0 := by
  simp only [pop, List.range_succ, List.filter_append, List.length_append, List.filter_cons, List.filter_nil]; split <;> rfl

theorem moebius (j n : Nat) (t : Nat → Bool) :
    lsum (List.range (2 ^ n)) (fun B => if All n j B.testBit ∧ All n B t then (sgn' (pop n B + pop n j) : F) else 0)
      = if ∀ k, k < n → j.testBit k = t k then 1 else 0 := by
  induction n with
  | zero => simp [All, pop, sgn', lsum_cons, lsum_nil, List.range_succ]; grind
  | succ n ih =>
    have lo : ∀ B, B < 2 ^ n → B.testBit n = false ∧ (2 ^ n + B).testBit n = true ∧ (All n j (2 ^ n + B).testBit ↔ All n j B.testBit) ∧
        (All n (2 ^ n + B) t ↔ All n B t) ∧ pop n (2 ^ n + B) = pop n B := fun B hB => by
      have a := Nat.testBit_lt_two_pow hB
      have b : ∀ k, k < n → (2 ^ n + B).testBit k = B.testBit k := fun k hk => Nat.testBit_two_pow_add_gt hk B
      refine ⟨a, by rw [Nat.testBit_two_pow_add_eq, a]; rfl, ⟨fun h k hk e => b k hk ▸ h k hk e, fun h k hk e => (b k hk).symm ▸ h k hk e⟩,
        ⟨fun h k hk e => h k hk ((b k hk).symm ▸ e), fun h k hk e => h k hk (b k hk ▸ e)⟩, ?_⟩
      unfold pop; rw [List.filter_congr fun k hk => b k (List.mem_range.1 hk)]
    have s1 : ∀ k, (sgn' (k + 1) : F) = -sgn' k := fun k => by unfold sgn'; split <;> split <;> first | omega | grind
    have last : (∀ k, k < n + 1 → j.testBit k = t k) ↔ (∀ k, k < n → j.testBit k = t k) ∧ j.testBit n = t n :=
      ⟨fun h => ⟨fun k hk => h k (by omega), h n (by omega)⟩, fun h k hk => by
        by_cases c : k = n
        · exact c ▸ h.2
        · exact h.1 k (by omega)⟩
    rw [Nat.pow_succ, Nat.mul_two, List.range_add, lsum_append, lsum_map,
      lsum_congr (g := fun B => (if j.testBit n then 0 else 1) * if All n j B.testBit ∧ All n B t then (sgn' (pop n B + pop n j) : F) else 0)
        fun B hB => by
          have l := lo B (List.mem_range.1 hB)
          simp only [all_succ, pop_succ, l.1]
          cases j.testBit n <;> simp <;> grind,
      lsum_congr (l := List.range (2 ^ n)) (f := fun B => if All (n + 1) j (2 ^ n + B).testBit ∧ _ then _ else _)
        (g := fun B => (if t n then (if j.testBit n then 1 else -1) else 0) *
          if All n j B.testBit ∧ All n B t then (sgn' (pop n B + pop n j) : F) else 0) fun B hB => by
          have l := lo B (List.mem_range.1 hB)
          have a := s1 (pop n B + pop n j)
          have b := s1 (pop n B + pop n j + 1)
          simp only [all_succ, pop_succ, l.2.1, l.2.2.1, l.2.2.2.1, l.2.2.2.2]
          cases j.testBit n <;> cases t n <;> simp <;> split <;> grind,
      lsum_mul_left, lsum_mul_left, ih]
    simp only [last]
    cases j.testBit n <;> cases t n <;> simp <;> grind

theorem Mono.oh {n j : Nat} {m : Nat → CF} {b : Nat → Bool} (h : Mono ev n m b) (hj : j < 2 ^ n) :
    evalC ev (oh n m j) = if numN b n = j then 1 else 0 := by
  have e : (∀ k, k < n → j.testBit k = b k) ↔ numN b n = j :=
    ⟨fun H => by rw [← numN_congr H, Sig.Circ.numN_testBit, Nat.mod_eq_of_lt hj], fun H k hk => by rw [← H, testBit_numN b n k hk]⟩
  rw [evalC_oh, lsum_congr (g := fun B => if All n j B.testBit ∧ All n B b then (sgn' (pop n B + pop n j) : F) else 0) fun B hB => by
    rw [h B (List.mem_range.1 hB)]
    simp only [and_iff hj]
    by_cases u : All n j B.testBit <;> by_cases v : All n B b <;> simp only [u, v, if_true, if_false, and_self, and_true, and_false] <;> grind,
    moebius]
  simp only [e]

theorem lsum_pick {n t : Nat} (ht : t < n) (g : Nat → F) {d : Nat → F} (hd : ∀ x, x < n → d x = if t = x then 1 else 0) :
    lsum (List.range n) (fun x => g x * d x) = g t := by
  rw [lsum_single List.nodup_range (List.mem_range.2 ht) fun x hx ne => by
    rw [hd x (List.mem_range.1 hx), if_neg fun e => ne e.symm]; grind, hd t ht, if_pos rfl]; grind
theorem lsum_when {n t : Nat} (ht : t < n) (p : Nat → Prop) [DecidablePred p] {d : Nat → F} (hd : ∀ x, x < n → d x = if t = x then 1 else 0) :
    lsum (List.range n) (fun x => if p x then d x else 0) = if p t then 1 else 0 := by
  rw [← lsum_pick ht (fun x => if p x then 1 else 0) hd]
  exact lsum_congr fun x _ => by split <;> grind
theorem lsum_below (x : Nat) : ∀ v, lsum (List.range v) (fun y => if x = y then (1 : F) else 0) = if x < v then 1 else 0
  | 0 => by simp
  | v + 1 => by rw [lsum_range_succ, lsum_below x v]; (repeat' split) <;> first | omega | grind
theorem val_cmpP {n a x : Nat} {w d : Nat → CF} (ha : a < n) (hw : ∀ v, v < n → evalC ev (w v) = if a = v then 1 else 0)
    (hd : ∀ v, v < n → evalC ev (d v) = if x = v then 1 else 0) :
    evalP ev (cmpP n w d 0) = (if x < a then 1 else 0) ∧ evalP ev (cmpP n w d 1) = if x = a then 1 else 0 := by
  simp only [evalP, cmpP, lsum_map, if_true, Nat.succ_ne_zero, if_false]
  refine ⟨?_, ?_⟩
  · rw [← lsum_pick ha (fun v => if x < v then (1 : F) else 0) hw]
    refine lsum_congr fun v hv => ?_
    have hv := List.mem_range.1 hv
    rw [evalC_sum, lsum_congr fun y hy => hd y (by have := List.mem_range.1 hy; omega), lsum_below]; grind
  · rw [← lsum_pick ha (fun v => if x = v then (1 : F) else 0) hw]
    exact lsum_congr fun v hv => by rw [hd v (List.mem_range.1 hv)]; grind

theorem val_pairUp (n t : Nat) (l : List Prd) (h : Holds ev n t (pairUp n t l).1) : val ev (pairUp n t l).2 = val ev l := by
  fun_induction pairUp n t l with
  | case1 => rfl
  | case2 => rfl
  | case3 t s s' =>
    have := h 0 _ rfl
    simp only [val, List.foldr, evalC_add, evalC_ref, Nat.add_zero] at this ⊢
    grind
  | case4 t s s' rest _ r ih =>
    have a := h 0 _ rfl
    have b := h 1 _ rfl
    have c := ih fun k p hk => by
      have := h (k + 2) p hk
      rw [show t + 2 + k = t + (k + 2) by omega]; exact this
    simp only [val, List.foldr, evalC_add, evalC_ref, Nat.add_zero] at a b c ⊢
    simp only [r, c]; grind

theorem lex {u v w p q : Nat} (hu : u < w) (hv : v < w) : u + w * p < v + w * q ↔ p < q ∨ (p = q ∧ u < v) := by
  rcases Nat.lt_trichotomy p q with h | h | h
  · have := Nat.mul_le_mul_left w (show p + 1 ≤ q from h); rw [Nat.mul_succ] at this; omega
  · subst h; omega
  · have := Nat.mul_le_mul_left w (show q + 1 ≤ p from h); rw [Nat.mul_succ] at this; omega
theorem val_digits {B X A : Nat} (hB : 0 < B) (sg : Nat → Prd) : ∀ m, (∀ d, d < m →
    evalC ev (sg d).1 = (if X / B ^ d % B < A / B ^ d % B then 1 else 0) ∧ evalC ev (sg d).2 = if X / B ^ d % B = A / B ^ d % B then 1 else 0) →
    val ev ((List.range m).reverse.map sg) = if X % B ^ m < A % B ^ m then 1 else 0
  | 0, _ => by simp [val, Nat.mod_one]
  | m + 1, h => by
    have i := val_digits hB sg m fun d hd => h d (by omega)
    have p : 0 < B ^ m := Nat.pow_pos hB
    unfold val at i ⊢
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons, List.foldr_cons, i,
      (h m (by omega)).1, (h m (by omega)).2, Nat.mod_pow_succ, Nat.mod_pow_succ]
    simp only [lex (Nat.mod_lt X p) (Nat.mod_lt A p)]
    (repeat' split) <;> first | omega | grind
theorem val_dig {m : Nat → CF} {b : Nat → Bool} (h : Mono ev 2 m b) (g : Nat → Int) : evalC ev (dig g m) = (g (numN b 2) : F) := by
  simp +decide only [dig, evalC_add, evalC_smul, evalC_cst, h 1 (by omega), h 2 (by omega), h 3 (by omega), all_succ, all_zero,
    Ring.intCast_add, Ring.intCast_sub, numN_succ, Sig.Circ.numN_zero]
  cases b 0 <;> cases b 1 <;> simp <;> grind

theorem numN_cut (b : Nat → Bool) {a c n : Nat} (h : a + c ≤ n) : numN b n / 2 ^ a % 2 ^ c = numN (drop a b) c := by
  rw [show n = a + (c + (n - a - c)) by omega, numN_split, Nat.add_mul_div_left _ _ (Nat.two_pow_pos a), Nat.div_eq_of_lt (numN_lt b a),
    Nat.zero_add, numN_split, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (numN_lt _ c)]
theorem numN_parts (b : Nat → Bool) (a c : Nat) : numN b (a + c) / 2 ^ a = numN (drop a b) c ∧ numN b (a + c) % 2 ^ a = numN b a := by
  rw [numN_split, Nat.add_mul_div_left _ _ (Nat.two_pow_pos a), Nat.div_eq_of_lt (numN_lt b a), Nat.zero_add, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (numN_lt b a)]
  exact ⟨rfl, rfl⟩
/-- The bits of side s. -/
def sideB (s : Nat) (b : Nat → Bool) (k : Nat) : Bool := if s = 0 then b k else !b k
theorem numN_side (s : Nat) (b : Nat → Bool) (n : Nat) : numN (sideB s b) n = flip s (2 ^ n) (numN b n) := by
  unfold flip
  split
  · rename_i h; exact numN_congr fun k _ => if_pos h
  · rename_i h
    induction n with
    | zero => rfl
    | succ n ih =>
      have := numN_lt b n
      rw [numN_succ, numN_succ, ih, sideB, if_neg h, Nat.pow_succ]
      cases b n <;> simp <;> omega
theorem lsum_bits (b : Nat → Bool) : ∀ n, lsum (List.range n) (fun t => (((2 : Int) ^ t : Int) : F) * if b t then 1 else 0) = ((numN b n : Int) : F)
  | 0 => Ring.intCast_zero.symm
  | n + 1 => by
    rw [lsum_range_succ, lsum_bits b n, numN_succ, Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Ring.intCast_add, Ring.intCast_mul]
    cases b n
    · simp only [Bool.toNat_false, Int.natCast_zero, Ring.intCast_zero, Bool.false_eq_true, if_false]; rfl
    · simp only [Bool.toNat_true, Int.natCast_one, Ring.intCast_one, if_true]; rfl

theorem above_split (l : List Nat) (sh u : Nat) (h : (l.filter fun x => x / 2 ^ sh = u / 2 ^ sh).length ≤ 1) :
    above l u = base l sh (u / 2 ^ sh) + if u % 2 ^ sh < cut l sh (u / 2 ^ sh) then 1 else 0 := by
  have p := Nat.two_pow_pos sh
  have k : above l u = base l sh (u / 2 ^ sh) +
      ((l.filter fun x => x / 2 ^ sh = u / 2 ^ sh).filter fun x => u % 2 ^ sh < x % 2 ^ sh).length := by
    clear h
    unfold above base
    induction l with
    | nil => rfl
    | cons x l ih =>
      have e := lex (p := u / 2 ^ sh) (q := x / 2 ^ sh) (Nat.mod_lt u p) (Nat.mod_lt x p)
      rw [Nat.mod_add_div, Nat.mod_add_div] at e
      simp only [List.filter_cons, decide_eq_true_eq]
      (repeat' split) <;> (try simp only [List.filter_cons, decide_eq_true_eq]) <;> (repeat' split) <;>
        (try simp only [List.length_cons]) <;> omega
  rw [k, cut]
  generalize (l.filter fun x => x / 2 ^ sh = u / 2 ^ sh) = m at h
  match m, h with
  | [], _ => simp
  | [x], _ => simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.add_zero]; split <;> rfl
end MM.Index
