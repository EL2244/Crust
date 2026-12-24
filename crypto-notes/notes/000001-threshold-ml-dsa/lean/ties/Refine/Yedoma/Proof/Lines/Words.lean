import Refine.Yedoma.Proof.Lines.Needs
/-! # Turned words and totals -/
namespace Refine.Yedoma
open _root_.ExactSeeds.Lines _root_.ExactSeeds.Proof
variable {σ W S α β : Type} {G : Gates σ W S} {V : Reading σ W S} {u u' : V.World} {k n : ℕ} {t : List W}

/-- The word holds f, which is at most its greatest value. -/
def Reading.IsWord (V : Reading σ W S) (u : V.World) (n : ℕ) (x : Word W) (f : ℕ → ℕ) : Prop :=
  V.Num u n x.digits f ∧ x.digits.length = x.top.size ∧ V.Each u n fun l => f l ≤ x.top
theorem Reading.Later.word (h : V.Later k t u u') {x f} (y : V.IsWord u n x f) : V.IsWord u' n x f := ⟨h.num y.1, y.2.1, h.each y.2.2⟩
theorem size_full (w : ℕ) : (2 ^ w - 1).size = w := by
  apply le_antisymm
  · exact Nat.size_le.2 (by have := Nat.two_pow_pos w; omega)
  · cases w with
    | zero => simp
    | succ w => exact Nat.lt_size.2 (by have := Nat.two_pow_pos w; rw [pow_succ]; omega)
theorem Reading.All.word {c x} (h : V.All u n c x) : V.IsWord u n ⟨x.map .Is, 2 ^ c - 1⟩ fun l => num c (V.row x l) :=
  ⟨h.digits, by simp [h.1, size_full], fun _ l _ => by have := num_lt c (V.row x l); show num c _ ≤ 2 ^ c - 1; omega⟩

theorem mod_turn {l n a : ℕ} (hl : l < n) (ha : a ≤ n) : (l + n - a) % n = if l < a then l + n - a else l - a := by
  split
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [show l + n - a = l - a + n by omega, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
theorem step_le {size n e : ℕ} (hs : 0 < size) : n / size * (e % size) ≤ n :=
  (Nat.mul_le_mul_left _ (Nat.mod_lt e hs).le).trans (Nat.div_mul_le_self n size)
/-- The lane that a turn reads. -/
def turnSource (size n e l : ℕ) : ℕ := (l + n - n / size * (e % size)) % n
theorem source_lt {size n e l : ℕ} (hl : l < n) : turnSource size n e l < n := Nat.mod_lt _ (by omega)
theorem source_source {size n a b l : ℕ} (hs : 0 < size) (hd : size ∣ n) (hl : l < n) :
    turnSource size n b (turnSource size n a l) = turnSource size n (a + b) l := by
  obtain ⟨g, rfl⟩ := hd
  have h1 := @step_le size (size * g) a hs
  have h2 := @step_le size (size * g) b hs
  have h3 := @step_le size (size * g) (a + b) hs
  have hl' := @source_lt size _ a _ hl
  unfold turnSource at *
  rw [Nat.mul_div_cancel_left _ hs] at *
  have e : g * ((a + b) % size) = g * (a % size) + g * (b % size) ∨ g * ((a + b) % size) + size * g = g * (a % size) + g * (b % size) := by
    have ha := Nat.mod_lt a hs
    have hb := Nat.mod_lt b hs
    rw [Nat.add_mod, ← Nat.mul_add]
    by_cases c : a % size + b % size < size
    · left; rw [Nat.mod_eq_of_lt c]
    · right
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), mul_comm size g, ← Nat.mul_add]; congr 1; omega
  rw [mod_turn hl' h2, mod_turn hl h1, mod_turn hl h3]
  split_ifs <;> omega

namespace Units
variable (C : Units G V n) (hn : n < lanes)
include C hn
theorem moved' {a f size e} (hs : 0 < size) (x : V.Val u n a f) :
    V.Gives 1 u (G.moved size e a) fun r u' => V.Val u' n r fun l => f (turnSource size n e l) := by
  cases a with
  | Zero => exact C.pure ⟨x.1, fun a l hl => x.2 a _ (source_lt hl)⟩
  | One => exact C.pure ⟨x.1, fun a l hl => x.2 a _ (source_lt hl)⟩
  | Is w =>
    have hw := Reading.fits_is.1 x.1
    have hk := @step_le size n e hs
    simp only [Gates.moved]
    split
    · next h => exact C.pure ⟨x.1, fun a l hl => by simpa [turnSource, h, Nat.mod_eq_of_lt hl] using x.2 a l hl⟩
    refine C.counted hw ?_
    refine C.map ((C.concat _ _ (by simp [lanes]) (by simp; omega) (by simp; exact ⟨⟨_, hw, by omega⟩, _, hw, by omega⟩)).imp ?_)
    intro r u' l h
    have e' : n / size * (e % size) + (n - n / size * (e % size)) = n := by omega
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, e'] at h
    refine ⟨Reading.fits_is.2 h.1, fun a i hi => ?_⟩
    show V.val r i = f (turnSource size n e i)
    rw [h.2 a i hi, ← l.each x.2 a _ (source_lt hi), turnSource, mod_turn hi hk]
    simp only [joined, Reading.value_is]
    split
    · congr 1; omega
    · rw [if_pos (by omega), zero_add]
theorem turned' {x f size e minus} (hs : 0 < size) (h : V.IsWord u n x f) :
    V.Gives (x.digits.length * 3) u (G.turned x size e minus) fun y u' =>
      V.IsWord u' n y (fun l => if minus then 2 ^ x.top.size - 1 - f (turnSource size n e l) else f (turnSource size n e l)) ∧
        y.top = if minus then 2 ^ x.top.size - 1 else x.top := by
  unfold Gates.turned
  refine C.bind (C.mapM (k := 3) (fun i b u => V.Val u n b fun l => (if minus then 1 else 0) + bit (f (turnSource size n e l)) i)
    (fun _ _ _ _ _ l => l.val) fun i hi u' l => ?_) le_rfl fun ds u' l hd => C.pure ⟨⟨⟨fun w m => ?_, fun a k hk => ?_⟩, ?_, ?_⟩, ?_⟩
  · have := l.val (h.1.digit i)
    rw [List.getD_eq_getElem _ _ hi] at this
    refine C.bind (C.moved' hn hs this) (by omega) fun b u'' _ hb => ?_
    cases minus
    · exact C.pure (by simpa using hb)
    · exact (C.no' hb).more (by omega)
  · obtain ⟨i, hi, e⟩ := List.getElem_of_mem m
    exact Reading.fits_is.1 (e ▸ (hd.2 i hi).1)
  · have hf := l.each h.2.2 a _ (source_lt (size := size) (e := e) hk)
    have hb : f (turnSource size n e k) < 2 ^ x.top.size := lt_of_le_of_lt hf (Nat.lt_size_self _)
    have c := num_compl x.top.size (bit (f (turnSource size n e k)))
    rw [num_bit, Nat.mod_eq_of_lt hb] at c
    funext i
    by_cases hi : i < ds.length
    · have := (hd.2 i hi).2 a k hk
      simp only [Reading.digitsAt, List.getD_eq_getElem _ _ hi, this]
      cases minus
      · simp
      · have e' : 2 ^ x.top.size - 1 - f (turnSource size n e k) = num x.top.size fun i => 1 + bit (f (turnSource size n e k)) i := by omega
        simp only [if_true]
        rw [e', bit_num, below, if_pos (by rw [← h.2.1, ← hd.1]; exact hi)]
    · simp only [Reading.digitsAt, List.getD_eq_default _ _ (Nat.le_of_not_lt hi), Reading.value_zero]
      refine (bit_of_lt' (n := x.top.size) ?_ (by rw [← h.2.1, ← hd.1]; omega)).symm
      split <;> omega
  · cases minus <;> simp [hd.1, h.2.1, size_full]
  · intro a k hk
    have hf := l.each h.2.2 a _ (source_lt (size := size) (e := e) hk)
    cases minus <;> simp [hd.1, h.2.1] <;> omega
  · simp [hd.1, h.2.1]
end Units

theorem weight_column (words : List (Word W)) (i l : ℕ) :
    V.weight (words.filterMap (·.digits[i]?)) l = (words.map fun x => (V.digitsAt x.digits l i).val).sum := by
  induction words with
  | nil => rfl
  | cons x words ih =>
    unfold Reading.weight at *
    rw [List.filterMap_cons, List.map_cons, List.sum_cons, ← ih, Reading.digitsAt, List.getD_eq_getElem?_getD]
    cases x.digits[i]? <;> simp
theorem total_columns (words : List (Word W)) (a b l : ℕ) :
    V.total (columns words a b) (b - a) l = (words.map fun x => num (b - a) fun i => V.digitsAt x.digits l (a + i)).sum := by
  have e : V.total (columns words a b) (b - a) l =
      ∑ i ∈ Finset.range (b - a), (words.map fun x => (V.digitsAt x.digits l (a + i)).val * 2 ^ i).sum := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    rw [columns, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range', weight_column, one_mul,
      List.sum_map_mul_right, mul_comm]
  rw [e]
  induction words with
  | nil => simp
  | cons x words ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, num] at ih ⊢; rw [ih (by
      clear ih e
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi := Finset.mem_range.1 hi
      rw [columns, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range', weight_column, one_mul,
        List.sum_map_mul_right, mul_comm])]
theorem columns_fit {words : List (Word W)} (h : ∀ x ∈ words, V.Fits u n x.digits) (a b : ℕ) :
    ∀ x ∈ columns words a b, V.Fits u n x ∧ x.length ≤ words.length := by
  intro x m
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 m
  refine ⟨fun w m => ?_, List.length_filterMap_le _ _⟩
  obtain ⟨y, m, e⟩ := List.mem_filterMap.1 m
  exact h y m w (List.mem_of_getElem? e)

theorem Units.total' (C : Units G V n) {words : List (Word W)} {fs : List (ℕ → ℕ)} {b c : ℕ} (h : List.Forall₂ (V.IsWord u n) words fs)
    (few : words.length ≤ c) (hc : c ≤ 16) (hb : b ≤ 30) (small : (words.map fun x : Word W => x.top).sum < 2 ^ b) :
    V.Gives (b * (38 * c + 29)) u (G.total words) fun y u' =>
      V.IsWord u' n y (fun l => (fs.map (· l)).sum) ∧ y.top = (words.map fun x : Word W => x.top).sum := by
  have hs : ((words.map fun x : Word W => x.top).sum).size ≤ b := Nat.size_le.2 small
  have key : V.Each u n fun l => (fs.map (· l)).sum ≤ (words.map fun x : Word W => x.top).sum ∧
      ∀ w, (words.map fun x : Word W => x.top).sum < 2 ^ w → (words.map fun x => num w fun i => V.digitsAt x.digits l (0 + i)).sum = (fs.map (· l)).sum := by
    intro a l hl
    clear hs small few
    induction h with
    | nil => simp
    | cons x _ ih =>
      have h1 := x.1.2 a l hl
      have h2 := x.2.2 a l hl
      simp only [List.map_cons, List.sum_cons, zero_add] at *
      refine ⟨by omega, fun w hw => ?_⟩
      rw [ih.2 w (by omega), show (fun i => V.digitsAt _ l i) = _ from h1, num_bit, Nat.mod_eq_of_lt (by omega)]
  unfold Gates.total
  refine C.needs (small.trans_le (Nat.pow_le_pow_right two_pos (by omega))) ?_
  refine C.bind (C.joined' (fun x m => (columns_fit (n := n) (fun x m => ?_) _ _ x m).imp_right (·.trans few)) hc) (Nat.mul_le_mul_right _ hs) fun r u' l hr =>
    C.pure ⟨⟨⟨hr.2.1, (hr.2.2.and (l.each key)).mono fun k _ e => ?_⟩, hr.1, (l.each key).mono fun _ _ e => e.1⟩, rfl⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
    exact ((List.forall₂_iff_get.1 h).2 i hi (h.length_eq ▸ hi)).1.1
  · have := total_columns (V := V) words 0 ((words.map fun x : Word W => x.top).sum).size k
    rw [Nat.sub_zero] at this
    rw [e.1]
    dsimp only
    rw [this, e.2.2 _ (Nat.lt_size_self _), Nat.mod_eq_of_lt (lt_of_le_of_lt e.2.1 (Nat.lt_size_self _))]
end Refine.Yedoma
