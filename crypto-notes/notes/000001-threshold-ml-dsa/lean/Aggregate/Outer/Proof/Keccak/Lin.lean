import Aggregate.Outer.Proof.Keccak.Cube
import Aggregate.Outer.Proof.Keccak.Rows

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

namespace Aggregate.Iop.Keccak

variable {E : Type} [Field E] [Fintype E] [CharP E 2] {ly : Layout} {κ δ : ℚ} {D : ℕ}

section Lists
omit [Fintype E] [CharP E 2]

theorem sum_list_map {ι α : Type} (s : Finset ι) (l : List α) (F : ι → α → E) :
    ∑ j ∈ s, (l.map (F j)).sum = (l.map fun e => ∑ j ∈ s, F j e).sum := by
  induction l with
  | nil => simp
  | cons e l ih => simp only [List.map_cons, List.sum_cons, sum_add_distrib, ih]

theorem mul_list_map {α : Type} (c : E) (l : List α) (F : α → E) :
    c * (l.map F).sum = (l.map fun e => c * F e).sum := by
  induction l with
  | nil => simp
  | cons e l ih => simp only [List.map_cons, List.sum_cons, mul_add, ih]

theorem list_map_mul {α : Type} (c : E) (l : List α) (F : α → E) :
    (l.map F).sum * c = (l.map fun e => F e * c).sum := by
  induction l with
  | nil => simp
  | cons e l ih => simp only [List.map_cons, List.sum_cons, add_mul, ih]

theorem list_map_congr {α : Type} {l : List α} {F G : α → E} (h : ∀ e ∈ l, F e = G e) :
    (l.map F).sum = (l.map G).sum := by
  rw [List.map_congr_left h]

end Lists

def dot (a s : Fin 64 → E) : E := ∑ z, s z * a z

def cell (ly : Layout) (w : ℕ → ℕ → Fin 64 → E) (f : Form E) (k c : ℕ) (a : Fin 64 → E)
    (p : ℕ → E) : E :=
  qb ly f p k * eqv 6 p c * dot a (trueSlices ly w f p)

def rowCell (ly : Layout) (w : ℕ → ℕ → Fin 64 → E) (f : Form E) (k c : ℕ) (a : Fin 64 → E) : E :=
  ∑ t ∈ range (2 ^ ly.fv), eqT ly f.r t * if kindOf ly t = k then dot a (w (instOf ly t) c) else 0

variable {w : ℕ → ℕ → Fin 64 → E} {f : Form E}

omit [Fintype E] [CharP E 2] in
theorem qb_eq (p : ℕ → E) (k : ℕ) : qb ly f p k = jf ly f k * ∑ b ∈ banks ly (k % 4),
    eqv ly.lf (onB ly f.r) b * eqv ly.lf (fun i => p (6 + i)) b := by
  unfold qb eqv
  congr 1
  refine sum_congr rfl fun b _ => ?_
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  split_ifs <;> rfl

omit [Fintype E] [CharP E 2] in
theorem degIn_column_bank (i c b : ℕ) :
    DegIn 1 i fun p : ℕ → E => eqv 6 p c * eqv ly.lf (fun i => p (6 + i)) b := by
  by_cases hi : i < 6
  · exact (degIn_eqv_low 6 c).mul (degIn_eqv_out b (Or.inl hi))
  · exact (degIn_eqv_low_out c (by omega)).mul (degIn_eqv 6 ly.lf b)

omit [Fintype E] [CharP E 2] in
theorem degIn_cell (k c : ℕ) (a : Fin 64 → E) (i : ℕ) : DegIn 2 i (cell ly w f k c a) := by
  have h1 : DegIn 1 i fun p : ℕ → E => qb ly f p k * eqv 6 p c := by
    have e : (fun p : ℕ → E => qb ly f p k * eqv 6 p c) = fun p => ∑ b ∈ banks ly (k % 4),
        (jf ly f k * eqv ly.lf (onB ly f.r) b) *
          (eqv 6 p c * eqv ly.lf (fun i => p (6 + i)) b) := by
      funext p
      rw [qb_eq, mul_sum, sum_mul]
      exact sum_congr rfl fun b _ => by ring
    rw [e]
    exact DegIn.sum _ fun b _ => (degIn_const _).mul (degIn_column_bank i c b)
  have h2 : DegIn 1 i fun p : ℕ → E => dot a (trueSlices ly w f p) := by
    unfold dot trueSlices
    refine DegIn.sum _ fun z _ => ?_
    refine DegIn.mul (n := 1) (m := 0) ?_ (degIn_const _)
    exact DegIn.sum _ fun c' _ => DegIn.sum _ fun b _ =>
      DegIn.mul (n := 1) (m := 0) (degIn_column_bank i c' b) (degIn_const _)
  exact h1.mul h2

omit [Fintype E] [CharP E 2] in
theorem sum_rows_kind (h : Fits ly) {k : ℕ} (hk : k < 8) (g : ℕ → ℕ → E) :
    ∑ t ∈ range (2 ^ ly.fv), eqT ly f.r t *
        (if kindOf ly t = k then g (uOf ly t) (bOf ly t) else 0) =
      ∑ b ∈ range (2 ^ ly.lf),
        jf ly f k * (if b ∈ banks ly (k % 4) then eqv ly.lf (onB ly f.r) b else 0) *
          ∑ u ∈ range (2 ^ ly.lu), eqv ly.lu (onU ly f.r) u * g u b := by
  have := sum_rows h f.r fun u j b => if 4 * j + cls ly b = k then g u b else 0
  unfold kindOf
  rw [this]
  simp only [mul_sum]
  rw [sum_comm (s := range (2 ^ ly.lf))]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b hb => ?_
  have hc := cls_lt (ly := ly) b
  have hm := mem_banks h (mem_range.1 hb) (Nat.mod_lt k (by norm_num : 0 < 4))
  rw [sum_range_succ, sum_range_succ, sum_range_zero, zero_add]
  unfold jf
  by_cases h4 : cls ly b = k % 4
  · rw [if_pos (hm.2 h4)]
    by_cases h1 : k / 4 = 1
    · rw [if_pos h1, if_neg (by omega : ¬ 4 * 0 + cls ly b = k),
        if_pos (by omega : 4 * 1 + cls ly b = k), if_pos rfl]
      ring
    · rw [if_neg h1, if_pos (by omega : 4 * 0 + cls ly b = k),
        if_neg (by omega : ¬ 4 * 1 + cls ly b = k), if_neg (by norm_num : ¬ (0 : ℕ) = 1)]
      ring
  · rw [if_neg (fun hb' => h4 (hm.1 hb')), if_neg (by omega : ¬ 4 * 0 + cls ly b = k),
      if_neg (by omega : ¬ 4 * 1 + cls ly b = k)]
    ring

omit [Fintype E] in
theorem eqv_column_bitsOf {c' c : ℕ} (b : ℕ) (hc' : c' < 2 ^ 6) (hc : c < 2 ^ 6) :
    eqv 6 (bitsOf (c' + 2 ^ 6 * b) : ℕ → E) c = if c' = c then 1 else 0 := by
  rw [eqv_bitsOf_low hc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc']

omit [Fintype E] in
theorem eqv_bank_bitsOf {c' b' b : ℕ} (hc' : c' < 2 ^ 6) (hb' : b' < 2 ^ ly.lf)
    (hb : b < 2 ^ ly.lf) :
    eqv ly.lf (fun i => (bitsOf (c' + 2 ^ 6 * b') : ℕ → E) (6 + i)) b =
      if b' = b then 1 else 0 := by
  rw [eqv_bitsOf 6 hb, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hc', zero_add,
    Nat.mod_eq_of_lt hb']

omit [Fintype E] in
theorem trueSlices_bitsOf {c' b' : ℕ} (hc' : c' < 2 ^ 6) (hb' : b' < 2 ^ ly.lf) (z : Fin 64) :
    trueSlices ly w f (bitsOf (c' + 2 ^ 6 * b')) z =
      ∑ u ∈ range (2 ^ ly.lu), eqv ly.lu (onU ly f.r) u * w (u + 2 ^ ly.lu * b') c' z := by
  unfold trueSlices
  rw [sum_eq_single c', sum_eq_single b']
  · rw [eqv_column_bitsOf b' hc' hc', eqv_bank_bitsOf hc' hb' hb', if_pos rfl, if_pos rfl, one_mul,
      one_mul]
  · intro b hb hne
    rw [eqv_bank_bitsOf hc' hb' (mem_range.1 hb), if_neg (Ne.symm hne), mul_zero, zero_mul]
  · intro hn
    exact absurd (mem_range.2 hb') hn
  · intro c hc hne
    refine sum_eq_zero fun b _ => ?_
    rw [eqv_column_bitsOf b' hc' (by simpa using hc), if_neg (Ne.symm hne), zero_mul, zero_mul]
  · intro hn
    exact absurd (mem_range.2 (by simpa using hc')) hn

omit [Fintype E] in
theorem qb_bitsOf (h : Fits ly) {c' b' : ℕ} (hc' : c' < 2 ^ 6) (hb' : b' < 2 ^ ly.lf) (k : ℕ) :
    qb ly f (bitsOf (c' + 2 ^ 6 * b')) k =
      jf ly f k * if b' ∈ banks ly (k % 4) then eqv ly.lf (onB ly f.r) b' else 0 := by
  rw [qb_eq, ← sum_ite_eq]
  congr 1
  refine sum_congr rfl fun b hb => ?_
  rw [eqv_bank_bitsOf hc' hb' (lt_of_mem_banks h hb)]
  split_ifs <;> simp

omit [Fintype E] in
theorem sum_cell (h : Fits ly) {k c : ℕ} (hk : k < 8) (hc : c < 64) (a : Fin 64 → E) :
    ∑ j ∈ range (2 ^ (6 + ly.lf)), cell ly w f k c a (bitsOf j) = rowCell ly w f k c a := by
  have hc6 : c < 2 ^ 6 := by simpa using hc
  have := sum_rows_kind (f := f) h hk fun u b => dot a (w (u + 2 ^ ly.lu * b) c)
  unfold rowCell instOf
  rw [this, sum_range_two_pow_add, sum_eq_single c]
  · refine sum_congr rfl fun b hb => ?_
    rw [mem_range] at hb
    unfold cell dot
    rw [qb_bitsOf h hc6 hb, eqv_column_bitsOf b hc6 hc6, if_pos rfl, mul_one]
    congr 1
    simp only [trueSlices_bitsOf hc6 hb, sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun u _ => sum_congr rfl fun z _ => by ring
  · intro c' hc' hne
    refine sum_eq_zero fun b _ => ?_
    unfold cell
    rw [eqv_column_bitsOf b (mem_range.1 hc') hc6, if_neg hne, mul_zero, zero_mul]
  · intro hn
    exact absurd (mem_range.2 hc6) hn

def CarOk (f : Form E) : Prop := ∀ e ∈ f.car, e.1 < 8 ∧ ∀ c, e.2.1 = .inl c → c < 64

def laneWeights (f : Form E) (x y : Fin 5) (z : Fin 64) : E :=
  Wt f (fun z' => if z = z' then 1 else 0) x y

def lam (f : Form E) (z : Fin 64) : E := eqv 6 f.r z

theorem Wt_eq_dot (s : Fin 64 → E) (x y : Fin 5) : Wt f s x y = dot (laneWeights f x y) s :=
  Wt_eq_sum f s x y

omit [Fintype E] [CharP E 2] in
theorem shifted_zero (s : Fin 64 → E) : shifted f s 0 = dot (lam f) s := by
  unfold shifted dot lam
  exact sum_congr rfl fun z _ => by rw [add_zero, mul_comm]

theorem laneColumn_lt {k c : ℕ} {x y : Fin 5} (h : laneColumn k (lane x y) = some c) : c < 64 := by
  have hx := x.2
  have hy := y.2
  unfold laneColumn lane at h
  split_ifs at h <;> simp only [Option.some.injEq] at h <;> omega

theorem lastSum_eq (p : ℕ → E) : lastSum ly f p (trueSlices ly w f p) =
    ∑ x, ∑ y, ([0, 1, 4, 5].map fun k => (laneColumn k (lane x y)).elim 0 fun c =>
        cell ly w f k c (laneWeights f x y) p).sum +
      (f.car.map fun e => e.2.1.elim (fun c => e.2.2 * cell ly w f e.1 c (lam f) p)
        fun _ => 0).sum := by
  unfold lastSum
  congr 1
  · refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    have : Ga f (trueSlices ly w f p) x y + ∑ y', (Ga f (trueSlices ly w f p) (x + 1) y' +
        Gb f (trueSlices ly w f p) (x + 4) y') = dot (laneWeights f x y) (trueSlices ly w f p) :=
      Wt_eq_dot _ x y
    rw [this, list_map_mul]
    refine list_map_congr fun k _ => ?_
    cases laneColumn k (lane x y) with
    | none => simp
    | some c => rfl
  · rw [shifted_zero, mul_list_map]
    refine list_map_congr fun e _ => ?_
    cases e.2.1 with
    | inl c =>
      simp only [Sum.elim_inl, cell]
      ring
    | inr c => simp

theorem degIn_lastSum (i : ℕ) : DegIn 2 i fun p => lastSum ly f p (trueSlices ly w f p) := by
  simp only [lastSum_eq]
  refine DegIn.add ?_ ?_
  · refine DegIn.sum _ fun x _ => DegIn.sum _ fun y _ => DegIn.list_sum _ fun k _ => ?_
    cases laneColumn k (lane x y) with
    | none => exact (degIn_const 0).mono (by norm_num)
    | some c => exact degIn_cell k c _ i
  · refine DegIn.list_sum _ fun e _ => ?_
    cases e.2.1 with
    | inl c => exact (degIn_const e.2.2).mul (degIn_cell e.1 c _ i)
    | inr c => exact (degIn_const 0).mono (by norm_num)

def columnPart (ly : Layout) (w : ℕ → ℕ → Fin 64 → E) (f : Form E) : E :=
  ∑ x, ∑ y, ([0, 1, 4, 5].map fun k => (laneColumn k (lane x y)).elim 0 fun c =>
      rowCell ly w f k c (laneWeights f x y)).sum +
    (f.car.map fun e => e.2.1.elim (fun c => e.2.2 * rowCell ly w f e.1 c (lam f)) fun _ => 0).sum

theorem sum_lastSum (h : Fits ly) (hf : CarOk f) :
    ∑ j ∈ range (2 ^ (6 + ly.lf)), lastSum ly f (bitsOf j) (trueSlices ly w f (bitsOf j)) =
      columnPart ly w f := by
  simp only [lastSum_eq]
  unfold columnPart
  rw [sum_add_distrib]
  congr 1
  · rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_list_map]
    refine list_map_congr fun k hk => ?_
    have hk8 : k < 8 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      omega
    cases hc : laneColumn k (lane x y) with
    | none => simp
    | some c => exact sum_cell h hk8 (laneColumn_lt hc) _
  · rw [sum_list_map]
    refine list_map_congr fun e he => ?_
    cases hc : e.2.1 with
    | inl c =>
      simp only [Sum.elim_inl]
      rw [← mul_sum, sum_cell h (hf e he).1 ((hf e he).2 c hc)]
    | inr c => simp

theorem laneColumn_none {k : ℕ} (l : ℕ) (h0 : k ≠ 0) (h1 : k ≠ 1) (h4 : k ≠ 4) (h5 : k ≠ 5) :
    laneColumn k l = none := by
  unfold laneColumn
  rw [if_neg h0, if_neg h1, if_neg (by omega)]

theorem Wt_Si_zero (k n : ℕ) (x y : Fin 5) : Wt f (Si w k n 0 x y) x y =
    ([0, 1, 4, 5].map fun k' => if k = k' then
      (laneColumn k' (lane x y)).elim 0 fun c => dot (laneWeights f x y) (w n c) else 0).sum := by
  have hS : Wt f (Si w k n 0 x y) x y =
      (laneColumn k (lane x y)).elim 0 fun c => dot (laneWeights f x y) (w n c) := by
    rw [Wt_eq_dot]
    unfold Si
    split_ifs with hk
    · unfold run S0
      cases laneColumn k (lane x y) with
      | none => simp [dot]
      | some c => rfl
    · rw [laneColumn_none _ (by omega) (by omega) (by omega) (by omega)]
      simp [dot]
  rw [hS]
  by_cases h0 : k = 0
  · subst h0; simp
  by_cases h1 : k = 1
  · subst h1; simp
  by_cases h4 : k = 4
  · subst h4; simp
  by_cases h5 : k = 5
  · subst h5; simp
  rw [laneColumn_none _ h0 h1 h4 h5]
  simp [h0, h1, h4, h5]

omit [Fintype E] [CharP E 2] in
theorem sum_carVal (k n : ℕ) : ∑ z : Fin 64, eqv 6 f.r z * carVal w f.car k n z =
    (f.car.map fun e => if k = e.1 then
      e.2.2 * e.2.1.elim (fun c => dot (lam f) (w n c)) (fun c => dot (lam f) (bitOf c))
      else 0).sum := by
  unfold carVal
  simp only [mul_list_map]
  rw [sum_list_map]
  refine list_map_congr fun e _ => ?_
  by_cases hk : e.1 = k
  · simp only [if_pos hk, if_pos hk.symm]
    cases e.2.1 <;> simp only [Sum.elim_inl, Sum.elim_inr, dot, lam, mul_sum] <;>
      exact sum_congr rfl fun z _ => by ring
  · simp only [if_neg hk, if_neg (Ne.symm hk), mul_zero, sum_const_zero]

omit [Fintype E] in
theorem sum_rows_const (h : Fits ly) {k : ℕ} (hk : k < 8) (v : E) :
    ∑ t ∈ range (2 ^ ly.fv), eqT ly f.r t * (if kindOf ly t = k then v else 0) =
      jf ly f k * (∑ b ∈ banks ly (k % 4), eqv ly.lf (onB ly f.r) b) * v := by
  rw [sum_rows_kind h hk fun _ _ => v, ← sum_mul, ← sum_mul, sum_eqv, one_mul, ← mul_sum,
    ← sum_filter]
  congr 3
  ext b
  simp only [mem_filter, mem_range]
  exact ⟨fun hb => hb.2, fun hb => ⟨lt_of_mem_banks h hb, hb⟩⟩

theorem formValue_zero (h : Fits ly) (hf : CarOk f) :
    formValue ly w 0 f = columnPart ly w f + known ly f := by
  unfold formValue columnPart known
  simp only [mul_add, sum_add_distrib, adjoint, Wt_Si_zero, sum_carVal]
  rw [add_assoc, ← List.sum_map_add]
  congr 1
  · simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    simp only [mul_list_map]
    rw [sum_list_map]
    refine list_map_congr fun k _ => ?_
    cases laneColumn k (lane x y) with
    | none => simp
    | some c => rfl
  · simp only [mul_list_map]
    rw [sum_list_map]
    refine list_map_congr fun e he => ?_
    cases e.2.1 with
    | inl c =>
      simp only [Sum.elim_inl, mul_zero, add_zero, rowCell, mul_sum]
      refine sum_congr rfl fun t _ => ?_
      split_ifs <;> ring
    | inr c =>
      simp only [Sum.elim_inr, zero_add]
      rw [sum_rows_const h (hf e he).1]
      unfold dot lam
      congr 2
      exact sum_congr rfl fun z _ => mul_comm _ _

def rpOf (ly : Layout) (f : Form E) (p : ℕ → E) : ℕ → E := fun i =>
  if i < ly.lu then onU ly f.r i else if i < ly.lu + 6 + ly.lf then p (i - ly.lu) else 0

theorem phys_eq {u c : ℕ} (b : ℕ) (hu : u < 2 ^ ly.lu) (hc : c < 64) :
    ly.phys (c + 64 * (u + 2 ^ ly.lu * b)) = u + 2 ^ ly.lu * (c + 2 ^ 6 * (b + 2 ^ ly.lf * 0)) := by
  unfold Layout.phys
  rw [Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt hc, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc,
    Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hu]
  simp

omit [Fintype E] [CharP E 2] in
theorem eqv_add_of_lt {m a : ℕ} (n : ℕ) (p : ℕ → E) (b : ℕ) (ha : a < 2 ^ m) :
    eqv (m + n) p (a + 2 ^ m * b) = eqv m p a * eqv n (fun i => p (m + i)) b := by
  rw [eqv_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha,
    Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt ha, zero_add]

omit [Fintype E] in
theorem sum_rp (h : Fits ly) (p g : ℕ → E) :
    ∑ y ∈ range (2 ^ ly.mu), eqv ly.mu (rpOf ly f p) y * g y =
      ∑ c ∈ range 64, ∑ b ∈ range (2 ^ ly.lf), eqv 6 p c * eqv ly.lf (fun i => p (6 + i)) b *
        ∑ u ∈ range (2 ^ ly.lu), eqv ly.lu (onU ly f.r) u *
          g (ly.phys (c + 64 * (u + 2 ^ ly.lu * b))) := by
  obtain ⟨-, -, -, hlu, -, hb⟩ := h
  have hlf : ly.lf ≤ ly.mu - 6 - ly.lu := (Nat.clog_le_iff_le_pow (by norm_num)).2 hb
  obtain ⟨m, hm⟩ : ∃ m, ly.mu = ly.lu + (6 + (ly.lf + m)) := ⟨ly.mu - 6 - ly.lu - ly.lf, by omega⟩
  rw [hm, sum_range_two_pow_add]
  simp only [mul_sum]
  rw [show range 64 = range (2 ^ 6) by norm_num]
  have swap : ∀ F : ℕ → ℕ → ℕ → E,
      ∑ c ∈ range (2 ^ 6), ∑ b ∈ range (2 ^ ly.lf), ∑ u ∈ range (2 ^ ly.lu), F c b u =
      ∑ u ∈ range (2 ^ ly.lu), ∑ c ∈ range (2 ^ 6), ∑ b ∈ range (2 ^ ly.lf), F c b u := by
    intro F
    rw [sum_comm (s := range (2 ^ ly.lu))]
    exact sum_congr rfl fun c _ => sum_comm
  rw [swap]
  refine sum_congr rfl fun u hu => ?_
  rw [sum_range_two_pow_add]
  refine sum_congr rfl fun c hc => ?_
  rw [sum_range_two_pow_add]
  refine sum_congr rfl fun b hb' => ?_
  rw [mem_range] at hu hc hb'
  have hval : ∀ e < 2 ^ m, eqv (ly.lu + (6 + (ly.lf + m))) (rpOf ly f p)
      (u + 2 ^ ly.lu * (c + 2 ^ 6 * (b + 2 ^ ly.lf * e))) =
      eqv ly.lu (onU ly f.r) u * (eqv 6 p c * (eqv ly.lf (fun i => p (6 + i)) b *
        if e = 0 then 1 else 0)) := by
    intro e he
    rw [eqv_add_of_lt _ _ _ hu, eqv_add_of_lt _ _ _ hc, eqv_add_of_lt _ _ _ hb', ← eqv_zero he]
    congr 1
    · exact eqv_congr (fun i hi => if_pos hi) _
    congr 1
    · refine eqv_congr (fun i hi => ?_) _
      unfold rpOf
      rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
    congr 1
    · refine eqv_congr (fun i hi => ?_) _
      unfold rpOf
      rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
    · refine eqv_congr (fun i _ => ?_) _
      unfold rpOf
      rw [if_neg (by omega), if_neg (by omega)]
  rw [sum_eq_single 0]
  · rw [hval 0 (by positivity), if_pos rfl, phys_eq b hu (by simpa using hc)]
    ring
  · intro e he hne
    rw [hval e (mem_range.1 he), if_neg hne]
    ring
  · intro hn
    exact absurd (mem_range.2 (by positivity)) hn

omit [Fintype E] in
theorem slices_iff (h : Fits ly) {K : Type} [Field K] [Algebra (ZMod 2) K]
    (β : Module.Basis (Fin 64) (ZMod 2) K) (W : ℕ → K) (p : ℕ → E) (s : Fin 64 → E) :
    s = trueSlices ly (wordsIn ly β W) f p ↔ Slices β ly.mu W (rpOf ly f p) s := by
  unfold Slices
  simp only [sum_rp h]
  exact funext_iff

theorem tracks_lincheck (hB : Bounds E D κ δ) (h : Fits ly) {K : Type} [Field K]
    [Algebra (ZMod 2) K] (β : Module.Basis (Fin 64) (ZMod 2) K) (W : ℕ → K) (f : Form E)
    (hf : CarOk f) :
    Tracks κ δ (f.claim = formValue ly (wordsIn ly β W) 0 f) (fun o => Slices β ly.mu W o.1 o.2)
      (lincheck ly f) := by
  have hr := tracks_rounds (κ := κ) (δ := δ) (round := fun _ => column) (fun _ => 1) (fun _ => 1)
    (fun _ => 2) (6 + ly.lf) (fun _ _ claim g hg => tracks_column hB claim g hg)
    (fun p => lastSum ly f p (trueSlices ly (wordsIn ly β W) f p)) (fun k _ => degIn_lastSum k)
    (f.claim + known ly f)
  simp only [ite_self, prod_const_one, one_mul] at hr
  rw [sum_lastSum h hf] at hr
  refine (hr.congr (R' := fun o => o.1 = lastSum ly f o.2 (trueSlices ly (wordsIn ly β W) f o.2))
    ?_ fun _ => Iff.rfl).bind fun o => ?_
  · rw [formValue_zero h hf]
    constructor
    · intro e
      rw [← e, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    · intro e
      rw [e, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  · refine tracks_send
      (Q := fun s => lastSum ly f o.2 s = o.1 ∧ s = trueSlices ly (wordsIn ly β W) f o.2)
      (fun s => tracks_check (tracks_ret (slices_iff h β W o.2 s))) ?_
    exact ⟨fun e => ⟨_, e.symm, rfl⟩, fun ⟨s, e, hs⟩ => by rw [← e, hs]⟩

def Always {S : Type} (I : S → Prop) : Prot S → Prop
  | .done none => True
  | .done (some s) => I s
  | .send _ k => ∀ m, Always I (k m)
  | .chal _ _ k => ∀ c, Always I (k c)

section Always
variable {S T : Type}

theorem Always.bind {I : S → Prop} {J : T → Prop} {q : S → Prot T} (hq : ∀ s, I s → Always J (q s)) :
    ∀ {p : Prot S}, Always I p → Always J (p.bind q)
  | .done none, _ => trivial
  | .done (some s), h => hq s h
  | .send _ _, h => fun m => Always.bind hq (h m)
  | .chal _ _ _, h => fun c => Always.bind hq (h c)

theorem always_true : ∀ p : Prot S, Always (fun _ => True) p
  | .done none => trivial
  | .done (some _) => trivial
  | .send _ k => fun m => always_true (k m)
  | .chal _ _ k => fun c => always_true (k c)

theorem always_bind {J : T → Prop} (p : Prot S) {q : S → Prot T} (hq : ∀ s, Always J (q s)) :
    Always J (p.bind q) := Always.bind (fun s _ => hq s) (always_true p)

theorem always_check {I : S → Prop} {b : Prop} [Decidable b] {k : Prot S} (h : Always I k) :
    Always I (check b k) := by
  unfold check
  split_ifs
  · exact h
  · trivial

theorem bind_congr_of_always {I : S → Prop} {q q' : S → Prot T} (hq : ∀ s, I s → q s = q' s) :
    ∀ {p : Prot S}, Always I p → p.bind q = p.bind q'
  | .done none, _ => rfl
  | .done (some s), h => hq s h
  | .send M _, h => congrArg (Prot.send M) (funext fun m => bind_congr_of_always hq (h m))
  | .chal C μ _, h => congrArg (Prot.chal C μ) (funext fun c => bind_congr_of_always hq (h c))

theorem Tracks.bind_of_always {I : S → Prop} {P : Prop} {R : S → Prop} {R' : T → Prop} {p : Prot S}
    {q : S → Prot T} (hp : Tracks κ δ P R p) (hI : Always I p)
    (good : Prot T) (hgood : ¬ Doomed (ENNReal.ofReal δ) R' good)
    (hq : ∀ s, I s → Tracks κ δ (R s) R' (q s)) : Tracks κ δ P R' (p.bind q) := by
  rw [bind_congr_of_always (q' := fun s => if I s then q s else check (R s) good)
    (fun s hs => (if_pos hs).symm) hI]
  refine hp.bind fun s => ?_
  split_ifs with hs
  · exact hq s hs
  · exact ⟨fun hR => doomed_check.2 fun h => absurd h hR, fun hR hd => hgood (doomed_check.1 hd hR)⟩

end Always

omit [Field E] [Fintype E] [CharP E 2] in
theorem constants_ok (i : ℕ) (v : E) :
    ∀ e ∈ constants i v, e.1 < 8 ∧ ∀ c, e.2.1 = .inl c → c < 64 := by
  intro e he
  simp only [constants, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> simp

omit [Fintype E] [CharP E 2] in
theorem topCarried_ok (v : Fin 5 → E) (η : E) (r : ℕ → E) :
    ∀ e ∈ topCarried ly v η r, e.1 < 8 ∧ ∀ c, e.2.1 = .inl c → c < 64 := by
  intro e he
  simp only [topCarried, List.mem_append, List.mem_flatMap] at he
  rcases he with (⟨y, -, x, -, he⟩ | he) | he
  · have hx := x.2
    have hy := y.2
    have hl : lane x y < 25 := by unfold lane; omega
    rcases he with (he | he) | he
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> simp <;> omega
    · split_ifs at he with h7
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> simp <;> omega
      · simp at he
    · split_ifs at he with h17
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        subst he
        simp
        omega
      · simp at he
  · split_ifs at he
    · simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at he
      obtain ⟨y, hy, rfl | rfl | rfl⟩ := he <;> simp <;> omega
    · simp at he
  · exact constants_ok _ _ e he

omit [CharP E 2] in
theorem always_top : Always CarOk (top (E := E) ly) := by
  exact fun _ => always_check (always_bind _ fun o => always_bind _ fun c => topCarried_ok _ _ _)

omit [CharP E 2] in
theorem always_lower (i : ℕ) (f : Form E) (hf : CarOk f) : Always CarOk (lower ly i f) := by
  refine always_bind _ fun o => always_bind _ fun c => ?_
  intro e he
  rcases List.mem_append.1 he with he | he
  · obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    exact hf e' he'
  · exact constants_ok _ _ e he

omit [CharP E 2] in
theorem always_layers : ∀ (l : List ℕ) {p : Prot (Form E)}, Always CarOk p →
    Always CarOk (l.foldl (fun p i => p.bind (lower ly i)) p)
  | [], _, h => h
  | i :: l, _, h => always_layers l (Always.bind (always_lower i) h)

theorem tracks_then_lincheck (hB : Bounds E D κ δ) (h : Fits ly) {K : Type} [Field K]
    [Algebra (ZMod 2) K] (β : Module.Basis (Fin 64) (ZMod 2) K) (W : ℕ → K) {P : Prop}
    (hp : Tracks κ δ P (fun g => g.claim = formValue ly (wordsIn ly β W) 0 g)
      ([4, 3, 2, 1, 0].foldl (fun p i => p.bind (lower ly i)) (top (E := E) ly))) :
    Tracks κ δ P (fun o => Slices β ly.mu W o.1 o.2) (step3 (E := E) ly) :=
  hp.bind_of_always (always_layers _ always_top)
    (ret (0, fun z => ∑ y ∈ range (2 ^ ly.mu), eqv ly.mu 0 y * if bit β (W y) z = 1 then 1 else 0))
    (fun hd => doomed_ret.1 hd fun _ => rfl) (tracks_lincheck hB h β W)

end Aggregate.Iop.Keccak
