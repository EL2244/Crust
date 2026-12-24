import Cost.Proof.Nilas.Cells
/-! # The routines for queries, as circuits -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Nilas
open Classical Common _root_.Nilas Val Cost.Mldsa Cost.Ladder Finset Function
open Cost.Short (pairOf)
open Data (code)
open Circuit Shape
variable {Λ : Lent} {a g k n : ℕ}

theorem depth_none : ∀ n, depth n .none = 0 | 0 | _ + 1 => rfl
theorem depth_succ (d : Need) : depth (n + 1) d ≤ depth n d.snd + 1 := by cases d <;> first | exact Nat.zero_le _ | exact le_rfl
theorem depth_sub : ∀ {n} {d e : Need}, d.Sub e → depth n d ≤ depth n e
  | 0, _, _, _ => le_rfl
  | n + 1, .none, _, _ => Nat.zero_le _
  | n + 1, .all, .none, h | n + 1, .part .., .none, h => h.elim
  | n + 1, .all, .all, _ => le_rfl
  | n + 1, .all, .part .., h => h.elim
  | n + 1, .part .., .all, h | n + 1, .part .., .part .., h => Nat.succ_le_succ (depth_sub h.parts.2)
theorem depth_trim (t : Shape) : ∀ n d, depth n ((entries n t).trim d) ≤ depth n d
  | 0, _ => le_rfl
  | n + 1, .none => le_rfl
  | n + 1, .all | n + 1, .part .. => Nat.succ_le_succ (depth_trim t n _)
theorem reads_reg' (w : ℕ) (d : Need) : (reg w).reads d ≤ w + 2 := by
  have := reads_cell w (known (num 0)) (known (num 0)) d
  have : d.cut (w + 1) ≤ w + 1 := (Need.sub_all d).cut
  simp only [reads_known, reg] at *; omega
theorem whole_node (x y : Shape) : (node x y).whole = x.whole + y.whole + 2 := by
  simp only [Shape.whole, Shape.reads, Shape.text, Need.fst, Need.snd]; omega
theorem whole_reg (w : ℕ) : (reg w).whole = w + 5 + w / 2 ^ 64 := by
  simp only [Shape.whole, Shape.reads, Shape.text, Need.fst, Need.snd, Need.cut, Val.size, Nat.size_zero]; omega
theorem whole_num (w : ℕ) : (known (num w)).whole = w.size + 1 := Nat.zero_add _
theorem reads_entries : ∀ n d, (entries n (reg k)).reads d ≤ (k + 3) * depth n d
  | 0, d => (reads_known _ d).le.trans (Nat.zero_le _)
  | n + 1, .none => le_rfl
  | n + 1, .all => by have := reads_entries n .all; have := reads_reg' k .all; simp only [entries, Shape.reads, depth, Need.fst, Need.snd, Nat.mul_succ] at *; omega
  | n + 1, .part _ x y => by have := reads_entries n y; have := reads_reg' k x; change (reg k).reads x + (entries n (reg k)).reads y + 1 ≤ (k + 3) * (depth n y + 1); rw [Nat.mul_succ]; omega
theorem text_entries (h : k < 2 ^ 64) : ∀ n, (entries n (reg k)).text = 4 * n + 1
  | 0 => rfl
  | n + 1 => by have := text_entries h n; simp only [entries, Shape.text, Val.size, Nat.size_zero, Nat.div_eq_of_lt h] at *; omega
theorem join_reg (w : ℕ) : (reg w).join (reg w) = reg w := by simp [Shape.join, Shape.orVal, Shape.orNum, Shape.width, Shape.left, Shape.right]
theorem join_entries : ∀ n, (entries n (reg k)).join (entries n (reg k)) = entries n (reg k)
  | 0 => by simp [entries, Shape.join, Shape.orVal, Shape.orNum]
  | n + 1 => by simp only [entries, Shape.join, Shape.around, Shape.left, Shape.right, join_reg, join_entries n]; rfl
theorem lays_id {t : Shape} : Lays Λ a g .id t t 1 (fun _ => 0) id := lays_of rfl le_rfl fun _ _ => ⟨le_rfl, .refl _⟩
theorem lays_key {T : Val} {u x y : Shape} (h : (node x y).size ≤ keyBits) : Lays Λ a g (.op .get) (node (.table T u) (node x y)) u ((node x y).text + 1)
    (fun d => ((node x y).whole + u.reads d + 2 * a) * a) fun _ => .all :=
  lays_of (if_neg (not_lt.2 h)) le_rfl fun d _ => ⟨le_rfl, Need.sub_all _⟩
/-- A call of a further oracle, from its code. -/
abbrev askSide : Code := .comp .ask (.pair (.num 1) .id)
theorem lays_side {j : ℕ} {x y u : Shape} (h : Λ.out none (node (known (num 1)) (node (known (num j)) (node x y))) = some u) :
    let t := node (known (num 1)) (node (known (num j)) (node x y))
    Lays Λ a g askSide (node (known (num j)) (node x y)) u 5
      (fun d => t.whole + Λ.fee none t u d + g * ((t.size - 1) / 1088 + max 1 (Λ.squeeze none t u d))) fun _ => .all :=
  lays_free ((lays_num (k := 1)).pair lays_id) (lays_ask h)
/-- The shapes of a query's fields and of its answer. -/
abbrev fields (ℓ : ℕ) : Shape := node (reg 513) (node (reg (ℓ + 1)) (reg 385))
abbrev valued (n k : ℕ) : Shape := node (reg 513) (entries n (reg k))
abbrev place (n k : ℕ) : Shape := Shape.cell 0 (known (num 1)) (valued n k)
theorem reads_valued (d : Need) : (valued n k).reads d ≤ 516 + (k + 3) * depth n d.snd := by
  have := reads_reg' 513 d.fst; have := reads_entries (k := k) n d.snd
  cases d <;> first | exact Nat.zero_le _ | (change (reg 513).reads _ + (entries n (reg k)).reads _ + 1 ≤ _; omega)
theorem reads_place (d : Need) : (place n k).reads d ≤ 518 + (k + 3) * depth n d.snd.snd := by
  have := reads_cell 0 (known (num 1)) (valued n k) d
  have := reads_valued (n := n) (k := k) d.snd
  have : d.cut (0 + 1) ≤ 1 := (Need.sub_all d).cut
  simp only [reads_known, place] at *; omega
theorem trim_place (d : Need) : depth n ((place n k).trim d).snd.snd ≤ depth n d.snd.snd := by
  have := depth_trim (reg k) n d.snd.snd
  rcases d with _ | _ | ⟨_, _, _ | _ | _⟩ <;> first | exact le_rfl | exact this
theorem look_lays (hk : k < 2 ^ 64) (hn : n ≤ 1536) (ℓ : ℕ) (T : Val) : Lays Λ a g cellLook (node (fields ℓ) (.table T (place n k))) (place n k) (ℓ / 2 ^ 62 + 6300)
    (fun d => (1450 + (k + 3) * depth n d.snd.snd + 2 * a) * a + ℓ + 520 + (k + 3) * depth n d.snd.snd) fun _ => .all := by
  have s : Nat.size 8 = 4 := by decide
  have spot := lays_free (lays_free (lays_fst (L := Λ) (a := a) (g := g) (x := fields ℓ) (y := .table T (place n k))) lays_snd) lays_fst
  have test := lays_free (spot.pair (lays_num (k := 8))) lays_shr
  have low := lays_free (spot.pair (lays_num (k := 8))) lays_low
  rw [show min (ℓ + 1) 8 = min ℓ 7 + 1 by omega] at low
  have read := lays_free (lays_snd.pair ((lays_free lays_fst lays_fst).pair (low.pair (lays_free (lays_free lays_fst lays_snd) lays_snd))))
    (lays_key (x := reg 513) (y := node (reg (min ℓ 7 + 1)) (reg 385)) (by simp only [Shape.size, Val.size, Nat.size_zero, keyBits]; omega))
  have key : (node (reg 513) (node (reg (min ℓ 7 + 1)) (reg 385))).whole ≤ 930 := by
    simp only [Shape.whole, Shape.reads, Shape.text, Need.fst, Need.snd, Need.cut, Val.size, Nat.size_zero]; omega
  have txt : (node (reg 513) (node (reg (min ℓ 7 + 1)) (reg 385))).text ≤ 11 := by simp only [Shape.text, Val.size, Nat.size_zero]; omega
  rcases le_or_gt ℓ 7 with l | l
  · rw [show ℓ + 1 - 8 = 0 by omega] at test
    refine (test.zero read).mono (by omega) (fun d => ?_) fun _ => trivial
    have := reads_place (n := n) (k := k) d
    exact (Nat.mul_le_mul_right a (by omega)).trans (Nat.le_add_right_of_le (Nat.le_add_right_of_le (Nat.le_add_right _ _)))
  · obtain ⟨j, rfl⟩ : ∃ j, ℓ = 8 + j := ⟨ℓ - 8, by omega⟩
    rw [show 8 + j + 1 - 8 = j + 1 by omega] at test
    have e : (known (num 0)).join (place n k) = place n k := by simp [Shape.join, Shape.orVal, Shape.orNum, Shape.width, Shape.left, Shape.right]
    have h := Lays.test (w := j + 1) test (lays_num (k := 0)) read
    rw [e] at h
    have tx : (place n k).text = 4 * n + 8 := by simp only [Shape.text, text_entries hk, Val.size, Nat.size_zero, Nat.size_one]; omega
    refine h.mono (by rw [tx]; simp only [Shape.text, Val.size, Nat.size_zero] at *; omega) (fun d => ?_) fun _ => Need.sub_all _
    have := reads_place (n := n) (k := k) d; have := reads_place (n := n) (k := k) ((place n k).trim d); have := Nat.mul_le_mul_left (k + 3) (trim_place (n := n) (k := k) d)
    have := Nat.mul_le_mul_right a (show (node (reg 513) (node (reg (min (8 + j) 7 + 1)) (reg 385))).whole + (place n k).reads ((place n k).trim d) + 2 * a ≤
      1450 + (k + 3) * depth n d.snd.snd + 2 * a by omega)
    omega
/-- The two private calls. F m bounds the fee and the permutations of a pad of which m entries are read. -/
theorem fresh_lays (ℓ : ℕ) (t : Shape) {dig pad : ℕ} {F : ℕ → ℕ} (hd : dig < 16) (hp : pad < 16)
    (h : ∀ y, Λ.out none (node (known (num 1)) (node (known (num dig)) y)) = some (reg 513) ∧ ∀ d,
      Λ.fee none (node (known (num 1)) (node (known (num dig)) y)) (reg 513) d ≤ 515 ∧ Λ.squeeze none (node (known (num 1)) (node (known (num dig)) y)) (reg 513) d = 1)
    (h' : ∀ y, Λ.out none (node (known (num 1)) (node (known (num pad)) y)) = some (entries n (reg k)) ∧ ∀ d,
      Λ.fee none (node (known (num 1)) (node (known (num pad)) y)) (entries n (reg k)) d +
        g * max 1 (Λ.squeeze none (node (known (num 1)) (node (known (num pad)) y)) (entries n (reg k)) d) ≤ F (depth n d)) :
    Lays Λ a g (cellFresh dig pad askSide) (node (fields ℓ) t) (valued n k) 50
      (fun d => g * (2 * ((ℓ + 1040) / 1088) + 1) + F (depth n d.snd) + 2 * ℓ + ℓ / 2 ^ 62 + 3000) fun _ => .all := by
  have s : dig.size ≤ 4 := Nat.size_le.2 hd; have s' : pad.size ≤ 4 := Nat.size_le.2 hp
  have one := (lays_id (Λ := Λ) (a := a) (g := g)).pair (lays_free ((lays_num (k := dig)).pair (lays_fst (x := fields ℓ) (y := t))) (lays_side (h _).1))
  have fld := lays_free (lays_fst (L := Λ) (a := a) (g := g) (x := node (fields ℓ) t) (y := reg 513)) lays_fst
  have two := lays_snd.pair (lays_free ((lays_num (k := pad)).pair ((lays_free fld lays_fst).pair ((lays_free (lays_free fld lays_snd) lays_fst).pair lays_snd)))
    (lays_side (h' _).1))
  refine (one.comp (N := fun _ => g * ((ℓ + 1040) / 1088 + 1) + ℓ + ℓ / 2 ^ 63 + 1500) (M := fun _ => .all) two fun d e _ => ⟨?_, Need.sub_all _⟩).mono (by omega)
    (fun d => ?_) fun _ => trivial
  · have := (h (node (reg 513) (node (reg (ℓ + 1)) (reg 385)))).2 e.snd
    rw [this.2]
    have := Nat.mul_le_mul_left g (show ((node (known (num 1)) (node (known (num dig)) (node (reg 513) (node (reg (ℓ + 1)) (reg 385))))).size - 1) / 1088 + max 1 1 ≤ (ℓ + 1040) / 1088 + 1 by
      simp only [Shape.size, Val.size, Nat.size_zero, Nat.size_one]; omega)
    simp only [whole_node, whole_reg, whole_num, Nat.size_one]; omega
  · let z := node (known (num 1)) (node (known (num pad)) (node (reg 513) (node (reg (ℓ + 1)) (reg 513))))
    have f : Λ.fee none z _ _ + g * max 1 (Λ.squeeze none z _ _) ≤ _ := (h' _).2 d.snd
    have := Nat.mul_le_mul_left g (show (z.size - 1) / 1088 ≤ (ℓ + 1040) / 1088 by
      simp only [z, Shape.size, Val.size, Nat.size_zero, Nat.size_one]; omega)
    have w : z.whole ≤ ℓ + ℓ / 2 ^ 63 + 1100 := by simp only [z, whole_node, whole_reg, whole_num, Nat.size_one]; omega
    change 0 + (z.whole + Λ.fee none z (entries n (reg k)) d.snd + g * ((z.size - 1) / 1088 + max 1 (Λ.squeeze none z (entries n (reg k)) d.snd))) +
      (g * ((ℓ + 1040) / 1088 + 1) + ℓ + ℓ / 2 ^ 63 + 1500) ≤ _
    rw [Nat.mul_add g (2 * _), Nat.mul_left_comm g 2, Nat.mul_add, Nat.mul_add]; omega
theorem read_lays (hk : k < 2 ^ 64) (hn : n ≤ 1536) (ℓ : ℕ) (T : Val) {dig pad : ℕ} {N : ℕ → ℕ} (mono : Monotone N)
    (fresh : Lays Λ a g (cellFresh dig pad askSide) (node (fields ℓ) (.table T (place n k))) (valued n k) 50 (fun d => N (depth n d.snd)) fun _ => .all) :
    ∃ u, Lays Λ a g (cellRead dig pad askSide) (node (fields ℓ) (.table T (place n k))) u (ℓ / 2 ^ 62 + 19000)
      (fun d => (1450 + (k + 3) * depth n d.snd + 2 * a) * a + N (depth n d.snd) + ℓ + 1050 + 2 * ((k + 3) * depth n d.snd)) fun _ => .all := by
  let t := node (fields ℓ) (.table T (place n k)); let u := Shape.cell 0 (reg 513) (entries n (reg k))
  have inner : Lays Λ a g .snd (place n k) u 1 (fun _ => 0) fun d => .part 1 .none d :=
    lays_of (i := 0) (k := fun d => (0, .part 1 .none d)) (by
      simp [lay, u, Shape.part, Shape.right, Shape.orNum, Shape.width, Shape.left]) le_rfl fun _ _ => ⟨le_rfl, .refl _⟩
  have x := (lays_snd (x := t)).comp (N := fun _ => 0) (M := fun d => .part 1 .none (.part 1 .none d)) inner fun _ _ h => ⟨le_rfl, le_rfl, trivial, h⟩
  have y := (lays_fst (L := Λ) (a := a) (g := g) (x := t) (y := place n k)).comp (N := fun _ => 0) (M := fun _ => .part 1 .all .none) fresh
    fun _ _ _ => ⟨le_rfl, le_rfl, Need.sub_all _, trivial⟩
  have e : u.join (valued n k) = u := by simp only [u, Shape.join, Shape.width, Shape.left, Shape.right, join_reg, join_entries]; rfl
  have h := Lays.test (w := 0) lays_snd x y
  rw [e] at h
  have tr (d : Need) : depth n (u.trim d).snd ≤ depth n d.snd := by
    have := depth_trim (reg k) n d.snd
    cases d <;> first | exact le_rfl | exact this
  have rd (d : Need) : u.reads d ≤ 517 + (k + 3) * depth n d.snd := by
    have := reads_cell 0 (reg 513) (entries n (reg k)) d
    have := reads_reg' 513 d.fst; have := reads_entries (k := k) n d.snd
    have : d.cut (0 + 1) ≤ 1 := (Need.sub_all d).cut
    simp only [u]; omega
  have pick := h.mono (m' := 12400) (n' := fun d => N (depth n d.snd) + 520 + (k + 3) * depth n d.snd) (K' := fun d => .part 1 .all (.part 1 .none (u.trim d)))
    (by simp only [u, Shape.text, text_entries hk, Val.size, Nat.size_zero]; omega) (fun d => by have := mono (tr d); have := rd d; omega) fun d =>
    Need.union_sub ⟨le_rfl, trivial, le_rfl, trivial, Need.none_sub _⟩ (Need.union_sub ⟨le_rfl, trivial, .refl _⟩ ⟨le_rfl, trivial, trivial⟩)
  refine ⟨u, ((lays_id.pair (look_lays hk hn ℓ T)).comp (M := fun _ => .all)
    (N := fun d => (1450 + (k + 3) * depth n d.snd + 2 * a) * a + ℓ + 520 + (k + 3) * depth n d.snd) pick fun d e h => ⟨?_, Need.sub_all _⟩).mono
    (by omega) (fun d => by omega) fun _ => trivial⟩
  have := Nat.mul_le_mul_left (k + 3) ((depth_sub (n := n) h.parts.2.parts.2.parts.2).trans (tr d))
  have := Nat.mul_le_mul_right a (show 1450 + (k + 3) * depth n e.snd.snd.snd + 2 * a ≤ 1450 + (k + 3) * depth n d.snd + 2 * a by omega)
  omega
end Cost.Nilas
