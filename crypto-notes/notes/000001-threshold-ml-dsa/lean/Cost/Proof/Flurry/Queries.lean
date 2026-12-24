import Cost.Proof.Flurry.Plan
import Cost.Proof.Range.Queries
/-! # The routines for queries in the lattice solvers -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Flurry
open Classical Common _root_.Flurry _root_.Flurry.Setup Val Cost.Mldsa Cost.Ladder Finset Function
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth)
open Cost.Nilas.Core (nth setAt setVal run_setAt)
open Cost.Range (toll library wire toll_mono)
open Data (code)
open Circuit Shape
open Common.Ladder (Written)
open Cost.Nilas (askSide lays_id lays_key lays_side reads_reg' depth_sub text_entries join_entries join_reg whole_node whole_reg whole_num wired_of lays_called)
open Cost.Range (halves valued place reach reach_sub trim_halves reads_halves reads_place blocks blocks' blocks_mono blocks'_mono onH bare)
variable {Λ : Lent} {a g k n : ℕ} {F : Form} {G : Setting} {M : Reduction}

/-- On (the code of a context and an opening, the table). -/
def look : Code := .ite (ap .shr (.comp .fst (.comp .snd (.comp .fst .fst))) (.num 513)) (.num 0) (ap .get .snd (.pair (.pair (.comp .fst (.comp .fst .fst))
  (.pair (ap .low (.comp .fst (.comp .snd (.comp .fst .fst))) (.num 513)) (.comp .snd (.comp .snd (.comp .fst .fst))))) (.comp .snd .fst)))
def fresh : Code := .comp (.pair .snd (.comp askSide (.pair (.num 2) (.pair (.comp .fst (.comp .fst .fst)) .snd))))
  (.pair .id (.comp .fst (.comp askSide (.pair (.num 1) (.pair (.num 0) .fst)))))
def cellRead : Code := .comp (.ite .snd (.comp .snd .snd) (.comp fresh .fst)) (.pair .id look)
/-- On (the input of `G` or of `H`, the value that holds the tables). -/
def tableG : Code := .ite (.comp .fst .fst) (.comp askSide (.pair (.num 1) .fst)) (.comp cellRead (.pair (.comp .snd .fst) (.comp .fst (.comp .snd .snd))))
def tableH : Code := .comp overlayCode (.pair .fst (.comp .fst (.comp .fst .snd)))
def tableAns : Code := .ite (.comp .fst .fst) (.comp tableG (.pair (.comp .snd .fst) (.comp .fst .snd))) (.comp readCode (.pair .fst (.comp .fst (.comp .fst .snd))))
instance : Sized tableG 300 := ⟨by decide +kernel⟩
instance : Sized tableH 100 := ⟨by decide +kernel⟩
instance : Sized tableAns 500 := ⟨by decide +kernel⟩
theorem plain_table : Cost.Plain anyCall tableAns 2 :=
  Plain.mono (by unfold tableAns tableG cellRead fresh look; infer_instance) (by decide)

/-! ## As circuits -/
abbrev spot (j ℓ : ℕ) : Shape := node (node (known (num j)) (node (reg (ℓ + 1)) (reg 7))) (reg 385)
theorem look_lays (hk : k < 32) (hn : n ≤ 1536) (h0 : 0 < n) {j : ℕ} (hj : j < 2) (ℓ : ℕ) (T : Val) : Lays Λ a g look (node (spot j ℓ) (.table T (place n k))) (place n k)
    (ℓ / 2 ^ 62 + 12500) (fun d => (1500 + reach n k d.snd.snd + 2 * a) * a + ℓ + 530 + reach n k d.snd.snd) fun _ => .all := by
  have s : Nat.size 513 = 10 := by decide +kernel
  have sj : j.size ≤ 1 := Nat.size_le.2 hj
  have lab := lays_free (lays_fst (L := Λ) (a := a) (g := g) (x := spot j ℓ) (y := .table T (place n k))) lays_fst
  have name := lays_free (lays_free lab lays_snd) lays_fst
  have test := lays_free (name.pair (lays_num (k := 513))) lays_shr
  have low := lays_free (name.pair (lays_num (k := 513))) lays_low
  rw [show min (ℓ + 1) 513 = min ℓ 512 + 1 by omega] at low
  have read := lays_free (lays_snd.pair (((lays_free lab lays_fst).pair (low.pair (lays_free (lays_free lab lays_snd) lays_snd))).pair (lays_free lays_fst lays_snd)))
    (lays_key (x := node (known (num j)) (node (reg (min ℓ 512 + 1)) (reg 7))) (y := reg 385) (by simp only [Shape.size, Val.size, Nat.size_zero, keyBits]; omega))
  have key : (spot j (min ℓ 512)).whole ≤ 940 := by simp only [whole_node, whole_reg, whole_num]; omega
  have txt : (spot j (min ℓ 512)).text ≤ 16 := by simp only [Shape.text, Val.size, Nat.size_zero]; omega
  rcases le_or_gt ℓ 512 with l | l
  · rw [show ℓ + 1 - 513 = 0 by omega] at test
    refine (test.zero read).mono (by change _ + (_ + ((spot j (min ℓ 512)).text + 1) + _) + _ ≤ _; omega) (fun d => ?_) fun _ => trivial
    have := reads_place (n := n) (k := k) d
    exact (Nat.mul_le_mul_right a (show (spot j (min ℓ 512)).whole + _ + _ ≤ _ by omega)).trans (Nat.le_add_right_of_le (Nat.le_add_right_of_le (Nat.le_add_right _ _)))
  · obtain ⟨i, rfl⟩ : ∃ i, ℓ = 513 + i := ⟨ℓ - 513, by omega⟩
    rw [show 513 + i + 1 - 513 = i + 1 by omega] at test
    have e : (known (num 0)).join (place n k) = place n k := by simp [Shape.join, Shape.orVal, Shape.orNum, Shape.width, Shape.left, Shape.right]
    have h := Lays.test (w := i + 1) test (lays_num (k := 0)) read
    rw [e] at h
    have tx : (place n k).text = 8 * n + 10 := by
      simp only [Shape.text, text_entries (show 23 < 2 ^ 64 by decide), text_entries (show k < 2 ^ 64 by omega), Val.size, Nat.size_zero, Nat.size_one]; omega
    refine h.mono (by rw [tx]; change _ + _ + (_ + ((spot j (min (513 + i) 512)).text + 1) + _) + _ + min (known (num 0)).text _ + _ ≤ _
                      have := min_le_left (known (num 0)).text (8 * n + 10); simp only [Shape.text, Val.size, Nat.size_zero] at *; omega) (fun d => ?_) fun _ => Need.sub_all _
    have tr : reach n k ((place n k).trim d).snd.snd ≤ reach n k d.snd.snd := by
      have := trim_halves (n := n) (k := k) d.snd.snd
      have u : reach n k ((halves n k).trim d.snd.snd) ≤ reach n k d.snd.snd := by have := Nat.mul_le_mul_left (k + 3) this.2; unfold reach; omega
      rcases d with _ | _ | ⟨_, _, _ | _ | _⟩ <;> first | exact le_rfl | exact u
    have := reads_place (n := n) (k := k) d; have := reads_place (n := n) (k := k) ((place n k).trim d)
    have := Nat.mul_le_mul_right a (show (spot j (min (513 + i) 512)).whole + (place n k).reads ((place n k).trim d) + 2 * a ≤ 1500 + reach n k d.snd.snd + 2 * a by omega)
    change 0 + 0 + ((spot j (min (513 + i) 512)).whole + _ + _) * a + _ + _ + _ ≤ _
    omega
def calling (g ℓ m m' : ℕ) : ℕ := g * (2 * ((ℓ + 540) / 1088) + 1 + max 1 (blocks m + blocks' 23 m')) + 2 ^ 15 * blocks m + 26 * (m + m') + 2 * ℓ + ℓ / 2 ^ 62 + 2000
theorem fresh_lays {j : ℕ} (hj : j < 2) (ℓ : ℕ) (t : Shape) : Lays ownLent a g fresh (node (spot j ℓ) t) (valued 1536 23) 50
    (fun d => calling g ℓ (depth 1536 d.snd.fst) (depth 1536 d.snd.snd)) fun _ => .all := by
  have sj : j.size ≤ 1 := Nat.size_le.2 hj
  let z₁ := node (known (num 1)) (node (known (num 1)) (node (known (num 0)) (spot j ℓ)))
  have ask := lays_free ((lays_num (k := 1)).pair ((lays_num (k := 0)).pair (lays_fst (L := ownLent) (a := a) (g := g) (x := spot j ℓ) (y := t))))
    (lays_side (u := valued 1536 23) rfl)
  have dig := ask.comp (N := fun _ => g * ((ℓ + 540) / 1088 + 1) + ℓ + ℓ / 2 ^ 63 + 950) (M := fun _ => .all) lays_fst fun d e h => ⟨by
    have z : depth 1536 e.snd.fst = 0 ∧ depth 1536 e.snd.snd = 0 := by
      have := reach_sub (n := 1536) h.parts.2; exact ⟨Nat.le_zero.1 this.1, Nat.le_zero.1 this.2⟩
    have r : (valued 1536 23).reads e ≤ 517 := by
      have := reads_reg' 513 e.fst; have := reads_halves (n := 1536) (k := 23) e.snd
      simp only [reach, z] at this
      cases e <;> first | exact Nat.zero_le _ | (change (reg 513).reads _ + (halves 1536 23).reads _ + 1 ≤ _; omega)
    change z₁.whole + ((valued 1536 23).reads e + 2 ^ 15 * blocks (depth 1536 e.snd.fst)) +
      g * ((z₁.size - 1) / 1088 + max 1 (1 + blocks (depth 1536 e.snd.fst) + blocks' 23 (depth 1536 e.snd.snd))) ≤ _
    have := Nat.mul_le_mul_left g (show (z₁.size - 1) / 1088 + 1 ≤ (ℓ + 540) / 1088 + 1 by simp only [z₁, Shape.size, Val.size, Nat.size_zero, Nat.size_one]; omega)
    have w : z₁.whole ≤ ℓ + ℓ / 2 ^ 63 + 430 := by simp only [z₁, whole_node, whole_reg, whole_num, Nat.size_one, Nat.size_zero]; omega
    rw [z.1, z.2, show max 1 (1 + blocks 0 + blocks' 23 0) = 1 by decide, show blocks 0 = 0 by decide]; omega, trivial⟩
  have lab := lays_free (lays_free (lays_fst (L := ownLent) (a := a) (g := g) (x := node (spot j ℓ) t) (y := reg 513)) lays_fst) lays_fst
  have two := lays_snd.pair (lays_free ((lays_num (k := 2)).pair (lab.pair lays_snd)) (lays_side (u := halves 1536 23) rfl))
  refine (((lays_id (Λ := ownLent) (a := a) (g := g)).pair dig).comp (N := fun _ => g * ((ℓ + 540) / 1088 + 1) + ℓ + ℓ / 2 ^ 63 + 950) (M := fun _ => .all) two
    fun d e _ => ⟨by omega, Need.sub_all _⟩).mono (by omega) (fun d => ?_) fun _ => trivial
  let z := node (known (num 1)) (node (known (num 2)) (node (node (known (num j)) (node (reg (ℓ + 1)) (reg 7))) (reg 513)))
  have s2 : Nat.size 2 = 2 := by decide
  have := reads_halves (n := 1536) (k := 23) d.snd
  have := Nat.mul_le_mul_left g (show (z.size - 1) / 1088 ≤ (ℓ + 540) / 1088 by simp only [z, Shape.size, Val.size, Nat.size_zero, Nat.size_one, s2]; omega)
  have w : z.whole ≤ ℓ + ℓ / 2 ^ 63 + 560 := by simp only [z, whole_node, whole_reg, whole_num, Nat.size_one, s2]; omega
  change 0 + (z.whole + ((halves 1536 23).reads d.snd + 2 ^ 15 * blocks (depth 1536 d.snd.fst)) +
    g * ((z.size - 1) / 1088 + max 1 (blocks (depth 1536 d.snd.fst) + blocks' 23 (depth 1536 d.snd.snd)))) + (g * ((ℓ + 540) / 1088 + 1) + ℓ + ℓ / 2 ^ 63 + 950) ≤ _
  unfold calling reach at *
  rw [Nat.mul_add g (2 * _ + 1), Nat.mul_add g (2 * _), Nat.mul_left_comm g 2, Nat.mul_add g, Nat.mul_add g]; omega
theorem read_lays (hn : n ≤ 1536) (h0 : 0 < n) {t₁ t₂ : Shape} {ℓ p : ℕ} {L : ℕ → ℕ} (mono : Monotone L)
    (lk : Lays Λ a g look (node t₁ t₂) (place n 23) p (fun d => L (reach n 23 d.snd.snd)) fun _ => .all)
    (fr : Lays Λ a g fresh (node t₁ t₂) (valued n 23) 50 (fun d => calling g ℓ (depth n d.snd.fst) (depth n d.snd.snd)) fun _ => .all) :
    ∃ u, Lays Λ a g cellRead (node t₁ t₂) u (p + 24800) (fun d => L (reach n 23 d.snd) + calling g ℓ (depth n d.snd.fst) (depth n d.snd.snd) + 520 + reach n 23 d.snd) fun _ => .all := by
  let t := node t₁ t₂
  let u := Shape.cell 0 (reg 513) (halves n 23)
  have inner : Lays Λ a g .snd (place n 23) u 1 (fun _ => 0) fun d => .part 1 .none d :=
    lays_of (i := 0) (k := fun d => (0, .part 1 .none d)) (by
      simp [lay, u, Shape.part, Shape.right, Shape.orNum, Shape.width, Shape.left]) le_rfl fun _ _ => ⟨le_rfl, .refl _⟩
  have x := (lays_snd (x := t)).comp (N := fun _ => 0) (M := fun d => .part 1 .none (.part 1 .none d)) inner fun _ _ h => ⟨le_rfl, le_rfl, trivial, h⟩
  have y := (lays_fst (L := Λ) (a := a) (g := g) (x := t) (y := place n 23)).comp (N := fun _ => 0) (M := fun _ => .part 1 .all .none) fr
    fun _ _ _ => ⟨le_rfl, le_rfl, Need.sub_all _, trivial⟩
  have e : u.join (valued n 23) = u := by
    simp only [u, Shape.join, Shape.width, Shape.left, Shape.right, Shape.around, join_reg, join_entries]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rfl
  have h := Lays.test (w := 0) lays_snd x y
  rw [e] at h
  have tr (d : Need) : depth n (u.trim d).snd.fst ≤ depth n d.snd.fst ∧ depth n (u.trim d).snd.snd ≤ depth n d.snd.snd := by
    have := trim_halves (n := n) (k := 23) d.snd
    cases d <;> first | exact ⟨le_rfl, le_rfl⟩ | exact this
  have rd (d : Need) : u.reads d ≤ 518 + reach n 23 d.snd := by
    have := reads_cell 0 (reg 513) (halves n 23) d
    have := reads_reg' 513 d.fst; have := reads_halves (n := n) (k := 23) d.snd
    have : d.cut (0 + 1) ≤ 1 := (Need.sub_all d).cut
    simp only [u]; omega
  have pick := h.mono (m' := 24700) (n' := fun d => calling g ℓ (depth n d.snd.fst) (depth n d.snd.snd) + 520 + reach n 23 d.snd)
    (K' := fun d => .part 1 .all (.part 1 .none (u.trim d)))
    (by simp only [u, Shape.text, text_entries (show 23 < 2 ^ 64 by decide), Val.size, Nat.size_zero]; omega) (fun d => by
      have := rd d; obtain ⟨p, p'⟩ := tr d
      have := blocks_mono p; have := blocks'_mono (k := 23) p'
      have := Nat.mul_le_mul_left g (show 2 * ((ℓ + 540) / 1088) + 1 + max 1 (blocks (depth n (u.trim d).snd.fst) + blocks' 23 (depth n (u.trim d).snd.snd)) ≤
        2 * ((ℓ + 540) / 1088) + 1 + max 1 (blocks (depth n d.snd.fst) + blocks' 23 (depth n d.snd.snd)) by omega)
      simp only [calling]; omega) fun d =>
    Need.union_sub ⟨le_rfl, trivial, le_rfl, trivial, Need.none_sub _⟩ (Need.union_sub ⟨le_rfl, trivial, .refl _⟩ ⟨le_rfl, trivial, trivial⟩)
  refine ⟨u, (((lays_id (Λ := Λ) (a := a) (g := g) (t := t)).pair lk).comp (M := fun _ => .all) (N := fun d => L (reach n 23 d.snd)) pick fun d e h => ⟨?_, Need.sub_all _⟩).mono
    (by omega) (fun d => by beta_reduce; omega) fun _ => trivial⟩
  obtain ⟨p, p'⟩ := reach_sub (n := n) (show e.snd.snd.snd.Sub (u.trim d).snd from h.parts.2.parts.2.parts.2); obtain ⟨r, r'⟩ := tr d
  exact (Nat.zero_add _).trans_le (mono (by unfold reach; omega))
section
variable {T : Written} {tbl x t rest z : Val}
abbrev laidOut (tbl x t rest z : Val) : Val := pair (pair (pair tbl x) (pair t rest)) z
theorem tables_hold (h : Tbl n T tbl) (h₁ : ∀ key : Val, (Range.padded 23).Holds (t.get key.path)) :
    (tables.fill (laidOut tbl x t rest z)).Holds (laidOut tbl x t rest z) := ⟨⟨⟨⟨rfl, h.2.2.1⟩, rfl⟩, ⟨rfl, h₁⟩, rfl⟩, rfl⟩
theorem lays_inner (j : ℕ) (t u : Shape) (z : Shape) : Lays Λ a g (.pair (.comp .snd .fst) (.comp .fst .snd)) (node (node (known (num j)) t) (node u z)) (Shape.both t u) 7
    (fun _ => 0) fun _ => .all := ((lays_free lays_fst lays_snd).pair (lays_free lays_snd lays_fst)).mono le_rfl (fun _ => le_rfl) fun _ => Need.sub_all _
theorem wired_hash (e : M.ans = tableAns) (h : Tbl n T tbl) (hs : (tables.fill (laidOut tbl x t rest z)).Holds (laidOut tbl x t rest z)) (ℓ : ℕ) :
    Wired hashLent a g M tables (query 0 (bits (ℓ + 1))) (fun d => lookUnits a g ℓ (d.cut 2050) + 32) (laidOut tbl x t rest z) := by
  obtain ⟨-, y, h1, h2⟩ := wired_read (M := ⟨.id, readCode, .id, .id⟩) (rest := x) rfl h a g ℓ
  have r : Lays hashLent a g readCode _ y.out y.pre (fun d => (y.back d).1) fun _ => .all := ⟨y, h1, rfl, le_rfl, fun d => ⟨le_rfl, Need.sub_all _⟩⟩
  have w := lays_free ((lays_fst (L := hashLent) (a := a) (g := g) (x := node (known (num 0)) (bits (ℓ + 1))) (y := tables.fill (laidOut tbl x t rest z))).pair
    (lays_free (lays_free lays_snd lays_fst) lays_fst)) r
  exact wired_of hs e ((lays_free lays_fst lays_fst).zero w) fun d => by have := h2 d; beta_reduce at *; omega
theorem kept_hash {E : Library} (e : M.ans = tableAns) (h : Tbl n T tbl) (hs : (tables.fill (laidOut tbl x t rest z)).Holds (laidOut tbl x t rest z)) :
    KeptTable E g M tables (.comp .fst (.comp .fst .fst)) (fun y => code (0, y)) (laidOut tbl x t rest z) :=
  kept_table h hs rfl (fun _ => ⟨_, (lays_free (lays_free lays_fst lays_fst) lays_fst).mono (by decide) (fun _ => le_rfl) fun _ => .refl _⟩) fun f y => by
    rw [e, tableAns, value_ite (u := num 0) rfl, if_pos rfl, value_comp (u := pair (code (0, y)) (pair tbl x)) rfl]
    exact value_comp (c := overlayCode) rfl
theorem wired_commit (e : M.ans = tableAns) {s : Val} (hs : (tables.fill s).Holds s) {j : ℕ} (hj : j < 2) (ℓ : ℕ) :
    Wired ownLent a g M tables (query 1 (fields j ℓ)) (fun d => commitUnits a g ℓ (depth 1536 d.snd.fst) (depth 1536 d.snd.snd)) s := by
  obtain ⟨u, r⟩ := read_lays (Λ := ownLent) (a := a) (g := g) le_rfl (by decide) (L := fun y => (1500 + y + 2 * a) * a + ℓ + 530 + y)
    (fun y y' h => by have := Nat.mul_le_mul_right a (show 1500 + y + 2 * a ≤ 1500 + y' + 2 * a by omega); beta_reduce; omega)
    (look_lays (by decide) le_rfl (by decide) hj ℓ s.fst.snd.fst) (fresh_lays hj ℓ _)
  have inner := lays_free ((lays_free (lays_fst (L := ownLent) (a := a) (g := g) (x := node (known (num 0)) (spot j ℓ)) (y := twin.fill s.fst)) lays_snd).pair
    (lays_free (lays_free lays_snd lays_snd) lays_fst)) r
  have w := lays_free (lays_inner (Λ := ownLent) (a := a) (g := g) 1 (node (known (num 0)) (spot j ℓ)) (twin.fill s.fst) (known s.snd))
    (c := tableG) ((lays_free lays_fst lays_fst).zero inner)
  exact wired_of hs e (Nilas.Lays.pos one_ne_zero (lays_free lays_fst lays_fst) w) fun d => by
    simp only [commitUnits, calling, reach, Nat.mul_add 26, Nat.mul_add 104, ← Nat.add_assoc 1500, show 23 + 3 = 26 from rfl]; omega
theorem passes_table {E : Library} (e : M.ans = tableAns) {s : Val} (hs : (tables.fill s).Holds s) : Passes g E M tables [2, 3, 4, 5, 6] id s := fun k hk => by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by simp at hk; omega⟩
  have sz : (j + 1).size ≤ 3 := Nat.size_le.2 (by simp at hk; omega)
  refine ⟨fun v y hy => ?_, fun Λ a t x hx => ?_⟩
  · obtain rfl : y = pair (num 1) (pair (num (j + 1)) v) := by
      obtain _ | ⟨y₁, y₂⟩ := y; exact hy.elim
      obtain _ | ⟨y₃, y₄⟩ := y₂; exact hy.2.elim
      obtain ⟨rfl, rfl, rfl⟩ : y₁ = num 1 ∧ y₃ = num (j + 1) ∧ y₄ = v := ⟨hy.1, hy.2.1, hy.2.2⟩; rfl
    refine ⟨pair (num 1) (pair (num 1) (pair (num (j + 1)) v)), 3 + (7 + (3 + (4 + (4 + (pair (num 1) (pair (num 1) (pair (num (j + 1)) v))).size + 1) + 1) + 1) + 1) + 1,
      ⟨rfl, rfl, rfl, rfl⟩, by omega, ?_⟩
    rw [e, tableAns, Nilas.run_pos (x := num 1) (m := 3) rfl (by simp), run]
    change Prog.bind (Prog.bind (run E tableG (pair (pair (num (j + 1)) v) s.fst)) _) _ = _
    rw [tableG, Nilas.run_pos (x := num (j + 1)) (m := 3) rfl (by simp)]; rfl
  · have ask := lays_free ((lays_num (k := 1)).pair (lays_fst (L := Λ) (a := a) (g := g) (x := node (known (num (j + 1))) t) (y := twin.fill s.fst)))
      (lays_free ((lays_num (k := 1)).pair lays_id) (lays_called (a := a) hx))
    have w := lays_free (lays_inner (Λ := Λ) (a := a) (g := g) 1 (node (known (num (j + 1))) t) (twin.fill s.fst) (known s.snd))
      (c := tableG) (Nilas.Lays.pos j.succ_ne_zero (lays_free lays_fst lays_fst) ask)
    exact wired_of hs e (Nilas.Lays.pos one_ne_zero (lays_free lays_fst lays_fst) w) fun d => by omega
end

/-! ## As programs -/
theorem tag_ne {i j : ℕ} {x y : Val} (h : pair (num i) x = pair (num j) y) : i = j := num.inj (pair.inj h).1
instance (priority := high) : Faithful Cover := ⟨fun x y e => by
  have h := code_inj (α := Vec 6 Fq × Vec 6 (ZMod (2 ^ 23))) e
  exact funext fun i => Prod.ext (congrFun (congrArg Prod.fst h) i) (congrFun (congrArg Prod.snd h) i)⟩
instance {n : ℕ} : Faithful (Finset (Fin n)) := ⟨fun x y e => by
  have h := code_inj (α := Fin n → Bool) e
  ext i; simpa using congrFun h i⟩
instance : Faithful (Label G) := ⟨fun x y e => by
  cases x <;> cases y <;> first | (have h := tag_ne e; simp at h; done) | (have h := code_inj (pair.inj e).2; simp only [Prod.mk.injEq] at h; simp [h])⟩
instance : Faithful (Opening G) := ⟨fun ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ e => by simpa using code_inj (α := Bytes × Finset (Party G) × (Party G → Dig) × Bytes × Bytes) e⟩
instance : Faithful (Vouch G) := ⟨fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ e => by simpa using code_inj (α := Finset (Party G) × Dig × Bytes × Bytes) e⟩
instance : Faithful (Request G) := ⟨fun x y e => by
  have e : pair (code x.kid) (pair (code x.mu) (pair (code x.salt) (pair (code x.S) (pair (code x.L) (code x.sum))))) =
    pair (code y.kid) (pair (code y.mu) (pair (code y.salt) (pair (code y.S) (pair (code y.L) (code y.sum))))) := e
  simp only [pair.injEq] at e
  obtain ⟨a, b, c, d, f, h⟩ := e
  have a := code_inj a; have b := code_inj b; have c := code_inj c; have d := code_inj d; have f := code_inj f; have h := code_inj h
  cases x; cases y; simp only at a b c d f h; rw [a, b, c, d, f, h]⟩
instance : Faithful Note := ⟨fun x y e => by
  cases x <;> cases y <;> first | (have h := tag_ne e; simp at h; done) | (have h := code_inj (pair.inj e).2; (try simp only [Prod.mk.injEq] at h); simp [h])⟩
instance : Faithful (Paired G) := ⟨fun x y e => by
  cases x <;> cases y <;> first | (have h := tag_ne e; simp at h; done) | (have h := code_inj (pair.inj e).2; simp only [Prod.mk.injEq] at h; simp [h])⟩
instance : Faithful (GIn G) := ⟨fun x y e => by
  cases x <;> cases y <;> first | (have h := tag_ne e; simp at h; done) | (have h := code_inj (pair.inj e).2; (try simp only [Prod.mk.injEq] at h); simp [h])⟩
instance : Faithful (Own G) := ⟨fun x y e => by
  cases x <;> cases y <;> first | (have h := tag_ne e; simp at h; done) | (have h := code_inj (pair.inj e).2; (try simp only [Prod.mk.injEq] at h); simp [h])⟩
instance : ∀ x : Paired G, Faithful x.Ans := fun x => by cases x <;> exact ⟨fun _ _ e => code_inj e⟩
instance : ∀ x : GIn G, Faithful x.Ans | .pair _ x => inferInstanceAs (Faithful x.Ans) | .commit .. | .key _ | .turn _ | .spin .. | .bind .. => ⟨fun _ _ e => code_inj e⟩
instance : ∀ x : Own G, Faithful x.Ans | .g x => inferInstanceAs (Faithful x.Ans) | .hidden _ _ x => inferInstanceAs (Faithful x.Ans) | .pad .. => ⟨fun _ _ e => code_inj e⟩
theorem cover_size (x : Cover) : (code x).size ≤ 76810 := by
  have := size_six (plain x)
  have b : ∀ y : ZMod (2 ^ 23), (code y).size ≤ 24 := fun y => Nilas.size_nat (ZMod.val_lt y)
  have := Nilas.size_fn (f := upper x) fun i => b _
  have e : (code x).size = (code (plain x)).size + (code (upper x)).size + 1 := rfl
  omega
theorem long_le (v : Val) : long g v ≤ 70 * g := by unfold long; dsimp only; split_ifs <;> omega
abbrev toH (G : Setting) (y : Bytes) : Prog (Bytes ⊕ Own G) (Plain G) Out := call (R := Plain G) (.inl y)
theorem sim_onH {β γ : Type} {T : β → γ → ℕ → Prop} {p : Prog (bare g).Q (bare g).R β} {m : Cost.Run γ} (h : Sim 0 (bare g).port T p m) :
    Sim 0 (wire (Plain G) g (long g)) T (onH (toH G) p) m := by
  induction h with
  | ret h => exact .ret h
  | @ask T x u k k' hc _ ih =>
    rcases x with y | e
    · have f : (wire (Plain G) g (long g)).fee (.inl y) = (bare g).port.fee (.inl y) := by
        change toll g _ + long g (pair (num 0) _) = (bare g).toll _
        rw [Range.bare_toll, long, if_pos (by simp [Val.fst])]; rfl
      exact Sim.ask (J := wire (Plain G) g (long g)) (x := .inl y) hc fun r w hr => f ▸ ih r w hr.1
    · exact e.elim
  | draw C b hC _ ih => exact .draw C b hC ih
  | alike h h' _ ih => exact .alike ⟨alike_via h.1 _, h.2.via _⟩ h' ih
theorem ex_onH {β : Type} {v p} {r : Rep β} {c n} (e : Ex (bare g).library 0 (bare g).port v p r c n) : Ex lib 0 (wire (Plain G) g (long g)) v (onH (toH G) p) r c n :=
  ⟨sim_onH ((Nilas.ex_lib _).1 e).out⟩
/-- A call of a further oracle, from its code. -/
theorem own_ex (z : Own G) : Ex lib 0 (wire (Plain G) g (long g)) (code z) (own z) (fun r w => w = code r ∧ w.size ≤ 2 ^ 17) askSide
    (toll g ((code z).size + 3) + long g (pair (num 1) (code z)) + (code z).size + 8) :=
  ⟨Sim.ask (J := wire (Plain G) g (long g)) (x := .inr z) (k := .ret) (k' := fun w => .ret (w, 4 + (2 + (code z).size + 1) + 1)) rfl fun r w hr => .ret ⟨hr, by
    change 4 + (2 + (code z).size + 1) + 1 + (0 + (toll g (2 + (code z).size + 1) + long g (pair (num 1) (code z)))) ≤ _
    rw [show 2 + (code z).size + 1 = (code z).size + 3 by omega]; omega⟩⟩
theorem fresh_ex {Q X Y : Type} {R : Q → Type} {J : Port Q R} [Data X] [Data Y] (e o t : Val) {n n' : ℕ} {p : Prog Q R (Dig × Y)} {p' : Dig → Prog Q R X}
    (h : Ex lib 0 J (pair (num 1) (pair (num 0) (pair e o))) p asCode askSide n) (h' : ∀ dg, Ex lib 0 J (pair (num 2) (pair e (code dg))) (p' dg) asCode askSide n') :
    Ex lib 0 J (pair (pair e o) t) (do let dg := (← p).1; pure (dg, ← p' dg)) asCode fresh (n + n' + 40) := by
  have one : Ex lib 0 J (pair (pair e o) t) (Prod.fst <$> p) asCode (.comp .fst (.comp askSide (.pair (.num 1) (.pair (.num 0) .fst)))) (n + 9) :=
    ⟨(h.after (c' := .pair (.num 1) (.pair (.num 0) .fst)) (k := 6) rfl).out.maps Prod.fst (fun r => (r.1.fst, r.2 + 1 + 1)) |>.mono (by
      rintro _ _ j ⟨b, z, ⟨u, u'⟩, rfl, rfl⟩; exact ⟨congrArg Val.fst u, by simp only; omega⟩)⟩
  rw [show (do let dg := (← p).1; pure (dg, ← p' dg) : Prog Q R (Dig × X)) = Prod.fst <$> p >>= fun dg => do pure (dg, ← p' dg) from (bind_map_left Prod.fst p fun dg => do pure (dg, ← p' dg)).symm]
  refine ⟨Sim.next one fun dg w m g hw hm => ?_⟩
  obtain rfl : w = code dg := hw
  have a := (h' dg).after (v := pair (pair (pair e o) t) (code dg)) (c' := .pair (.num 2) (.pair (.comp .fst (.comp .fst .fst)) .snd)) (k := 11) rfl
  exact a.out.maps _ _ |>.mono (by
    rintro _ _ g' ⟨b, z, ⟨u, u'⟩, rfl, rfl⟩
    exact ⟨congrArg (pair (code dg)) u, by simp only; omega⟩)
theorem run_look (j x : ℕ) (i o t : Val) (hj : j < 2) : let y := pair (pair (num j) (pair (num x) i)) o; ∃ n ≤ 4 * y.size + 90,
    run lib look (pair y t) = pure (if x < 2 ^ 513 then t.get y.path else num 0, n) := by
  have s : Nat.size 513 = 10 := by decide +kernel
  intro y
  let get : Code := ap .get .snd (.pair (.pair (.comp .fst (.comp .fst .fst))
    (.pair (ap .low (.comp .fst (.comp .snd (.comp .fst .fst))) (.num 513)) (.comp .snd (.comp .snd (.comp .fst .fst))))) (.comp .snd .fst))
  have e : run lib look (pair y t) = (if num (x / 2 ^ 513) = num 0 then run lib get (pair y t) else run lib (.num 0) (pair y t)).bind
      fun r => .ret (r.1, 7 + (Nat.size 513 + 1) + 1 + (x.size + Nat.size 513 + 1) + 1 + r.2 + 1) := rfl
  by_cases l : x < 2 ^ 513
  · rw [if_pos (congrArg num (Nat.div_eq_of_lt l))] at e
    have e' : run lib get (pair y t) = pure (t.get (pair (pair (num j) (pair (num (x % 2 ^ 513)) i)) o).path,
      1 + (5 + (7 + (Nat.size 513 + 1) + 1 + (x.size + Nat.size 513 + 1) + 1 + 7 + 1) + 1 + 3 + 1) + 1 + 2 * (pair (pair (num j) (pair (num (x % 2 ^ 513)) i)) o).size + 1) := rfl
    rw [e', Nat.mod_eq_of_lt l] at e
    refine ⟨_, ?_, by rw [if_pos l]; exact e⟩
    simp only [y, Val.size, s]; omega
  · rw [if_neg fun u => l ((Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).1 (num.inj u))] at e
    refine ⟨_, ?_, by rw [if_neg l]; exact e⟩
    simp only [y, Val.size, s, Nat.size_zero]; omega
variable {K : Kept F.G} {w : Val}
theorem tableH_ex (h : Tabled n K w) (y : Bytes) : Ex lib 0 (wire (Plain F.G) g (long g)) (pair (code y) w) (readH (toH F.G) y K) (sized 2050) tableH
    (toll g ((code y).size + 2) + 3 * (code y).size + 13500) := by
  obtain ⟨tbl, x, t, rest, T, rfl, h1, h2, -⟩ := h
  have a := ex_onH (G := F.G) (overlay_toll (O := bare g) h1 y)
  have e : onH (toH F.G) ((bare g).overlay T y) = readH (toH F.G) y K := by
    rw [readH, h2, Oracles.overlay]; cases T.lookup y <;> rfl
  rw [e, Range.bare_toll] at a
  exact (a.after (k := 7) rfl).mono (fun _ _ => id) (by omega)
theorem ansH_ex (h : Tabled n K w) (y : Bytes) (z : Val) : Ex lib 0 (wire (Plain F.G) g (long g)) (pair (code (0, y)) (pair w z)) (readH (toH F.G) y K) (sized 2050) tableAns
    (toll g ((code y).size + 2) + 3 * (code y).size + 13500) := by
  obtain ⟨tbl, x, t, rest, T, rfl, h1, h2, -⟩ := h
  have a := ex_onH (G := F.G) (overlay_toll (O := bare g) h1 y)
  have e : onH (toH F.G) ((bare g).overlay T y) = readH (toH F.G) y K := by
    rw [readH, h2, Oracles.overlay]; cases T.lookup y <;> rfl
  rw [e, Range.bare_toll] at a
  exact (ex_zero (k := 3) rfl ((a.after (c' := .pair (.comp .snd .fst) (.comp .fst .snd)) (k := 7) rfl).after (k := 7) rfl)).mono (fun _ _ => id) (by omega)
theorem tableG_ex (h : Tabled n K w) (x : GIn F.G) : Ex lib 0 (wire (Plain F.G) g (long g)) (pair (code x) w) (readG x K) (sized (2 ^ 17)) tableG
    (2 * (toll g ((code x).size + 600) + long g (pair (num 1) (code (.g x : Own F.G)))) + 6 * (code x).size + 900) := by
  have pass (j : ℕ) (v : Val) (e : code x = pair (num (j + 1)) v) (e' : readG x K = own (V := fun _ : Bytes => Out) (.g x)) :
      Ex lib 0 (wire (Plain F.G) g (long g)) (pair (code x) w) (readG x K) (sized (2 ^ 17)) tableG
        (2 * (toll g ((code x).size + 600) + long g (pair (num 1) (code (.g x : Own F.G)))) + 6 * (code x).size + 900) := by
    have s : (code (.g x : Own F.G)).size = Nat.size 1 + 1 + (code x).size + 1 := rfl
    rw [Nat.size_one] at s
    have := toll_mono g (show (code (.g x : Own F.G)).size + 3 ≤ (code x).size + 600 by omega)
    rw [e']
    exact (ex_pos (w := num (j + 1)) (k := 3) (by rw [e]; rfl) (by simp) ((own_ex (g := g) (.g x)).after (k := 4) rfl)).mono (fun _ _ => id) (by omega)
  cases x with
  | commit st sd =>
    obtain ⟨tbl, z, t, rest, T, rfl, -, -, h3, -, h5, -⟩ := h
    have sd' : (code sd).size ≤ 386 := Small.out sd
    have s₀ : (code (.commit st sd : GIn F.G)).size = Nat.size 0 + 1 + ((code st).size + (code sd).size + 1) + 1 := rfl
    rw [Nat.size_zero] at s₀
    have s₁ : (code (.g (.commit st sd) : Own F.G)).size = Nat.size 1 + 1 + (code (.commit st sd : GIn F.G)).size + 1 := rfl
    rw [Nat.size_one] at s₁
    have l₁ : long g (pair (num 1) (code (.g (.commit st sd) : Own F.G))) = 70 * g := (if_neg (by simp [Val.fst])).trans (if_pos (.inr rfl))
    let v := pair (code (st, sd)) t
    let B := toll g ((code (.commit st sd : GIn F.G)).size + 600) + 70 * g + (code (.commit st sd : GIn F.G)).size
    have fr : Ex lib 0 (wire (Plain F.G) g (long g)) v (do let d := (← own (V := fun _ : Bytes => Out) (.g (.commit st sd))).1; pure (d, ← own (.pad st d)))
        asCode fresh (B + 20 + (B + 550) + 40) :=
      fresh_ex (code st) (code sd) t (Ex.mono (own_ex (g := g) (.g (.commit st sd))) (fun _ _ u => u.1) (by
        have := toll_mono g (show (code (.g (.commit st sd) : Own F.G)).size + 3 ≤ (code (.commit st sd : GIn F.G)).size + 600 by omega); simp only [B]; omega))
      fun d => Ex.mono (own_ex (g := g) (.pad st d)) (fun _ _ u => u.1) (by
        have := Nilas.dig_size d; have := long_le (g := g) (pair (num 1) (code (.pad st d : Own F.G)))
        have s₂ : (code (.pad st d : Own F.G)).size = Nat.size 2 + 1 + ((code st).size + (code d).size + 1) + 1 := rfl
        rw [show Nat.size 2 = 2 by decide] at s₂
        have := toll_mono g (show (code (.pad st d : Own F.G)).size + 3 ≤ (code (.commit st sd : GIn F.G)).size + 600 by omega); simp only [B]; omega)
    obtain ⟨m, lm, got⟩ : ∃ m ≤ 4 * (code (st, sd)).size + 90, run lib look v = pure (code (K.cells (st, sd)), m) := by
      have fin (j x : ℕ) (i : Val) (hj : j < 2) (e : code st = pair (num j) (pair (num x) i)) (e' : Label.name st = num x) :
          ∃ m ≤ 4 * (code (st, sd)).size + 90, run lib look v = pure (code (K.cells (st, sd)), m) := by
        obtain ⟨m, l, r⟩ := run_look j x i (code sd) t hj
        have c : code (st, sd) = pair (pair (num j) (pair (num x) i)) (code sd) := by rw [← e]; rfl
        refine ⟨m, c ▸ l, ?_⟩
        simp only [v]; rw [c, r]; congr 2
        split_ifs with u
        · exact c ▸ h3 (st, sd)
        · by_cases u' : K.cells (st, sd) = none
          · rw [u']; rfl
          · exact absurd (e' ▸ h5 _ u' :) u
      cases st; exacts [fin 0 _ _ (by decide) rfl rfl, fin 1 _ _ (by decide) rfl rfl]
    have got' : run lib (.pair .id look) v = pure (pair v (code (K.cells (st, sd))), 1 + m + 1) := by rw [run]; change Prog.bind (run _ look _) _ = _; rw [got]; rfl
    have rd : Ex lib 0 (wire (Plain F.G) g (long g)) v (readG (.commit st sd) K) asCode cellRead (2 * B + m + 620) := by
      simp only [readG]
      cases u : K.cells (st, sd) with
      | none => rw [u] at got'; exact ((ex_zero (k := 1) rfl (fr.after (c' := .fst) (k := 1) rfl)).after got').mono (fun _ _ => id) (by omega)
      | some r =>
        rw [u] at got'
        exact ((ex_pos (w := code (some r)) (k := 1) rfl nofun (Ex.pure (h := (⟨_, 3, rfl, rfl, le_rfl⟩ : Ev lib (pair v (code (some r))) r asCode _ 3)))).after got').mono
          (fun _ _ => id) (by omega)
    refine (ex_zero (k := 3) rfl (rd.after (k := 9) rfl)).mono (fun r w u => ⟨u, ?_⟩) ?_
    · have := Nilas.dig_size r.1; have := cover_size r.2; rw [show w = code r from u]; change (code r.1).size + (code r.2).size + 1 ≤ _; omega
    · have : (code (st, sd)).size = (code st).size + (code sd).size + 1 := rfl
      simp only [B, l₁]; omega
  | key e => exact pass 0 _ rfl rfl
  | turn e => exact pass 1 _ rfl rfl
  | spin => exact pass 2 _ rfl rfl
  | bind => exact pass 3 _ rfl rfl
  | pair => exact pass 4 _ rfl rfl
end Cost.Flurry
