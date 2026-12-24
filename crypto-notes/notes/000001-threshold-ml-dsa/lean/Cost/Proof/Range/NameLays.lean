import Cost.Proof.Range.NameCode
import Cost.Proof.Range.SeedQueries
/-! # Queries on names and lots, as circuits -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
set_option exponentiation.threshold 600
namespace Cost.Range.Lists
open Classical Common RangeKeys Val Cost.Mldsa Cost.Ladder Finset Function
open ShortLived (Row rows)
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth below)
open Data (code)
open RangeKeys.Sampler (Blocks dealing)
open RangeKeys.Hashed (Book Name Start Members Front Cut Bits)
open RangeKeys.Lists (Turn Listing bareDealing blank)
open Circuit Shape
open Cost.Nilas (askSide lays_id lays_key lays_side lays_called reads_reg' reads_entries depth_sub depth_trim text_entries join_entries join_reg whole_node whole_reg whole_num whole_entries wired_of run_asks)
open Seeds (atop seedAns seedAnsBy)
variable {Λ : Lent} {a g k n b N : ℕ} {t u φ : Shape} {c : Code} {M M' : Reduction}

/-! ## Names -/
theorem pad_lays (j : ℕ) (hj : j < 2) (hN : 1 ≤ N ∧ N ≤ 128) {m i : ℕ} (h : Flat (allLent b N) a g c t (reg (512 - N)) m i) :
    Flat (allLent b N) a g (padC j c) t (entries N (reg 1)) (m + 8) (i + g + 1060) := by
  have s := Nat.size_le.2 (show j < 2 ^ 1 from hj)
  refine .of (((flat_num 1).two ((flat_num 6).two ((flat_num j).two h))).feed (lays_ask (t := .node (known (num 1)) (.node (known (num 6)) (.node (known (num j)) (reg (512 - N))))) rfl))
    (by omega) fun d => ?_
  have r := reads_entries (k := 1) N d; have := Seeds.depth_le N d
  change (Shape.node _ _).whole + ((entries N (reg 1)).reads d + 0) + g * ((_ - 1) / 1088 + max 1 1) + _ ≤ _
  simp only [whole_node, whole_reg, whole_num, Shape.size, Val.size, Nat.size_zero, Nat.size_one, show Nat.size 6 = 3 by decide]
  rw [cut_small (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add, max_self, mul_one]; omega
theorem flat_mask (hN : 1 ≤ N ∧ N ≤ 128) : Flat Λ a g (mask (N - 1)) (.node (entries N (reg 1)) (reg N)) (reg N) 6144 8765 := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  exact (mask_lays n (by omega) 0 (n + 1) (by omega) hN.2).le (by omega) (by have := Nat.mul_le_mul (show n ≤ 127 by omega) (show n + 11 ≤ 138 by omega); omega)
theorem both_rows (hN : 1 ≤ N) (x y : Shape) : Shape.both (entries N x) y = .node (entries N x) y := by obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩; rfl
theorem shows_lays (j : ℕ) (hj : j < 2) (hN : 1 ≤ N ∧ N ≤ 128) {w : ℕ} (hw : 512 ≤ w ∧ w ≤ 513) : Flat (allLent b N) a g (showsC N j) (reg w) (reg N) 6210 (g + 9830) := by
  have s := Nat.size_le.2 (show N < 2 ^ 8 by omega)
  have one := flat_id.two (pad_lays (b := b) (a := a) (g := g) j hj hN ((flat_id.lowK (w := w) (k := 512) (by omega)).shrK (k := N) (by omega)))
  have two := (flat_snd (Λ := allLent b N) (a := a) (g := g) (x := reg w) (y := entries N (reg 1))).two (flat_fst.lowK (k := N) (by omega))
  rw [both_rows hN.1] at two
  exact (one.next (two.next (flat_mask hN))).le (by rw [show Nat.size 512 = 10 by decide +kernel]; omega) (by omega)
theorem hides_lays (j : ℕ) (hj : j < 2) (hN : 1 ≤ N ∧ N ≤ 128) {x y z : Shape} {m i ℓ : ℕ} (hc : Flat (allLent b N) a g c (.node (.node (.node x y) z) (reg (512 - N))) (reg N) m i)
    (h₁ : (Shape.node x y).whole ≤ 2 * ℓ) (h₂ : (Shape.node x y).size + 7 ≤ ℓ) :
    Flat (allLent b N) a g (hidesC N j c) (.node (.node x y) z) (reg 514) (m + 6200) (g * (ℓ / 1088 + 2) + 2 * ℓ + i + 12050) := by
  have s := Nat.size_le.2 (show N < 2 ^ 8 by omega)
  let v := Shape.node (.node (.node x y) z) (reg (512 - N))
  have first : Flat (allLent b N) a g (.comp .ask (.pair (.num 1) (.pair (.num 5) .fst))) (.node (.node x y) z) (reg (512 - N)) 7 (g * (ℓ / 1088 + 1) + 2 * ℓ + 530) :=
    .of (((flat_num 1).two ((flat_num 5).two flat_fst)).feed (lays_ask (t := .node (known (num 1)) (.node (known (num 5)) (.node x y)))
      (congrArg some (bits_pos (by omega))))) (by omega) fun d => by
        have := reads_reg' (512 - N) d
        have e : ((Shape.node (known (num 1)) (.node (known (num 5)) (.node x y))).size - 1) / 1088 + max 1 1 ≤ ℓ / 1088 + 1 := Nat.add_le_add_right (Nat.div_le_div_right (by
          change 2 + (Nat.size 5 + 1 + (Shape.node x y).size + 1) + 1 - 1 ≤ _; rw [show Nat.size 5 = 3 by decide]; omega)) _
        have := Nat.mul_le_mul_left g e
        change (Shape.node _ _).whole + ((reg (512 - N)).reads d + 0) + g * (_ + max 1 1) + _ ≤ _
        rw [whole_node, whole_node, whole_num, whole_num, Nat.size_one, show Nat.size 5 = 3 by decide]; omega
  have pad := (flat_id (t := v)).two (pad_lays (b := b) (a := a) (g := g) j hj hN flat_snd)
  have low := (flat_snd (Λ := allLent b N) (a := a) (g := g) (x := v) (y := entries N (reg 1))).two (flat_fst.next hc)
  rw [both_rows hN.1] at low
  have sum := ((flat_fst.next flat_snd).shlK (k := N) (by omega)).add (low.next (flat_mask hN)) (by omega)
  rw [show max (512 - N + N) N + 1 = 513 by omega] at sum
  have top : Flat (allLent b N) a g (.op .add) (.node (reg 513) (known (num (2 ^ 512)))) (reg 514) 1 1026 :=
    lays_of (k := fun d => let n := d.cut (514 + 1); if n ≤ 1 then (0, .none) else (min n 513 + min n 513, .part 0 (.low n) (.low n))) (i := 0)
      (by change wired a .add _ _ = _; simp only [wired, Shape.width, Val.nat, big_size]; rfl) le_rfl fun d _ => ⟨by dsimp only; split <;> omega, Need.sub_all _⟩
  exact ((flat_id.two first).next (pad.next ((sum.two (flat_num _)).next top))).le (by omega) (by rw [Nat.mul_add g _ 2, Nat.mul_add g _ 1]; omega)
theorem whole_string (ℓ : ℕ) : (bits (ℓ + 1)).whole ≤ 2 * ℓ + 7 ∧ (bits (ℓ + 1)).size ≤ ℓ + 3 :=
  ⟨(whole_reg _).trans_le (by have := Nat.div_le_self (ℓ + 1) (2 ^ 64); omega), by change max _ _ ≤ _; simp only [Shape.size, Val.size, Nat.size_zero]; omega⟩
section
variable (hN : 1 ≤ N ∧ N ≤ 128) (ℓ ℓ' : ℕ)
include hN
theorem session_lays : Flat (allLent b N) a g (nameC N) (sessionQuery ℓ ℓ').right (reg 514) 12450 (g * ((ℓ + ℓ' + 540) / 1088 + 3) + 2 * (ℓ + ℓ' + 540) + 21900) := by
  obtain ⟨w₁, s₁⟩ := whole_string ℓ; obtain ⟨w₂, s₂⟩ := whole_string ℓ'
  have one := flat_id.two ((flat_snd.next flat_fst).next (shows_lays (b := b) (a := a) (g := g) 0 (by decide) hN (w := 513) (by omega)) :
    Flat _ _ _ _ (.node (known (num 0)) (.node (reg 513) (.node (bits (ℓ + 1)) (bits (ℓ' + 1))))) _ _ _)
  exact .of (Lays.zero flat_fst (one.next (hides_lays 1 (by decide) hN (ℓ := ℓ + ℓ' + 540) (flat_fst.next flat_snd) (by
    rw [whole_node, whole_node, whole_node, whole_num, whole_reg, cut_small (by decide), Nat.size_zero]; omega) (by
    change 1 + (514 + ((bits (ℓ + 1)).size + (bits (ℓ' + 1)).size + 1) + 1) + 1 + 7 ≤ _; omega)))) (by omega) fun _ => by rw [Nat.mul_add g _ 2, Nat.mul_add g _ 3]; omega
theorem list_lays : Flat (allLent b N) a g (nameC N) (listQuery N ℓ).right (reg 514) 10700 (g * ((ℓ + 25 * N + 20) / 1088 + 2) + 2 * (ℓ + 25 * N + 20) + 21200) := by
  obtain ⟨w₁, s₁⟩ := whole_string ℓ
  have rows : ∀ n, (entries n slot).size = 25 * n + 1 := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => change 24 + _ + 1 = _; rw [ih]; omega
  have bad : Flat (allLent b N) a g (bads (N - 1)) (entries N slot) (reg N) 4480 9150 := by
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    exact (bads_lays n (by omega) 0).le (by omega) (by have := Nat.mul_le_mul (show n ≤ 127 by omega) (show n + 17 ≤ 144 by omega); omega)
  have one := flat_id.two (((flat_snd.next flat_snd).next flat_fst).next bad :
    Flat _ _ _ _ (.node (known (num 1)) (.node (known (num 0)) (.node (entries N slot) (bits (ℓ + 1))))) _ _ _)
  exact .of (Nilas.Lays.pos one_ne_zero flat_fst (Lays.zero (flat_snd.next flat_fst) (one.next (hides_lays 0 (by decide) hN (ℓ := ℓ + 25 * N + 20) (flat_fst.next flat_snd) (by
    rw [whole_node, whole_node, whole_node, whole_num, whole_num, whole_entries, show slot.whole = 30 by decide +kernel, Nat.size_zero, Nat.size_one]; omega) (by
    change 2 + (1 + ((entries N slot).size + (bits (ℓ + 1)).size + 1) + 1) + 1 + 7 ≤ _; rw [rows]; omega))))) (by omega) fun _ => by omega
theorem other_lays : Flat (allLent b N) a g (nameC N) (otherQuery ℓ).right (reg 514) 6240 (g * ((ℓ + 20) / 1088 + 2) + 2 * (ℓ + 20) + 13100) := by
  obtain ⟨w₁, s₁⟩ := whole_string ℓ
  have s := Nat.size_le.2 (show N < 2 ^ 8 by omega)
  have one : Flat (allLent b N) a g (.pair .id (.num 0)) (.node (known (num 1)) (.node (known (num 1)) (bits (ℓ + 1)))) _ _ _ := flat_id.two (flat_num 0)
  exact .of (Nilas.Lays.pos one_ne_zero flat_fst (Nilas.Lays.pos one_ne_zero (flat_snd.next flat_fst) (one.next (hides_lays 0 (by decide) hN (ℓ := ℓ + 20)
    ((Flat.eager .sub (k := 512 - N + (512 - N)) flat_snd flat_snd (by omega) rfl).lowK (k := N) (by omega)) (by
    rw [whole_node, whole_node, whole_num, Nat.size_one]; omega) (by change 2 + (2 + (bits (ℓ + 1)).size + 1) + 1 + 7 ≤ _; omega))))) (by omega) fun _ => by omega
abbrev titled : Shape := .node (reg 512) (.node (reg 7) (reg 13))
abbrev lot : Shape := .node titled (entries 17 (reg 23))
theorem moved_lays : Flat (allLent b N) a g (movedC N) titled titled 12740 (g + 14330) := by
  have r : Flat (allLent b N) a g (rankC (N - 1)) (.node (reg N) (reg 7)) (reg 7) 6500 4500 := by
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    exact rank_lays (by omega)
  have one : Flat (allLent b N) a g _ titled (.node titled (reg N)) _ _ := flat_id.two (flat_fst.next (shows_lays 1 (by decide) hN (w := 512) (by omega)))
  have two : Flat (allLent b N) a g _ (.node titled (reg N)) (reg 7) _ _ := (flat_snd.two ((flat_fst.next flat_snd).next flat_fst)).next r
  exact (one.next ((flat_fst.next flat_fst).two (two.two ((flat_fst.next flat_snd).next flat_snd)))).le (by omega) (by omega)
end

/-! ## The routine -/
theorem flat_kind (i j : ℕ) (hi : i < 4) (hj : j < 4) (x z : Shape) : Flat Λ a g (kindIs i) (.node (.node (known (num j)) x) z) (known (num (if j = i then 1 else 0))) 13 0 := by
  have := Nat.size_le.2 (show i < 2 ^ 2 from hi); have := Nat.size_le.2 (show j < 2 ^ 2 from hj)
  refine .of (((flat_fst.next flat_fst).two (flat_num i)).feed (lays_out (lays_known .eq (num j) (num i)) (by simp [Op.run]))) (by simp only [Op.run, Val.size]; omega) fun _ => le_rfl
variable {u w : Val} {m : Need → ℕ}
theorem lays_below {x : Shape} (h : Wired Λ a g M' (atop φ) x m w) : ∃ z : Circuit.Laid, Lays Λ a g M'.ans (.node x ((atop φ).fill w)) z.out z.pre (fun d => (z.back d).1) (fun _ => .all) ∧
    ∀ d, z.pre + (z.back d).1 ≤ m d := let ⟨_, z, h1, h2⟩ := h; ⟨z, ⟨z, h1, rfl, le_rfl, fun d => ⟨le_rfl, Need.sub_all _⟩⟩, h2⟩
theorem wired_hash' (e : M.ans = lateAns N M'.ans) (h : Wired Λ a g M' (atop φ) (.node (known (num 0)) (.node (known (num 0)) t)) m w) :
    Wired Λ a g M (under φ) (.node (known (num 0)) t) (fun d => m d + 16) (pair u w) := by
  obtain ⟨z, r, l⟩ := lays_below h
  exact wired_of (φ := under φ) ⟨rfl, h.1⟩ e (Lays.zero (flat_fst.next flat_fst) ((((flat_num 0).two flat_fst).two (flat_snd.next flat_snd)).feed r)) fun d => by
    have := l d; beta_reduce; omega
theorem wired_name (e : M.ans = lateAns N M'.ans) (hs : ((atop φ).fill w).Holds w) {i j k : ℕ} (h : Flat Λ a g (nameC N) t (reg 514) i j) (l : i + j + 30 ≤ k) :
    Wired Λ a g M (under φ) (.node (known (num 3)) t) (fun _ => k) (pair u w) :=
  wired_of (φ := under φ) ⟨rfl, hs⟩ e (Nilas.Lays.pos (by decide) (flat_fst.next flat_fst) (Nilas.Lays.pos one_ne_zero (flat_kind 3 3 (by decide) (by decide) ..)
    ((flat_fst.next flat_snd).next h))) fun _ => by omega
theorem flat_lot (hN : 1 ≤ N ∧ N ≤ 128) (j : ℕ) (z : Shape) : Flat (allLent b N) a g (lotAt N) (.node (lotQuery j) z) lot 12760 (g + 14330) :=
  ((((flat_fst.next flat_snd).next flat_fst).next (moved_lays hN)).two ((flat_fst.next flat_snd).next flat_snd)).le (by omega) (by omega)
theorem wired_commit' (hN : 1 ≤ N ∧ N ≤ 128) (e : M.ans = lateAns N M'.ans) (h : Wired (allLent b N) a g M' (atop φ) (.node (known (num 0)) (.node (known (num 1)) lot)) m w) :
    Wired (allLent b N) a g M (under φ) (lotQuery 1) (fun d => m d + (g + 27200)) (pair u w) := by
  obtain ⟨z, r, l⟩ := lays_below h
  have x := Flat.of (Nilas.Lays.pos (c' := .pair (.num 1) (lotAt N)) one_ne_zero (flat_kind 1 1 (by decide) (by decide) ..)
    ((flat_num 0).two ((flat_num 1).two (flat_lot (b := b) (a := a) (g := g) hN 1 ((under φ).fill (pair u w)))))) le_rfl fun _ => le_rfl
  exact wired_of (φ := under φ) ⟨rfl, h.1⟩ e (Nilas.Lays.pos one_ne_zero (flat_fst.next flat_fst) (Lays.zero (flat_kind 3 1 (by decide) (by decide) ..)
    ((x.two (flat_snd.next flat_snd)).feed r))) fun d => by have := l d; beta_reduce; omega
theorem wired_draw' (hN : 1 ≤ N ∧ N ≤ 128) (e : M.ans = lateAns N M'.ans) (h : Wired (allLent b N) a g M' (atop φ) (.node (known (num 1)) lot) m w) :
    Wired (allLent b N) a g M (under φ) (lotQuery 2) (fun d => m d + (g + 27200)) (pair u w) := by
  obtain ⟨z, r, l⟩ := lays_below h
  have x := Flat.of (Lays.zero (c := .pair (.num 0) (.pair (.num 1) (lotAt N))) (flat_kind 1 2 (by decide) (by decide) ..)
    ((flat_num 1).two (flat_lot (b := b) (a := a) (g := g) hN 2 ((under φ).fill (pair u w))))) le_rfl fun _ => le_rfl
  exact wired_of (φ := under φ) ⟨rfl, h.1⟩ e (Nilas.Lays.pos two_ne_zero (flat_fst.next flat_fst) (Lays.zero (flat_kind 3 2 (by decide) (by decide) ..)
    ((x.two (flat_snd.next flat_snd)).feed r))) fun d => by have := l d; beta_reduce; omega

/-! ## The routines below, at names of 512 bits -/
theorem fresh_lays' (t : Shape) : Lays (allLent (k + 1) N) a g fresh (.node lot t) (valued 1536 (k + 1)) 40
    (fun d => calling (k + 1) g (depth 1536 d.snd.fst) (depth 1536 d.snd.snd) + 800) fun _ => .all := by
  have one := (lays_id (Λ := allLent (k + 1) N) (a := a) (g := g)).pair (lays_free ((lays_num (k := 0)).pair (lays_fst (x := lot) (y := t))) (lays_side (u := reg 513) rfl))
  have lab := lays_free (lays_free (lays_fst (L := allLent (k + 1) N) (a := a) (g := g) (x := .node lot t) (y := reg 513)) lays_fst) lays_fst
  have two := lays_snd.pair (lays_free ((lays_num (k := 2)).pair (lab.pair lays_snd)) (lays_side (u := halves 1536 (k + 1)) rfl))
  refine (one.comp (N := fun _ => g + 1650) (M := fun _ => .all) two fun d e _ => ⟨?_, Need.sub_all _⟩).mono (by omega) (fun d => ?_) fun _ => trivial
  · have := reads_reg' 513 e.snd
    change 0 + ((Shape.node (known (num 1)) (.node (known (num 0)) lot)).whole + ((reg 513).reads e.snd + 0) + g * (((Shape.node (known (num 1)) (.node (known (num 0)) lot)).size - 1) / 1088 + max 1 1)) ≤ _
    have : (Shape.node (known (num 1)) (.node (known (num 0)) lot)).whole ≤ 1100 := by decide +kernel
    rw [show ((Shape.node (known (num 1)) (.node (known (num 0)) lot)).size - 1) / 1088 + max 1 1 = 1 by decide +kernel]; omega
  · have := reads_halves (n := 1536) (k := k + 1) d.snd
    change 0 + ((Shape.node (known (num 1)) (.node (known (num 2)) (.node titled (reg 513)))).whole + ((halves 1536 (k + 1)).reads d.snd + 2 ^ 15 * blocks (depth 1536 d.snd.fst)) +
      g * (((Shape.node (known (num 1)) (.node (known (num 2)) (.node titled (reg 513)))).size - 1) / 1088 + max 1 (blocks (depth 1536 d.snd.fst) + blocks' (k + 1) (depth 1536 d.snd.snd)))) + (g + 1650) ≤ _
    have : (Shape.node (known (num 1)) (.node (known (num 2)) (.node titled (reg 513)))).whole ≤ 1100 := by decide +kernel
    rw [show ((Shape.node (known (num 1)) (.node (known (num 2)) (.node titled (reg 513)))).size - 1) / 1088 = 0 by decide +kernel, Nat.zero_add (max _ _)]
    unfold calling reach at *; rw [Nat.mul_add g 1]; omega
theorem read_lays' (hk : k < 16) (hn : n ≤ 1536) (h0 : 0 < n) (T : Val) (fr : Lays Λ a g fresh (.node lot (.table T (place n (k + 1)))) (valued n (k + 1)) 40
    (fun d => calling (k + 1) g (depth n d.snd.fst) (depth n d.snd.snd) + 800) fun _ => .all) : ∃ u, Lays Λ a g cellRead (.node lot (.table T (place n (k + 1)))) u 26000
    (fun d => commitUnits (k + 1) a g (depth n d.snd.fst) (depth n d.snd.snd) + 360 * a - 26100) fun _ => .all := by
  let t := Shape.node lot (.table T (place n (k + 1))); let u := Shape.cell 0 (reg 513) (halves n (k + 1))
  have inner : Lays Λ a g .snd (place n (k + 1)) u 1 (fun _ => 0) fun d => .part 1 .none d :=
    lays_of (i := 0) (k := fun d => (0, .part 1 .none d)) (by
      simp [lay, u, Shape.part, Shape.right, Shape.orNum, Shape.width, Shape.left]) le_rfl fun _ _ => ⟨le_rfl, .refl _⟩
  have x := (lays_snd (x := t)).comp (N := fun _ => 0) (M := fun d => .part 1 .none (.part 1 .none d)) inner fun _ _ h => ⟨le_rfl, le_rfl, trivial, h⟩
  have y := (lays_fst (L := Λ) (a := a) (g := g) (x := t) (y := place n (k + 1))).comp (N := fun _ => 0) (M := fun _ => .part 1 .all .none) fr
    fun _ _ _ => ⟨le_rfl, le_rfl, Need.sub_all _, trivial⟩
  have e : u.join (valued n (k + 1)) = u := by
    simp only [u, Shape.join, Shape.width, Shape.left, Shape.right, Shape.around, join_reg, join_entries]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rfl
  have h := Lays.test (w := 0) lays_snd x y
  rw [e] at h
  have tr (d : Need) : depth n (u.trim d).snd.fst ≤ depth n d.snd.fst ∧ depth n (u.trim d).snd.snd ≤ depth n d.snd.snd := by
    have := trim_halves (n := n) (k := k + 1) d.snd
    cases d <;> first | exact ⟨le_rfl, le_rfl⟩ | exact this
  have rd (d : Need) : u.reads d ≤ 518 + reach n (k + 1) d.snd := by
    have := reads_cell 0 (reg 513) (halves n (k + 1)) d
    have := reads_reg' 513 d.fst; have := reads_halves (n := n) (k := k + 1) d.snd
    have : d.cut (0 + 1) ≤ 1 := (Need.sub_all d).cut
    simp only [u]; omega
  have pick := h.mono (m' := 25000) (n' := fun d => calling (k + 1) g (depth n d.snd.fst) (depth n d.snd.snd) + 1320 + reach n (k + 1) d.snd)
    (K' := fun d => .part 1 .all (.part 1 .none (u.trim d)))
    (by simp only [u, Shape.text, text_entries (show 23 < 2 ^ 64 by decide), text_entries (show k + 1 < 2 ^ 64 by omega), Val.size, Nat.size_zero]; omega) (fun d => by
      have := rd d; obtain ⟨p, p'⟩ := tr d
      have := blocks_mono p; have := blocks'_mono (k := k + 1) p'; have := Nat.mul_le_mul_left (k + 1 + 3) p'
      have := Nat.mul_le_mul_left g (show 1 + max 1 (blocks (depth n (u.trim d).snd.fst) + blocks' (k + 1) (depth n (u.trim d).snd.snd)) ≤
        1 + max 1 (blocks (depth n d.snd.fst) + blocks' (k + 1) (depth n d.snd.snd)) by omega)
      simp only [calling]; omega) fun d =>
    Need.union_sub ⟨le_rfl, trivial, le_rfl, trivial, Need.none_sub _⟩ (Need.union_sub ⟨le_rfl, trivial, .refl _⟩ ⟨le_rfl, trivial, trivial⟩)
  have look := lays_free ((lays_snd (L := Λ) (a := a) (g := g) (x := lot) (y := .table T (place n (k + 1)))).pair lays_fst)
    (lays_key (x := titled) (y := entries 17 (reg 23)) (by decide +kernel))
  refine ⟨u, ((lays_id.pair look).comp (M := fun _ => .all) (N := fun d => (1230 + reach n (k + 1) d.snd + 2 * a) * a + 360 * a) pick fun d e h => ⟨?_, Need.sub_all _⟩).mono
    (by rw [show lot.text = 81 by decide +kernel]; omega) (fun d => ?_) fun _ => trivial⟩
  · obtain ⟨p, p'⟩ := reach_sub (n := n) (show e.snd.snd.snd.Sub (u.trim d).snd from h.parts.2.parts.2.parts.2); obtain ⟨r, r'⟩ := tr d
    have := Nat.mul_le_mul_left (k + 1 + 3) (p'.trans r'); have := reads_place (n := n) (k := k + 1) e.snd
    change 0 + (lot.whole + (place n (k + 1)).reads e.snd + 2 * a) * a ≤ _
    rw [show lot.whole = 1064 by decide +kernel, Nat.zero_add, ← Nat.add_mul]
    exact Nat.mul_le_mul_right a (by unfold reach at *; omega)
  · simp only [commitUnits, calling, reach, ← Nat.add_assoc 1230]; omega
theorem wired_cell (hb : 0 < b ∧ b ≤ 16) (e : M.ans = tableAns) {s : Val} (hs : ((tables b).fill s).Holds s) : Wired (allLent b N) a g M (tables b) (.node (known (num 1)) lot)
    (fun d => commitUnits b a g (depth 1536 d.snd.fst) (depth 1536 d.snd.snd) + 360 * a) s := by
  obtain ⟨b, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  obtain ⟨u, r⟩ := read_lays' (a := a) (g := g) (k := b) (by omega) le_rfl (by decide) s.snd.fst.fst (fresh_lays' (N := N) _)
  have x := lays_free ((lays_free (lays_fst (L := allLent (b + 1) N) (a := a) (g := g) (x := .node (known (num 1)) lot) (y := (tables (b + 1)).fill s)) lays_snd).pair
    (lays_free (lays_free (lays_free lays_snd lays_snd) lays_fst) lays_fst)) r
  exact wired_of hs e (Nilas.Lays.pos one_ne_zero (lays_free lays_fst lays_fst) x) fun d => by simp only [commitUnits]; omega
theorem wired_seed {ans : Code} {s : Val} (e : M.ans = seedAns ans .ask) (hs : ((atop φ).fill s).Holds s) :
    Wired (allLent b N) a g M (atop φ) (.node (known (num 1)) lot) (fun d => Seeds.drawUnits a g (Seeds.reach d)) s := by
  let asking : Shape := .node (known (num 1)) (.node (known (num 3)) lot)
  have fr (t : Shape) : Lays (allLent b N) a g (.comp .ask (.pair (.num 1) (.pair (.num 3) .fst))) (.node lot t) (Seeds.answer 1280 1536) 40
      (fun d => Seeds.calling g (Seeds.span 1280 1536 d)) fun _ => .all :=
    (lays_free ((lays_num (k := 1)).pair ((lays_num (k := 3)).pair lays_fst)) (lays_ask (t := asking) rfl)).mono (by omega) (fun d => by
      have := Seeds.reads_answer (n := 1280) (n' := 1536) d
      change asking.whole + ((Seeds.answer 1280 1536).reads d + 2 ^ 15 * blocks (Seeds.span 1280 1536 d).2.2) + g * ((asking.size - 1) / 1088 + max 1 (Seeds.streams (Seeds.span 1280 1536 d))) ≤ _
      have : asking.whole ≤ 1100 := by decide +kernel
      rw [show (asking.size - 1) / 1088 = 0 by decide +kernel, Nat.zero_add]; unfold Seeds.calling; omega) fun _ => trivial
  obtain ⟨u, r⟩ := Seeds.read_lays (x₀ := titled) (y₀ := entries 17 (reg 23)) le_rfl le_rfl (by decide) s.fst.fst (lays_id.mono le_rfl (fun _ => le_rfl) fun _ => Need.sub_all _)
    (by decide +kernel) (by decide +kernel) (fr _)
  have x := lays_free ((lays_free (lays_fst (L := allLent b N) (a := a) (g := g) (x := .node (known (num 1)) lot) (y := (atop φ).fill s)) lays_snd).pair
    (lays_free (lays_free lays_snd lays_fst) lays_fst)) r
  exact wired_of hs e (Nilas.Lays.pos one_ne_zero (lays_free lays_fst lays_fst) x) fun d => by
    have := Nat.mul_le_mul_right a (show (Shape.node titled (entries 17 (reg 23))).whole + 10 + Seeds.wires (Seeds.span 1280 1536 d) + 2 * a ≤ 1230 + Seeds.wires (Seeds.span 1280 1536 d) + 2 * a by
      rw [show (Shape.node titled (entries 17 (reg 23))).whole = 1064 by decide +kernel]; omega)
    change _ ≤ Seeds.drawUnits a g (Seeds.span 1280 1536 d); simp only [Seeds.drawUnits, Seeds.wires] at *; omega
theorem wired_more {φ t : Shape} {n n' : Need → ℕ} {s : Val} (h : Wired Λ a g M φ t n s) (l : ∀ d, n d ≤ n' d) : Wired Λ a g M φ t n' s :=
  let ⟨p, z, h1, h2⟩ := h; ⟨p, z, h1, fun d => (h2 d).trans (l d)⟩

/-! ## The claims on queries -/
variable {P : Pool} [Sound P] {Q' : Type} {R' : Q' → Type} [Data Q'] [∀ x, Data (R' x)] {E : Library} {x : Seeds.Caps} {ans : Code} {v : Val}
theorem named_of {room : ℕ} (e : M.ans = lateAns P.N (seedAns ans .ask)) (hs : ((atop φ).fill w).Holds w) (q : Quickly P R' g E M (pair u w))
    (st : Stays R' E (2 ^ 21) (room + (P.most * P.N * P.Λ + 1) * 2 ^ 23) (fun _ => ((P.N + 2) * P.Λ + 2 ^ 8) * 2 ^ 33) M (under φ)
      {y : Hashed.Move P.B P.X | ¬ y.isHash ∧ (code y).size ≤ x.w ∧ Neat y} (pair u w)) : Named P R' g E M (under φ) room x (pair u w) := by
  have hN := parties (P := P)
  let K : Reduction := ⟨.id, seedAns ans .ask, .id, .id⟩
  exact ⟨q, fun a => wired_more (wired_draw' (M' := K) hN e (wired_seed rfl hs)) fun d => by unfold movedUnits; omega,
    fun a ℓ ℓ' => wired_name (M' := K) e hs (session_lays hN ℓ ℓ') (by simp only [nameUnits, Nat.add_assoc, Nat.reduceAdd]; omega),
    fun a ℓ => ⟨wired_name (M' := K) e hs (list_lays hN ℓ) (by simp only [nameUnits, Nat.add_assoc, Nat.reduceAdd]; omega),
      wired_name (M' := K) e hs (other_lays hN ℓ) (by simp only [nameUnits, Nat.add_assoc, Nat.reduceAdd]; omega)⟩, st⟩
theorem reads_of (e : M.ans = lateAns P.N (seedAns tableAns .ask)) (l : Range.Laid P.inner.G w) (hs : ((atop (tables P.r.b)).fill (pair v w)).Holds (pair v w))
    (h : Named P R' g E M (under (tables P.r.b)) ((P.n + 1) * cellBits) x (pair u (pair v w))) : Reads P R' g E M x (pair u (pair v w)) := by
  have hN := parties (P := P)
  let K : Reduction := ⟨.id, seedAns tableAns .ask, .id, .id⟩; let T : Reduction := ⟨.id, tableAns, .id, .id⟩
  obtain ⟨tbl, rest, c, rest', z, n, L, rfl, h₁, -⟩ := l
  refine ⟨h, fun a ℓ => wired_more (wired_hash' (M' := K) (t := bits (ℓ + 1)) e (Seeds.wired_base (N := T) (x := known (num 0)) (y := bits (ℓ + 1)) rfl hs (wired_hash (a := a) (g := g) rfl h₁ hs.2 ℓ)))
    fun d => le_rfl, ?_, fun a => wired_more (wired_commit' (M' := K) hN e (Seeds.wired_base (N := T) (x := known (num 1)) rfl hs
      (wired_cell (a := a) (g := g) (b := P.r.b) ⟨(small (F := P.form)).1, (small (F := P.form)).2.1⟩ rfl hs.2))) fun d => by simp only [movedUnits]; omega⟩
  exact kept_table h₁ (show ((under (tables P.r.b)).fill _).Holds _ from ⟨rfl, hs⟩) rfl
    (fun _ => ⟨_, (lays_free (lays_free (lays_free lays_snd lays_snd) lays_fst) lays_fst).mono (by decide) (fun _ => le_rfl) fun _ => .refl _⟩) fun f y => by
    rw [e, lateAns, value_ite (u := num 0) rfl, if_pos rfl, value_comp (u := pair (pair (num 0) (pair (num 0) (code y))) (pair v (pair (pair tbl rest) (pair (pair c rest') z)))) rfl,
      seedAns, seedAnsBy, value_ite (u := num 0) rfl, if_pos rfl, value_comp (u := pair (pair (num 0) (code y)) (pair (pair tbl rest) (pair (pair c rest') z))) rfl,
      tableAns, value_ite (u := num 0) rfl, if_pos rfl, value_comp (u := pair (pair (num 0) (code y)) (pair tbl rest)) rfl]
    exact value_comp (c := overlayCode) rfl
theorem moves_of (e : M.ans = lateAns P.N (seedAns plainAns .ask)) (hs : ((atop (known (num 0))).fill (pair v w)).Holds (pair v w))
    (h : Named P R' g E M (under (known (num 0))) 0 x (pair u (pair v w))) : Moves P R' g E M x (pair u (pair v w)) := by
  have hN := parties (P := P)
  let K : Reduction := ⟨.id, seedAns plainAns .ask, .id, .id⟩; let T : Reduction := ⟨.id, plainAns, .id, .id⟩
  have pass := Seeds.passes_of (g := g) (E := E) (M := K) (N := T) rfl hs (passes_plain rfl w)
  have once (z : Val) : ∃ y n, (Cost.Nilas.below 0 (known z)).Holds y ∧ n ≤ y.size + 48 ∧
      run E M.ans (pair (pair (num 0) z) (pair u (pair v w))) = .ask (.inl y) fun r => .ret (r, n) := by
    obtain ⟨y, m, a₁, a₂, a₃⟩ := (pass 0 (by decide)).1 z
    refine ⟨y, 3 + (7 + m + 1) + 1, a₁, by omega, ?_⟩
    rw [e, lateAns, run]
    change Prog.bind (if num 0 = num 0 then Prog.bind (run E K.ans (pair (pair (num 0) (pair (num 0) z)) (pair v w))) _ else _) _ = _
    rw [if_pos rfl, a₃]; rfl
  refine ⟨h, once, fun Λ a t y hy => wired_more (wired_hash' (M' := K) e ((pass 0 (by decide)).2 Λ a t y hy)) fun d => by omega, fun a => ?_⟩
  obtain ⟨b, hb⟩ : ∃ b, P.r.b = b + 1 := ⟨P.r.b - 1, by have := (small (F := P.form)).1; change 0 < P.r.b at this; omega⟩
  let t : Shape := .node (known (num 1)) (.node (known (num 1)) lot)
  refine wired_more (wired_commit' (M' := K) hN e ((pass 1 (by decide)).2 _ a lot ⟨.node (reg 513) (cover P.r.b), 1, _⟩ rfl)) fun d => ?_
  have r : (Shape.node (reg 513) (cover P.r.b)).reads d ≤ 517 + reach 1536 P.r.b d.snd := by
    have := reads_reg' 513 d.fst; have := reads_halves (n := 1536) (k := P.r.b) d.snd
    rw [show cover P.r.b = halves 1536 P.r.b by rw [hb]; rfl]
    cases d <;> first | exact Nat.zero_le _ | (change (reg 513).reads _ + (halves 1536 P.r.b).reads _ + 1 ≤ _; omega)
  have := Nat.mul_le_mul_left g (show (t.size - 1) / 1088 + max 1 (1 + blocks (depth 1536 d.snd.fst) + blocks' P.r.b (depth 1536 d.snd.snd)) ≤
    1 + max 1 (blocks (depth 1536 d.snd.fst) + blocks' P.r.b (depth 1536 d.snd.snd)) by rw [show (t.size - 1) / 1088 = 0 by decide +kernel]; omega)
  have : t.whole ≤ 1100 := by decide +kernel
  have le : ∀ d : Need, (match (Shape.node (reg 513) (cover P.r.b)).value, d with | some _, _ | _, .none => ((0 : ℕ), Need.none) | _, _ => (t.whole + ((Shape.node (reg 513) (cover P.r.b)).reads d +
      2 ^ 15 * blocks (depth 1536 d.snd.fst)) + g * ((t.size - 1) / 1088 + max 1 (1 + blocks (depth 1536 d.snd.fst) + blocks' P.r.b (depth 1536 d.snd.snd))), .all)).1 ≤
      t.whole + ((Shape.node (reg 513) (cover P.r.b)).reads d + 2 ^ 15 * blocks (depth 1536 d.snd.fst)) + g * ((t.size - 1) / 1088 + max 1 (1 + blocks (depth 1536 d.snd.fst) +
        blocks' P.r.b (depth 1536 d.snd.snd))) := fun d => by cases d <;> first | exact Nat.zero_le _ | exact le_rfl
  refine (Nat.add_le_add_right (Nat.add_le_add_right (le d) _) _).trans ?_
  simp only [commitUnits, movedUnits, reach] at *; omega
omit [Sound P] in
theorem passes_forger (e : M.ans = forgerAns) (s : Val) : Passes g E M s := fun j hj => by
  let tag : Code := .ite (ap .eq (.comp .fst .fst) (.num 1)) (.num 1) (ap .add (.comp .fst .fst) (.num 1))
  have sj := Nat.size_le.2 (show j < 2 ^ 2 from hj)
  refine ⟨fun v => ?_, fun Λ a t y hy => ?_⟩
  · have test : run E (kindIs 1) (pair (pair (num j) v) s) = pure (num (if num j = num 1 then 1 else 0), 3 + (Nat.size 1 + 1) + 1 + (j.size + 1 + (Nat.size 1 + 1)) + 1) := rfl
    rw [e, passed]
    by_cases h₀ : j = 0
    · subst h₀; exact ⟨pair (num 0) (pair (num 0) v), _, ⟨rfl, rfl, rfl⟩, by rw [Nat.size_zero]; omega, run_asks (run_pair rfl (run_else (m := 3) (n := 1) rfl rfl))⟩
    rw [if_neg h₀]
    by_cases h₁ : j = 1
    · subst h₁
      exact ⟨_, _, rfl, by simp only [Nat.size_zero, Nat.size_one]; omega, run_asks (run_pair rfl (run_then (x := num 1) (m := 3) rfl (by simp)
        (run_pair rfl (run_pair (run_then test (by simp) rfl) (j := 3) rfl))))⟩
    · rw [if_neg fun z => h₁ (num.inj z)] at test
      rw [if_neg h₁]
      exact ⟨pair (num 0) (pair (num 1) (pair (num (j + 1)) v)), _, rfl, by simp only [Nat.size_zero, Nat.size_one]; omega,
        run_asks (run_pair rfl (run_then (m := 3) rfl (fun z => h₀ (num.inj z)) (run_pair rfl (run_pair (run_else test
          (n := 3 + (Nat.size 1 + 1) + 1 + (j.size + Nat.size 1 + 1) + 1) rfl) (j := 3) rfl))))⟩
  · let z := Shape.node (.node (known (num j)) t) (known s)
    have fin {c : Code} {u : Shape} (h : Flat Λ a g c z u 35 0) (e₁ : passed j t = (known (num 0)).both u) (e₂ : M.ans = .comp .ask (.pair (.num 0) c)) :
        Wired Λ a g M (known (num 0)) (.node (known (num j)) t) (fun d => (y.back d).1 + 40) s :=
      wired_of rfl e₂ (((flat_num 0).two h).feed (lays_called (e₁ ▸ hy))) fun d => by omega
    by_cases h₀ : j = 0
    · subst h₀; exact fin (.of (Lays.zero (flat_fst.next flat_fst) flat_fst) (by omega) fun _ => le_rfl) rfl e
    have tg : Flat Λ a g tag z (known (num (if j = 1 then 1 else j + 1))) 25 0 := by
      have k := flat_kind (Λ := Λ) (a := a) (g := g) 1 j (by decide) hj t (known s)
      by_cases h₁ : j = 1
      · rw [if_pos h₁] at k ⊢; exact .of (Nilas.Lays.pos one_ne_zero k (flat_num 1)) (by omega) fun _ => le_rfl
      · rw [if_neg h₁] at k ⊢
        exact .of (Lays.zero k (((flat_fst.next flat_fst).two (flat_num 1)).feed (lays_known .add (num j) (num 1)))) (by change 13 + (3 + 1 + 1 + (j.size + Nat.size 1 + 1 + 1) + 1) + 1 ≤ _; rw [Nat.size_one]; omega) fun _ => le_rfl
    exact fin (.of (Nilas.Lays.pos h₀ (flat_fst.next flat_fst) ((flat_num 1).two (tg.two (flat_fst.next flat_snd)))) (by omega) fun _ => le_rfl) (by rw [passed, if_neg h₀]) e
end Cost.Range.Lists
