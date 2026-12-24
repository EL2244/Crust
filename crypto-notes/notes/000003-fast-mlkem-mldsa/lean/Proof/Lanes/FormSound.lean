import Proof.Lanes.Form
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
/-! # Soundness of the arithmetic on forms -/
namespace PQ.Lanes

theorem p2_eq (s : Nat) : p2 s = 2 ^ s := by simp [p2]

theorem p2_pos (s : Nat) : 0 < p2 s := by rw [p2_eq]; exact Int.pow_pos (by decide)

theorem ile_iff {a b : Int} : ile a b = true ↔ a ≤ b := by
  cases a <;> cases b <;> simp [ile, Nat.ble_eq] <;> omega

theorem ieq_iff {a b : Int} : ieq a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [ieq, Nat.beq_eq]

theorem izero_iff {a : Int} : izero a = true ↔ a = 0 := by
  cases a <;> simp [izero, Nat.beq_eq]

theorem ineg_iff {a : Int} : ineg a = true ↔ a < 0 := by
  cases a <;> simp [ineg]

theorem ile_false {a b : Int} : ile a b = false ↔ b < a := by
  rw [← Bool.not_eq_true, ile_iff]; omega

theorem ineg_false {a : Int} : ineg a = false ↔ 0 ≤ a := by
  rw [← Bool.not_eq_true, ineg_iff]; omega

theorem imin_eq (a b : Int) : imin a b = min a b := by
  unfold imin
  cases h : ile a b
  · have := ile_false.1 h; simp only [Bool.cond_false]; omega
  · have := ile_iff.1 h; simp only [Bool.cond_true]; omega

theorem imax_eq (a b : Int) : imax a b = max a b := by
  unfold imax
  cases h : ile a b
  · have := ile_false.1 h; simp only [Bool.cond_false]; omega
  · have := ile_iff.1 h; simp only [Bool.cond_true]; omega

theorem even_iff {a : Int} {s : Nat} : even a s = true ↔ (2 : Int) ^ s ∣ a := by
  unfold even
  rw [Nat.beq_eq, ← Int.natAbs_dvd_natAbs, Int.natAbs_pow]
  exact Nat.dvd_iff_mod_eq_zero.symm

variable {α : Nat → Int}

theorem Ts.add_sound : ∀ (a b : Ts), (a.add b).sum α = a.sum α + b.sum α ∧ (a.Ok α → b.Ok α → (a.add b).Ok α)
  | .nil, b => by simp [Ts.add, Ts.sum]
  | .cons c k lo hi r, b => by
    have ih := Ts.add_sound r
    rw [Ts.add]
    induction b with
    | nil => exact ⟨by simp [Ts.merge, Ts.sum], fun h _ => h⟩
    | cons c' k' lo' hi' r' ihb =>
      unfold Ts.merge
      cases e : Nat.beq k k'
      · cases Nat.ble k k'
        · simp only [Bool.cond_false, Ts.sum, Ts.Ok] at ihb ⊢
          exact ⟨by rw [ihb.1]; ring, fun h1 h2 => ⟨h2.1, ihb.2 h1 h2.2⟩⟩
        · simp only [Bool.cond_false, Bool.cond_true, Ts.sum, Ts.Ok]
          exact ⟨by rw [(ih _).1]; simp only [Ts.sum]; ring, fun h1 h2 => ⟨h1.1, (ih _).2 h1.2 h2⟩⟩
      · obtain rfl := Nat.eq_of_beq_eq_true e
        cases z : izero (c + c')
        · simp only [Bool.cond_false, Bool.cond_true, Ts.sum, Ts.Ok]
          exact ⟨by rw [(ih _).1]; ring, fun h1 h2 => ⟨h1.1, (ih _).2 h1.2 h2.2⟩⟩
        · have := izero_iff.1 z
          simp only [Bool.cond_true, Ts.sum, Ts.Ok]
          refine ⟨?_, fun h1 h2 => (ih _).2 h1.2 h2.2⟩
          rw [(ih _).1]
          have : c * α k + c' * α k = 0 := by rw [← add_mul, this, zero_mul]
          linarith

theorem Ts.add_sum (a b : Ts) : (a.add b).sum α = a.sum α + b.sum α := (Ts.add_sound a b).1
theorem Ts.add_ok {a b : Ts} (h1 : a.Ok α) (h2 : b.Ok α) : (a.add b).Ok α := (Ts.add_sound a b).2 h1 h2

theorem Ts.scale_sum (m : Int) : ∀ a : Ts, (a.scale m).sum α = m * a.sum α
  | .nil => by simp [Ts.scale, Ts.sum]
  | .cons c k lo hi r => by simp only [Ts.scale, Ts.sum, Ts.scale_sum m r]; ring

theorem Ts.scale_ok (m : Int) : ∀ {a : Ts}, a.Ok α → (a.scale m).Ok α
  | .nil, _ => trivial
  | .cons .., h => ⟨h.1, Ts.scale_ok m h.2⟩

theorem Ts.least_le : ∀ {a : Ts}, a.Ok α → a.least ≤ a.sum α
  | .nil, _ => le_refl _
  | .cons c k lo hi r, h => by
    have := Ts.least_le h.2
    simp only [Ts.least, Ts.sum]
    cases e : ineg c
    · have := ineg_false.1 e; simp only [Bool.cond_false]; nlinarith [h.1.1]
    · have := ineg_iff.1 e; simp only [Bool.cond_true]; nlinarith [h.1.2]

theorem Ts.le_most : ∀ {a : Ts}, a.Ok α → a.sum α ≤ a.most
  | .nil, _ => le_refl _
  | .cons c k lo hi r, h => by
    have := Ts.le_most h.2
    simp only [Ts.most, Ts.sum]
    cases e : ineg c
    · have := ineg_false.1 e; simp only [Bool.cond_false]; nlinarith [h.1.2]
    · have := ineg_iff.1 e; simp only [Bool.cond_true]; nlinarith [h.1.1]

theorem Ts.high_low (s : Nat) : ∀ a : Ts, a.sum α = 2 ^ s * (a.high s).sum α + (a.low s).sum α
  | .nil => by simp [Ts.high, Ts.low, Ts.sum]
  | .cons c k lo hi r => by
    have ih := Ts.high_low s r
    unfold Ts.high Ts.low
    cases e : even c s
    · simp only [Bool.cond_false, Ts.sum, ih]; ring
    · obtain ⟨d, rfl⟩ := even_iff.1 e
      have : (2 : Int) ^ s ≠ 0 := by positivity
      simp only [Bool.cond_true, Ts.sum, ih, p2_eq, Int.mul_ediv_cancel_left _ this]; ring

theorem Ts.high_ok (s : Nat) : ∀ {a : Ts}, a.Ok α → (a.high s).Ok α
  | .nil, _ => trivial
  | .cons c k lo hi r, h => by
    unfold Ts.high
    cases even c s
    · exact Ts.high_ok s h.2
    · exact ⟨h.1, Ts.high_ok s h.2⟩

theorem Ts.low_ok (s : Nat) : ∀ {a : Ts}, a.Ok α → (a.low s).Ok α
  | .nil, _ => trivial
  | .cons c k lo hi r, h => by
    unfold Ts.low
    cases even c s
    · exact ⟨h.1, Ts.low_ok s h.2⟩
    · exact Ts.low_ok s h.2

theorem Ts.eq_nil {a : Ts} (h : a.isNil = true) : a = .nil := by cases a <;> simp_all [Ts.isNil]

theorem Val.const_at (c : Int) : (Val.const c).At α c := ⟨trivial, by simp [Val.const, Ts.sum], le_refl _, le_refl _⟩

theorem Val.one_at {k : Nat} {lo hi : Int} (h1 : lo ≤ α k) (h2 : α k ≤ hi) : (Val.one k lo hi).At α (α k) :=
  ⟨⟨⟨h1, h2⟩, trivial⟩, by simp [Val.one, Ts.sum], h1, h2⟩

theorem Val.At.add {a b : Val} {A B : Int} (ha : a.At α A) (hb : b.At α B) : (a.add b).At α (A + B) := by
  have l := add_le_add ha.lo hb.lo
  have h := add_le_add ha.hi hb.hi
  unfold Val.add
  cases e : Nat.beq a.s b.s
  · cases e' : Nat.ble a.s b.s
    · have : b.s ≤ a.s := by have := Nat.ble_eq ▸ (Bool.not_eq_true _ ▸ e' : ¬ Nat.ble a.s b.s = true); omega
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le this
      refine ⟨Ts.add_ok ha.ok (Ts.scale_ok _ hb.ok), ?_, l, h⟩
      simp only [Bool.cond_false, Ts.add_sum, Ts.scale_sum, p2_eq]
      have e1 := ha.eq
      have e2 := hb.eq
      rw [show a.s - b.s = d by omega]
      rw [hd, pow_add] at e1
      rw [hd, pow_add]
      linear_combination e1 + 2 ^ d * e2
    · have : a.s ≤ b.s := Nat.le_of_ble_eq_true e'
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le this
      refine ⟨Ts.add_ok (Ts.scale_ok _ ha.ok) hb.ok, ?_, l, h⟩
      simp only [Bool.cond_false, Bool.cond_true, Ts.add_sum, Ts.scale_sum, p2_eq]
      have e1 := ha.eq
      have e2 := hb.eq
      rw [show b.s - a.s = d by omega]
      rw [hd, pow_add] at e2
      rw [hd, pow_add]
      linear_combination e2 + 2 ^ d * e1
  · have := Nat.eq_of_beq_eq_true e
    refine ⟨Ts.add_ok ha.ok hb.ok, ?_, l, h⟩
    simp only [Bool.cond_true, Ts.add_sum]
    have e2 := hb.eq
    rw [← this] at e2
    linear_combination ha.eq + e2

theorem Val.At.scale {a : Val} {A : Int} (m : Int) (ha : a.At α A) : (a.scale m).At α (m * A) := by
  unfold Val.scale
  cases z : izero m
  · have e : m * A * 2 ^ a.s = m * a.c + (a.ts.scale m).sum α := by
      rw [Ts.scale_sum]; linear_combination m * ha.eq
    cases n : ineg m
    · have := ineg_false.1 n
      exact ⟨Ts.scale_ok _ ha.ok, e, by simp only [Bool.cond_false]; nlinarith [ha.lo], by simp only [Bool.cond_false]; nlinarith [ha.hi]⟩
    · have := ineg_iff.1 n
      exact ⟨Ts.scale_ok _ ha.ok, e, by simp only [Bool.cond_false, Bool.cond_true]; nlinarith [ha.hi],
        by simp only [Bool.cond_false, Bool.cond_true]; nlinarith [ha.lo]⟩
  · rw [izero_iff.1 z, zero_mul A]; exact Val.const_at 0

theorem Val.At.sub {a b : Val} {A B : Int} (ha : a.At α A) (hb : b.At α B) : (a.sub b).At α (A - B) := by
  have := ha.add (hb.scale (-1))
  rwa [show A + -1 * B = A - B by ring] at this

theorem ceil_le {L V : Int} {s : Nat} (h : L ≤ V * 2 ^ s) : -((-L) / p2 s) ≤ V := by
  have := Int.le_ediv_of_mul_le (p2_pos s) (show -V * p2 s ≤ -L by rw [p2_eq]; linarith)
  omega

theorem le_floor {L V : Int} {s : Nat} (h : V * 2 ^ s ≤ L) : V ≤ L / p2 s :=
  Int.le_ediv_of_mul_le (p2_pos s) (by rw [p2_eq]; exact h)

theorem Val.At.tight {a : Val} {A : Int} (ha : a.At α A) : a.tight.At α A := by
  have l : imax a.lo (-((-(a.c + a.ts.least)) / p2 a.s)) ≤ A := by
    rw [imax_eq]; exact max_le ha.lo (ceil_le (by have := Ts.least_le ha.ok; linarith [ha.eq]))
  have h : A ≤ imin a.hi ((a.c + a.ts.most) / p2 a.s) := by
    rw [imin_eq]; exact le_min ha.hi (le_floor (by have := Ts.le_most ha.ok; linarith [ha.eq]))
  unfold Val.tight
  cases e : Nat.beq a.s 0
  · cases n : (a.ts.low a.s).isNil
    · exact ⟨ha.ok, ha.eq, l, h⟩
    · refine ⟨Ts.high_ok _ ha.ok, ?_, l, h⟩
      have e1 := ha.eq
      rw [Ts.high_low a.s, Ts.eq_nil n] at e1
      have : a.c = 2 ^ a.s * (A - (a.ts.high a.s).sum α) := by simp only [Ts.sum] at e1; linarith
      have p : (2 : Int) ^ a.s ≠ 0 := by positivity
      simp only [Bool.cond_false, Bool.cond_true, p2_eq]
      rw [this, Int.mul_ediv_cancel_left _ p]; ring
  · have := Nat.eq_of_beq_eq_true e
    exact ⟨ha.ok, by simpa [this] using ha.eq, l, h⟩

theorem Val.At.split {a h l : Val} {A : Int} {j : Nat} (ha : a.At α A) (e : a.split j = some (h, l)) :
    h.At α (A / 2 ^ j) ∧ l.At α (A % 2 ^ j) := by
  unfold Val.split at e
  simp only [Nat.add_eq] at e
  generalize hq : (a.c + (a.ts.low (a.s + j)).least) / p2 (a.s + j) = g at e
  cases c : ile (a.c - g * p2 (a.s + j) + (a.ts.low (a.s + j)).most) (p2 (a.s + j) - 1)
  · simp [c] at e
  · simp only [c, Bool.cond_true, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    have c := ile_iff.1 c
    have lok := Ts.low_ok (a.s + j) ha.ok
    have l1 := Ts.least_le lok
    have l2 := Ts.le_most lok
    have g0 : g * p2 (a.s + j) ≤ a.c + (a.ts.low (a.s + j)).least := hq ▸ Int.ediv_mul_le _ (p2_pos _).ne'
    have e1 := ha.eq
    rw [Ts.high_low (a.s + j)] at e1
    rw [p2_eq] at c g0
    generalize hH : (a.ts.high (a.s + j)).sum α = H at *
    generalize hL : (a.ts.low (a.s + j)).sum α = L at *
    have ps : (0 : Int) < 2 ^ a.s := by positivity
    have pj : (0 : Int) < 2 ^ j := by positivity
    have key : (A - (g + H) * 2 ^ j) * 2 ^ a.s = a.c - g * 2 ^ (a.s + j) + L := by rw [pow_add] at e1 ⊢; linarith
    have r0 : 0 ≤ A - (g + H) * 2 ^ j := by
      by_contra n
      have : (A - (g + H) * 2 ^ j) * 2 ^ a.s < 0 := mul_neg_of_neg_of_pos (by omega) ps
      linarith
    have r1 : A - (g + H) * 2 ^ j < 2 ^ j := by
      by_contra n
      have : 2 ^ j * 2 ^ a.s ≤ (A - (g + H) * 2 ^ j) * 2 ^ a.s := mul_le_mul_of_nonneg_right (by omega) ps.le
      rw [pow_add] at c key
      linarith
    have u := (Int.ediv_emod_unique (a := A) (b := 2 ^ j) (r := A - (g + H) * 2 ^ j) (q := g + H) pj).2 ⟨by ring, r0, r1⟩
    refine ⟨⟨Ts.high_ok _ ha.ok, by simp only [u.1, hH]; ring, ?_, ?_⟩, lok, by simp only [u.2, hL, p2_eq]; exact key, ?_, ?_⟩
    · simp only [p2_eq]; exact Int.ediv_le_ediv pj ha.lo
    · simp only [p2_eq]; exact Int.ediv_le_ediv pj ha.hi
    · rw [u.2]; exact ceil_le (by rw [key, p2_eq]; linarith)
    · rw [u.2]; exact le_floor (by rw [key, p2_eq]; linarith)

theorem Val.At.over {a l : Val} {A : Int} {j : Nat} (ha : a.At α A) (hl : l.At α (A % 2 ^ j)) :
    (a.over j l).At α (A / 2 ^ j) := by
  have d := ha.sub hl
  have pj : (0 : Int) < 2 ^ j := by positivity
  refine ⟨d.ok, ?_, ?_, ?_⟩
  · simp only [Val.over, Nat.add_eq]
    rw [← d.eq, pow_add]
    have := Int.mul_ediv_add_emod A (2 ^ j)
    linear_combination 2 ^ (a.sub l).s * this
  · simp only [Val.over, p2_eq]; exact Int.ediv_le_ediv pj ha.lo
  · simp only [Val.over, p2_eq]; exact Int.ediv_le_ediv pj ha.hi

end PQ.Lanes
