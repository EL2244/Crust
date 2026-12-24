import Isa.Sym.Trie
/-! # Linear forms over integers, and their ranges -/
namespace PQ.Sample
open Isa Sym

/-- Coefficients of the variables 0, 1, ..; variable 0 has the value 1. -/
abbrev Form := List Int

def ev (γ : Nat → Int) : Nat → Form → Int
  | _, [] => 0
  | i, c :: r => c * γ i + ev γ (i + 1) r

def fadd : Form → Form → Form
  | [], g => g
  | f, [] => f
  | a :: f, b :: g => (a + b) :: fadd f g

def fmul (k : Int) : Form → Form
  | [] => []
  | a :: f => (k * a) :: fmul k f

def fsub (f g : Form) : Form := fadd f (fmul (-1) g)
def cst (v : Int) : Form := [v]
def var : Nat → Form
  | 0 => [1]
  | i + 1 => 0 :: var i

/-- All coefficients are multiples of `m` (zero, for `m = 0`). -/
def multiple (m : Int) : Form → Bool
  | [] => true
  | a :: f => decide (a % m = 0) && multiple m f

def same (f g : Form) : Bool := multiple 0 (fsub f g)

abbrev Span := Int × Int

def scale (c : Int) (s : Span) : Span := if 0 ≤ c then (c * s.1, c * s.2) else (c * s.2, c * s.1)

def range0 (iv : Trie Span) : Nat → Form → Option Span
  | _, [] => some (0, 0)
  | i, c :: r =>
    match range0 iv (i + 1) r with
    | none => none
    | some s =>
      if c = 0 then some s else
      match iv.get i with
      | none => none
      | some x => some ((scale c x).1 + s.1, (scale c x).2 + s.2)

def meet : Option Span → Option Span → Option Span
  | none, b => b
  | a, none => a
  | some a, some b => some (max a.1 b.1, min a.2 b.2)

/-- The quotient of the coefficients at the last variable of `g`. -/
def ratio : Form → Form → Int
  | a :: f, b :: g => if multiple 0 g then (if b = 0 then 0 else a / b) else ratio f g
  | _, _ => 0

def rangeBy (iv : Trie Span) (f : Form) : List (Form × Span) → Option Span
  | [] => range0 iv 0 f
  | (g, x) :: r =>
    let a := ratio f g
    meet (rangeBy iv f r) ((range0 iv 0 (fsub f (fmul a g))).map fun s => ((scale a x).1 + s.1, (scale a x).2 + s.2))

variable {γ : Nat → Int}

@[simp] theorem ev_fadd : ∀ (i : Nat) (f g : Form), ev γ i (fadd f g) = ev γ i f + ev γ i g
  | _, [], _ => by simp [fadd, ev]
  | _, _ :: _, [] => by simp [fadd, ev]
  | i, a :: f, b :: g => by simp only [fadd, ev, ev_fadd, Int.add_mul]; omega

@[simp] theorem ev_fmul (k : Int) : ∀ (i : Nat) (f : Form), ev γ i (fmul k f) = k * ev γ i f
  | _, [] => by simp [fmul, ev]
  | i, a :: f => by simp only [fmul, ev, ev_fmul k, Int.mul_add, Int.mul_assoc]

@[simp] theorem ev_fsub (i : Nat) (f g : Form) : ev γ i (fsub f g) = ev γ i f - ev γ i g := by
  simp only [fsub, ev_fadd, ev_fmul]; omega

theorem ev_cst (h : γ 0 = 1) (v : Int) : ev γ 0 (cst v) = v := by simp [cst, ev, h]

theorem ev_var' : ∀ (j i : Nat), ev γ i (var j) = γ (i + j)
  | 0, i => by simp [var, ev]
  | j + 1, i => by simp only [var, ev, ev_var' j, Int.zero_mul, Int.zero_add]; congr 1; omega

@[simp] theorem ev_var (j : Nat) : ev γ 0 (var j) = γ j := by rw [ev_var', Nat.zero_add]

theorem multiple_dvd {m : Int} : ∀ {f : Form} (i : Nat), multiple m f = true → m ∣ ev γ i f
  | [], _, _ => Int.dvd_zero _
  | a :: f, i, h => by
    simp only [multiple, Bool.and_eq_true, decide_eq_true_eq] at h
    exact Int.dvd_add (Int.dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero h.1)) (multiple_dvd (i + 1) h.2)

theorem same_ev {f g : Form} (h : same f g = true) : ev γ 0 f = ev γ 0 g := by
  have := multiple_dvd (γ := γ) 0 h
  rw [ev_fsub, Int.zero_dvd] at this; omega

theorem ev_congr {δ : Nat → Int} : ∀ (f : Form) (i : Nat), (∀ j, j < i + f.length → γ j = δ j) → ev γ i f = ev δ i f
  | [], _, _ => rfl
  | c :: r, i, h => by
    simp only [ev, h i (by simp), ev_congr r (i + 1) fun j hj => h j (by simp; omega)]

def In (x : Int) (s : Span) : Prop := s.1 ≤ x ∧ x ≤ s.2

theorem scale_in {x : Int} {s : Span} (c : Int) (h : In x s) : In (c * x) (scale c s) := by
  unfold scale; split
  · rename_i k; exact ⟨Int.mul_le_mul_of_nonneg_left h.1 k, Int.mul_le_mul_of_nonneg_left h.2 k⟩
  · have k : c ≤ 0 := by omega
    exact ⟨Int.mul_le_mul_of_nonpos_left k h.2, Int.mul_le_mul_of_nonpos_left k h.1⟩

theorem range0_in {iv : Trie Span} (H : ∀ i s, iv.get i = some s → In (γ i) s) : ∀ {f : Form} {i s},
    range0 iv i f = some s → In (ev γ i f) s
  | [], _, _, h => by cases h; exact ⟨Int.le_refl _, Int.le_refl _⟩
  | c :: r, i, s, h => by
    simp only [range0] at h
    split at h
    · cases h
    rename_i t ht
    have := range0_in H ht
    split at h
    · rename_i z; cases h; simpa [ev, z] using this
    split at h
    · cases h
    rename_i x hx
    cases h
    have k := scale_in c (H i x hx)
    simp only [In, ev] at *; omega

theorem rangeBy_in {iv : Trie Span} (H : ∀ i s, iv.get i = some s → In (γ i) s) {f : Form} : ∀ {l : List (Form × Span)} {s},
    (∀ e ∈ l, In (ev γ 0 e.1) e.2) → rangeBy iv f l = some s → In (ev γ 0 f) s
  | [], _, _, h => range0_in H h
  | (g, x) :: r, s, L, h => by
    simp only [rangeBy] at h
    have A : ∀ t, rangeBy iv f r = some t → In (ev γ 0 f) t := fun t => rangeBy_in H fun e he => L e (List.mem_cons_of_mem _ he)
    have B : ∀ t, (range0 iv 0 (fsub f (fmul (ratio f g) g))).map
        (fun s => ((scale (ratio f g) x).1 + s.1, (scale (ratio f g) x).2 + s.2)) = some t → In (ev γ 0 f) t := by
      intro t ht
      obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 ht
      have k1 := range0_in H hu
      have k2 := scale_in (ratio f g) (L _ (List.mem_cons_self ..))
      simp only [In, ev_fsub, ev_fmul] at *; omega
    generalize rangeBy iv f r = p at *
    generalize Option.map _ _ = q at *
    match p, q with
    | none, q => exact B s h
    | some a, none => exact A s h
    | some a, some b =>
      cases h
      have := A a rfl; have := B b rfl
      simp only [In] at *; omega

end PQ.Sample
