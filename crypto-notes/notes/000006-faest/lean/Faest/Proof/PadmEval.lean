import Faest.Proof.PadmDP
import Faest.Proof.IrredFast
/-! Evaluating the recursion: generating polynomials packed into numbers. -/
namespace Faest
namespace Padm

theorem LB_add (s : Sh) (a b : Nat) (φ ψ : Nat → Nat) :
    LB s a b (fun c => φ c + ψ c) = LB s a b φ + LB s a b ψ := by
  induction s generalizing a b φ ψ with
  | cell ma mb dd => simp only [LB]; split <;> simp [Nat.mul_add]
  | node cap l r ihl ihr => simp only [LB]; split; rfl; split; rfl; simp only [ihr, ihl, bsum_add]

theorem LB_mul (s : Sh) (a b k : Nat) (φ : Nat → Nat) :
    LB s a b (fun c => k * φ c) = k * LB s a b φ := by
  induction s generalizing a b φ with
  | cell ma mb dd => simp only [LB]; split; rfl; exact Nat.mul_left_comm ..
  | node cap l r ihl ihr => simp only [LB]; split; rfl; split; rfl; simp only [ihr, ihl, bsum_mul]

theorem LB_mono (s : Sh) (a b : Nat) {φ ψ : Nat → Nat} (h : ∀ c, φ c ≤ ψ c) :
    LB s a b φ ≤ LB s a b ψ := by
  have : ψ = fun c => φ c + (ψ c - φ c) := funext fun c => by have := h c; omega
  rw [this, LB_add]; omega

def PP (X : Nat) : Sh → Nat → Nat → Nat
  | .cell ma mb dd, a, b => if a + b = 0 then 1 else ma ^ a * mb ^ b * X ^ (1 + (a + b) * dd)
  | .node cap l r, a, b => if a + b = 0 then 1 else if cap < a + b then 0 else
      X * bsum a fun x x' => bsum b fun y y' => PP X l x y * PP X r x' y'

theorem LB_pow (X : Nat) (s : Sh) (a b : Nat) : LB s a b (fun c => X ^ c) = PP X s a b := by
  induction s generalizing a b with
  | cell ma mb dd => simp [LB, PP]
  | node cap l r ihl ihr =>
    simp only [LB, PP]; split; rfl
    split; rfl
    have e (x' y' c : Nat) : LB r x' y' (fun c' => X ^ (1 + c + c')) = (X * PP X r x' y') * X ^ c := by
      simp only [Nat.pow_add]; rw [LB_mul, ihr]; grind
    simp only [e, LB_mul, ihl, ← bsum_mul]
    congr 1; funext x x'; congr 1; funext y y'; grind

def geo (Y : Nat) : Nat → Nat
  | 0 => 0
  | c + 1 => geo Y c + (Y + 1) ^ c

theorem geo_eq (Y c : Nat) : (Y + 1) ^ c = 1 + Y * geo Y c := by
  induction c with
  | zero => rfl
  | succ c ih => rw [geo, Nat.pow_succ, Nat.mul_add]; grind

/-- Reading off the sum of the coefficients up to degree `T`. -/
theorem extract_le (s : Sh) (a b T Y : Nat) (htot : LB s a b (fun _ => 1) ≤ Y) :
    PP (Y + 1) s a b % (Y + 1) ^ (T + 1) % Y ≤ LB s a b fun c => if c ≤ T then 1 else 0 := by
  have h1 : PP (Y + 1) s a b = LB s a b (fun c => if c ≤ T then (Y + 1) ^ c else 0) +
      (Y + 1) ^ (T + 1) * LB s a b (fun c => if c ≤ T then 0 else (Y + 1) ^ (c - (T + 1))) := by
    rw [← LB_pow, ← LB_mul, ← LB_add]; congr 1; funext c
    split
    · simp
    · rw [← Nat.pow_add]; simp; congr 1; omega
  have h2 : LB s a b (fun c => if c ≤ T then (Y + 1) ^ c else 0) < (Y + 1) ^ (T + 1) := by
    have := LB_mono s a b (φ := fun c => if c ≤ T then (Y + 1) ^ c else 0)
      (ψ := fun _ => (Y + 1) ^ T * 1) fun c => by
        split
        · simpa using Nat.pow_le_pow_right (by omega) ‹_›
        · omega
    rw [LB_mul] at this
    have h3 := Nat.mul_le_mul_left ((Y + 1) ^ T) htot
    have h4 : 0 < (Y + 1) ^ T := Nat.pow_pos (by omega)
    rw [Nat.pow_succ, Nat.mul_add]; omega
  have h5 : LB s a b (fun c => if c ≤ T then (Y + 1) ^ c else 0) =
      LB s a b (fun c => if c ≤ T then 1 else 0) +
        Y * LB s a b (fun c => if c ≤ T then geo Y c else 0) := by
    rw [← LB_mul, ← LB_add]; congr 1; funext c
    split
    · exact geo_eq Y c
    · simp
  rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2, h5, Nat.add_mul_mod_self_left]
  exact Nat.mod_le _ _

/-! ### Tables -/

def addL : List Nat → List Nat → List Nat
  | a :: u, b :: v => (a + b) :: addL u v
  | u, [] => u
  | [], v => v

def row : Nat → List Nat
  | 0 => [1]
  | n + 1 => addL (0 :: row n) (row n)

def go : List Nat → Nat → (Nat → Nat) → Nat
  | [], _, _ => 0
  | c :: w, i, g => c * g i + go w (i + 1) g

theorem go_addL (u v : List Nat) (i g) : go (addL u v) i g = go u i g + go v i g := by
  fun_induction addL u v generalizing i <;> simp_all [go, Nat.add_mul] <;> omega

theorem length_addL (u v : List Nat) : (addL u v).length = max u.length v.length := by
  fun_induction addL u v <;> simp_all <;> omega

theorem length_row (n : Nat) : (row n).length = n + 1 := by
  induction n <;> simp [row, length_addL, *]

theorem go_succ (w : List Nat) (i g) : go w (i + 1) g = go w i fun j => g (j + 1) := by
  induction w generalizing i <;> simp [go, *]

theorem go_congr (w : List Nat) (i : Nat) {g g' : Nat → Nat} (h : ∀ j, j < i + w.length → g j = g' j) :
    go w i g = go w i g' := by
  induction w generalizing i with
  | nil => rfl
  | cons c w ih =>
    simp only [go]; rw [h i (by simp), ih (i + 1) fun j hj => h j (by simp; omega)]

theorem bsum_go (n : Nat) (f : Nat → Nat → Nat) : bsum n f = go (row n) 0 fun i => f i (n - i) := by
  induction n generalizing f with
  | zero => simp [bsum, row, go]
  | succ n ih =>
    simp only [bsum, row, go_addL, go, ih, go_succ, Nat.zero_mul, Nat.zero_add, Nat.add_sub_add_right]
    congr 1
    exact go_congr _ _ fun j hj => by rw [length_row] at hj; congr 1; omega

def dot3 : List Nat → List Nat → List Nat → Nat
  | c :: w, p :: u, q :: v => Nat.add (Nat.mul c (Nat.mul p q)) (dot3 w u v)
  | _, _, _ => 0

theorem go_zero (w : List Nat) (i) : go w i (fun _ => 0) = 0 := by
  induction w generalizing i <;> simp [go, *]

theorem dot3_eq (w u v : List Nat) : dot3 w u v = go w 0 fun y => u.getD y 0 * v.getD y 0 := by
  induction w generalizing u v with
  | nil => simp [dot3, go]
  | cons c w ih =>
    obtain _ | ⟨p, u⟩ := u
    · simp [dot3, go_zero]
    · obtain _ | ⟨q, v⟩ := v
      · simp [dot3, go_zero]
      · simp [dot3, go, ih, go_succ]

noncomputable def forceL {α : Type} : List Nat → (List Nat → α) → α
  | [], k => k []
  | x :: l, k => force x fun x => forceL l fun l => k (x :: l)
theorem forceL_eq {α : Type} (l : List Nat) (k : List Nat → α) : forceL l k = k l := by
  induction l generalizing k <;> simp [forceL, force_eq, *]
noncomputable def forceLL {α : Type} : List (List Nat) → (List (List Nat) → α) → α
  | [], k => k []
  | x :: l, k => forceL x fun x => forceLL l fun l => k (x :: l)
theorem forceLL_eq {α : Type} (l : List (List Nat)) (k : List (List Nat) → α) : forceLL l k = k l := by
  induction l generalizing k <;> simp [forceLL, forceL_eq, *]

noncomputable def pasK {α : Type} : Nat → (List (List Nat) → List Nat → α) → α
  | 0, k => k [] [1]
  | n + 1, k => pasK n fun t r => forceL (addL (0 :: r) r) fun r' => k (t ++ [r]) r'
theorem pasK_eq {α : Type} (n : Nat) (k : List (List Nat) → List Nat → α) :
    pasK n k = k ((List.range n).map row) (row n) := by
  induction n generalizing k <;> simp [pasK, row, forceL_eq, List.range_succ, *]

def mk (A B : Nat) (f : Nat → Nat → Nat) : List (List Nat) :=
  (List.range (A + 1)).map fun a => (List.range (B + 1)).map (f a)

def entry (pas : List (List Nat)) (X B cap : Nat) (t u : List (List Nat)) (a b : Nat) : Nat :=
  if a + b = 0 then 1 else if cap < a + b then 0 else
    X * go (pas.getD a []) 0 fun x => dot3 (pas.getD b []) (t.getD x []) ((u.getD (a - x) []).drop (B - b))

theorem entry_eq (X A B cap : Nat) (l r : Sh) {a b : Nat} (ha : a ≤ A) (hb : b ≤ B) :
    entry ((List.range (A + B + 1)).map row) X B cap (mk A B (PP X l)) ((mk A B (PP X r)).map List.reverse) a b = PP X (.node cap l r) a b := by
  have hp (n : Nat) (h : n < A + B + 1) : ((List.range (A + B + 1)).map row).getD n [] = row n := by
    simp [List.getD_eq_getElem?_getD, h]
  simp only [entry, PP, bsum_go, dot3_eq, hp a (by omega), hp b (by omega)]
  split; rfl
  split; rfl
  congr 1
  refine go_congr _ _ fun x hx => go_congr _ _ fun y hy => ?_
  rw [length_row] at hx hy
  have h1 : x < A + 1 := by omega
  have h2 : a - x < A + 1 := by omega
  have h3 : y < B + 1 := by omega
  have h4 : B - b + y < B + 1 := by omega
  have h5 : B - (B - b + y) = b - y := by omega
  simp [mk, List.getD_eq_getElem?_getD, h1, h2, h3, h4, h5]

/-- Each table is evaluated by itself, so that no single reduction runs long. -/
noncomputable def evalT (pas : List (List Nat)) (X A B : Nat) : Sh → List (List Nat)
  | .cell ma mb dd => force ma fun ma => force mb fun mb => force dd fun dd =>
      forceLL (mk A B (PP X (.cell ma mb dd))) id
  | .node cap l r => force cap fun cap => forceLL (evalT pas X A B l) fun t =>
      forceLL ((evalT pas X A B r).map List.reverse) fun u => forceLL (mk A B (entry pas X B cap t u)) id

theorem evalT_eq (X A B : Nat) (s : Sh) :
    evalT ((List.range (A + B + 1)).map row) X A B s = mk A B (PP X s) := by
  induction s with
  | cell ma mb dd => simp only [evalT, force_eq, forceLL_eq, id]
  | node cap l r ihl ihr =>
    simp only [evalT, ihl, ihr, forceLL_eq, force_eq, id]
    refine List.map_congr_left fun a ha => List.map_congr_left fun b hb => entry_eq X A B cap l r ?_ ?_
    · have := List.mem_range.1 ha; omega
    · have := List.mem_range.1 hb; omega

/-- The value at the root, from the tables of its children. -/
noncomputable def rootVal (X A B cap : Nat) (l r : Sh) : Nat :=
  force X fun X => force A fun A => force B fun B => pasK (A + B + 1) fun pas _ => forceLL pas fun pas =>
    forceLL (evalT pas X A B l) fun t => forceLL ((evalT pas X A B r).map List.reverse) fun u =>
      entry pas X B cap t u A B

theorem rootVal_eq (X A B cap : Nat) (l r : Sh) : rootVal X A B cap l r = PP X (.node cap l r) A B := by
  simp only [rootVal, force_eq, pasK_eq, evalT_eq, forceLL_eq]
  exact entry_eq X A B cap l r (Nat.le_refl _) (Nat.le_refl _)

end Padm
end Faest
