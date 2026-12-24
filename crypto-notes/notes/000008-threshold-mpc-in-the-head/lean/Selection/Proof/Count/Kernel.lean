import Selection.Proof.Count.Shapes
import Selection.Proof.Count.Subsets
/-!
The computation that the kernel runs. It is written with recursors, which the kernel unfolds fastest. Polynomials are
evaluated at a large number `Z` and taken modulo `Z ^ Q`. One table of perfect subtrees serves all rotations of a set.
`Z` is taken odd, so that the numbers differ in their low bits and a kernel's hash tables tell them apart quickly.
-/
namespace Selection.Count.K
noncomputable section

def join (m sh x y : Nat) : Nat := Nat.add (Nat.add x y) (Nat.mul (Nat.mod (Nat.mul x y) m) sh)

def zip (f : Nat → Nat → Nat) (xs : List Nat) : List Nat → List Nat :=
  List.rec (fun _ => []) (fun x _ ih ys => List.rec [] (fun y ys _ => f x y :: ih ys) ys) xs
def zipJoin (Z Q d : Nat) : List Nat → List Nat → List Nat := zip (join (Nat.pow Z (Nat.sub Q d)) (Nat.pow Z d))
def app (xs ys : List Nat) : List Nat := List.rec ys (fun x _ ih => x :: ih) xs
def drop (k : Nat) : List Nat → List Nat := Nat.rec id (fun _ ih xs => List.rec [] (fun _ xs _ => ih xs) xs) k
def turn (k : Nat) (xs : List Nat) : List Nat := drop k (app xs xs)
def total (m : Nat) (xs : List Nat) : Nat := List.rec 0 (fun x _ ih => Nat.add (Nat.mod x m) ih) xs

def rot (n A : Nat) : Nat := Nat.add (Nat.shiftRight A 1) (Nat.shiftLeft (Nat.land A 1) n)

def least (n A c : Nat) : Nat → Bool :=
  Nat.rec (fun _ => true) (fun _ ih x => Bool.rec false (ih (rot n x)) (Nat.ble A x)) c

def fixed (n A c : Nat) : Nat → Nat :=
  Nat.rec (fun _ => 0) (fun _ ih x => Bool.rec (ih (rot n x)) (Nat.succ (ih (rot n x))) (Nat.beq A x)) c

def ones (c : Nat) : Nat → Nat := Nat.rec (fun _ => 0) (fun _ ih A => Nat.add (Nat.land A 1) (ih (Nat.shiftRight A 1))) c

def first (leaf c : Nat) : Nat → List Nat :=
  Nat.rec (fun _ => []) (fun _ ih A => Nat.mul (Nat.land A 1) leaf :: ih (Nat.shiftRight A 1)) c

def rows (τ Z Q d : Nat) : (k : Nat) → List Nat → List (List Nat) :=
  Nat.rec (fun _ r => [r])
    (fun d ih k r => r :: ih (Nat.mod (Nat.mul 2 k) τ) (zipJoin Z Q (Nat.succ d) r (turn k r))) d

def nth (h : Nat) : List (List Nat) → List Nat :=
  Nat.rec (fun l => List.rec [] (fun x _ _ => x) l) (fun _ ih l => List.rec [] (fun _ l _ => ih l) l) h

def eval (Z Q : Nat) (rows : List (List Nat)) (t : Plan) : List Nat :=
  Plan.rec (fun h s => zip (fun _ y => y) (nth h rows) (turn s (nth h rows)))
    (fun h s => zip (fun _ y => Nat.mul y Z) (nth h rows) (turn s (nth h rows)))
    (fun d _ _ l r => zipJoin Z Q d l r) t

def share (n A : Nat) : Nat := Nat.div (Nat.succ n) (fixed n A (Nat.succ n) A)

/-- The weighted sum over the rotations of `A`, modulo `Z - 1`, if `A` is the least of them. The first summand is
large unless the number of rotations that fix `A` divides `n + 1`. -/
def term (n Z Q b D : Nat) (t : Plan) (A : Nat) : Nat :=
  Bool.rec 0 (Nat.add (Nat.mul (Nat.mod (Nat.succ n) (fixed n A (Nat.succ n) A)) (Nat.pow Z 2)) (Nat.mod (Nat.mul
    (Nat.mul (share n A) (Bool.rec 1 (Nat.pred (Nat.pred Z)) (Nat.beq (Nat.land (Nat.add (Nat.succ n) (ones (Nat.succ n) A)) 1) 1)))
    (total (Nat.pow Z Q) (eval Z Q (rows (Nat.succ n) Z Q D 1 (first (Nat.pow Z b) (Nat.succ n) A)) t))) (Nat.pred Z)))
    (Bool.rec false (least n A (Nat.succ n) A) (Nat.ble (Nat.succ A) (Nat.pow 2 (Nat.succ n))))

def sumAt (f : Nat → Nat) (n : Nat) : Nat → Nat → Nat :=
  Nat.rec (fun _ o => f o) (fun _ ih m o => Nat.add (ih (Nat.mul 2 m) o) (ih (Nat.mul 2 m) (Nat.add o m))) n

end

theorem zip_eq (f xs ys) : zip f xs ys = List.zipWith f xs ys := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih => cases ys; rfl; exact congrArg _ (ih _)

theorem app_eq (xs ys) : app xs ys = xs ++ ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg _ ih

theorem drop_eq (k xs) : drop k xs = xs.drop k := by
  induction k generalizing xs with
  | zero => rfl
  | succ k ih => cases xs; rfl; exact ih _

theorem land_one (x) : Nat.land x 1 = x % 2 := Nat.and_two_pow_sub_one_eq_mod x 1
theorem half (x) : Nat.shiftRight x 1 = x / 2 := rfl
theorem shift (x n) : Nat.shiftLeft x n = x * 2 ^ n := Nat.shiftLeft_eq x n

theorem rot_eq (n A) : rot n A = Count.rot n A := by rw [rot, land_one, shift, Nat.mul_comm]; rfl

theorem least_iff (n A c x) : least n A c x = true ↔ ∀ k < c, A ≤ rots n k x := by
  induction c generalizing x with
  | zero => exact iff_of_true rfl fun _ h => nomatch h
  | succ c ih =>
    rw [Nat.forall_lt_succ_left', ← Nat.ble_eq]
    simp only [rots, ← rot_eq, ← ih]
    change Bool.rec false (least n A c (rot n x)) (Nat.ble A x) = true ↔ _
    cases Nat.ble A x <;> simp

theorem fixed_eq (n A c x) : fixed n A c x = sum c fun k => if A = rots n k x then 1 else 0 := by
  induction c generalizing x with
  | zero => rfl
  | succ c ih =>
    rw [sum_first]
    have := ih (rot n x)
    simp only [rots, ← rot_eq]
    rw [← this]
    simp only [← Nat.beq_eq]
    change ((Bool.rec (fixed n A c (rot n x)) (fixed n A c (rot n x) + 1) (Nat.beq A x) : Nat) : Int) = _
    cases Nat.beq A x <;> simp <;> omega

theorem ones_eq (c A) : ones c A = Count.ones c A := by
  induction c generalizing A with
  | zero => rfl
  | succ c ih => rw [Count.ones, ← ih, ← land_one]; rfl

theorem sumAt_eq (f n m o) : sumAt f n m o = sum (2 ^ n) fun q => f (o + m * q) := by
  induction n generalizing m o with
  | zero => simp only [sum, Nat.pow_zero, Nat.mul_zero, Nat.add_zero, Int.zero_add]; rfl
  | succ n ih =>
    rw [Nat.pow_succ', sum_two]
    change ((sumAt f n (2 * m) o + sumAt f n (2 * m) (o + m) : Nat) : Int) = _
    rw [Int.natCast_add, ih, ih]
    congr 1 <;> exact sum_congr fun q _ => by congr 2; grind

variable {N Z Q τ : Nat} {r r' : List Nat} {g g' : Nat → Int}

/-- The first `τ` entries are the values of `g` modulo `N`. -/
def Starts (N τ : Nat) (r : List Nat) (g : Nat → Int) : Prop := ∀ s < τ, ∃ y, r[s]? = some y ∧ (N : Int) ∣ y - g s
def Lists (N τ : Nat) (r : List Nat) (g : Nat → Int) : Prop := r.length = τ ∧ Starts N τ r g

theorem lists_zip {f : Nat → Nat → Nat} {F : Int → Int → Int} (h : Lists N τ r g) (h' : Starts N τ r' g')
    (hf : ∀ (x y : Nat) (a b : Int), (N : Int) ∣ x - a → (N : Int) ∣ y - b → (N : Int) ∣ f x y - F a b) :
    Lists N τ (zip f r r') fun s => F (g s) (g' s) := by
  rw [zip_eq]
  refine ⟨?_, fun s hs => ?_⟩
  · rw [List.length_zipWith, h.1]
    cases τ with
    | zero => omega
    | succ τ => obtain ⟨_, e, _⟩ := h' τ (by omega); have := (List.getElem?_eq_some_iff.1 e).1; omega
  · obtain ⟨x, e, d⟩ := h.2 s hs
    obtain ⟨y, e', d'⟩ := h' s hs
    exact ⟨_, by rw [List.getElem?_zipWith, e, e'], hf _ _ _ _ d d'⟩

theorem starts_turn {k} (h : Lists N τ r g) (hg : ∀ s, g (s + τ) = g s) (hk : k ≤ τ) :
    Starts N τ (turn k r) fun s => g (s + k) := by
  intro s hs
  rw [turn, drop_eq, app_eq, List.getElem?_drop, List.getElem?_append, h.1, Nat.add_comm k]
  split
  · exact h.2 _ (by assumption)
  · have := h.2 (s + k - τ) (by omega)
    rwa [← hg, show s + k - τ + τ = s + k by omega] at this

theorem lists_join {d} (hl : r.length = τ) (h : Starts (Z ^ Q) τ r g) (h' : Starts (Z ^ Q) τ r' g') :
    Lists (Z ^ Q) τ (zipJoin Z Q d r r') fun s => merge Z d (g s) (g' s) := by
  refine lists_zip ⟨hl, h⟩ h' fun x y a b ⟨p, hp⟩ ⟨q, hq⟩ => ?_
  obtain ⟨k, hk⟩ : Z ^ Q ∣ Z ^ (Q - d) * Z ^ d := by rw [← Nat.pow_add]; exact Nat.pow_dvd_pow _ (by omega)
  have e := Nat.div_add_mod (x * y) (Z ^ (Q - d))
  change _ ∣ ((x + y + x * y % Z ^ (Q - d) * Z ^ d : Nat) : Int) - _
  rw [merge]
  have hk := congrArg (Nat.cast : Nat → Int) hk
  have e := congrArg (Nat.cast : Nat → Int) e
  push_cast at hk e hp hq ⊢
  generalize (x * y / Z ^ (Q - d) : Int) = u at *
  generalize (x * y % Z ^ (Q - d) : Int) = v at *
  exact ⟨p + q - k * u + Z ^ d * (p * y + a * q), by grind⟩

theorem lists_first (leaf c A) : Lists N c (first leaf c A) fun s => if A.testBit s then leaf else 0 := by
  induction c generalizing A with
  | zero => exact ⟨rfl, fun _ h => by omega⟩
  | succ c ih =>
    refine ⟨congrArg (· + 1) (ih _).1, fun s hs => ?_⟩
    cases s with
    | zero =>
      refine ⟨Nat.land A 1 * leaf, rfl, ?_⟩
      rcases Nat.mod_two_eq_zero_or_one A with e | e <;> simp [e]
    | succ s => simp only [Nat.testBit_succ]; exact (ih (A / 2)).2 s (by omega)

theorem total_eq (h : Lists N τ r g) : total N r = sum τ fun s => g s % N := by
  induction r generalizing τ g with
  | nil => obtain ⟨rfl, _⟩ := h; rfl
  | cons x r ih =>
    obtain ⟨rfl, h⟩ := h
    obtain ⟨_, e, d⟩ := h 0 (by simp)
    cases e
    rw [List.length_cons, sum_first, ← ih (g := fun s => g (s + 1)) ⟨rfl, fun s hs => h (s + 1) (by simpa)⟩]
    change ((x % N + total N r : Nat) : Int) = _
    have := Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd d)
    rw [← this]
    rfl

variable {x : Nat → Bool} {b D : Nat}

theorem periodic (hx : ∀ s, x (s % τ) = x s) (z : Int) (h s) : perfect x z b D h (s + τ) = perfect x z b D h s :=
  perfect_congr z _ _ _ fun j => by rw [← hx, ← hx (s + j), Nat.add_right_comm, Nat.add_mod_right]

theorem lists_rows (hx : ∀ s, x (s % τ) = x s) (hτ : 0 < τ) (d j h k) (hd : j + d = D) (hh : h ≤ d) (hk : k % τ = 2 ^ j % τ)
    (hk' : k ≤ τ) (hr : Lists (Z ^ Q) τ r (perfect x Z b D j)) :
    Lists (Z ^ Q) τ (nth h (rows τ Z Q d k r)) (perfect x Z b D (j + h)) := by
  induction d generalizing j h k r with
  | zero => obtain rfl : h = 0 := by omega
            exact hr
  | succ d ih =>
    cases h with
    | zero => exact hr
    | succ h =>
      rw [← Nat.add_assoc, Nat.add_right_comm]
      refine ih (j + 1) h (2 * k % τ) (by omega) (by omega) ?_ (Nat.le_of_lt (Nat.mod_lt _ hτ)) ?_
      · rw [Nat.mod_mod, Nat.pow_succ', Nat.mul_mod, hk, ← Nat.mul_mod]
      · have := lists_join (d := d + 1) hr.1 hr.2 (starts_turn hr (periodic hx _ _) hk')
        refine cast (congrArg _ (funext fun s => ?_)) this
        rw [perfect, show D - j = d + 1 by omega, perfect_congr (x' := x) _ b D j (s := s + k) (s' := s + 2 ^ j) fun i => ?_]
        rw [← hx, ← hx (s + 2 ^ j + i), Nat.add_right_comm, Nat.add_mod, hk, ← Nat.add_mod, Nat.add_right_comm]

def _root_.Selection.Count.Plan.small (τ D : Nat) : Plan → Bool
  | .deep h s | .flat h s => h ≤ D ∧ s ≤ τ
  | .node _ l r => l.small τ D ∧ r.small τ D

theorem lists_eval {R : List (List Nat)} {T : Nat → Nat → Int} (hT : ∀ h s, T h (s + τ) = T h s)
    (hR : ∀ h ≤ D, Lists (Z ^ Q) τ (nth h R) (T h)) (t : Plan) (ht : t.small τ D) :
    Lists (Z ^ Q) τ (eval Z Q R t) fun c => t.value (Z : Int) fun h s => T h (c + s) := by
  induction t with
  | deep h s =>
    obtain ⟨h1, h2⟩ := of_decide_eq_true ht
    exact lists_zip (F := fun _ y => y) (hR h h1) (starts_turn (hR h h1) (hT h) h2) fun _ _ _ _ _ d => d
  | flat h s =>
    obtain ⟨h1, h2⟩ := of_decide_eq_true ht
    refine lists_zip (F := fun _ y => Z * y) (hR h h1) (starts_turn (hR h h1) (hT h) h2) fun _ y _ _ _ ⟨p, d⟩ => ?_
    exact ⟨Z * p, by change ((y * Z : Nat) : Int) - _ = _; grind⟩
  | node d l r il ir =>
    obtain ⟨h1, h2⟩ := of_decide_eq_true ht
    exact lists_join (il h1).1 (il h1).2 (ir h2).2

/-- The leaves whose repetition is in `A`. -/
def allowed (τ A : Nat) (s : Nat) : Bool := A.testBit (s % τ)

def value (τ Z b D : Nat) (t : Plan) (A : Nat) : Int := t.value (Z : Int) (perfect (allowed τ A) Z b D)

open Classical in
noncomputable def weightOf (n A : Nat) : Int := if Least n A then share n A else 0

theorem divides {n A : Nat} {t : Plan} (hA : A < 2 ^ (n + 1)) (h : term n Z Q b D t A < Z ^ 2) (l : Least n A) :
    Nat.mod (Nat.succ n) (fixed n A (Nat.succ n) A) = 0 := by
  rw [term, show Nat.ble A.succ (Nat.pow 2 n.succ) = true from Nat.ble_eq.mpr hA, (least_iff ..).2 l] at h
  refine Nat.eq_zero_of_not_pos fun p => Nat.not_le.2 h (Nat.le_trans ?_ (Nat.le_add_right ..))
  exact Nat.le_mul_of_pos_left _ p

theorem term_spec {n A : Nat} {t : Plan} (ht : t.small (n + 1) D) (hA : A < 2 ^ (n + 1)) (hZ : 1 < Z)
    (h : term n Z Q b D t A < Z ^ 2) :
    (Z : Int) - 1 ∣ term n Z Q b D t A - weightOf n A *
      sum (n + 1) fun c => sign (n + 1) (rots n c A) * (value (n + 1) Z b D t (rots n c A) % (Z ^ Q : Nat)) := by
  have hx (s) : allowed (n + 1) A (s % (n + 1)) = allowed (n + 1) A s := by simp only [allowed, Nat.mod_mod]
  have h0 : Lists (Z ^ Q) (n + 1) (first (Nat.pow Z b) (n + 1) A) (perfect (allowed (n + 1) A) Z b D 0) := by
    refine ⟨(lists_first (N := Z ^ Q) ..).1, fun s hs => ?_⟩
    have := (lists_first (N := Z ^ Q) (Z ^ b) (n + 1) A).2 s hs
    simp only [perfect, allowed, Nat.mod_eq_of_lt hs]
    simpa using this
  have h1 := total_eq (lists_eval (periodic hx _) (fun h hh => by
    simpa using lists_rows hx (by omega) D 0 h 1 (by omega) hh rfl (by omega) h0) t ht)
  have h2 (c) : value (n + 1) Z b D t (rots n c A) =
      t.value (Z : Int) fun h s => perfect (allowed (n + 1) A) Z b D h (c + s) := by
    rw [value]; congr 1; funext h s
    refine perfect_congr _ _ _ _ fun j => ?_
    rw [allowed, allowed, bit_rots c hA (Nat.mod_lt _ (by omega)), Nat.mod_add_mod]
    congr 2; omega
  have hd := divides hA h
  simp only [Least, ← least_iff] at hd
  simp only [sign_rots _ hA, sum_mul, h2, ← h1, term, weightOf, Least, ← least_iff]
  rw [show Nat.ble A.succ (Nat.pow 2 n.succ) = true from Nat.ble_eq.mpr hA]
  simp only [Nat.pow_eq]
  generalize total _ _ = F
  obtain ⟨m, rfl⟩ : ∃ m, Z = m + 2 := ⟨Z - 2, by omega⟩
  cases hl : least n A (n + 1) A
  · simp
  · rw [hd hl, sign, ← ones_eq, land_one]
    simp only [← Nat.beq_eq]
    change _ ∣ ((0 * _ + share n A * (Bool.rec 1 m (Nat.beq ((n + 1 + ones (n + 1) A) % 2) 1) : Nat) * F % (m + 1) : Nat) : Int) - _
    have e (y : Nat) : ((y % (m + 1) : Nat) : Int) = y - (m + 1 : Nat) * (y / (m + 1) : Nat) := by
      have := Nat.div_add_mod y (m + 1); omega
    rw [Nat.zero_mul, Nat.zero_add, e]
    generalize (_ / (m + 1) : Nat) = w
    cases Nat.beq _ 1
    · exact ⟨-w, by simp; grind⟩
    · exact ⟨share n A * F - w, by simp; grind⟩

theorem term_out {n A : Nat} {t : Plan} (hA : 2 ^ (n + 1) ≤ A) : term n Z Q b D t A = 0 := by
  have : Nat.ble A.succ (Nat.pow 2 n.succ) = false := Bool.eq_false_iff.2 fun h => Nat.not_lt.2 hA (Nat.ble_eq.mp h)
  rw [term, this]

theorem weightOf_spec {n A : Nat} (h : Nat.mod (Nat.succ n) (fixed n A (Nat.succ n) A) = 0) (l : Least n A) :
    weightOf n A * sum (n + 1) (fun c => if A = rots n c A then 1 else 0) = (n + 1 : Nat) := by
  rw [weightOf, ite_eq_left l, ← fixed_eq, ← Int.natCast_mul]
  exact congrArg _ (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h))

end Selection.Count.K
