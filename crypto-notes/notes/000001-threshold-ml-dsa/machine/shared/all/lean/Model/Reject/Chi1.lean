import Model.Sign.Block
namespace Rej.ChiAux
open Sig

def force {α : Type} (v : Nat) (k : Nat → α) : α := Nat.casesOn v (k 0) (fun p => k (Nat.succ p))
theorem force_eq {α : Type} (v : Nat) (k : Nat → α) : force v k = k v := by cases v <;> rfl

def val : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => f 0 + 2 ^ 88 * val n (fun i => f (i + 1))
def shf (a : Nat) (f : Nat → Nat) : Nat → Nat := fun i => if a ≤ i then f (i - a) else 0
def Rep (N : Nat) (f : Nat → Nat) : Prop := ∃ n, (∀ i, n ≤ i → f i = 0) ∧ N = val n f

theorem val_add (n : Nat) : ∀ f g : Nat → Nat, val n (fun i => f i + g i) = val n f + val n g := by
  induction n with
  | zero => intro _ _; rfl
  | succ n ih => intro f g; simp only [val]; rw [ih, Nat.mul_add]; omega

theorem val_smul (c n : Nat) : ∀ f : Nat → Nat, val n (fun i => c * f i) = c * val n f := by
  induction n with
  | zero => intro _; rfl
  | succ n ih => intro f; simp only [val]; rw [ih, Nat.mul_add, Nat.mul_left_comm]

theorem val_zero (n : Nat) : ∀ f : Nat → Nat, (∀ i, f i = 0) → val n f = 0 := by
  induction n with
  | zero => intro _ _; rfl
  | succ n ih => intro f h; simp only [val]; rw [h 0, ih _ (fun i => h _)]

theorem val_ext (n : Nat) : ∀ (m : Nat) (f : Nat → Nat), (∀ i, n ≤ i → f i = 0) → val (m + n) f = val n f := by
  induction n with
  | zero => intro m f h; exact val_zero _ _ (fun i => h i (Nat.zero_le _))
  | succ n ih =>
    intro m f h
    rw [← Nat.add_assoc]; simp only [val]
    rw [ih m _ (fun i hi => h _ (by omega))]

theorem val_shf (n : Nat) (f : Nat → Nat) (a : Nat) : val (n + a) (shf a f) = val n f * 2 ^ (88 * a) := by
  induction a with
  | zero =>
    have : shf 0 f = f := by funext i; simp [shf]
    rw [this]; simp
  | succ a ih =>
    have e : (fun i => shf (a + 1) f (i + 1)) = shf a f := by funext i; simp [shf]
    have z : shf (a + 1) f 0 = 0 := by simp [shf]
    rw [← Nat.add_assoc]; simp only [val]
    rw [e, z, ih, Nat.zero_add, Nat.mul_succ, Nat.pow_add, Nat.mul_comm (2 ^ 88), Nat.mul_assoc]

theorem val_digit (k : Nat) : ∀ (n : Nat) (f : Nat → Nat), (∀ i, n ≤ i → f i = 0) → (∀ i, f i < 2 ^ 88) →
    val n f / 2 ^ (88 * k) % 2 ^ 88 = f k := by
  induction k with
  | zero =>
    intro n f h0 hb
    cases n with
    | zero => rw [h0 0 (Nat.le_refl _)]; simp [val]
    | succ n =>
      simp only [val]
      rw [Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hb 0)]
  | succ k ih =>
    intro n f h0 hb
    cases n with
    | zero => rw [h0 _ (Nat.zero_le _)]; simp [val]
    | succ n =>
      simp only [val]
      rw [Nat.mul_succ, Nat.add_comm (88 * k), Nat.pow_add, ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos 88), Nat.div_eq_of_lt (hb 0), Nat.zero_add]
      exact ih n _ (fun i hi => h0 _ (by omega)) (fun i => hb _)

theorem Rep.add {N N' : Nat} {f g : Nat → Nat} (h : Rep N f) (k : Rep N' g) : Rep (N + N') (fun i => f i + g i) := by
  obtain ⟨n, h0, rfl⟩ := h
  obtain ⟨m, k0, rfl⟩ := k
  refine ⟨m + n, fun i hi => by show f i + g i = 0; rw [h0 i (by omega), k0 i (by omega)], ?_⟩
  rw [val_add, val_ext n m f h0, Nat.add_comm m n, val_ext m n g k0]

theorem Rep.smul {N : Nat} {f : Nat → Nat} (c : Nat) (h : Rep N f) : Rep (c * N) (fun i => c * f i) := by
  obtain ⟨n, h0, rfl⟩ := h
  exact ⟨n, fun i hi => by show c * f i = 0; rw [h0 i hi, Nat.mul_zero], (val_smul c n f).symm⟩

theorem Rep.shift {N : Nat} {f : Nat → Nat} (a : Nat) (h : Rep N f) : Rep (N <<< (88 * a)) (shf a f) := by
  obtain ⟨n, h0, rfl⟩ := h
  refine ⟨n + a, fun i hi => ?_, by rw [val_shf, Nat.shiftLeft_eq]⟩
  unfold shf; rw [if_pos (by omega)]; exact h0 _ (by omega)

theorem rep_single (c : Nat) : Rep c (fun i => if i = 0 then c else 0) :=
  ⟨1, fun i hi => if_neg (by omega), by simp [val]⟩

theorem rep_zero : Rep 0 (fun _ => 0) := ⟨0, fun _ _ => rfl, rfl⟩

theorem Rep.congr {N : Nat} {f g : Nat → Nat} (h : Rep N f) (e : ∀ i, f i = g i) : Rep N g := by
  rw [← show f = g from funext e]; exact h

theorem Rep.digit {N : Nat} {f : Nat → Nat} (h : Rep N f) (hb : ∀ i, f i < 2 ^ 88) (k : Nat) :
    N >>> (88 * k) % 2 ^ 88 = f k := by
  obtain ⟨n, h0, rfl⟩ := h
  rw [Nat.shiftRight_eq_div_pow]; exact val_digit k n f h0 hb

def mulU (a b : Nat) : Nat := a * b / 2 ^ 128 + 1
def RR (l : Nat) : Nat → Nat
  | 0 => l
  | j + 1 => mulU (RR l j) (mulU l l)
def GG (l : Nat) : Nat → Nat
  | 0 => 2 ^ 128
  | j + 1 => mulU (GG l j) (RR l j)
def clamp (G : Nat) : Nat := min (G / 2 ^ 64 + 1) (2 ^ 64)

def lamN : Nat := 340281997771459554606705594037025887460
def muN : Nat := 340746527798686713862509514540430921046
def TT (j : Nat) : Nat := clamp (GG lamN j)
theorem TT_le (j : Nat) : TT j ≤ 2 ^ 64 := Nat.min_le_right _ _

def UP (a : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => UP a n + TT (a + n) <<< (88 * n)
def DN (a : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => DN a n <<< (88 * 1) + TT (a + n)

theorem UP_add (a n m : Nat) : UP a (n + m) = UP a n + UP (a + n) m <<< (88 * n) := by
  induction m with
  | zero => simp [UP]
  | succ m ih =>
    rw [← Nat.add_assoc]; simp only [UP]
    rw [ih]; simp only [Nat.shiftLeft_eq]
    rw [Nat.add_mul, Nat.mul_add 88, Nat.pow_add, Nat.add_assoc a n m, Nat.mul_assoc, Nat.mul_comm (2 ^ (88 * m)), Nat.add_assoc]

theorem DN_add (a n m : Nat) : DN a (n + m) = DN a n <<< (88 * m) + DN (a + n) m := by
  induction m with
  | zero => simp [DN]
  | succ m ih =>
    rw [← Nat.add_assoc]; simp only [DN]
    rw [ih]; simp only [Nat.shiftLeft_eq]
    rw [Nat.add_mul, Nat.mul_succ 88 m, Nat.pow_add, Nat.mul_assoc, Nat.add_assoc a n m, Nat.add_assoc]

theorem rep_UP (a n : Nat) : Rep (UP a n) (fun i => if i < n then TT (a + i) else 0) := by
  induction n with
  | zero => exact rep_zero.congr (fun i => by simp)
  | succ n ih =>
    refine (ih.add ((rep_single (TT (a + n))).shift n)).congr (fun i => ?_)
    simp only [shf]
    by_cases h1 : i < n
    · rw [if_pos h1, if_neg (by omega), if_pos (by omega)]; rfl
    · by_cases h2 : i = n
      · subst h2; simp
      · rw [if_neg h1, if_pos (by omega), if_neg (by omega), if_neg (by omega)]

theorem rep_DN (a n : Nat) : Rep (DN a n) (fun i => if i < n then TT (a + (n - 1 - i)) else 0) := by
  induction n with
  | zero => exact rep_zero.congr (fun i => by simp)
  | succ n ih =>
    refine ((ih.shift 1).add (rep_single (TT (a + n)))).congr (fun i => ?_)
    simp only [shf]
    cases i with
    | zero => simp
    | succ i =>
      rw [if_pos (by omega), if_neg (Nat.succ_ne_zero i), Nat.add_zero, Nat.add_sub_cancel]
      by_cases h : i < n
      · rw [if_pos h, if_pos (by omega), show n + 1 - 1 - (i + 1) = n - 1 - i by omega]
      · rw [if_neg h, if_neg (by omega)]

def inner {α : Type} (k : Nat → Nat → Nat → Nat → α) : Nat → Nat → Nat → Nat → Nat → Nat → α
  | 0, _, G, R, up, dn => k G R up dn
  | fuel + 1, t, G, R, up, dn =>
    force (clamp G) fun T => force (mulU G R) fun G' => force (mulU R (mulU lamN lamN)) fun R' =>
    force (up + T <<< (88 * t)) fun up' => force (dn <<< (88 * 1) + T) fun dn' => force (t + 1) fun t' =>
    inner k fuel t' G' R' up' dn'

theorem inner_eq {α : Type} (k : Nat → Nat → Nat → Nat → α) (a fuel : Nat) : ∀ t,
    inner k fuel t (GG lamN (a + t)) (RR lamN (a + t)) (UP a t) (DN a t)
      = k (GG lamN (a + (t + fuel))) (RR lamN (a + (t + fuel))) (UP a (t + fuel)) (DN a (t + fuel)) := by
  induction fuel with
  | zero => intro t; rfl
  | succ fuel ih =>
    intro t
    simp only [inner, force_eq]
    rw [show t + (fuel + 1) = t + 1 + fuel by omega, ← ih (t + 1)]; rfl

def outer : Nat → Nat → Nat → Nat → Nat → Nat → Nat
  | 0, n, _, _, up, dn => dn + (2 ^ 64 + up <<< (88 * 1)) <<< (88 * n)
  | b + 1, n, G, R, up, dn =>
    inner (fun G' R' u d => force (up + u <<< (88 * n)) fun up' => force (dn <<< (88 * 100) + d) fun dn' =>
      force (n + 100) fun n' => outer b n' G' R' up' dn') 100 0 G R 0 0

theorem outer_eq (b : Nat) : ∀ n, outer b n (GG lamN (1 + n)) (RR lamN (1 + n)) (UP 1 n) (DN 1 n)
    = DN 1 (n + 100 * b) + (2 ^ 64 + UP 1 (n + 100 * b) <<< (88 * 1)) <<< (88 * (n + 100 * b)) := by
  induction b with
  | zero => intro n; rfl
  | succ b ih =>
    intro n
    have h := inner_eq (fun G' R' u d => force (UP 1 n + u <<< (88 * n)) fun up' =>
      force (DN 1 n <<< (88 * 100) + d) fun dn' => force (n + 100) fun n' => outer b n' G' R' up' dn') (1 + n) 100 0
    simp only [force_eq, Nat.zero_add, Nat.add_zero] at h
    rw [← UP_add, ← DN_add, Nat.add_assoc 1 n 100, ih (n + 100)] at h
    rw [show n + 100 * (b + 1) = n + 100 + 100 * b by omega, ← h]
    simp only [outer, force_eq]; rfl

def tabN : Nat := outer 60 0 (GG lamN 1) (RR lamN 1) 0 0
def tabF (i : Nat) : Nat :=
  (if i < 6000 then TT (1 + (6000 - 1 - i)) else 0)
    + shf 6000 (fun i => (if i = 0 then 2 ^ 64 else 0) + shf 1 (fun i => if i < 6000 then TT (1 + i) else 0) i) i

theorem rep_tab : Rep tabN tabF := by
  have e := outer_eq 60 0
  rw [Nat.zero_add, Nat.add_zero, show 100 * 60 = 6000 from rfl, show UP 1 0 = 0 from rfl, show DN 1 0 = 0 from rfl] at e
  rw [tabN, e]
  exact (rep_DN 1 6000).add (((rep_single (2 ^ 64)).add ((rep_UP 1 6000).shift 1)).shift 6000)

theorem tabF_le (i : Nat) : tabF i ≤ 3 * 2 ^ 64 := by
  have a := TT_le (1 + (6000 - 1 - i))
  have b := TT_le (1 + (i - 6000 - 1))
  simp only [tabF, shf]
  split <;> split <;> (try split) <;> (try split) <;> (try split) <;> omega

theorem le_tabF {j : Int} (h : j.natAbs ≤ 6000) : TT j.natAbs ≤ tabF (j + 6000).toNat := by
  have a := TT_le j.natAbs
  simp only [tabF, shf]
  rcases Int.lt_trichotomy j 0 with c | c | c
  · rw [if_pos (by omega), show 1 + (6000 - 1 - (j + 6000).toNat) = j.natAbs by omega]; omega
  · subst c; simp at a ⊢; omega
  · rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega), if_pos (by omega),
      show 1 + ((j + 6000).toNat - 6000 - 1) = j.natAbs by omega]; omega

def sgnF (a : Nat → Int) : Nat → (Nat → Nat) → Nat → Nat
  | 0, f => f
  | n + 1, f => sgnF (fun i => a (i + 1)) n (fun i => f i + shf (a 0).natAbs f i)
def sgnN (a : Nat → Int) : Nat → Nat → Nat
  | 0, y => y
  | n + 1, y => sgnN (fun i => a (i + 1)) n (y + y <<< (88 * (a 0).natAbs))

theorem rep_sgn (n : Nat) : ∀ (a : Nat → Int) {N : Nat} {f : Nat → Nat}, Rep N f → Rep (sgnN a n N) (sgnF a n f) := by
  induction n with
  | zero => intro _ _ _ h; exact h
  | succ n ih => intro a N f h; exact ih _ (h.add (h.shift _))

theorem shf_le {f : Nat → Nat} {c : Nat} (h : ∀ i, f i ≤ c) (a i : Nat) : shf a f i ≤ c := by
  unfold shf; split
  · exact h _
  · exact Nat.zero_le _

theorem sgnF_le (n : Nat) : ∀ (a : Nat → Int) (f : Nat → Nat) (c : Nat), (∀ i, f i ≤ c) → ∀ i, sgnF a n f i ≤ 2 ^ n * c := by
  induction n with
  | zero => intro _ f c h i; simpa [sgnF] using h i
  | succ n ih =>
    intro a f c h i
    have := ih (fun i => a (i + 1)) (fun i => f i + shf (a 0).natAbs f i) (2 * c)
      (fun i => by have := h i; have := shf_le h (a 0).natAbs i; omega) i
    rw [Nat.pow_succ, Nat.mul_assoc]; exact this

def rowN (V : Nat) (m : Int) (off : Nat) : Nat := sgnN (wAt m) 14 V <<< (88 * off)
def rowF (m : Int) (off : Nat) : Nat → Nat := shf off (sgnF (wAt m) 14 tabF)
def allN (V : Nat) : Nat := 1 * rowN V 0 5798 + 7 * rowN V 1 10772 + 21 * rowN V 2 13840 + 35 * rowN V 3 15200
  + 35 * rowN V 4 15448 + 21 * rowN V 5 13726 + 7 * rowN V 6 7364 + 1 * rowN V 7 0
def allF (i : Nat) : Nat := 1 * rowF 0 5798 i + 7 * rowF 1 10772 i + 21 * rowF 2 13840 i + 35 * rowF 3 15200 i
  + 35 * rowF 4 15448 i + 21 * rowF 5 13726 i + 7 * rowF 6 7364 i + 1 * rowF 7 0 i

theorem rep_row (m : Int) (off : Nat) : Rep (rowN tabN m off) (rowF m off) := (rep_sgn 14 _ rep_tab).shift off
theorem rep_all : Rep (allN tabN) allF :=
  ((((((((rep_row 0 5798).smul 1).add ((rep_row 1 10772).smul 7)).add ((rep_row 2 13840).smul 21)).add
    ((rep_row 3 15200).smul 35)).add ((rep_row 4 15448).smul 35)).add ((rep_row 5 13726).smul 21)).add
    ((rep_row 6 7364).smul 7)).add ((rep_row 7 0).smul 1)
theorem rowF_le (m : Int) (off i : Nat) : rowF m off i ≤ 2 ^ 14 * (3 * 2 ^ 64) :=
  shf_le (sgnF_le 14 _ _ _ tabF_le) off i
theorem allF_lt (i : Nat) : allF i < 2 ^ 88 := by
  have a0 := rowF_le 0 5798 i; have a1 := rowF_le 1 10772 i; have a2 := rowF_le 2 13840 i
  have a3 := rowF_le 3 15200 i; have a4 := rowF_le 4 15448 i; have a5 := rowF_le 5 13726 i
  have a6 := rowF_le 6 7364 i; have a7 := rowF_le 7 0 i
  unfold allF; omega

def dig (N i : Nat) : Nat := N >>> (88 * i) % 2 ^ 88 + 2 ^ 29
def term2 (N j : Nat) : Nat := dig N (39843 + 340 * j) * dig N (39843 + 340 * j) + dig N (39843 - 340 * j) * dig N (39843 - 340 * j)
def quadS (N : Nat) : Nat → Nat
  | 0 => 2 ^ 128 * (dig N 39843 * dig N 39843)
  | j + 1 => quadS N j + GG muN (j + 1) * term2 N (j + 1)
def quadL (N : Nat) : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, acc => acc
  | fuel + 1, j, G, R, acc =>
    force (mulU G R) fun G' => force (mulU R (mulU muN muN)) fun R' => force (j + 1) fun j' =>
    force (acc + G' * term2 N j') fun acc' => quadL N fuel j' G' R' acc'

theorem quadL_eq (N fuel : Nat) : ∀ j, quadL N fuel j (GG muN j) (RR muN j) (quadS N j) = quadS N (j + fuel) := by
  induction fuel with
  | zero => intro j; rfl
  | succ fuel ih =>
    intro j
    simp only [quadL, force_eq]
    rw [show j + (fuel + 1) = j + 1 + fuel by omega, ← ih (j + 1)]; rfl

def check : Bool := force tabN fun V => force (allN V) fun N =>
  Nat.ble (quadL N 110 0 (2 ^ 128) muN (quadS N 0)) (52182175 * 2 ^ 298 / 10 ^ 8)

end Rej.ChiAux
