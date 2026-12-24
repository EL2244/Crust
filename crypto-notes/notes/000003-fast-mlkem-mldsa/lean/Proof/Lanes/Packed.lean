import Proof.Lanes.Second
import Proof.Lanes.FormSound
/-! # Soundness of the packed residue forms -/
namespace PQ.Lanes

def ofD (B : Nat) : List Nat → Nat
  | [] => 0
  | d :: l => d + B * ofD B l

def dot (ν : Nat → Int) : Nat → List Nat → Int
  | _, [] => 0
  | i, d :: l => d * ν i + dot ν (i + 1) l

def zipAdd : List Nat → List Nat → List Nat
  | [], b => b
  | a, [] => a
  | a :: r, b :: s => (a + b) :: zipAdd r s

variable {ν : Nat → Int} {B : Nat}

theorem ofD_zipAdd : ∀ a b, ofD B (zipAdd a b) = ofD B a + ofD B b
  | [], b => by simp [zipAdd, ofD]
  | _ :: _, [] => by simp [zipAdd, ofD]
  | a :: r, b :: s => by simp only [zipAdd, ofD, ofD_zipAdd r s]; ring

theorem dot_zipAdd : ∀ a b i, dot ν i (zipAdd a b) = dot ν i a + dot ν i b
  | [], b, _ => by simp [zipAdd, dot]
  | _ :: _, [], _ => by simp [zipAdd, dot]
  | a :: r, b :: s, i => by simp only [zipAdd, dot, dot_zipAdd r s]; push_cast; ring

theorem le_zipAdd {m n : Nat} : ∀ {a b}, (∀ d ∈ a, d ≤ m) → (∀ d ∈ b, d ≤ n) → ∀ d ∈ zipAdd a b, d ≤ m + n
  | [], b, _, h => fun d hd => by have := h d (by simpa [zipAdd] using hd); omega
  | _ :: _, [], h, _ => fun d hd => by have := h d (by simpa [zipAdd] using hd); omega
  | a :: r, b :: s, h1, h2 => fun d hd => by
    rcases List.mem_cons.1 hd with rfl | hd
    · exact Nat.add_le_add (h1 a (by simp)) (h2 b (by simp))
    · exact le_zipAdd (fun d h => h1 d (by simp [h])) (fun d h => h2 d (by simp [h])) d hd

theorem ofD_scale (m : Nat) : ∀ l, ofD B (l.map (m * ·)) = m * ofD B l
  | [] => rfl
  | d :: l => by simp only [List.map, ofD, ofD_scale m l]; ring

theorem dot_scale (m : Nat) : ∀ l i, dot ν i (l.map (m * ·)) = m * dot ν i l
  | [], _ => by simp [dot]
  | d :: l, i => by simp only [List.map, dot, dot_scale m l]; push_cast; ring

theorem le_scale {m n : Nat} {l : List Nat} (h : ∀ d ∈ l, d ≤ n) : ∀ d ∈ l.map (m * ·), d ≤ m * n := fun d hd => by
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hd
  exact Nat.mul_le_mul_left _ (h e he)

theorem ofD_shift (l : List Nat) : ∀ k, ofD B (List.replicate k 0 ++ l) = B ^ k * ofD B l
  | 0 => by simp
  | k + 1 => by simp only [List.replicate_succ, List.cons_append, ofD, ofD_shift l k]; ring

theorem dot_shift (l : List Nat) : ∀ k i, dot ν i (List.replicate k 0 ++ l) = dot ν (i + k) l
  | 0, _ => by simp
  | k + 1, i => by
    simp only [List.replicate_succ, List.cons_append, dot, dot_shift l k]
    rw [show i + 1 + k = i + (k + 1) by omega]; simp

theorem le_shift {n k : Nat} {l : List Nat} (h : ∀ d ∈ l, d ≤ n) : ∀ d ∈ List.replicate k 0 ++ l, d ≤ n := fun d hd => by
  rcases List.mem_append.1 hd with hd | hd
  · rw [List.eq_of_mem_replicate hd]; omega
  · exact h d hd

theorem dot_zero : ∀ {l : List Nat} {i}, (∀ d ∈ l, d ≤ 0) → dot ν i l = 0
  | [], _, _ => rfl
  | d :: l, i, h => by
    have : d = 0 := by have := h d (by simp); omega
    simp [dot, this, dot_zero (l := l) fun d hd => h d (by simp [hd])]

theorem ofD_eq_zero (hB : 0 < B) : ∀ {l : List Nat}, ofD B l = 0 → ∀ d ∈ l, d ≤ 0
  | [], _ => by simp
  | e :: l, h => fun d hd => by
    simp only [ofD] at h
    have h1 : e = 0 := by omega
    have h2 : ofD B l = 0 := by
      rcases Nat.mul_eq_zero.1 (show B * ofD B l = 0 by omega) with h | h <;> omega
    rcases List.mem_cons.1 hd with rfl | hd
    · omega
    · exact ofD_eq_zero hB h2 d hd

/-- Digits below the base are determined by the number. -/
theorem dot_unique (hB : 0 < B) : ∀ {a b : List Nat} {i}, (∀ d ∈ a, d < B) → (∀ d ∈ b, d < B) → ofD B a = ofD B b →
    dot ν i a = dot ν i b
  | [], b, _, _, _, e => (dot_zero (ofD_eq_zero hB e.symm)).symm
  | a :: r, [], _, _, _, e => dot_zero (ofD_eq_zero hB e)
  | a :: r, b :: s, i, h1, h2, e => by
    simp only [ofD] at e
    have ha := h1 a (by simp)
    have hb := h2 b (by simp)
    have e1 : a = b := by
      have := congrArg (· % B) e
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
    subst e1
    have e2 : ofD B r = ofD B s := Nat.eq_of_mul_eq_mul_left hB (by omega)
    simp only [dot, dot_unique hB (fun d h => h1 d (by simp [h])) (fun d h => h2 d (by simp [h])) e2]

theorem digits_exist (hB : 0 < B) : ∀ n x, x < B ^ n → ∃ l, x = ofD B l ∧ ∀ d ∈ l, d < B
  | 0, x, h => ⟨[], by simpa [ofD] using h, by simp⟩
  | n + 1, x, h => by
    obtain ⟨l, e, hl⟩ := digits_exist hB n (x / B) (Nat.div_lt_of_lt_mul (by rw [Nat.pow_succ, Nat.mul_comm] at h; exact h))
    refine ⟨x % B :: l, by rw [ofD, ← e, Nat.mod_add_div], fun d hd => ?_⟩
    rcases List.mem_cons.1 hd with rfl | hd
    · exact Nat.mod_lt _ hB
    · exact hl d hd

def maskN (h : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => 2 ^ h - 1 + 2 ^ (2 * h) * maskN h n

theorem land_digit {w a b x y : Nat} (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    (a + 2 ^ w * x) &&& (b + 2 ^ w * y) = (a &&& b) + 2 ^ w * (x &&& y) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.add_comm a, Nat.add_comm b, Nat.add_comm (a &&& b), Nat.testBit_two_pow_mul_add _ ha,
    Nat.testBit_two_pow_mul_add _ hb, Nat.testBit_two_pow_mul_add _ (Nat.and_lt_two_pow _ hb)]
  split <;> simp

theorem land_maskN (h : Nat) : ∀ (n : Nat) (l : List Nat), (∀ d ∈ l, d < 2 ^ (2 * h)) → ofD (2 ^ (2 * h)) l < (2 ^ (2 * h)) ^ n →
    ofD (2 ^ (2 * h)) l &&& maskN h n = ofD (2 ^ (2 * h)) (l.map (· % 2 ^ h))
  | _, [], _, _ => by simp [ofD]
  | 0, l, _, hx => by
    have z := ofD_eq_zero (Nat.two_pow_pos (2 * h)) (show ofD (2 ^ (2 * h)) l = 0 by simpa using hx)
    have : l.map (· % 2 ^ h) = l := by
      conv => rhs; rw [← List.map_id l]
      exact List.map_congr_left fun d hd => by have := z d hd; simp [show d = 0 by omega]
    rw [this]; simp at hx; simp [hx]
  | n + 1, d :: l, hl, hx => by
    have p : 2 ^ h - 1 < 2 ^ (2 * h) := by
      have := Nat.pow_le_pow_right (n := 2) (by decide) (show h ≤ 2 * h by omega)
      have := Nat.two_pow_pos h
      omega
    have : ofD (2 ^ (2 * h)) l < (2 ^ (2 * h)) ^ n := by
      simp only [ofD, Nat.pow_succ] at hx
      exact Nat.lt_of_mul_lt_mul_left (a := 2 ^ (2 * h)) (by rw [Nat.mul_comm _ (_ ^ n)]; omega)
    simp only [ofD, maskN, List.map]
    rw [land_digit (hl d (by simp)) p, land_maskN h n l (fun d hd => hl d (by simp [hd])) this, Nat.and_two_pow_sub_one_eq_mod]

theorem geom (B : Nat) (hB : 1 < B) (m : Nat) (f : Nat → Nat) (f0 : f 0 = 0) (fs : ∀ n, f (n + 1) = m + B * f n) (n : Nat) :
    (B ^ n - 1) / (B - 1) * m = f n := by
  obtain ⟨b, rfl⟩ : ∃ b, B = b + 1 := ⟨B - 1, by omega⟩
  have : ∀ n, ∃ r, (b + 1) ^ n = b * r + 1 ∧ f n = r * m := fun n => by
    induction n with
    | zero => exact ⟨0, by simp, by simp [f0]⟩
    | succ n ih =>
      obtain ⟨r, e1, e2⟩ := ih
      exact ⟨1 + (b + 1) * r, by rw [Nat.pow_succ, e1]; ring, by rw [fs, e2]; ring⟩
  obtain ⟨r, e1, e2⟩ := this n
  rw [e1, e2, Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by omega)]

theorem room_eq (h n : Nat) : Qf.room h n = (2 ^ (2 * h)) ^ n := Nat.pow_mul ..

theorem land_halves {h n : Nat} (h0 : 0 < h) {l : List Nat} (hl : ∀ d ∈ l, d < 2 ^ (2 * h)) (hn : ofD (2 ^ (2 * h)) l < Qf.room h n) :
    ofD (2 ^ (2 * h)) l &&& halves h n = ofD (2 ^ (2 * h)) (l.map (· % 2 ^ h)) := by
  rw [← land_maskN h n l hl (room_eq h n ▸ hn),
    ← geom (2 ^ (2 * h)) (Nat.one_lt_two_pow (by omega)) (2 ^ h - 1) (maskN h) rfl (fun _ => rfl), ← room_eq]
  rfl

theorem ofD_divmod (m : Nat) : ∀ l, ofD B l = ofD B (l.map (· % m)) + m * ofD B (l.map (· / m))
  | [] => rfl
  | d :: l => by
    have := ofD_divmod m l
    have := Nat.mod_add_div d m
    simp only [List.map, ofD]
    rw [ofD_divmod m l]
    nlinarith

theorem dot_divmod (m : Nat) : ∀ l i, dot ν i l = dot ν i (l.map (· % m)) + m * dot ν i (l.map (· / m))
  | [], _ => by simp [dot]
  | d :: l, i => by
    have : ((d % m : Nat) : Int) + m * (d / m : Nat) = d := by exact_mod_cast Nat.mod_add_div d m
    simp only [List.map, dot]
    rw [dot_divmod m l]
    linear_combination (-ν i) * this

def Qf.Is (P : Par) (ν : Nat → Int) (a : Qf) (g : Int) : Prop :=
  ∃ l, a.x = ofD (2 ^ (2 * P.h)) l ∧ (∀ d ∈ l, d ≤ a.bnd) ∧ (P.q : Int) ∣ g - (a.c + dot ν a.off l)

variable {P : Par}

theorem Qf.Is.congr {a : Qf} {g g' : Int} (h : a.Is P ν g) (e : (P.q : Int) ∣ g' - g) : a.Is P ν g' := by
  obtain ⟨l, h1, h2, h3⟩ := h
  exact ⟨l, h1, h2, by have := Int.dvd_add e h3; rwa [show g' - g + (g - (a.c + dot ν a.off l)) = g' - (a.c + dot ν a.off l) by ring] at this⟩

theorem Qf.const_is (c : Nat) : (Qf.const c).Is P ν c := ⟨[], rfl, by simp, by simp [Qf.const, dot]⟩

theorem Qf.unit_is (v : Nat) : (Qf.unit v).Is P ν (ν v) := ⟨[1], by simp [Qf.unit, ofD], by simp [Qf.unit], by simp [Qf.unit, dot]⟩

theorem cast_mod (a q : Nat) : (q : Int) ∣ (a : Int) - (a % q : Nat) := by
  have : ((a % q : Nat) : Int) + q * (a / q : Nat) = a := by exact_mod_cast Nat.mod_add_div a q
  exact ⟨(a / q : Nat), by linarith⟩

theorem Qf.Is.fold {a : Qf} {g : Int} (h : a.Is P ν g) : (a.fold P).Is P ν g := by
  unfold Qf.fold
  cases c : (Nat.ble (Nat.pow 2 (Nat.mul 2 P.h)) a.bnd || Nat.beq P.h 0 || Nat.ble (Qf.room P.h a.n) a.x)
  · obtain ⟨l, h1, h2, h3⟩ := h
    simp only [Bool.or_eq_false_iff] at c
    have c1 : a.bnd < 2 ^ (2 * P.h) := Nat.lt_of_not_le fun n => Bool.noConfusion ((Nat.ble_eq_true_of_le n).symm.trans c.1.1)
    have c3 : a.x < Qf.room P.h a.n := Nat.lt_of_not_le fun n => Bool.noConfusion ((Nat.ble_eq_true_of_le n).symm.trans c.2)
    have c2 : 0 < P.h := Nat.pos_of_ne_zero fun n => by simp [n] at c
    have lo := land_halves c2 (fun d hd => Nat.lt_of_le_of_lt (h2 d hd) c1) (h1 ▸ c3)
    have dm := ofD_divmod (B := 2 ^ (2 * P.h)) (2 ^ P.h) l
    rw [← h1] at lo dm
    refine ⟨zipAdd (l.map (· % 2 ^ P.h)) ((l.map (· / 2 ^ P.h)).map (2 ^ P.h % P.q * ·)), ?_, ?_, ?_⟩
    · show (a.x &&& halves P.h a.n) + 2 ^ P.h % P.q * ((a.x - (a.x &&& halves P.h a.n)) >>> P.h) = _
      rw [ofD_zipAdd, ofD_scale, lo, Nat.shiftRight_eq_div_pow]
      congr 2
      rw [show a.x - _ = 2 ^ P.h * ofD (2 ^ (2 * P.h)) (l.map (· / 2 ^ P.h)) by omega, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
    · refine le_zipAdd (m := 2 ^ P.h) (n := 2 ^ P.h % P.q * (a.bnd >>> P.h)) (fun d hd => ?_) (le_scale fun d hd => ?_)
      · obtain ⟨e, _, rfl⟩ := List.mem_map.1 hd
        exact (Nat.mod_lt _ (Nat.two_pow_pos _)).le
      · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hd
        rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_div_right (h2 e he)
    · show (P.q : Int) ∣ g - (a.c + dot ν a.off _)
      rw [dot_divmod (2 ^ P.h) l] at h3
      rw [dot_zipAdd, dot_scale]
      have := Int.dvd_add h3 (Dvd.dvd.mul_right (cast_mod (2 ^ P.h) P.q) (dot ν a.off (l.map (· / 2 ^ P.h))))
      convert this using 1; ring
  · exact h

theorem Qf.Is.norm {a : Qf} {g : Int} (h : a.Is P ν g) : (a.norm P).Is P ν g := by
  unfold Qf.norm
  cases Nat.ble P.big a.bnd
  · exact h
  · exact h.fold

theorem Qf.Is.mulAdd {a b : Qf} {g g' : Int} (m : Nat) (ha : a.Is P ν g) (hb : b.Is P ν g') :
    (Qf.mulAdd P m a b).Is P ν (m * g + g') := by
  obtain ⟨la, a1, a2, a3⟩ := ha
  obtain ⟨lb, b1, b2, b3⟩ := hb
  have key : ∀ D : Int, D = m * dot ν a.off la + dot ν b.off lb →
      (P.q : Int) ∣ m * g + g' - (((m * a.c + b.c) % P.q : Nat) + D) := fun D e => by
    have := Int.dvd_add (Int.dvd_add (Dvd.dvd.mul_left a3 m) b3) (cast_mod (m * a.c + b.c) P.q)
    convert this using 1; rw [e]; push_cast; ring
  refine Qf.Is.norm ?_
  cases z : Nat.beq b.bnd 0
  · cases z' : Nat.beq a.bnd 0
    · cases o : Nat.ble a.off b.off
      · have : b.off ≤ a.off := Nat.le_of_not_le fun n => Bool.noConfusion ((Nat.ble_eq_true_of_le n).symm.trans o)
        refine ⟨zipAdd (List.replicate (a.off - b.off) 0 ++ la.map (m * ·)) lb, ?_, le_zipAdd (le_shift (le_scale a2)) b2, key _ ?_⟩
        · show (m * a.x) <<< (2 * P.h * (a.off - b.off)) + b.x = _
          rw [ofD_zipAdd, ofD_shift, ofD_scale, ← a1, ← b1, Nat.shiftLeft_eq, Nat.pow_mul]; ring
        · show dot ν b.off _ = _
          rw [dot_zipAdd, dot_shift, dot_scale, show b.off + (a.off - b.off) = a.off by omega]
      · have : a.off ≤ b.off := Nat.le_of_ble_eq_true o
        refine ⟨zipAdd (la.map (m * ·)) (List.replicate (b.off - a.off) 0 ++ lb), ?_, le_zipAdd (le_scale a2) (le_shift b2), key _ ?_⟩
        · show m * a.x + b.x <<< (2 * P.h * (b.off - a.off)) = _
          rw [ofD_zipAdd, ofD_shift, ofD_scale, ← a1, ← b1, Nat.shiftLeft_eq, Nat.pow_mul]; ring
        · show dot ν a.off _ = _
          rw [dot_zipAdd, dot_shift, dot_scale, show a.off + (b.off - a.off) = b.off by omega]
    · have := Nat.eq_of_beq_eq_true z'
      exact ⟨lb, b1, b2, key _ (by show dot ν b.off lb = _; rw [dot_zero (l := la) (this ▸ a2)]; ring)⟩
  · have := Nat.eq_of_beq_eq_true z
    refine ⟨la.map (m * ·), ?_, le_scale a2, key _ ?_⟩
    · show m * a.x = _
      rw [ofD_scale, a1]
    · show dot ν a.off _ = _
      rw [dot_scale, dot_zero (l := lb) (this ▸ b2)]; ring

theorem Qf.Is.isZero {a : Qf} {g : Int} (h : a.Is P ν g) (z : a.isZero P = true) : (P.q : Int) ∣ g := by
  obtain ⟨l, h1, h2, h3⟩ := h.fold
  unfold Qf.isZero at z
  generalize a.fold P = a at *
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, Nat.ble_eq] at z
  obtain ⟨⟨⟨⟨⟨⟨z1, z2⟩, z3⟩, z4⟩, z5⟩, z6⟩, z7⟩ := z
  generalize Nat.div a.x P.q = e at *
  have pB := Nat.two_pow_pos (2 * P.h)
  obtain ⟨le, e1, e2⟩ := digits_exist pB a.n e (room_eq .. ▸ z7)
  have e3 : e = ofD (2 ^ (2 * P.h)) (le.map (· % 2 ^ P.h)) := by
    rw [← land_halves z4 e2 (e1 ▸ z7), ← e1]; exact z6.symm
  have u : dot ν a.off l = dot ν a.off ((le.map (· % 2 ^ P.h)).map (P.q * ·)) := by
    refine dot_unique pB (fun d hd => Nat.lt_of_le_of_lt (h2 d hd) z2) (fun d hd => ?_) ?_
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hd
      obtain ⟨b, _, rfl⟩ := List.mem_map.1 hc
      have := Nat.mod_lt b (Nat.two_pow_pos P.h)
      rw [Nat.two_mul, Nat.pow_add]
      exact Nat.mul_lt_mul_of_le_of_lt z3 this (Nat.two_pow_pos _)
    · rw [ofD_scale, ← e3, ← h1]; exact z5.symm
  rw [u, dot_scale] at h3
  have c : (P.q : Int) ∣ a.c := Int.natCast_dvd_natCast.2 (Nat.dvd_of_mod_eq_zero z1)
  have := Int.dvd_add (Int.dvd_add h3 c) (Int.dvd_mul_right P.q (dot ν a.off (le.map (· % 2 ^ P.h))))
  convert this using 1; ring

theorem Qf.Is.same {a b : Qf} {g g' : Int} {m : Nat} (ha : a.Is P ν g) (hb : b.Is P ν g') (z : a.same P m b = true) :
    (P.q : Int) ∣ g - m * g' := by
  simp only [Qf.same, Bool.and_eq_true, Nat.ble_eq] at z
  have := (hb.mulAdd (P.q - m) ha).isZero z.2
  rw [Nat.cast_sub z.1] at this
  have := Int.dvd_sub this (Int.dvd_mul_right P.q g')
  convert this using 1; ring

theorem res_dvd (hq : 0 < P.q) (c : Int) : (P.q : Int) ∣ c - res P c := by
  have : 0 ≤ c % (P.q : Int) := Int.emod_nonneg _ (by omega)
  have e : (res P c : Int) = c % (P.q : Int) := Int.toNat_of_nonneg this
  rw [e]; exact Int.dvd_self_sub_emod

/-- From a multiple by a power of two to the number itself. -/
theorem inv_dvd {s : Nat} (h : invOk P s = true) (V : Int) : (P.q : Int) ∣ V - inv2 P s * (V * 2 ^ s) := by
  have e : inv2 P s * 2 ^ s % P.q = 1 := Nat.eq_of_beq_eq_true h
  have := cast_mod (inv2 P s * 2 ^ s) P.q
  rw [e] at this
  have := Dvd.dvd.mul_left this (-V)
  convert this using 1; push_cast; ring

end PQ.Lanes
