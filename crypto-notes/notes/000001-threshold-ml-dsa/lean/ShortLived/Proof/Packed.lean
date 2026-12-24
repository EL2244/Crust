import Fips204.Witness.Ring
import ShortLived.Commit
import Common.Tools.Norm
/-! # Vectors of polynomials as natural numbers

A polynomial over ZMod m is one number with 64 bits for each coefficient. The product of two such numbers holds the product
of the polynomials before its reduction. -/
namespace ShortLived.Packed
open Common Finset Fips204.Twin Fips204.Pack
variable {m m₁ m₂ n : ℕ} {β : Type}

/-- The number N holds the polynomial a. -/
def Has (m N : ℕ) (a : Fin 256 → ZMod m) : Prop :=
  ∃ g : ℕ → ℕ, N = joined 64 g 256 ∧ (∀ x < 256, g x < m ∧ g x < 2 ^ 23) ∧ ∀ k : Fin 256, a k = g k
/-- Element r of v. -/
def row {S : Type} (v : Vec n S) (r : Fin n) : Fin 256 → S := fun k => v (finProdFinEquiv (r, k))
/-- The numbers f hold the vector v. -/
def Is (m n : ℕ) (f : ℕ → ℕ) (v : Vec n (ZMod m)) : Prop := ∀ r : Fin n, Has m (f r) (row v r)

theorem Has.dig {N a} (h : Has m N a) (k : Fin 256) : dig 64 N k = (a k).val := by
  obtain ⟨g, e0, b, e⟩ := h
  rw [e0, dig_eq, Fips204.joined_digit (fun i hi => (b i hi).2.trans (by norm_num)) k.isLt, e, ZMod.val_cast_of_lt (b k k.isLt).1]
/-- `mk 64`, where the step `2 ^ 64 a + b` is computed as `(2 ^ 64 + 1) a + b - a`. -/
noncomputable def lanes (f : ℕ → ℕ) (k : ℕ) : ℕ :=
  (k.rec id fun i r a => now (Nat.sub (Nat.add (Nat.mul a 18446744073709551617) (f i)) a) r : ℕ → ℕ) 0
theorem lanes_eq (f k) : lanes f k = mk 64 f k := by
  have step (a b : ℕ) : Nat.sub (Nat.add (Nat.mul a 18446744073709551617) b) a = Nat.add (Nat.shiftLeft a 64) b := by
    rw [show 18446744073709551617 = 2 ^ 64 + 1 by norm_num]
    simp only [Nat.sub_eq, Nat.add_eq, Nat.mul_eq, Nat.shiftLeft_eq', Nat.shiftLeft_eq]
    rw [Nat.mul_add, Nat.mul_one, Nat.add_right_comm, Nat.add_sub_cancel]
  simp only [lanes, Fips204.Twin.mk, now_eq, step]
noncomputable def poly (m : ℕ) (g : ℕ → ℕ) : ℕ := lanes (fun x => Nat.mod (g x) m) 256
theorem has_poly (hm : 0 < m ∧ m ≤ 2 ^ 23) {g : ℕ → ℕ} {a : Fin 256 → ZMod m} (h : ∀ k : Fin 256, (g k : ZMod m) = a k) :
    Has m (poly m g) a :=
  ⟨_, (lanes_eq ..).trans (mk_eq ..), fun _ _ => ⟨Nat.mod_lt _ hm.1, (Nat.mod_lt _ hm.1).trans_le hm.2⟩,
    fun k => (h k).symm.trans (ZMod.natCast_mod _ _).symm⟩
theorem is_cut {F : ℕ → ℕ} {v : Vec n (ZMod m)} (h : ∀ r : Fin n, Has m (F r) (row v r)) : Is m n (cut n F) v :=
  fun r => by rw [cut_eq F r.isLt]; exact h r

noncomputable def one (m : ℕ) (φ : ℕ → ℕ) (a : ℕ) : ℕ := now a fun a => poly m fun x => φ (dig 64 a x)
noncomputable def two (m : ℕ) (φ : ℕ → ℕ → ℕ) (a b : ℕ) : ℕ :=
  now a fun a => now b fun b => poly m fun x => φ (dig 64 a x) (dig 64 b x)
theorem Has.one (hm : 0 < m ∧ m ≤ 2 ^ 23) {a u φ} {w : Fin 256 → ZMod m} (ha : Has m₁ a u)
    (h : ∀ k, (φ (u k).val : ZMod m) = w k) : Has m (one m φ a) w := by
  rw [Packed.one, now_eq]; exact has_poly hm fun k => by rw [ha.dig, h]
theorem Has.two (hm : 0 < m ∧ m ≤ 2 ^ 23) {a b u v φ} {w : Fin 256 → ZMod m} (ha : Has m₁ a u) (hb : Has m₂ b v)
    (h : ∀ k, (φ (u k).val (v k).val : ZMod m) = w k) : Has m (two m φ a b) w := by
  rw [Packed.two, now_eq, now_eq]; exact has_poly hm fun k => by rw [ha.dig, hb.dig, h]

theorem minus (hm : 0 < m) : ((m - 1 : ℕ) : ZMod m) = -1 := by
  rw [Nat.cast_sub hm, ZMod.natCast_self, Nat.cast_one, zero_sub]
noncomputable def add (m : ℕ) : ℕ → ℕ → ℕ := two m Nat.add
noncomputable def sub (m : ℕ) : ℕ → ℕ → ℕ := two m fun x y => Nat.add x (Nat.mul (m - 1) y)
theorem Has.add [NeZero m] (hm : 0 < m ∧ m ≤ 2 ^ 23) {a b u v} (ha : Has m a u) (hb : Has m b v) : Has m (add m a b) (u + v) :=
  ha.two hm hb fun k => by simp
theorem Has.sub [NeZero m] (hm : 0 < m ∧ m ≤ 2 ^ 23) {a b u v} (ha : Has m a u) (hb : Has m b v) : Has m (sub m a b) (u - v) :=
  ha.two hm hb fun k => by simp [minus hm.1, sub_eq_add_neg]

/-! ## Products -/
/-- The number P holds 512 values up to B, which give w under X^256 = -1. -/
def Wide (m B P : ℕ) (w : Fin 256 → ZMod m) : Prop :=
  ∃ c : ℕ → ℕ, P = joined 64 c 512 ∧ (∀ x, c x ≤ B) ∧ ∀ k : Fin 256, (c k : ZMod m) - c (k + 256) = w k
theorem Wide.add {B B' P P' w w'} (h : Wide m B P w) (h' : Wide m B' P' w') : Wide m (B + B') (P + P') (w + w') := by
  obtain ⟨c, e0, b, e⟩ := h
  obtain ⟨c', e0', b', e'⟩ := h'
  refine ⟨fun x => c x + c' x, by simp only [e0, e0', joined, add_mul, sum_add_distrib], fun x => Nat.add_le_add (b x) (b' x), fun k => ?_⟩
  rw [Pi.add_apply, ← e, ← e']; push_cast; ring
theorem Has.mul {a b u v} (ha : Has m a u) (hb : Has m b v) :
    Wide m (2 ^ 54) (a * b) fun k => ∑ e, (if e ≤ k then u (k - e) else -u (k - e)) * v e := by
  obtain ⟨f, ea, bf, ef⟩ := ha
  obtain ⟨g, eb, bg, eg⟩ := hb
  refine ⟨fun k => ∑ e ∈ range 256, if e ≤ k ∧ k - e < 256 then f (k - e) * g e else 0, ?_, fun x => ?_, fun k => ?_⟩
  · rw [ea, eb, joined, joined, joined, sum_mul_sum]
    simp only [sum_mul]
    rw [sum_comm, sum_comm (s := range 512)]
    refine sum_congr rfl fun e he => ?_
    have he := mem_range.1 he
    simp only [ite_mul, zero_mul]
    rw [← sum_filter]
    refine sum_bij' (fun i _ => i + e) (fun k _ => k - e) (fun i hi => ?_) (fun k hk => ?_) (fun i _ => by omega)
      (fun k hk => ?_) fun i _ => ?_
    · have := mem_range.1 hi; simp only [mem_filter, mem_range]; omega
    · simp only [mem_filter, mem_range] at hk ⊢; omega
    · simp only [mem_filter, mem_range] at hk; omega
    · rw [Nat.add_sub_cancel, mul_add, pow_add]; ring
  · refine (sum_le_card_nsmul _ _ (2 ^ 23 * 2 ^ 23) fun e he => ?_).trans (by simp)
    split_ifs with c
    · exact Nat.mul_le_mul (bf _ c.2).2.le (bg _ (mem_range.1 he)).2.le
    · exact Nat.zero_le _
  · push_cast
    rw [← sum_sub_distrib, sum_range]
    refine sum_congr rfl fun e _ => ?_
    have := k.isLt
    have := e.isLt
    rw [ef, eg, Fin.val_sub]
    by_cases c : e ≤ k
    · have c' : e.val ≤ k.val := c
      rw [if_pos c, if_pos (by omega), if_neg (by omega), sub_zero, show (256 - e.val + k.val) % 256 = k.val - e.val by omega]
    · have c' : ¬ e.val ≤ k.val := c
      rw [if_neg c, if_neg (by omega), if_pos (by omega), zero_sub, neg_mul,
        show (256 - e.val + k.val) % 256 = k.val + 256 - e.val by omega]
noncomputable def fold (m P : ℕ) : ℕ :=
  now P fun P => poly m fun x => Nat.add (dig 64 P x) (Nat.mul (m - 1) (dig 64 P (Nat.add x 256)))
theorem Wide.fold (hm : 0 < m ∧ m ≤ 2 ^ 23) {B P w} (h : Wide m B P w) (hB : B < 2 ^ 64) : Has m (fold m P) w := by
  obtain ⟨c, e0, b, e⟩ := h
  rw [e0, Packed.fold, now_eq]
  refine has_poly hm fun k => ?_
  have := k.isLt
  rw [dig_eq, dig_eq, Fips204.joined_digit (fun i _ => (b i).trans_lt hB) (by omega),
    Fips204.joined_digit (fun i _ => (b i).trans_lt hB) (show Nat.add k 256 < 512 by simp; omega), ← e]
  simp [minus hm.1, sub_eq_add_neg]

theorem parts (r : Fin n) (k : Fin 256) : (finProdFinEquiv (r, k)).divNat = r ∧ (finProdFinEquiv (r, k)).modNat = k :=
  Prod.mk.inj (finProdFinEquiv.symm_apply_apply (r, k))
theorem Has.scale (hm : 0 < m ∧ m ≤ 2 ^ 23) {c a} {cz : Fin 256 → ℤ} {v : Vec n (ZMod m)} {r} (hc : Has m c fun k => cz k)
    (ha : Has m a (row v r)) : Has m (fold m (c * a)) (row (scale cz v) r) := by
  have := (hc.mul ha).fold hm (by norm_num)
  convert this using 1
  funext k; simp only [row, Common.scale, ringMul, (parts r k).1, (parts r k).2]
/-- The polynomial X^g. -/
noncomputable def mono (m g : ℕ) : ℕ := now g fun g => poly m fun k => cond (Nat.beq g k) 1 (cond (Nat.beq g (Nat.add k 256)) (m - 1) 0)
theorem Has.rot (hm : 0 < m ∧ m ≤ 2 ^ 23) {a} (g : ZMod 512) {v : Vec n (ZMod m)} {r} (ha : Has m a (row v r)) :
    Has m (fold m (mono m g.val * a)) (row (rot g v) r) := by
  refine Has.scale hm ?_ ha
  rw [mono, now_eq]
  refine has_poly hm fun k => ?_
  simp only [Bool.cond_eq_ite, Nat.beq_eq, Nat.add_eq]
  split_ifs <;> simp [minus hm.1]

theorem hq : 0 < q ∧ q ≤ 2 ^ 23 := by decide
/-- The numbers f hold the matrix A. -/
def IsM (f : ℕ → ℕ) (A : Mat) : Prop := ∀ (r : Fin 6) (c : Fin 5), Has q (f (5 * r + c)) (A r c)
noncomputable def app (A v : ℕ → ℕ) (r : ℕ) : ℕ := fold q
  (A (5 * r + 0) * v 0 + A (5 * r + 1) * v 1 + A (5 * r + 2) * v 2 + A (5 * r + 3) * v 3 + A (5 * r + 4) * v 4)
theorem IsM.app {f g A v} (hA : IsM f A) (hv : Is q 5 g v) (r : Fin 6) : Has q (app f g r) (row (A.app v) r) := by
  have h (c : Fin 5) := (hA r c).mul (hv c)
  have := (((((h 0).add (h 1)).add (h 2)).add (h 3)).add (h 4)).fold hq (by norm_num)
  convert this using 1
  · rfl
  funext k; simp only [row, Mat.app, ringMul, (parts r k).1, (parts r k).2, Fin.sum_univ_five, Pi.add_apply]

/-! ## From rows to all places -/
theorem all_places {P : Fin (n * 256) → Prop} (h : ∀ r k, P (finProdFinEquiv (r, k))) (i) : P i := by
  obtain ⟨⟨r, k⟩, rfl⟩ := finProdFinEquiv.surjective i; exact h r k
noncomputable def sumN (n : ℕ) (f : ℕ → ℕ) : ℕ := n.rec 0 fun i r => Nat.add r (f i)
theorem sumN_eq (f : ℕ → ℕ) : sumN n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_range_succ, ← ih]; rfl
/-- The sum of φ over all values. -/
noncomputable def total (n : ℕ) (φ : ℕ → ℕ) (f : ℕ → ℕ) : ℕ := sumN n fun r => now (f r) fun a => sumN 256 fun x => φ (dig 64 a x)
theorem Is.total {f} {v : Vec n (ZMod m)} (h : Is m n f v) (φ : ℕ → ℕ) : total n φ f = ∑ i, φ (v i).val := by
  rw [Packed.total, sumN_eq, sum_range, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun r _ => ?_
  rw [now_eq, sumN_eq, sum_range]
  exact sum_congr rfl fun k _ => by rw [(h r).dig]; rfl
/-- The values φ of c bits each, one after the other. -/
noncomputable def packed (c n : ℕ) (φ : ℕ → ℕ) (f : ℕ → ℕ) : ℕ :=
  mk (c * 256) (fun r => now (f r) fun a => mk c (fun x => φ (dig 64 a x)) 256) n
theorem Is.packed {f} {v : Vec n (ZMod m)} (h : Is m n f v) (c : ℕ) (φ : ℕ → ℕ) :
    bitPack c (fun i => φ (v i).val) = Fips204.integerToBytes (packed c n φ f) (n * 256 * c / 8) := by
  have : Packed.packed c n φ f = ∑ i : Fin (n * 256), φ (v i).val * 2 ^ (c * i.val) := by
    rw [Packed.packed, mk_eq, joined, sum_range, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun r _ => ?_
    rw [now_eq, mk_eq, joined, sum_range, sum_mul]
    refine sum_congr rfl fun k _ => ?_
    rw [(h r).dig, mul_assoc, ← pow_add, finProdFinEquiv_apply_val]
    congr 2; ring
  rw [this, bitPack, Fips204.integerToBytes]
  exact List.ext_getElem (by simp) fun i _ _ => by simp

end ShortLived.Packed
