import Graupel.Keygen.Whole.Proof.Laws.Plan
import Graupel.Keygen.Whole.Proof.Read
import Graupel.Keygen.Checks.Proof.Digits
import Common.Tools.Ring
/-! # Key generation: how far the digit sums move -/
noncomputable section
namespace Graupel.Keygen.Whole.Moved
open Classical Finset Function Common
open Checks (prime primeQ count groupWeight)

/-! ## The primes and the counts -/
theorem gamma_low : ∀ i : Fin rowsUnderSk.length, rowsUnderSk[i].kind = .gamma →
    ∀ l : Fin 34, 6 ≤ l.val → prime l ∉ rowsUnderSk[i].primes := by decide +kernel
theorem gadget_dvd : ∀ l : Fin 34, 6 ≤ l.val → prime l ∈ lockPrimes → ∀ g < 2, prime l ∣ lockGadget g := by decide +kernel
/-- The bound on the move of a digit sum of each claim. -/
def bound : Target → ℤ
  | .rows l _ => if l.val < 6 then 62233000 else 3811000
  | .key _ => 11264
  | .shares .. => 15360
theorem total : ∑ l : Fin 34, (count l * Nat.clog 3 (prime l) : ℕ) * (if l.val < 6 then 62233000 else 3811000 : ℤ) ^ 2 +
    (6 * Nat.clog 3 q : ℕ) * 11264 ^ 2 + ∑ l : Fin 6, (10 * Nat.clog 3 (primeQ l) : ℕ) * (15360 : ℤ) ^ 2 ≤ 2140 * 10 ^ 15 := by
  decide +kernel
attribute [local irreducible] rowsUnderSk rowsUnderOk group places RingSk.element RingOk.element prime count

/-! ## Sums over the places and the claims -/
def placeEquiv : (Fin 4 × Fin 15360) ⊕ (Fin 4 × Fin 15360) ⊕ Fin 15360 ⊕ (Fin 5 × Fin 960) ⊕ (Fin 5 × Fin 15360) ⊕
    Fin (5 * 256) ⊕ Fin (6 * 256) ⊕ Fin 128 ≃ Place where
  toFun
    | .inl y => .sk y.1 y.2 | .inr (.inl y) => .square y.1 y.2 | .inr (.inr (.inl k)) => .ok k
    | .inr (.inr (.inr (.inl y))) => .lock y.1 y.2 | .inr (.inr (.inr (.inr (.inl y)))) => .product y.1 y.2
    | .inr (.inr (.inr (.inr (.inr (.inl i))))) => .s1 i | .inr (.inr (.inr (.inr (.inr (.inr (.inl i)))))) => .s2 i
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr k)))))) => .auto k
  invFun
    | .sk a k => .inl (a, k) | .square a k => .inr (.inl (a, k)) | .ok k => .inr (.inr (.inl k))
    | .lock j n => .inr (.inr (.inr (.inl (j, n)))) | .product j k => .inr (.inr (.inr (.inr (.inl (j, k)))))
    | .s1 i => .inr (.inr (.inr (.inr (.inr (.inl i))))) | .s2 i => .inr (.inr (.inr (.inr (.inr (.inr (.inl i))))))
    | .auto k => .inr (.inr (.inr (.inr (.inr (.inr (.inr k))))))
  left_inv := by rintro (_ | _ | _ | _ | _ | _ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _ | _ | _ | _ | _ | _) <;> rfl
theorem sum_place {M : Type} [AddCommMonoid M] (f : Place → M) : ∑ p, f p =
    ∑ y : Fin 4 × Fin 15360, f (.sk y.1 y.2) + (∑ y : Fin 4 × Fin 15360, f (.square y.1 y.2) + (∑ k, f (.ok k) +
    (∑ y : Fin 5 × Fin 960, f (.lock y.1 y.2) + (∑ y : Fin 5 × Fin 15360, f (.product y.1 y.2) + (∑ i, f (.s1 i) +
    (∑ i, f (.s2 i) + ∑ k, f (.auto k))))))) := by
  rw [← placeEquiv.sum_comp]
  simp only [Fintype.sum_sum_type]
  rfl
def targetEquiv : (Σ l, Fin (count l)) ⊕ Fin 6 ⊕ Fin 6 × Fin 10 ≃ Target where
  toFun | .inl y => .rows y.1 y.2 | .inr (.inl c) => .key c | .inr (.inr y) => .shares y.1 y.2
  invFun | .rows l c => .inl ⟨l, c⟩ | .key c => .inr (.inl c) | .shares l c => .inr (.inr (l, c))
  left_inv := by rintro (_ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _) <;> rfl
theorem sum_bound : ∑ d : Digit, bound d.1 ^ 2 ≤ 2140 * 10 ^ 15 := by
  refine le_of_eq_of_le ?_ total
  rw [Fintype.sum_sigma]
  simp only [sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [← targetEquiv.sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_prod_type, add_assoc]
  simp only [targetEquiv, Equiv.coe_fn_mk, bound, Target.p, sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_mul, mul_assoc,
    Nat.cast_ofNat]

/-! ## Sums under digits -/
section
variable {ι : Type} [Fintype ι] {D z : ι → ℤ} {B : ℤ}
theorem under_le (hD : ∀ i, |D i| ≤ 1) (h : ∑ i, |z i| ≤ B) : |∑ i, D i * z i| ≤ B :=
  ((abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hD i))).trans h
theorem under_zero (hD : ∀ i, D i = 0) : ∑ i, D i * z i = 0 := sum_eq_zero fun i _ => by rw [hD, zero_mul]
theorem one_le_card {c : ℤ} {n : ℕ} (hn : Fintype.card ι = n) (h : ∀ i, |z i| ≤ c) : ∑ i, |z i| ≤ n * c :=
  (sum_le_card_nsmul _ _ _ fun i _ => h i).trans_eq (by rw [card_univ, hn, nsmul_eq_mul])
omit [Fintype ι] in
theorem one_le_two {s : Finset ι} {S : ℤ} (h : ∑ i ∈ s, z i ^ 2 ≤ S) (hB : 0 ≤ B) (e : s.card * S ≤ B ^ 2) : ∑ i ∈ s, |z i| ≤ B :=
  le_of_pow_le_pow_left₀ two_ne_zero hB (sq_sum_le_card_mul_sum_sq.trans ((mul_le_mul_of_nonneg_left
    (by simpa only [sq_abs] using h) (Nat.cast_nonneg _)).trans e))
end

/-! ## The parts that read a and Γ -/
variable {x : Place → ℤ} {Γ : Gamma}
theorem auto_parts (h : Bounded x) : |x (.auto 0) - 368419| ≤ 111242 ∧ ∑ k with k ≠ 0, |x (.auto k)| ≤ 2201322 := by
  have low := h.low
  have key := h.key
  have pos : 0 ≤ ∑ k with k ≠ 0, x (.auto k) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨abs_le.2 ⟨by omega, by omega⟩, one_le_two (S := 38156044499) (by omega) (by norm_num) ?_⟩
  rw [filter_ne', card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; norm_num
theorem split_zero (f : Fin 128 → ℤ) : ∑ k, f k = f 0 + ∑ k with k ≠ 0, f k := by
  rw [filter_ne', add_sum_erase _ _ (mem_univ _)]
theorem auto_le (h : Bounded x) : ∑ k, |x (.auto k) - middle k| ≤ 2312564 := by
  have := auto_parts h
  rw [split_zero, sum_congr rfl (g := fun k => |x (.auto k)|) fun k hk => by
    rw [middle, Pi.single_eq_of_ne (mem_filter.1 hk).2, sub_zero], middle, Pi.single_eq_same]
  omega
theorem gamma_le (h : Bounded x) (r : Rounds x Γ) : ∑ k, |Γ k - nearGamma middle k| ≤ 41698000 := by
  have := auto_parts h
  have one (k) : 2 ^ 24 * |Γ k - nearGamma middle k| ≤ 62 * 2 ^ 24 + weight k * |x (.auto k) - middle k| := by
    have pos : 0 ≤ weight k := by unfold weight; split_ifs <;> norm_num
    have a := abs_le.1 (r k)
    have b := abs_le.1 (show |weight k * x (.auto k) - weight k * middle k| ≤ weight k * |x (.auto k) - middle k| by
      rw [← mul_sub, abs_mul, abs_of_nonneg pos])
    unfold nearGamma
    generalize weight k * |x (.auto k) - middle k| = c, weight k * x (.auto k) = u, weight k * middle k = v at *
    rcases abs_cases (Γ k - (v + 2 ^ 23) / 2 ^ 24) with e | e <;> omega
  have all := sum_le_sum (s := univ) fun k _ => one k
  have rest : ∑ k with k ≠ 0, weight k * |x (.auto k) - middle k| = 141967651 * ∑ k with k ≠ 0, |x (.auto k)| := by
    rw [mul_sum]
    exact sum_congr rfl fun k hk => by
      rw [middle, Pi.single_eq_of_ne (mem_filter.1 hk).2, sub_zero, weight, if_neg (mem_filter.1 hk).2]
  rw [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, split_zero fun k => weight k * _, rest,
    show middle 0 = 368419 from Pi.single_eq_same .., weight, if_pos rfl, nsmul_eq_mul] at all
  omega

/-! ## What the claims do not read -/
/-- The values vanish but at the products and at a. -/
def Far (x : Place → ℤ) : Prop := skOf x = 0 ∧ (fun a k => x (.square a k)) = 0 ∧ okOf x = 0 ∧ lockOf x = 0 ∧ pairOf x = 0
theorem payload_far {r : Row} (h : r.kind ≠ .gamma) (γ : Gamma) : r.payload (0, 0) 0 γ = 0 := by
  have : r.payload (0, 0) 0 γ = r.payload (0, 0) 0 0 := by
    unfold Row.payload Row.limb
    cases e : r.kind
    case gamma => exact (h e).elim
    all_goals dsimp only
  by_cases s : r.kind = .square
  · exact this.trans (Read.payload_unseeded (fun ⟨_, e⟩ => nomatch s.symm.trans e) 0)
  · simpa [this] using Read.payload_add s (0, 0) (0, 0) 0 0 0 0
/-- At the primes above Q, no group reads the products, a or Γ. -/
theorem read_far (T : Table) (h : Far x) (γ : Gamma) {g : Group} {l : Fin 34} (hl : 6 ≤ l.val) (hg : prime l ∈ g.primes) (a k) :
    (prime l : ℤ) ∣ g.read (phi x T γ 0) a k := by
  obtain ⟨sk, sq, ok, lock, s⟩ := h
  have dvd : (prime l : ℤ) ∣ (g.primes.prod : ℕ) := Int.natCast_dvd_natCast.2 (List.dvd_prod hg)
  suffices ∃ v : Parts, Read.Holds (phi x T γ 0) g v ∧ ∀ a k, (prime l : ℤ) ∣ v a k by
    obtain ⟨v, hv, d⟩ := this
    exact ((((Read.read_iff g _ v).2 hv a k).of_dvd dvd).dvd_iff).2 (d a k)
  unfold phi
  rw [sk, sq, ok, lock, s]
  rcases g with i | i | _ | j
  · refine ⟨0, ?_, fun _ _ => dvd_zero _⟩
    show _ * ((if _ then gadgetRow _ 0 else rowsUnderSk[i].payload (0, 0) 0 γ) - _ * RingSk.reduce _ (RingSk.element 0)) = _
    rw [show gadgetRow rowsUnderSk[i] 0 = 0 from payload_far (r := { rowsUnderSk[i] with kind := .switch }) nofun 0,
      payload_far fun e => gamma_low i e l hl hg, Proof.Rows.elt_zero, map_zero, ite_self, mul_zero, sub_zero, mul_zero]
  · refine ⟨0, ?_, fun _ _ => dvd_zero _⟩
    show rowsUnderOk[i].payload (0, 0) 0 0 + 0 + 0 - _ * RingSk.reduce _ (RingSk.ofOk (RingOk.element 0)) = _
    rw [payload_far (by rw [Proof.Two.Rows.switch_kind]; nofun), Proof.Rows.elt_zero, Proof.Bind.elt_zero]
    simp
  · exact (absurd hg (by revert l; unfold prime; decide +kernel))
  · refine ⟨fun a => if a.val / 2 = 1 then (lockGadget (a % 2) : ℤ) • fun k => x (.product j k) else 0, fun a => ?_, fun a k => ?_⟩
    · have e : (⟨(4 * j + a) / 4, by omega⟩ : Fin 5) = j := Fin.ext (by dsimp only; omega)
      show 0 + lockPart 0 0 _ + (if (4 * j.val + a) / 2 % 2 = 1 then LockRing.element (fun k => x (.product ⟨(4 * j + a) / 4, _⟩ k)) *
        lockGadget ((4 * j.val + a) % 2) else 0) - _ * LockRing.element 0 = _
      have z : lockInRows 0 = 0 := by simpa using Read.lockInRows_add 0 0
      rw [e, show (4 * j.val + a) / 2 % 2 = a / 2 by omega, show (4 * j.val + a) % 2 = a % 2 by omega, lockPart, Pi.zero_apply, z,
        Read.lock_zero]
      rw [zero_mul, ite_self, mul_zero, sub_zero, add_zero, zero_add]
      dsimp only
      split_ifs
      · rw [Read.lock_smul, mul_comm, Int.cast_natCast]
      · exact Read.lock_zero.symm
    · dsimp only
      split_ifs
      · exact (Int.natCast_dvd_natCast.2 (gadget_dvd l hl hg _ (by omega))).mul_right _
      · exact dvd_zero _
theorem weight_far (T : Table) (bits) {l : Fin 34} (c) (hl : 6 ≤ l.val) (i : Fin layout.X ⊕ Fin 128)
    (h : Far (i.elim (fun i => Pi.single (places.symm i) 1) 0)) : groupWeight (upload T) bits l c (.inl i) = 0 := by
  refine neg_eq_zero.2 (sum_eq_zero fun b hb => mul_eq_zero_of_right _ (sum_eq_zero fun r _ => mul_eq_zero_of_right _ ?_))
  have hold := (mem_filter.1 (mem_filter.1 hb).2).2
  refine (ZMod.intCast_zmod_eq_zero_iff_dvd ..).2 (dvd_add (dvd_sum fun j _ => Dvd.dvd.mul_left ?_ _) (dvd_zero _))
  dsimp only [upload]
  generalize group b = o at hold ⊢
  cases o
  · exact absurd hold (by dsimp only [Option.elim]; omega)
  · exact read_far T h _ hl hold ..
theorem far_single {p : Place} (h : (∃ j k, p = .product j k) ∨ ∃ k, p = .auto k) : Far (Pi.single p 1) := by
  refine ⟨?_, ?_, ?_, ?_, Prod.ext ?_ ?_⟩ <;> obtain ⟨_, _, rfl⟩ | ⟨_, rfl⟩ := h <;> funext <;>
    simp [skOf, okOf, lockOf, pairOf]
theorem far_zero : Far 0 := ⟨rfl, rfl, rfl, by simpa using Read.lockOf_add 0 0, rfl⟩
theorem digit_zero (k : ℕ) : Checks.digit 0 k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Checks.digit_succ]; exact ih
variable (P : Public)
theorem digits_zero {d : Digit} {c : Cell} (h : d.1.weight P.table P.bits P.weights c = 0) : P.digits d c = 0 := by
  rw [Public.digits, h, ZMod.valMinAbs_zero, digit_zero]
theorem key_zero (c k) {p : Place} (h : pairOf (Pi.single p 1) = 0) : P.digits ⟨.key c, k⟩ (.secret p) = 0 :=
  digits_zero P (sum_eq_zero fun r _ => mul_eq_zero_of_right _ (by
    show image _ (pairOf (Pi.single (places.symm (places p)) 1)) r = 0
    rw [Equiv.symm_apply_apply, h, image_zero]; rfl))

/-! ## The move of one digit sum -/
/-- The move under the digits D. -/
def move (x : Place → ℤ) (Γ : Gamma) (D : Cell → ℤ) : ℤ := ∑ p, D (.secret p) * x p + ∑ k, D (.bare (.gamma k)) * Γ k -
  ∑ k, (D (.secret (.auto k)) * middle k + D (.bare (.gamma k)) * nearGamma middle k)
theorem move_le (h : Bounded x) (r : Rounds x Γ) {D : Cell → ℤ} (one : ∀ c, |D c| ≤ 1) : |move x Γ D| ≤ 62233000 ∧
    ((∀ j k, D (.secret (.product j k)) = 0) → (∀ k, D (.secret (.auto k)) = 0) → (∀ k, D (.bare (.gamma k)) = 0) →
      |move x Γ D| ≤ 3811000 ∧
      ((∀ a k, D (.secret (.sk a k)) = 0) → (∀ a k, D (.secret (.square a k)) = 0) → (∀ j n, D (.secret (.lock j n)) = 0) →
        ((∀ k, D (.secret (.ok k)) = 0) → |move x Γ D| ≤ 11264) ∧
        ((∀ i, D (.secret (.s1 i)) = 0) → (∀ i, D (.secret (.s2 i)) = 0) → |move x Γ D| ≤ 15360))) := by
  have eq : move x Γ D = ∑ y : Fin 4 × Fin 15360, D (.secret (.sk y.1 y.2)) * x (.sk y.1 y.2) +
      ∑ y : Fin 4 × Fin 15360, D (.secret (.square y.1 y.2)) * x (.square y.1 y.2) + ∑ k, D (.secret (.ok k)) * x (.ok k) +
      ∑ y : Fin 5 × Fin 960, D (.secret (.lock y.1 y.2)) * x (.lock y.1 y.2) +
      ∑ y : Fin 5 × Fin 15360, D (.secret (.product y.1 y.2)) * x (.product y.1 y.2) +
      ∑ i, D (.secret (.s1 i)) * x (.s1 i) + ∑ i, D (.secret (.s2 i)) * x (.s2 i) +
      ∑ k, D (.secret (.auto k)) * (x (.auto k) - middle k) + ∑ k, D (.bare (.gamma k)) * (Γ k - nearGamma middle k) := by
    rw [move, sum_place, sum_add_distrib]
    simp only [mul_sub, sum_sub_distrib]
    abel
  have sk := abs_le.1 (under_le (fun y : Fin 4 × Fin 15360 => one (.secret (.sk y.1 y.2)))
    (one_le_card (z := fun y => x (.sk y.1 y.2)) (n := 4 * 15360) (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin])
      fun y => h.sk y.1 y.2))
  have sq := abs_le.1 (under_le (fun y : Fin 4 × Fin 15360 => one (.secret (.square y.1 y.2)))
    (one_le_two (z := fun y => x (.square y.1 y.2)) (B := 3718065)
      ((Fintype.sum_prod_type' fun a k => x (.square a k) ^ 2).trans_le h.square) (by norm_num)
      (by rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; norm_num)))
  have ok := abs_le.1 (under_le (fun k => one (.secret (.ok k))) (one_le_card (Fintype.card_fin _) h.ok))
  have lock := abs_le.1 (under_le (fun y : Fin 5 × Fin 960 => one (.secret (.lock y.1 y.2)))
    (one_le_card (z := fun y => x (.lock y.1 y.2)) (n := 5 * 960) (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin])
      fun y => h.lock y.1 y.2))
  have pr := abs_le.1 (under_le (fun y : Fin 5 × Fin 15360 => one (.secret (.product y.1 y.2)))
    (one_le_two (z := fun y => x (.product y.1 y.2)) (B := 14410663)
      ((Fintype.sum_prod_type' fun j k => x (.product j k) ^ 2).trans_le h.product) (by norm_num)
      (by rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; norm_num)))
  have s1 := abs_le.1 (under_le (fun i => one (.secret (.s1 i))) (one_le_card (Fintype.card_fin _) h.s1))
  have s2 := abs_le.1 (under_le (fun i => one (.secret (.s2 i))) (one_le_card (Fintype.card_fin _) h.s2))
  have au := abs_le.1 (under_le (fun k => one (.secret (.auto k))) (auto_le h))
  have ga := abs_le.1 (under_le (fun k => one (.bare (.gamma k))) (gamma_le h r))
  rw [eq]
  simp only [abs_le]
  refine ⟨by omega, fun a b c => ?_⟩
  rw [under_zero fun y : Fin 5 × Fin 15360 => a y.1 y.2, under_zero b, under_zero c]
  refine ⟨by omega, fun a b c => ?_⟩
  rw [under_zero fun y : Fin 4 × Fin 15360 => a y.1 y.2, under_zero fun y : Fin 4 × Fin 15360 => b y.1 y.2,
    under_zero fun y : Fin 5 × Fin 960 => c y.1 y.2]
  exact ⟨fun a => by rw [under_zero a]; omega, fun a b => by rw [under_zero a, under_zero b]; omega⟩
theorem digit_move (h : Bounded x) (r : Rounds x Γ) (d : Digit) : |sumOn P x Γ d - sumAt P d| ≤ bound d.1 := by
  have all := move_le h r (D := P.digits d) fun _ => Checks.digit_abs ..
  obtain ⟨⟨l, c⟩ | c | ⟨l, c⟩, k⟩ := d
  · show _ ≤ if l.val < 6 then _ else _
    split_ifs with hl
    · exact all.1
    have far {p : Place} (hp : Far (Pi.single p 1)) : P.digits ⟨.rows l c, k⟩ (.secret p) = 0 :=
      digits_zero P (weight_far _ _ _ (by omega) (.inl (places p)) (by rwa [Sum.elim_inl, Equiv.symm_apply_apply]))
    exact (all.2 (fun j k => far (far_single (.inl ⟨j, k, rfl⟩))) (fun k => far (far_single (.inr ⟨k, rfl⟩)))
      fun k => digits_zero P (weight_far _ _ _ (by omega) (.inr k) far_zero)).1
  · have off {p : Place} (h₁ : ∀ i, p ≠ .s1 i) (h₂ : ∀ i, p ≠ .s2 i) : P.digits ⟨.key c, k⟩ (.secret p) = 0 :=
      key_zero P c k (Prod.ext (funext fun i => Pi.single_eq_of_ne' (h₁ i) _) (funext fun i => Pi.single_eq_of_ne' (h₂ i) _))
    exact ((all.2 (fun _ _ => off nofun nofun) (fun _ => off nofun nofun) fun _ => digits_zero P rfl).2
      (fun _ _ => off nofun nofun) (fun _ _ => off nofun nofun) fun _ _ => off nofun nofun).1 fun _ => off nofun nofun
  · exact ((all.2 (fun _ _ => digits_zero P rfl) (fun _ => digits_zero P rfl) fun _ => digits_zero P rfl).2
      (fun _ _ => digits_zero P rfl) (fun _ _ => digits_zero P rfl) fun _ _ => digits_zero P rfl).2
      (fun _ => digits_zero P rfl) fun _ => digits_zero P rfl
end Graupel.Keygen.Whole.Moved

namespace Graupel.Keygen.Whole
theorem moves : Moves := fun P _ _ h r =>
  (Finset.sum_le_sum fun d _ => sq_le_sq' (abs_le.1 (Moved.digit_move P h r d)).1 (abs_le.1 (Moved.digit_move P h r d)).2).trans Moved.sum_bound
end Graupel.Keygen.Whole
