import Refine.GraupelFhe.Proof.Ring
import Refine.Graupel.Statement.Engine
/-! # All words in range hold an element, and the sampler's centre is near its real value -/
noncomputable section
namespace Refine.GraupelFhe
open Aeneas Aeneas.Std Aeneas.Std.WP Finset _root_.Graupel graupel_fhe Rust

/-! ## Words from numbers -/

/-- N words whose values are f 0, f 1, and so on. -/
def wordsOf (N : ℕ) (f : ℕ → ℕ) : List U32 := List.ofFn fun k : Fin N => (⟨BitVec.ofNat 32 (f k)⟩ : U32)
theorem wordsOf_length (N : ℕ) (f : ℕ → ℕ) : (wordsOf N f).length = N := by simp [wordsOf]
theorem wordsOf_get {N : ℕ} {f : ℕ → ℕ} {k : ℕ} (hk : k < N) (hf : f k < 2 ^ 32) : (wordsOf N f)[k]!.val = f k := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [wordsOf, hk])]
  simp only [wordsOf, List.getElem_ofFn, Option.getD_some]
  exact u32_mk_val _ hf
/-- The same as a vector. -/
def vecOf (N : ℕ) (f : ℕ → ℕ) (h : N ≤ 2 ^ 32 - 1) : alloc.vec.Vec U32 :=
  alloc.vec.Vec.from (wordsOf N f) (by rw [wordsOf_length]; exact h.trans usize_big)
theorem vecOf_val (N : ℕ) (f : ℕ → ℕ) (h : N ≤ 2 ^ 32 - 1) : (vecOf N f h).val = wordsOf N f := by
  simp [vecOf, alloc.vec.Vec.from_val]

theorem prime_pos (i : ℕ) : 0 < prime i := by
  rw [prime, List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_ge i 8 with h | h
  · revert i; decide +kernel
  · rw [List.getElem?_eq_none (by simp [lockPrimes, chainPrimes]; omega)]; simp
theorem prime_below_word (i : ℕ) : prime i < 2 ^ 32 := by
  rw [prime, List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_ge i 8 with h | h
  · revert i; decide +kernel
  · rw [List.getElem?_eq_none (by simp [lockPrimes, chainPrimes]; omega)]; simp
instance (i : ℕ) : NeZero (prime i) := ⟨(prime_pos i).ne'⟩
theorem val_small {i : ℕ} (x : ZMod (prime i)) : x.val < 2 ^ 32 := (ZMod.val_lt (n := prime i) x).trans (prime_below_word i)
theorem prime_large {i : ℕ} (hi : i < 8) : 11 < prime i := by revert i; decide +kernel
theorem unit32 {i : ℕ} (hi : i < 8) : (2 : ZMod (prime i)) ^ 32 ≠ 0 := by
  have : Fact (prime i).Prime := ⟨prime_prime i hi⟩
  exact pow_ne_zero _ (right_ne_zero_of_mul_eq_one (two_unit (prime_large hi)))
theorem cancel32 {i : ℕ} (hi : i < 8) (x : ZMod (prime i)) : 2 ^ 32 * (x * ((2 : ZMod (prime i)) ^ 32)⁻¹) = x := by
  have : Fact (prime i).Prime := ⟨prime_prime i hi⟩
  rw [mul_comm x, ← mul_assoc, mul_inv_cancel₀ (unit32 hi), one_mul]

/-! ## Slots -/

theorem Slots.reduced {v : List U32} {y : RQ} (h : Slots v y) : Reduced 1 15360 v := by
  refine ⟨by rw [h.1], fun k hk => ?_⟩
  rw [h.1] at hk
  obtain ⟨i, s, hs, rfl⟩ : ∃ i s, s < 15360 ∧ k = 15360 * i + s := ⟨k / 15360, k % 15360, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod k 15360).symm⟩
  have hi : i < 6 := by omega
  rw [show (15360 * i + s) / 15360 % 6 = i by omega, h.2 i hi s hs]
  exact ZMod.val_lt (n := prime i) _

/-- Equal slots name equal elements. -/
theorem slots_inj {x y : RQ} (h : ∀ i < 6, ∀ s < 15360, slotOf i s (limbOf i x) = slotOf i s (limbOf i y)) : x = y := by
  refine coefficients.injective (funext fun k => eq_of_residues fun i hi => ?_)
  have : Fact (prime i).Prime := ⟨prime_prime i (by omega)⟩
  obtain ⟨r1, r2, r3⟩ := common_roots (i := i) (by omega)
  have := wholeValue_inj (prime_large (by omega)) (neg_one_of_primitive r1) r2 r3 (c := limbOf i x) (c' := limbOf i y)
    (fun s hs => by rw [← slotOf_eq, ← slotOf_eq]; exact h i hi s hs) k k.isLt
  rw [limbOf, limbOf, coefficient, coefficient, dif_pos k.isLt, dif_pos k.isLt] at this
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).1 this

/-- Slot s of limb i, with no factor. -/
def slotMap (y : RQ) : (i : Fin 6) → Fin 15360 → ZMod (prime i) := fun i s => slotOf i s (limbOf i y)
theorem slotMap_injective : Function.Injective slotMap := fun x y h =>
  slots_inj fun i hi s hs => congrFun (congrFun h ⟨i, hi⟩) ⟨s, hs⟩

theorem card_RQ : Fintype.card RQ = Q ^ 15360 := by
  rw [← Fintype.card_congr coefficientEquiv, Fintype.card_fun, ZMod.card, Fintype.card_fin]
theorem Q_eq : Q = ∏ i : Fin 6, prime i := by
  rw [Q]; exact prod_congr rfl fun i _ => (prime_primes i).symm

theorem slotMap_surjective : Function.Surjective slotMap := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨slotMap_injective, ?_⟩ |>.2
  rw [card_RQ, Fintype.card_pi, Q_eq, ← prod_pow] <;> simp [Fintype.card_fun, ZMod.card]

theorem exists_slots {v : List U32} (h : Reduced 1 15360 v) : ∃ y, Slots v y := by
  obtain ⟨y, hy⟩ := slotMap_surjective fun i s => (v[15360 * i.val + s.val]!.val : ZMod (prime i)) * ((2 : ZMod (prime i)) ^ 32)⁻¹
  refine ⟨y, by rw [h.1], fun i hi s hs => ?_⟩
  have e := congrFun (congrFun hy ⟨i, hi⟩) ⟨s, hs⟩
  simp only [slotMap] at e
  rw [show (fun k => (((coefficient y k).val : ℕ) : ZMod (prime i))) = limbOf i y from rfl, e, cancel32 (by omega),
    ZMod.val_natCast, Nat.mod_eq_of_lt]
  have := h.2 (15360 * i + s) (by rw [h.1]; omega)
  rwa [show (15360 * i + s) / 15360 % 6 = i by omega] at this

theorem slots_of (y : RQ) : ∃ v : alloc.vec.Vec U32, Slots v.val y := by
  let g : ℕ → ℕ → ℕ := fun i s => (2 ^ 32 * slotOf i s (limbOf i y)).val
  let f (k : ℕ) : ℕ := g (k / 15360) (k % 15360)
  refine ⟨vecOf (6 * 15360) f (by norm_num), by rw [vecOf_val, wordsOf_length], fun i hi s hs => ?_⟩
  rw [vecOf_val, wordsOf_get (f := f) (by omega) (val_small _)]
  show g ((15360 * i + s) / 15360) ((15360 * i + s) % 15360) = _
  rw [show (15360 * i + s) / 15360 = i by omega, show (15360 * i + s) % 15360 = s by omega]
  rfl

/-! ## Nonce ciphertexts -/

/-- The root of order 5 modulo prime i. -/
abbrev omega5 (i : ℕ) : ZMod (prime i) := root i ^ 39424
theorem omega5_primitive {i : ℕ} (hi : i < 8) : IsPrimitiveRoot (omega5 i) 5 :=
  (root_primitive i hi).pow (by norm_num) (by norm_num)

/-- Part a of slot s of limb i of the main element with the parts y, with no factor. -/
def mainMap (y : Fin 4 → RQ) : (i : Fin 6) → Fin 4 → Fin 15360 → ZMod (prime i) := fun i a s =>
  ∑ b : Fin 4, omega5 i ^ 2 ^ (a.val + b.val) * slotOf i s (limbOf i (y b))

theorem mainMap_injective : Function.Injective mainMap := by
  intro x y h
  funext b
  refine slots_inj fun i hi s hs => ?_
  have : Fact (prime i).Prime := ⟨prime_prime i (by omega)⟩
  have := axis_inj (r := 5) (g := 2) (omega5_primitive (i := i) (by omega)) (by norm_num) (by decide) (by decide)
    (d := fun k => if hk : k < 4 then slotOf i s (limbOf i (x ⟨k, hk⟩)) - slotOf i s (limbOf i (y ⟨k, hk⟩)) else 0)
    (fun a ha => by
      have e := congrFun (congrFun (congrFun h ⟨i, hi⟩) ⟨a, by omega⟩) ⟨s, hs⟩
      simp only [mainMap] at e
      rw [show 5 - 1 = 4 from rfl, sum_range, ← sub_eq_zero.2 e, ← sum_sub_distrib]
      refine sum_congr rfl fun k _ => ?_
      rw [dif_pos k.isLt, ← pow_mul, ← pow_add]
      ring) b b.isLt
  simpa [dif_pos b.isLt, sub_eq_zero] using this

theorem mainMap_surjective : Function.Surjective mainMap := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨mainMap_injective, ?_⟩ |>.2
  rw [Fintype.card_fun, card_RQ, Fintype.card_pi, Q_eq, ← pow_mul, ← prod_pow]
  refine prod_congr rfl fun i _ => ?_
  rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin, ← pow_mul]

theorem mainSlots_iff {w : List U32} {y : Fin 4 → RQ} : MainSlots w y ↔ w.length = 6 * 61440 ∧
    ∀ i : Fin 6, ∀ a : Fin 4, ∀ s : Fin 15360, w[61440 * i.val + 15360 * a.val + s.val]!.val = (2 ^ 32 * mainMap y i a s).val :=
  ⟨fun h => ⟨h.1, fun i a s => h.2 i i.isLt a a.isLt s s.isLt⟩, fun h => ⟨h.1, fun i hi a ha s hs => h.2 ⟨i, hi⟩ ⟨a, ha⟩ ⟨s, hs⟩⟩⟩

theorem MainSlots.unique {w : List U32} {x y : Fin 4 → RQ} (hx : MainSlots w x) (hy : MainSlots w y) : x = y := by
  refine mainMap_injective (funext fun i => funext fun a => funext fun s => ?_)
  have : Fact (prime i).Prime := ⟨prime_prime i (by omega)⟩
  have h := ZMod.val_injective _ (((mainSlots_iff.1 hx).2 i a s).symm.trans ((mainSlots_iff.1 hy).2 i a s))
  exact mul_left_cancel₀ (unit32 (by omega)) h

theorem exists_main {w : List U32} (hl : w.length = 6 * 61440)
    (hw : ∀ i < 6, ∀ k < 61440, w[61440 * i + k]!.val < prime i) : ∃ y, MainSlots w y := by
  obtain ⟨y, hy⟩ := mainMap_surjective fun i a s =>
    (w[61440 * i.val + 15360 * a.val + s.val]!.val : ZMod (prime i)) * ((2 : ZMod (prime i)) ^ 32)⁻¹
  refine ⟨y, mainSlots_iff.2 ⟨hl, fun i a s => ?_⟩⟩
  rw [hy]
  dsimp only
  rw [cancel32 (by omega), ZMod.val_natCast, Nat.mod_eq_of_lt]
  have := hw i i.isLt (15360 * a + s) (by omega)
  rwa [← add_assoc] at this

theorem main_of (y : Fin 4 → RQ) : ∃ f : ℕ → ℕ, (∀ k, f k < 2 ^ 32) ∧ ∀ i : Fin 6, ∀ a : Fin 4, ∀ s : Fin 15360,
    f (61440 * i.val + 15360 * a.val + s.val) = (2 ^ 32 * mainMap y i a s).val := by
  let G : ℕ → ℕ → ℕ → ℕ := fun i a s => if h : i < 6 then (2 ^ 32 * mainMap y ⟨i, h⟩ (Fin.ofNat 4 a) (Fin.ofNat 15360 s)).val else 0
  have hG (i : Fin 6) (a : Fin 4) (s : Fin 15360) : G i a s = (2 ^ 32 * mainMap y i a s).val := by
    simp only [G, dif_pos i.isLt, Fin.eta]
    congr 3 <;> exact Fin.ext (by simp)
  refine ⟨fun k => G (k / 61440) (k % 61440 / 15360) (k % 15360), fun k => ?_, fun i a s => ?_⟩
  · simp only [G]; split_ifs
    · exact val_small _
    · norm_num
  · dsimp only
    rw [← hG, show (61440 * i.val + 15360 * a.val + s.val) / 61440 = i.val by omega,
      show (61440 * i.val + 15360 * a.val + s.val) % 61440 / 15360 = a.val by omega,
      show (61440 * i.val + 15360 * a.val + s.val) % 15360 = s.val by omega]

theorem chunk_at {v : List U32} {m N j : ℕ} (hj : j < N) : ((v.drop (m * N)).take N)[j]! = v[m * N + j]! := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt hj, List.getElem?_drop]

theorem take_drop_length {v : List U32} {m N M : ℕ} (hv : v.length = M * N) (hm : m < M) : ((v.drop (m * N)).take N).length = N := by
  simp only [List.length_take, List.length_drop, hv]
  have : (m + 1) * N ≤ M * N := Nat.mul_le_mul_right _ hm
  rw [Nat.add_mul, one_mul] at this
  omega

theorem exists_nonces {v : List U32} (h : Reduced 4 61440 v) : ∃ ct, HoldsNonces v ct := by
  have part (m : ℕ) (hm : m < 4) : ∃ y, MainSlots ((v.drop (m * (6 * 61440))).take (6 * 61440)) y := by
    refine exists_main (take_drop_length h.1 hm) fun i hi k hk => ?_
    rw [chunk_at (by omega)]
    have := h.2 (m * (6 * 61440) + (61440 * i + k)) (by rw [h.1]; omega)
    rwa [show (m * (6 * 61440) + (61440 * i + k)) / 61440 % 6 = i by omega] at this
  choose y hy using part
  have ey (m m' : ℕ) (h : m < 4) (h' : m' < 4) (e : m = m') : y m h = y m' h' := by subst e; rfl
  refine ⟨fun j => (y (2 * (j.val / 4)) (by omega) (Fin.ofNat 4 j.val), y (2 * (j.val / 4) + 1) (by omega) (Fin.ofNat 4 j.val)),
    by rw [h.1], fun c => ⟨?_, ?_⟩⟩
  · convert hy (2 * c.val) (by omega) using 2 with b
    simp only [Fin.val_mk]
    rw [ey (2 * ((4 * c.val + b.val) / 4)) (2 * c.val) _ (by omega) (by omega),
      show (Fin.ofNat 4 (4 * c.val + b.val)) = b from Fin.ext (by simp only [Fin.val_ofNat]; omega)]
  · convert hy (2 * c.val + 1) (by omega) using 2 with b
    simp only [Fin.val_mk]
    rw [ey (2 * ((4 * c.val + b.val) / 4) + 1) (2 * c.val + 1) _ (by omega) (by omega),
      show (Fin.ofNat 4 (4 * c.val + b.val)) = b from Fin.ext (by simp only [Fin.val_ofNat]; omega)]

theorem HoldsNonces.unique {v : List U32} {ct ct' : Fin 8 → Graupel.Ciphertext} (h : HoldsNonces v ct) (h' : HoldsNonces v ct') :
    ct = ct' := by
  funext j
  have c := (h.2 ⟨j.val / 4, by omega⟩)
  have c' := (h'.2 ⟨j.val / 4, by omega⟩)
  have e1 := congrFun (c.1.unique c'.1) ⟨j.val % 4, by omega⟩
  have e2 := congrFun (c.2.unique c'.2) ⟨j.val % 4, by omega⟩
  have ej : (⟨4 * (j.val / 4) + j.val % 4, by omega⟩ : Fin 8) = j := Fin.ext (by simp; omega)
  simp only [ej] at e1 e2
  exact Prod.ext e1 e2

theorem nonces_of (ct : Fin 8 → Graupel.Ciphertext) : ∃ v : alloc.vec.Vec U32, HoldsNonces v.val ct := by
  have part (m : Fin 4) := main_of fun b => (if m.val % 2 = 0 then Prod.fst else Prod.snd) (ct ⟨4 * (m.val / 2) + b.val, by omega⟩)
  choose f hf e using part
  let g (k : ℕ) : ℕ := f (Fin.ofNat 4 (k / (6 * 61440))) (k % (6 * 61440))
  refine ⟨vecOf (4 * (6 * 61440)) g (by norm_num), by rw [vecOf_val, wordsOf_length], fun c => ⟨mainSlots_iff.2 ⟨?_, fun i a s => ?_⟩,
    mainSlots_iff.2 ⟨?_, fun i a s => ?_⟩⟩⟩
  · exact take_drop_length (by rw [vecOf_val, wordsOf_length]) (by omega)
  · rw [vecOf_val, chunk_at (by omega), wordsOf_get (f := g) (by omega) (hf _ _)]
    have := e ⟨2 * c.val, by omega⟩ i a s
    show f (Fin.ofNat 4 ((2 * c.val * (6 * 61440) + (61440 * i.val + 15360 * a.val + s.val)) / (6 * 61440)))
      ((2 * c.val * (6 * 61440) + (61440 * i.val + 15360 * a.val + s.val)) % (6 * 61440)) = _
    rw [show (2 * c.val * (6 * 61440) + (61440 * i.val + 15360 * a.val + s.val)) / (6 * 61440) = 2 * c.val by omega,
      show (2 * c.val * (6 * 61440) + (61440 * i.val + 15360 * a.val + s.val)) % (6 * 61440) = 61440 * i.val + 15360 * a.val + s.val by omega]
    convert this using 4
    · exact Nat.mod_eq_of_lt (by omega)
    · funext b; simp [show 2 * c.val % 2 = 0 by omega, show 2 * c.val / 2 = c.val by omega]
  · exact take_drop_length (by rw [vecOf_val, wordsOf_length]) (by omega)
  · rw [vecOf_val, chunk_at (by omega), wordsOf_get (f := g) (by omega) (hf _ _)]
    have := e ⟨2 * c.val + 1, by omega⟩ i a s
    show f (Fin.ofNat 4 (((2 * c.val + 1) * (6 * 61440) + (61440 * i.val + 15360 * a.val + s.val)) / (6 * 61440)))
      (((2 * c.val + 1) * (6 * 61440) + (61440 * i.val + 15360 * a.val + s.val)) % (6 * 61440)) = _
    rw [show ((2 * c.val + 1) * (6 * 61440) + (61440 * i.val + 15360 * a.val + s.val)) / (6 * 61440) = 2 * c.val + 1 by omega,
      show ((2 * c.val + 1) * (6 * 61440) + (61440 * i.val + 15360 * a.val + s.val)) % (6 * 61440) =
        61440 * i.val + 15360 * a.val + s.val by omega]
    convert this using 4
    · exact Nat.mod_eq_of_lt (by omega)
    · funext b; simp [show (2 * c.val + 1) % 2 = 1 by omega, show (2 * c.val + 1) / 2 = c.val by omega]

/-! ## Residues and the lock rows -/

theorem limbs_of (n : ℕ) (hn : n ≤ 2 ^ 20) (x : ℕ → ZQ) : ∃ v : alloc.vec.Vec U32, Limbs n v.val x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · exact ⟨vecOf 0 (fun _ => 0) (by norm_num), by simp [vecOf_val, wordsOf], fun _ _ k hk => absurd hk (by omega)⟩
  refine ⟨vecOf (6 * n) (fun k => (x (k % n)).val % prime (k / n)) (by omega), by rw [vecOf_val, wordsOf_length], fun i hi k hk => ?_⟩
  rw [vecOf_val, wordsOf_get (f := fun k => (x (k % n)).val % prime (k / n)) (by nlinarith)
    ((Nat.mod_lt _ (prime_pos _)).trans (prime_below_word _))]
  simp only [show (n * i + k) % n = k by rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk],
    show (n * i + k) / n = i by rw [Nat.add_comm, Nat.add_mul_div_left _ _ hn0, Nat.div_eq_of_lt hk, zero_add]]

theorem lockRows_of (T : Table) : ∃ rows : alloc.vec.Vec U32, LockRows rows.val T := by
  let f (m : ℕ) : ℕ := let j := m / 15360
    ((LockRing.centred ((if j / 8 % 2 = 0 then T.bodiesOk else T.halvesOk).2.2.2 (Fin.ofNat 20 (j / 16)))
      (Fin.ofNat 15360 m)) % prime (j % 8)).toNat
  have hf (m : ℕ) : f m < 2 ^ 32 := by
    have h1 := Int.emod_nonneg (LockRing.centred ((if m / 15360 / 8 % 2 = 0 then T.bodiesOk else T.halvesOk).2.2.2
      (Fin.ofNat 20 (m / 15360 / 16))) (Fin.ofNat 15360 m)) (show (prime (m / 15360 % 8) : ℤ) ≠ 0 by exact_mod_cast (prime_pos _).ne')
    have h2 := Int.emod_lt_of_pos (LockRing.centred ((if m / 15360 / 8 % 2 = 0 then T.bodiesOk else T.halvesOk).2.2.2
      (Fin.ofNat 20 (m / 15360 / 16))) (Fin.ofNat 15360 m)) (show (0 : ℤ) < prime (m / 15360 % 8) by exact_mod_cast prime_pos _)
    have := prime_below_word (m / 15360 % 8)
    simp only [f]
    omega
  refine ⟨vecOf (20 * 2 * 8 * 15360) f (by norm_num), by rw [vecOf_val, wordsOf_length], fun r h i hi k => ?_⟩
  rw [vecOf_val, wordsOf_get (f := f) (by omega) (hf _)]
  have e1 : (15360 * (8 * (2 * r.val + h.val) + i) + k.val) / 15360 = 8 * (2 * r.val + h.val) + i := by omega
  simp only [f, e1]
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast (prime_pos _).ne')),
    show (8 * (2 * r.val + h.val) + i) % 8 = i by omega]
  have e2 : Fin.ofNat 20 ((8 * (2 * r.val + h.val) + i) / 16) = r := Fin.ext (by simp only [Fin.val_ofNat]; omega)
  have e3 : Fin.ofNat 15360 (15360 * (8 * (2 * r.val + h.val) + i) + k.val) = k := Fin.ext (by simp only [Fin.val_ofNat]; omega)
  have e4 : ((8 * (2 * r.val + h.val) + i) / 8 % 2 = 0) ↔ h = 0 := by
    constructor
    · intro c; exact Fin.ext (by simp only [Fin.val_zero]; omega)
    · rintro rfl; simp only [Fin.val_zero, add_zero]; omega
  rw [e2, e3]
  by_cases c : h = 0
  · rw [if_pos (e4.2 c), if_pos c]
  · rw [if_neg (fun x => c (e4.1 x)), if_neg c]

/-! ## The sampler's centre -/

theorem core_bound (A B m Fr P W r t S Y : ℝ) (hA : 256 ≤ A) (hB : 0 < B) (hm : 0 ≤ m) (hsmall : 7 * m ≤ 4 * A ^ 2 * B)
    (h1 : P * (2 * A * B) ≤ m * Fr) (h2 : m * Fr < (P + 1) * (2 * A * B)) (h3 : P = 2 * A * B * W + r) (h4 : A * t ≤ r)
    (h5 : r < A * (t + 1)) (h6 : 2 * S ≤ t + 1) (h7 : t ≤ 2 * S) (h8 : Fr ≤ 4 * A ^ 2 * B ^ 2 * Y)
    (h9 : 4 * A ^ 2 * B ^ 2 * Y ≤ Fr + 7) : |B * W + S - B * m * Y| ≤ 2 := by
  have hA0 : 0 < A := by linarith
  have hK : 0 < 2 * A * B := by positivity
  have l1 : m * Fr ≤ 4 * A ^ 2 * B ^ 2 * (m * Y) := by nlinarith [mul_le_mul_of_nonneg_left h8 hm]
  have l2 : 4 * A ^ 2 * B ^ 2 * (m * Y) ≤ m * Fr + 7 * m := by nlinarith [mul_le_mul_of_nonneg_left h9 hm]
  have l3 : 2 * A * B * (2 * A * B * W + A * t) ≤ m * Fr := by nlinarith [mul_le_mul_of_nonneg_left h4 hK.le]
  have l4 : m * Fr < 2 * A * B * (2 * A * B * W + A * (t + 1) + 1) := by nlinarith [mul_lt_mul_of_pos_left h5 hK]
  have hD : 0 < 4 * A ^ 2 * B := by positivity
  have u1 : B * W + t / 2 ≤ B * (m * Y) := by
    have : 4 * A ^ 2 * B * (B * W + t / 2) ≤ 4 * A ^ 2 * B * (B * (m * Y)) := by nlinarith
    exact le_of_mul_le_mul_left this hD
  have u2 : B * (m * Y) < B * W + (t + 1) / 2 + 1 / (2 * A) + 7 * m / (4 * A ^ 2 * B) := by
    have e : 4 * A ^ 2 * B * (B * W + (t + 1) / 2 + 1 / (2 * A) + 7 * m / (4 * A ^ 2 * B)) =
        2 * A * B * (2 * A * B * W + A * (t + 1) + 1) + 7 * m := by field_simp; ring
    have : 4 * A ^ 2 * B * (B * (m * Y)) < 4 * A ^ 2 * B * (B * W + (t + 1) / 2 + 1 / (2 * A) + 7 * m / (4 * A ^ 2 * B)) := by
      rw [e]; nlinarith
    exact lt_of_mul_lt_mul_left this hD.le
  have s1 : 1 / (2 * A) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have s2 : 7 * m / (4 * A ^ 2 * B) ≤ 1 := by rw [div_le_one hD]; exact hsmall
  rw [show B * m * Y = B * (m * Y) by ring, abs_le]
  constructor <;> linarith

theorem centre_near (d : Noise) (m : ℕ) (h : Refine.Graupel.Rounds d m) (x : ZQ) :
    ∃ j : ℤ, |(Refine.Graupel.centre d.bits m (fraction x) : ℝ) - 2 ^ d.bits * (m * (x.val / Q + j))| ≤ 2 := by
  obtain ⟨j, hj1, hj2⟩ := fraction_near x
  refine ⟨j, ?_⟩
  have hb : d.bits ≤ 55 := by cases d <;> decide
  have hm : m ≤ 2 ^ 47 := by
    have hq : Common.q = 8380417 := rfl
    cases d <;> simp only [Refine.Graupel.Rounds, P4, P, hq] at h <;> omega
  set b := d.bits
  set F := fraction x
  set P := m * (F / 2 ^ 64) + m * (F % 2 ^ 64) / 2 ^ 64 with hP
  set W := P / 2 ^ 64
  set r := P % 2 ^ 64
  set t := r / 2 ^ (63 - b)
  set S := (t + 1) / 2
  have ec : Refine.Graupel.centre b m F = ((W * 2 ^ b + S : ℕ) : ℤ) := rfl
  -- facts on numbers
  have n1 : P * 2 ^ 64 ≤ m * F ∧ m * F < (P + 1) * 2 ^ 64 := by
    have e := Nat.div_add_mod F (2 ^ 64)
    have a1 := Nat.div_mul_le_self (m * (F % 2 ^ 64)) (2 ^ 64)
    have a2 := Nat.lt_div_mul_add (a := m * (F % 2 ^ 64)) (show 0 < 2 ^ 64 by norm_num)
    constructor <;> nlinarith
  have n3 : P = 2 ^ 64 * W + r := (Nat.div_add_mod P (2 ^ 64)).symm
  have n4 : 2 ^ (63 - b) * t ≤ r ∧ r < 2 ^ (63 - b) * (t + 1) :=
    ⟨Nat.mul_div_le r _, Nat.lt_mul_div_succ r (by positivity)⟩
  have n6 : 2 * S ≤ t + 1 ∧ t ≤ 2 * S := ⟨Nat.mul_div_le _ _, by omega⟩
  have e64 : (2 : ℝ) ^ 64 = 2 * 2 ^ (63 - b) * 2 ^ b := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  have hA : (256 : ℝ) ≤ 2 ^ (63 - b) := by
    rw [show (256 : ℝ) = 2 ^ 8 by norm_num]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hs : 7 * (m : ℝ) ≤ 4 * (2 ^ (63 - b)) ^ 2 * 2 ^ b := by
    have : (m : ℝ) ≤ 2 ^ 47 := by exact_mod_cast hm
    have e : (4 : ℝ) * (2 ^ (63 - b)) ^ 2 * 2 ^ b = 2 ^ (128 - b) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
    rw [e]
    have : (2 : ℝ) ^ 73 ≤ 2 ^ (128 - b) := pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith
  have e128 : (2 : ℝ) ^ 128 = 4 * (2 ^ (63 - b)) ^ 2 * (2 ^ b) ^ 2 := by
    rw [show (2 : ℝ) ^ 128 = (2 ^ 64) ^ 2 by norm_num, e64]; ring
  rw [e128] at hj1 hj2
  have key := core_bound (2 ^ (63 - b)) (2 ^ b) m F P W r t S ((x.val : ℝ) / Q + j) hA (by positivity) (by positivity) hs
    (by rw [← e64]; exact_mod_cast n1.1) (by rw [← e64]; exact_mod_cast n1.2) (by rw [← e64]; exact_mod_cast n3)
    (by exact_mod_cast n4.1) (by exact_mod_cast n4.2) (by exact_mod_cast n6.1) (by exact_mod_cast n6.2)
    (by linarith) (by linarith)
  rw [ec]
  push_cast
  convert key using 2
  ring

end Refine.GraupelFhe
