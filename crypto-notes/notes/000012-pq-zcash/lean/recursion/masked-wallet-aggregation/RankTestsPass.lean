import TowerZeroKnowledge.SeededSealZeroKnowledge
/-! Challenges at which the prover's rank tests pass. -/
open Finset TowerProofs ReferenceVerifier AP VO
set_option maxRecDepth 100000
namespace MaskedSeal
attribute [local irreducible] instFintypeQ

/-- the generator of the field -/
def θ : Q := Q.of 2

/-- a is a sum of the weights eq(r, i), with coefficients in P -/
def Sp (P : Q → Prop) (r : List Q) (a : Q) : Prop := ∃ β : ℕ → Q, (∀ i, P (β i)) ∧ ∑ i ∈ range (2 ^ r.length), eqT r i * β i = a
namespace Sp
variable {P : Q → Prop} (z : P 0) (h : ∀ {a b}, P a → P b → P (a + b)) {r : List Q} {a b : Q}
include h
theorem add : Sp P r a → Sp P r b → Sp P r (a + b)
  | ⟨α, u, e⟩, ⟨β, v, f⟩ => ⟨α + β, fun i => h (u i) (v i), by simp only [Pi.add_apply, mul_add, sum_add_distrib, e, f]⟩
theorem cons (x) : Sp P r a → Sp P r b → Sp P (x :: r) (a + x * b)
  | ⟨α, u, e⟩, ⟨β, v, f⟩ => ⟨fun i => if i % 2 = 0 then α (i / 2) else α (i / 2) + β (i / 2), fun i => by dsimp only; split; exacts [u _, h (u _) (v _)], by
    rw [List.length_cons, TowerProofs.sum_pow, ← e, ← f, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by
      simp only [eqT, Nat.mul_mod_right, show (2 * i + 1) % 2 = 1 by omega, show 2 * i / 2 = i by omega, show (2 * i + 1) / 2 = i by omega, if_true, one_ne_zero, if_false]; ring⟩
include z
omit h in
theorem zero : Sp P r 0 := ⟨0, fun _ => z, by simp⟩
theorem const (p : P a) : ∀ r, Sp P r a
  | [] => ⟨fun _ => a, fun _ => p, by simp [eqT]⟩
  | x :: r => by simpa using cons h x (const p r) (zero z)
end Sp

def sums : List ℕ → List ℕ
  | [] => [0]
  | e :: l => sums l ++ (sums l).map (e + ·)
theorem sp_pow : ∀ l, ∀ m ∈ sums l, Sp Bit (l.map (θ ^ ·)) (θ ^ m)
  | [], m, u => by obtain rfl := List.mem_singleton.1 u; exact Sp.const (.inl rfl) Bit.add (.inr (pow_zero _)) _
  | e :: l, m, u => by
    rcases List.mem_append.1 u with u | u
    · simpa using Sp.cons Bit.add (θ ^ e) (sp_pow l m u) (Sp.zero (.inl rfl))
    · obtain ⟨n, w, rfl⟩ := List.mem_map.1 u
      simpa [pow_add] using Sp.cons Bit.add (θ ^ e) (Sp.zero (.inl rfl)) (sp_pow l n w)
theorem pow_of : ∀ i < 128, θ ^ i = Q.of (2 ^ i) := fun i => by
  have : ∀ i < 127, Q.of (2 ^ i) * θ = Q.of (2 ^ (i + 1)) := by decide +kernel
  induction i with
  | zero => exact fun _ => by decide
  | succ i e => exact fun l => by rw [pow_succ, e (by omega), this i (by omega)]
/-- If the subset sums of the exponents cover 0 to 127, the weights span the field over GF(2). -/
theorem sp_bits {l} (h : ∀ m < 128, m ∈ sums l) (a) : Sp Bit (l.map (θ ^ ·)) a := by
  have : ∀ n ≤ 128, Sp Bit (l.map (θ ^ ·)) (Q.apl (fun i => Q.of (2 ^ i)) a n) := fun n => by
    induction n with
    | zero => exact fun _ => Sp.zero (.inl rfl)
    | succ n e =>
      intro u; rw [Q.apl]; split; swap; exact e (by omega)
      exact Sp.add Bit.add (e (by omega)) (pow_of n u ▸ sp_pow l n (h n u))
  exact Q.apl_id a ▸ this 128 le_rfl

theorem fq_add {a b : Q} (u : Fq a) (v : Fq b) : Fq (a + b) := by rw [Fq, add_pow_char_pow, u, v]
theorem fq_zero : Fq 0 := zero_pow (by positivity)
/-- Two coordinates span the field over the subfield: 1, θ, θ², θ³ is a basis, and d is its dual. -/
theorem sp_sub (r a) : Sp Fq (θ :: θ ^ 2 :: r) a := by
  let d := fun m => Q.of ([0xefb5c9cf6cee01528e679764bdcdd8e4, 0x3cf37e23b8da67da5bac67b0a517147f, 0x55608d003683e1a838556f508c343ec7, 0x187a203118eaa908db0d5ca8f8e66170].getD m 0)
  have it : ∀ n (x : Q), x ^ 2 ^ n = (fun y => y * y)^[n] x := fun n x => by
    induction n with | zero => simp | succ n ih => rw [pow_succ, pow_mul, ih, Function.iterate_succ_apply', pow_two]
  have k : ∀ i < 4, d 0 ^ 2 ^ (32 * i) + θ * θ * d 2 ^ 2 ^ (32 * i) + θ * (d 1 ^ 2 ^ (32 * i) + θ * θ * d 3 ^ 2 ^ (32 * i)) = if i = 0 then 1 else 0 := by
    simp only [it, mul_k]; decide +kernel
  have t : ∀ y : Q, Fq (∑ i ∈ range 4, y ^ 2 ^ (32 * i)) := fun y => by
    have : y ^ 2 ^ 128 = y := by rw [← card_Q, FiniteField.pow_card]
    simp only [Fq, fr_sum, ← pow_mul, ← pow_add]; simp only [sum_range_succ, sum_range_zero, Nat.reduceMul, Nat.reduceAdd, this, pow_zero, pow_one]; ring
  have c := fun m => Sp.const (P := Fq) fq_zero @fq_add (t (d m * a)) r
  clear_value d
  have w := Sp.cons (P := Fq) @fq_add θ (Sp.cons (P := Fq) @fq_add (θ ^ 2) (c 0) (c 2)) (Sp.cons (P := Fq) @fq_add (θ ^ 2) (c 1) (c 3))
  refine Eq.mp (congrArg (Sp Fq _) ?_) w
  rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, mul_sum, ← sum_add_distrib]
  have g : ∀ (e : ℕ) (t a b c d x : Q), (a * x) ^ e + t ^ 2 * (c * x) ^ e + t * ((b * x) ^ e + t ^ 2 * (d * x) ^ e) =
      (a ^ e + t * t * c ^ e + t * (b ^ e + t * t * d ^ e)) * x ^ e := fun _ _ _ _ _ _ _ => by simp only [mul_pow]; ring
  exact (sum_congr rfl fun i m => (g ..).trans (congrArg (· * _) (k i (mem_range.1 m)))).trans (by simp)

/-- the seven challenges of step 7 -/
def zs : List Q := [1, 2, 4, 8, 16, 32, 64].map (θ ^ ·)
theorem tsField : TsField zs := fun a =>
  have ⟨β, u, e⟩ := sp_bits (l := [1, 2, 4, 8, 16, 32, 64]) (by decide +kernel) a; ⟨β, fun i => (u i).pow _, e⟩

theorem eqT_ne : ∀ (r : List Q) i, eqT r i ≠ 0 → i < 2 ^ r.length ∧ ∀ j (b : Bool), r[j]? = some (if b then 1 else 0) → i.testBit j = b
  | [], i, h => ⟨by simpa [eqT] using h, by simp⟩
  | x :: r, i, h => by
    obtain ⟨u, v⟩ := eqT_ne r (i / 2) (right_ne_zero_of_mul h)
    refine ⟨by rw [List.length_cons, pow_succ]; omega, fun j b e => ?_⟩
    rcases j with _ | j; swap; exact Nat.testBit_succ .. ▸ v j b e
    have := left_ne_zero_of_mul h; cases e
    rcases Nat.mod_two_eq_zero_or_one i with y | y <;> cases b <;> simp_all

/-- Samples on disjoint subcubes, and the point 0. -/
theorem tsZero {L : Lu} {η : ℕ → List Q} {X} (k : 0 < L.k ∧ L.k ≤ 2 ^ L.nv) (n : L.np < 16) (x : ∀ y ∈ X, y = 0)
    (h : ∀ q < L.np, ∃ r, (η q).drop 8 = θ :: θ ^ 2 :: r ∧ (∀ j < 4, r[j]? = some (if (q + 1).testBit j then 1 else 0)) ∧ ∀ j < r.length, 8 ≤ j → r[j]? = some 0) :
    TsZero L η X := fun a b u => by
  choose β v e using fun q => sp_sub (((η q).drop 8).drop 2) (b q)
  refine ⟨fun i => if i = 0 then a 0 else if i < 1024 then β (i / 4 % 16 - 1) i else 0, fun c => ⟨by dsimp only; split_ifs; exacts [u _, v .., fq_zero], fun l => (if_neg (by omega)).trans (if_neg (by omega))⟩, fun y m => ?_, fun q l => ?_⟩
  · rw [x y m, enc, Code.enc, sum_eq_single_of_mem 0 (mem_range.2 (by exact k.1)) fun i m n => ?_]; simp [rs]
    obtain ⟨j, t⟩ := Nat.exists_testBit_of_ne_zero n
    have : j < L.nv := (Nat.pow_lt_pow_iff_right one_lt_two).1 ((Nat.ge_two_pow_of_testBit t).trans_lt ((mem_range.1 m).trans_le k.2))
    refine mul_eq_zero_of_right _ ?_
    simp only [rs]; rw [if_pos (by positivity)]; exact prod_eq_zero (mem_range.2 this) (by simp [t, om])
  obtain ⟨r, p, s, t⟩ := h q l
  have e := e q; rw [p] at e; rw [prw, p, mle_eq, TowerProofs.ip, ← e]
  refine sum_congr rfl fun i _ => ?_
  by_cases z : eqT (θ :: θ ^ 2 :: r) i = 0; exact (mul_eq_zero_of_left z _).trans (mul_eq_zero_of_left z _).symm
  obtain ⟨f, g⟩ := eqT_ne _ _ z
  have lab : i / 2 ^ 2 % 2 ^ 4 = q + 1 := Nat.eq_of_testBit_eq fun j => by
    rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    by_cases c : j < 4; simpa [c] using g (j + 2) _ (s j c)
    simp [c, Nat.testBit_lt_two_pow (show q + 1 < 2 ^ j from (show _ < 2 ^ 4 by omega).trans_le (Nat.pow_le_pow_right two_pos (by omega)))]
  have lt : i < 2 ^ 10 := Nat.lt_pow_two_of_testBit _ fun j c => by
    by_cases w : j - 2 < r.length
    · obtain ⟨j, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩; exact g _ false (t j w (by omega))
    exact Nat.testBit_lt_two_pow (f.trans_le (Nat.pow_le_pow_right two_pos (by simp; omega)))
  rw [if_neg (by omega), if_pos (by omega), show i / 4 % 16 - 1 = q by omega]; rfl

/-- The same with any one further point: place 1 is seen by no sample and not by the point 0. -/
theorem tsPoints {L : Lu} {η : ℕ → List Q} {X} (k : 1 < L.k ∧ L.k ≤ 2 ^ L.nv) (N : L.N < 2 ^ 32) (n : L.np < 16) (x : ∀ y ∈ X, y = 0)
    (h : ∀ q < L.np, ∃ r, (η q).drop 8 = θ :: θ ^ 2 :: r ∧ (∀ j < 4, r[j]? = some (if (q + 1).testBit j then 1 else 0)) ∧ ∀ j < r.length, 8 ≤ j → r[j]? = some 0) :
    Vs.TsPoints L η X := fun y l a b u => by
  by_cases z : y = 0; exact tsZero ⟨by omega, k.2⟩ n (List.forall_mem_cons.2 ⟨z, x⟩) h a b u
  obtain ⟨g, f, e, s⟩ := tsZero ⟨by omega, k.2⟩ n x h a b u
  have nv : 0 < L.nv := Nat.pos_of_ne_zero fun w => by rw [w] at k; omega
  have g1 : ∀ y < 2 ^ 32, (rs cbQ (L.N + 1) L.k L.nv).gen y 1 = om cbQ y := fun y l => by
    simp only [rs]; rw [if_pos l, prod_eq_single_of_mem 0 (mem_range.2 nv) fun b _ w => if_neg (by simp [Nat.testBit_one_eq_true_iff_self_eq_zero, w])]; simp
  have o0 : om cbQ 0 = 0 := by simp [om]
  have oy : om cbQ y ≠ 0 := fun w => z (om_inj cantorQ 32 le_rfl _ (by omega) _ (by positivity) (w.trans o0.symm))
  generalize hc : (a y - enc L y g) / om cbQ y = c
  have en : ∀ y < 2 ^ 32, enc L y (fun i => g i + if i = 1 then c else 0) = enc L y g + c * om cbQ y := fun y l => by
    simp only [enc, Code.enc, add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq', mem_range, g1 y l]; exact congrArg _ (if_pos k.1)
  have fc : Fq c := by
    simp only [← hc, Fq, div_pow, sub_pow_char_pow, enc, Code.enc, fr_sum, mul_pow, rs_fix cantorQ, om_fix cantorQ (show y < 2 ^ 32 by omega), show ∀ i, _ = g i from fun i => (f i).1, show _ = a y from u y]
  refine ⟨fun i => g i + if i = 1 then c else 0, fun i => ⟨fq_add (f i).1 (by split; exacts [fc, fq_zero]), fun w => by dsimp only; rw [(f i).2 w, if_neg (by omega), add_zero]⟩,
    List.forall_mem_cons.2 ⟨by rw [en y (by omega), ← hc, div_mul_cancel₀ _ oy, add_sub_cancel], fun w m => by rw [en w (by rw [x w m]; positivity), e w m, x w m, o0, mul_zero, add_zero]⟩, fun q w => ?_⟩
  obtain ⟨r, p, t, -⟩ := h q w
  have : eqT ((η q).drop 8) 1 = 0 := by_contra fun v => by
    obtain ⟨j, c⟩ := Nat.exists_testBit_of_ne_zero (Nat.succ_ne_zero q)
    have : j < 4 := (Nat.pow_lt_pow_iff_right one_lt_two).1 ((Nat.ge_two_pow_of_testBit c).trans_lt (by omega))
    have := (eqT_ne _ _ v).2 (j + 2) _ (by rw [p]; exact t j this); rw [show (q + 1).testBit j = true from c] at this
    simp [Nat.testBit_one_eq_true_iff_self_eq_zero] at this
  rw [← s q w]; simp only [prw, mle_eq, TowerProofs.ip, mul_add, sum_add_distrib, mul_ite, mul_zero, sum_ite_eq', this, zero_mul, ite_self, add_zero]
end MaskedSeal
