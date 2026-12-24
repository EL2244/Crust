import Refine.GraupelFhe.Proof.Kernel
import Refine.GraupelFhe.Proof.Roots
/-! # The constructors form the tables -/
noncomputable section
namespace Refine.GraupelFhe
open Aeneas Aeneas.Std Aeneas.Std.WP Finset Graupel graupel_fhe Rust Result ControlFlow

/-! ## Facts on the eight primes -/
/-- None of the f numbers from m on divides p. -/
def noDivisor (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | f + 1, m => p % m != 0 && noDivisor p f (m + 1)
theorem noDivisor_spec (p f m k : ℕ) (h : noDivisor p f m = true) (hk : k < f) : p % (m + k) ≠ 0 := by
  induction f generalizing m k with
  | zero => omega
  | succ f ih =>
    simp only [noDivisor, Bool.and_eq_true, bne_iff_ne] at h
    rcases k with _ | k
    · exact h.1
    · rw [show m + (k + 1) = m + 1 + k by omega]; exact ih _ _ h.2 (by omega)
theorem no_divisor : ∀ i < 8, ∀ a < 175, noDivisor (prime i) 175 (175 * a + 2) = true := by decide +kernel
theorem prime_range : ∀ i < 8, 100 < prime i ∧ prime i < 30600 * 30600 := by decide +kernel
theorem prime_prime : ∀ i < 8, (prime i).Prime := fun i hi => by
  have h := prime_range i hi
  refine Nat.prime_def_le_sqrt.2 ⟨by omega, fun m h2 hm hd => ?_⟩
  have : m < 30600 := lt_of_le_of_lt hm (Nat.sqrt_lt.2 h.2)
  have e := Nat.div_add_mod (m - 2) 175
  refine noDivisor_spec _ _ _ ((m - 2) % 175) (no_divisor i hi ((m - 2) / 175) (by omega)) (by omega) ?_
  rw [show 175 * ((m - 2) / 175) + 2 + (m - 2) % 175 = m by omega]
  exact Nat.mod_eq_zero_of_dvd hd
/-- Powers modulo p by squaring, which the kernel of Lean runs on small numbers. -/
def powMod (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % p
  | f + 1, a, e => if e % 2 = 1 then a * powMod p f (a * a % p) (e / 2) % p else powMod p f (a * a % p) (e / 2)
theorem powMod_eq (p f a e : ℕ) (h : e < 2 ^ f) : powMod p f a e = a ^ e % p := by
  induction f generalizing a e with
  | zero => obtain rfl : e = 0 := by simpa using h
            simp [powMod]
  | succ f ih =>
    have e2 : (a * a % p) ^ (e / 2) % p = a ^ (2 * (e / 2)) % p := by rw [← Nat.pow_mod, pow_mul, sq]
    rw [powMod, ih _ _ (by rw [pow_succ] at h; omega), e2]
    split_ifs with c
    · rw [Nat.mul_mod_mod, ← pow_succ', show 2 * (e / 2) + 1 = e by omega]
    · rw [show 2 * (e / 2) = e by omega]
def FastPrim (odd : List ℕ) (m p w : ℕ) : Bool := powMod p 32 w (m / 2) != 1 && odd.all fun r => powMod p 32 w (m / r) != 1
theorem fastPrim_eq (odd : List ℕ) {m : ℕ} (h : m < 2 ^ 32) (p w : ℕ) : FastPrim odd m p w = Prim odd m p w := by
  simp only [FastPrim, Prim, powMod_eq _ _ _ _ (lt_of_le_of_lt (Nat.div_le_self _ _) h)]
/-- The first generator that gives a root of the order 512 times the odd primes. -/
def first (os : List ℕ) (i : ℕ) : ℕ :=
  if os = [5, 7, 11] then [3, 6, 3, 3, 3, 12, 6, 13].getD i 3 else if os = [7, 11] then [3, 6, 3, 3, 3, 6, 6, 13].getD i 3
  else if i = 7 then 13 else 3
def firstRoot (os : List ℕ) (i : ℕ) : ℕ := first os i ^ ((prime i - 1) / (512 * os.prod)) % prime i
def shapes : List (List ℕ) := [[5, 7, 11], [7, 11], []]
theorem shape_facts : ∀ os ∈ shapes, os.length ≤ 3 ∧ (∀ r ∈ os, 1 < r ∧ r ≤ 11) ∧ 0 < os.prod ∧ 512 * os.prod < 2 ^ 32 := by decide
theorem fast_facts : ∀ os ∈ shapes, ∀ i < 8, prime i % (512 * os.prod) = 1 ∧ 2 ≤ first os i ∧ first os i < 100 ∧
    FastPrim os (512 * os.prod) (prime i) (powMod (prime i) 32 (first os i) ((prime i - 1) / (512 * os.prod))) = true ∧
    ∀ k < first os i, 2 ≤ k →
      FastPrim os (512 * os.prod) (prime i) (powMod (prime i) 32 k ((prime i - 1) / (512 * os.prod))) = false := by
  decide +kernel
theorem exponent_small {i : ℕ} (hi : i < 8) (m : ℕ) : (prime i - 1) / m < 2 ^ 32 := by
  have := prime_range i hi
  have := Nat.div_le_self (prime i - 1) m
  omega
theorem first_facts : ∀ os ∈ shapes, ∀ i < 8, prime i % (512 * os.prod) = 1 ∧ 2 ≤ first os i ∧ first os i < 100 ∧
    Prim os (512 * os.prod) (prime i) (firstRoot os i) = true ∧
    ∀ k < first os i, 2 ≤ k → Prim os (512 * os.prod) (prime i) (k ^ ((prime i - 1) / (512 * os.prod)) % prime i) = false := by
  intro os ho i hi
  have h := fast_facts os ho i hi
  simp only [fastPrim_eq os (shape_facts os ho).2.2.2, powMod_eq _ _ _ _ (exponent_small hi _)] at h
  exact h
theorem root_eq : ∀ i < 8, root i = (firstRoot [5, 7, 11] i : ZMod (prime i)) := fun i hi => by
  have : ∀ i < 8, [184499015, 174522193, 105501982, 209408377, 623238, 196739033, 875733080, 623396308].getD i 1 =
    powMod (prime i) 32 (first [5, 7, 11] i) ((prime i - 1) / (512 * [5, 7, 11].prod)) := by decide +kernel
  rw [root, this i hi, powMod_eq _ _ _ _ (exponent_small hi _), firstRoot]

/-- A value that passes the test of primitive has the full order. -/
theorem firstRoot_primitive {os : List ℕ} (ho : os ∈ shapes) {i : ℕ} (hi : i < 8) :
    IsPrimitiveRoot (firstRoot os i : ZMod (prime i)) (512 * os.prod) := by
  have hp := prime_range i hi
  have : Fact (prime i).Prime := ⟨prime_prime i hi⟩
  obtain ⟨h1, h2, h3, h4, -⟩ := first_facts os ho i hi
  have hm : 0 < 512 * os.prod := by simp only [shapes, List.mem_cons, List.not_mem_nil, or_false] at ho; rcases ho with rfl | rfl | rfl <;> simp
  have ne (e : ℕ) (h : firstRoot os i ^ e % prime i ≠ 1) : (firstRoot os i : ZMod (prime i)) ^ e ≠ 1 := fun c =>
    h (by rw [val_pow, c, ZMod.val_one])
  have one : (firstRoot os i : ZMod (prime i)) ^ (512 * os.prod) = 1 := by
    have g0 : (first os i : ZMod (prime i)) ≠ 0 := fun h => by
      have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).1 h); omega
    have : 512 * os.prod ∣ prime i - 1 := by
      have := Nat.div_add_mod (prime i) (512 * os.prod)
      exact ⟨prime i / (512 * os.prod), by omega⟩
    rw [firstRoot, ZMod.natCast_mod, Nat.cast_pow, ← pow_mul, Nat.div_mul_cancel this, ZMod.pow_card_sub_one_eq_one g0]
  simp only [Prim, Bool.and_eq_true, bne_iff_ne, List.all_eq_true] at h4
  rw [← orderOf_eq_of_pow_and_pow_div_prime hm one fun q hq hd => ?_]
  · exact IsPrimitiveRoot.orderOf _
  · rcases (Nat.Prime.dvd_mul hq).1 hd with h | h
    · obtain rfl : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (hq.dvd_of_dvd_pow (show q ∣ 2 ^ 9 from h))
      exact ne _ h4.1
    · obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).1 h
      have : r.Prime := by
        simp only [shapes, List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr <;>
          rcases hr with rfl | rfl | rfl <;> norm_num
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hq this).1 hqr
      exact ne _ (h4.2 _ hr)

/-- The root of the common order has the order 197,120. -/
theorem root_primitive : ∀ i < 8, IsPrimitiveRoot (root i) 197120 := fun i hi =>
  root_eq i hi ▸ firstRoot_primitive (os := [5, 7, 11]) (by simp [shapes]) hi

theorem Tables.first_spec {os : List ℕ} (ho : os ∈ shapes) (i : ℕ) (hi : i < 8) (q : U64) (hq : q.val = prime i) (odd : Slice Usize)
    (e : odd.val.map (·.val) = os) :
    kernel.Tables.new odd q ⦃ t => IsTables t os (512 * os.prod) (firstRoot os i : ZMod (prime i)) ⦄ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := first_facts os ho i hi
  have hp := prime_range i hi
  have hs := shape_facts os ho
  have := Tables.new_spec odd q os (512 * os.prod) (first os i) e hs.1 hs.2.1 rfl (hq ▸ prime_prime i hi) (by omega) (by omega)
    (hq ▸ h1) h2 h3 (hq ▸ h4) (hq ▸ h5)
  rw [firstRoot, ZMod.natCast_mod, Nat.cast_pow]
  generalize prime i = p at hq ⊢
  subst hq
  exact this

/-- The tables of the main ring's roots, which the weights of the read-outs take. -/
theorem Tables.main_spec (i : ℕ) (hi : i < 8) (q : U64) (hq : q.val = prime i) (odd : Slice Usize)
    (ho : odd.val.map (·.val) = [5, 7, 11]) : kernel.Tables.new odd q ⦃ t => IsTables t [5, 7, 11] 197120 (root i) ⦄ :=
  root_eq i hi ▸ Tables.first_spec (os := [5, 7, 11]) (by simp [shapes]) i hi q hq odd ho

/-! ## The kernel -/
theorem deref_val {T : Type} (v : alloc.vec.Vec T) : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]

theorem factors_spec (w : Slice U64) (q : U64) (hq : q.val < 2 ^ 32) (hw : ∀ i < w.val.length, w.val[i]!.val < q.val) :
    kernel.portable.factors w q ⦃ r => r.val.length = w.val.length ∧ ∀ i < w.val.length,
      r.val[i]!.1.val = w.val[i]!.val ∧ r.val[i]!.2.val = w.val[i]!.val * 2 ^ 32 / q.val ⦄ := by
  unfold kernel.portable.factors kernel.portable.factors_loop
  refine spec_mono (push_loop _ (fun i (x : U32 × U32) => x.1.val = w.val[i]!.val ∧ x.2.val = w.val[i]!.val * 2 ^ 32 / q.val) _ _ rfl
    (fun k it it' v hk e hv => ?_) (fun it it' v e => by simp [kernel.portable.factors_loop.body, e])) fun r h => by simpa using h
  have hk' : k.val < w.val.length := by simpa using hk
  simp only [kernel.portable.factors_loop.body, e, bind_tc_ok]
  step as ⟨x, hx⟩
  have ex : x = w.val[k.val]! := by simp [hx, hk']
  have := hw _ hk'
  rw [← ex] at this ⊢
  step as ⟨y, h1, h2⟩
  step as ⟨v', hv'⟩
  exact ⟨y, v', h1, h2, rfl, hv'⟩

theorem lifted_matrices_spec (w : Slice (alloc.vec.Vec U64)) (q : U64) (h0 : 0 < q.val) (hq : q.val < 2 ^ 32) :
    kernel.portable.lifted_matrices w q ⦃ r => r.val.length = w.val.length ∧ ∀ f < w.val.length,
      r.val[f]!.val.length = w.val[f]!.val.length ∧
      ∀ j < w.val[f]!.val.length, r.val[f]!.val[j]!.val = w.val[f]!.val[j]!.val * 2 ^ 32 % q.val ⦄ := by
  unfold kernel.portable.lifted_matrices kernel.portable.lifted_matrices_loop
  refine spec_mono (push_loop _ (fun f (x : alloc.vec.Vec U32) => x.val.length = w.val[f]!.val.length ∧
      ∀ j < w.val[f]!.val.length, x.val[j]!.val = w.val[f]!.val[j]!.val * 2 ^ 32 % q.val) _ _ rfl
    (fun k it it' v hk e hv => ?_) (fun it it' v e => by simp [kernel.portable.lifted_matrices_loop.body, e])) fun r h => by simpa using h
  have hk' : k.val < w.val.length := by simpa using hk
  simp only [kernel.portable.lifted_matrices_loop.body, e, bind_tc_ok]
  step as ⟨x, hx⟩
  have ex : x = w.val[k.val]! := by simp [hx, hk']
  rw [← ex]
  step as ⟨y, h1, h2⟩
  rw [deref_val] at h1 h2
  step as ⟨v', hv'⟩
  exact ⟨y, v', h1, h2, rfl, hv'⟩

theorem axis_of {p d : ℕ} [NeZero p] {v : List U64} {x : List U32} {M : ℕ → ℕ → ZMod p} (h1 : v.length = d * d)
    (h2 : ∀ k < d * d, v[k]!.val = (M (k / d) (k % d)).val) (h3 : x.length = v.length)
    (h4 : ∀ j < v.length, x[j]!.val = v[j]!.val * 2 ^ 32 % p) : IsAxis x d M := by
  refine ⟨h3.trans h1, fun j hj k hk => ?_⟩
  have : j * d + k < d * d := by nlinarith
  rw [h4 _ (by omega), h2 _ this, ← ZMod.val_natCast, Nat.cast_mul, ZMod.natCast_zmod_val, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega),
    Nat.add_mul_mod_self_right, Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk, Nat.zero_add, mul_comm]
  norm_num

theorem Portable.new_spec {os : List ℕ} (ho : os ∈ shapes) (i : ℕ) (hi : i < 8) (q : U64) (hq : q.val = prime i) (odd : Slice Usize)
    (e : odd.val.map (·.val) = os) : kernel.portable.Portable.new odd q ⦃ K =>
      IsKernel K ((firstRoot os i : ZMod (prime i)) ^ os.prod) (os.map fun r => (r, (firstRoot os i : ZMod (prime i)) ^ (512 * os.prod / r))) ⦄ := by
  have hp := prime_range i hi
  have pp := prime_prime i hi
  have : Fact (prime i).Prime := ⟨pp⟩
  have hw := firstRoot_primitive ho hi
  have hodd : prime i % 2 = 1 := pp.eq_two_or_odd.resolve_left (by omega)
  have hm : 0 < os.prod := (shape_facts os ho).2.2.1
  have hψ : IsPrimitiveRoot ((firstRoot os i : ZMod (prime i)) ^ os.prod) 512 := hw.pow (by omega) (mul_comm _ _)
  unfold kernel.portable.Portable.new
  step with Tables.first_spec ho i hi q hq odd e as ⟨t, ht⟩
  have em : 512 * os.prod / 512 = os.prod := Nat.mul_div_cancel_left _ (by norm_num)
  obtain ⟨-, -, ⟨t1, t2⟩, ⟨t3, t4⟩, ⟨t5, t6⟩, ⟨t7, t8⟩, t9⟩ := ht
  rw [em] at t2 t4
  obtain ⟨⟨s⟩, es, rfl⟩ := spec_imp_exists (alloc.slice.Slice.to_vec_spec core.clone.CloneUsize odd fun _ _ => rfl)
  rw [es, bind_tc_ok]
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  have ea : a.val = prime i := by rw [ha, UScalar.cast_val_eq, hq]; exact Nat.mod_eq_of_lt (by simp; omega)
  have eb : b.val = prime i := by rw [hb, ← ha, ea]
  step as ⟨inv, hinv⟩
  step as ⟨c3, hc3⟩
  step as ⟨c4, hc4⟩
  step as ⟨c5, hc5⟩
  have e5 : c5.val = 2 ^ 32 % prime i := by
    have := Nat.mod_lt (2 ^ 32) (show 0 < prime i by omega)
    have e3 : c3.val = 2 ^ 32 := by rw [hc3]; simp [U64.size, U64.numBits]
    rw [hc5, UScalar.cast_val_eq, hc4, e3, hq]; exact Nat.mod_eq_of_lt (this.trans (by simp; omega))
  step with factors_spec (alloc.vec.Vec.deref t.twiddles) q (by omega) (fun j hj => by
    rw [deref_val] at hj ⊢
    have hj' : j < 256 := t1 ▸ hj
    exact hq ▸ (t2 j hj').trans_lt (ZMod.val_lt _)) as ⟨f1, f2, f3⟩
  step with factors_spec (alloc.vec.Vec.deref t.inverse_twiddles) q (by omega) (fun j hj => by
    rw [deref_val] at hj ⊢
    have hj' : j < 256 := t3 ▸ hj
    exact hq ▸ (t4 j hj').trans_lt (ZMod.val_lt _)) as ⟨g1, g2, g3⟩
  step with lifted_matrices_spec (alloc.vec.Vec.deref t.forward) q (by omega) (by omega) as ⟨m1, m2, m3⟩
  step with lifted_matrices_spec (alloc.vec.Vec.deref t.inverse) q (by omega) (by omega) as ⟨n1, n2, n3⟩
  rw [deref_val] at f2 f3 g2 g3 m2 m3 n2 n3
  refine ⟨⟨pp, by omega, by omega, ea, eb ▸ hinv, e5⟩, (hψ.pow (by norm_num) (show 512 = 256 * 2 by norm_num)).eq_neg_one_of_two_right,
    ?_, ⟨f2.trans t1, fun j hj => ?_⟩, ⟨g2.trans t3, fun j hj => ?_⟩, by simpa [Function.comp_def] using e, fun x hx => ?_,
    ⟨by simp [m2, t5], fun f hf => ?_⟩, ⟨by simp [n2, t7], fun f hf => ?_⟩⟩
  · simp only [t9, ZMod.natCast_zmod_val]
    refine inv_mul_cancel₀ fun h => ?_
    have : prime i ∣ 2 ^ 8 := (ZMod.natCast_eq_zero_iff 256 _).1 (by exact_mod_cast h)
    have := Nat.le_of_dvd (by norm_num) (pp.dvd_of_dvd_pow this)
    omega
  · obtain ⟨h1, h2⟩ := f3 j (t1 ▸ hj)
    exact ⟨h1.trans (t2 j hj), h2.trans (by rw [hq]; exact congrArg (· * 2 ^ 32 / prime i) (t2 j hj))⟩
  · obtain ⟨h1, h2⟩ := g3 j (t3 ▸ hj)
    exact ⟨h1.trans (t4 j hj), h2.trans (by rw [hq]; exact congrArg (· * 2 ^ 32 / prime i) (t4 j hj))⟩
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
    exact hw.pow (by omega) (Nat.div_mul_cancel (Dvd.dvd.mul_left (List.dvd_prod hr) _)).symm
  · have hf' : f < os.length := by simpa using hf
    obtain ⟨h1, h2⟩ := t6 f hf'
    obtain ⟨h3, h4⟩ := m3 f (t5 ▸ hf')
    have := axis_of h1 h2 h3 (hq ▸ h4)
    simpa [hf'] using this
  · have hf' : f < os.length := by simpa using hf
    obtain ⟨h1, h2⟩ := t8 f hf'
    obtain ⟨h3, h4⟩ := n3 f (t7 ▸ hf')
    have := axis_of h1 h2 h3 (hq ▸ h4)
    simpa [hf'] using this

end Refine.GraupelFhe
