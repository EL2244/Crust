import Refine.MoulinUnaided.Statement.Engine
import Refine.MoulinUnaided.Proof.Ring.Residues
import Refine.MoulinUnaided.Proof.Bytes
import Moulin.Proof.Engine.FactsMaps
import Moulin.Proof.Engine.FactsCell
/-! # Lists of coefficients and elements of O -/
noncomputable section
namespace Refine.MoulinUnaided.Engine
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust moulin_unaided moulin_mpc Finset Common
open _root_.Moulin.Engine Refine.MoulinUnaided.Ring
open Refine.MoulinUnaided.Wire (Calls Stream purpose ascii Landed LandedIs Fits fieldOf formOf EngineStep Holding Ends check)
open _root_.Moulin (Fp)
open moulin_mpc.ring.prime (Modulus)
variable {G : Setup}

/-- The words l hold n elements v of ℤ[Z^d], with coefficients of size at most b. -/
structure Short (l : List I64) (d n : ℕ) (v : ℕ → O) (b : ℕ) : Prop where
  (ints : Ints l (16384 / d * n) (coefs d v)) (inside : ∀ k < n, In d (v k)) (small : ∀ k < n, size (v k) ≤ b)
/-- r holds n elements v of ℤ[Z^d] modulo m. -/
structure Holds (r : ring.residues.Residues) (m : Modulus) (d n : ℕ) (v : ℕ → O) : Prop where
  (res : Residues r m (16384 / d * n) (coefs d v)) (inside : ∀ k < n, In d (v k))
/-- The strides of the ring and its two subrings. -/
def Stride (d : ℕ) : Prop := d = 1 ∨ d = 16 ∨ d = 128
variable {d n : ℕ} (hd : Stride d)
theorem Stride.dvd (h : Stride d) : d ∣ 16384 := by rcases h with rfl | rfl | rfl <;> decide
theorem Stride.split (h : Stride d) : 0 < d ∧ 0 < 16384 / d ∧ d * (16384 / d) = 16384 := by rcases h with rfl | rfl | rfl <;> decide
theorem value_eq : value .Q1 = Q ∧ value .Q2 = QK ∧ value .Q3 = Q0 ∧ value .Rest = π1 * π2 * π3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel
theorem mod_eq (c : Fin 36) : (Relation.cl (G := G) c).mod = value (modOf c) := by
  obtain ⟨a, b, c', -⟩ := value_eq
  unfold Relation.mod modOf; split_ifs <;> simp only [*, if_true, if_false]
theorem coefs_one (x : O) {i : ℕ} (h : i < 16384) : coefs 1 (fun _ => x) i = co x i := by simp [coefs, Nat.mod_eq_of_lt h]
include hd in theorem in_elem (x : ℕ → ℤ) (k : ℕ) : In d (elem d x k) := In_poly hd.dvd _
include hd in theorem coefs_elem (x : ℕ → ℤ) (i : ℕ) : coefs d (elem d x) i = x i := by
  have := hd.split
  unfold coefs elem
  rw [co_poly, Nat.mul_div_cancel_left _ this.1, if_pos ⟨dvd_mul_right _ _, Nat.mod_lt _ this.2.1⟩, Nat.div_add_mod]
include hd in theorem elem_coefs {v : ℕ → O} {k : ℕ} (h : In d (v k)) : elem d (coefs d v) k = v k := by
  have := hd.split
  rw [← h]; unfold elem strand
  refine Moulin.Engine.poly_congr d fun i hi => ?_
  unfold coefs
  rw [Nat.mul_add_div this.2.1, Nat.div_eq_of_lt hi, Nat.mul_add_mod, Nat.mod_eq_of_lt hi, add_zero, add_zero]
include hd in theorem co_mul {x y : O} (hx : In d x) (hy : In d y) {k : ℕ} (hk : k < 16384 / d) :
    co (x * y) (d * k) = nega (16384 / d) (fun i => co x (d * i)) (fun i => co y (d * i)) k := by
  have := hd.split
  have lt : d * k < 16384 := by rw [← this.2.2]; exact Nat.mul_lt_mul_of_pos_left hk this.1
  conv_lhs => rw [← hx]
  unfold strand poly nega
  rw [sum_mul, co_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_range.1 hi
  have le : d * i ≤ 16384 := by rw [← this.2.2]; exact Nat.mul_le_mul_left _ hi.le
  rw [smul_mul_assoc, co_smul, co_Z_pow_mul le y lt]
  simp only [Nat.mul_le_mul_left_iff this.1, add_zero]
  split
  · rw [Nat.mul_sub]
  · rw [Nat.mul_sub, mul_add, this.2.2, add_comm 16384, mul_neg]
include hd in theorem matVec_coefs {cols rows : ℕ} {A v : ℕ → O} (hA : ∀ k < rows * cols, In d (A k)) (hv : ∀ k < cols, In d (v k))
    {i : ℕ} (hi : i < 16384 / d * rows) : matVec (16384 / d) cols (coefs d A) (coefs d v) i =
      coefs d (fun r => ∑ e ∈ range cols, A (cols * r + e) * v e) i := by
  have := hd.split
  have r : i / (16384 / d) < rows := Nat.div_lt_of_lt_mul hi
  have at' (u : ℕ → O) (a : ℕ) {t : ℕ} (ht : t < 16384 / d) : coefs d u (16384 / d * a + t) = co (u a) (d * t) := by
    unfold coefs; rw [Nat.mul_add_div this.2.1, Nat.div_eq_of_lt ht, Nat.mul_add_mod, Nat.mod_eq_of_lt ht, add_zero]
  unfold matVec
  conv_rhs => unfold coefs
  rw [co_sum]
  refine sum_congr rfl fun e he => ?_
  have he := mem_range.1 he
  rw [co_mul hd (hA _ (by nlinarith)) (hv e he) (Nat.mod_lt _ this.2.1)]
  exact nega_congr (fun t ht => at' _ _ ht) (fun t ht => at' _ _ ht) (Nat.mod_lt _ this.2.1)
theorem Holds.congr {r m v w} (h : Holds r m d n v) (hw : ∀ k < n, In d (w k))
    (e : ∀ k < n, ∀ i < 16384, co (v k) i ≡ co (w k) i [ZMOD value m]) : Holds r m d n w := by
  refine ⟨h.res.congr fun i hi => e _ (Nat.div_lt_of_lt_mul hi) _ ?_, hw⟩
  have : 0 < 16384 / d := Nat.pos_of_ne_zero fun z => by simp [z] at hi
  exact (Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ this) (Nat.pos_of_ne_zero fun z => by simp [z] at this)).trans_le
    (Nat.mul_div_le _ _)
theorem holds_one {r m x} : Holds r m 1 1 (fun _ => x) ↔ Residues r m 16384 (co x) := ⟨fun h => h.res.congr fun i hi => by rw [coefs_one x hi],
    fun h => ⟨Residues.congr (n := 16384) h fun i hi => by rw [coefs_one x hi], fun _ _ => In_all _⟩⟩
theorem joined_spec (m : Modulus) {r : ℕ → ℤ} (h : ∀ g < count m, 0 ≤ r (first m + g) ∧ r (first m + g) < prime (first m + g)) :
    (0 ≤ joined m r ∧ joined m r < value m) ∧ ∀ g < count m, joined m r % prime (first m + g) = r (first m + g) := by
  have le := end_le m
  let c := Nat.chineseRemainderOfFinset (fun g => (r (first m + g)).toNat) (fun g => prime (first m + g)) (range (count m))
    (fun g _ => by have := @prime_range (first m + g); omega) fun a ha b hb ne => by
      have := mem_range.1 (mem_coe.1 ha); have := mem_range.1 (mem_coe.1 hb)
      exact prime_coprime (by omega) (by omega) (by simpa using ne)
  have pos : (0 : ℤ) < value m := by
    exact_mod_cast prod_pos fun g _ => by have := @prime_range (first m + g); omega
  have := epsilon_spec (p := fun x : ℤ => 0 ≤ x ∧ x < value m ∧ ∀ g < count m, x % prime (first m + g) = r (first m + g))
    ⟨(c.1 : ℤ) % value m, Int.emod_nonneg _ pos.ne', Int.emod_lt_of_pos _ pos, fun g hg => by
      have e : ((c.1 : ℤ)) % prime (first m + g) = (r (first m + g)).toNat % prime (first m + g) := by
        exact_mod_cast c.2 g (mem_range.2 hg)
      rw [Int.emod_emod_of_dvd _ (value_dvd hg), e, Int.toNat_of_nonneg (h g hg).1, Int.emod_eq_of_lt (h g hg).1 (h g hg).2]⟩
  exact ⟨⟨this.1, this.2.1⟩, this.2.2⟩
theorem flatten_cut : ∀ (ns : List ℕ) (y : Bytes), y.length = ns.sum → (Wire.cut ns y).flatten = y
  | [], y, h => by simpa [Wire.cut] using h
  | a :: ns, y, h => by
    rw [Wire.cut, List.flatten_cons, flatten_cut ns _ (by simp at h ⊢; omega), List.take_append_drop]
theorem residueBytes_congr {m n x y} (h : ∀ i < n, x i ≡ y i [ZMOD value m]) : residueBytes m n x = residueBytes m n y := by
  unfold residueBytes packed
  refine List.flatMap_congr fun g hg => ?_
  congr 2; funext i
  exact congrArg Int.toNat ((h i i.2).of_dvd (value_dvd (List.mem_range.1 hg)))
theorem value_pos (m : Modulus) : (0 : ℤ) < value m := by
  exact_mod_cast prod_pos fun g _ => by have := @prime_range (first m + g); omega
theorem residuesIn_of {m n y} (h : ∃ x, y = residueBytes m n x) :
    y = residueBytes m n (residuesIn m n y) ∧ ∀ i, 0 ≤ residuesIn m n y i ∧ residuesIn m n y i < value m :=
  let ⟨x, e⟩ := h
  epsilon_spec (p := fun x => y = residueBytes m n x ∧ ∀ i, 0 ≤ x i ∧ x i < value m) ⟨fun i => x i % value m,
    e.trans (residueBytes_congr fun _ _ => (Int.mod_modEq _ _).symm),
    fun _ => ⟨Int.emod_nonneg _ (value_pos m).ne', Int.emod_lt_of_pos _ (value_pos m)⟩⟩
/-- Bytes that pass the check of form hold residues. -/
theorem residuesIn_spec {m n y} (h : Fits (forms m n) y) : y = residueBytes m n (residuesIn m n y) := by
  refine (residuesIn_of ?_).1
  obtain ⟨h1, h2⟩ := h
  have flat := flatten_cut _ y h1
  generalize Wire.cut _ y = ps at h2 flat
  have len : ps.length = count m := by simpa [forms] using h2.length_eq.symm
  have hold (g) (hg : g < count m) : Wire.Form.Holds ⟨n, Nat.size (prime (first m + g)), prime (first m + g)⟩ (ps.getD g []) := by
    have := List.forall₂_iff_get.1 h2 |>.2 g (by simpa [forms]) (by omega)
    simpa [forms, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show g < ps.length by omega)] using this
  let r (i g : ℕ) : ℤ := (Wire.unpack (Nat.size (prime g)) n (ps.getD (g - first m) [])).getD i 0
  refine ⟨fun i => joined m (r i), ?_⟩
  rw [← flat, residueBytes, List.flatMap_def]; congr 1
  refine List.ext_getElem (by simp [len]) fun g h1 h2 => ?_
  have hg : g < count m := by omega
  have e : ps[g] = ps.getD g [] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
  rw [List.getElem_map, List.getElem_range, e, (hold g hg).1, packed]; congr 1
  refine List.ext_getElem (by simp [Wire.Form.read, Wire.unpack]) fun i h3 h4 => ?_
  have hi : i < n := by simpa using h4
  have val (g) : r i (first m + g) = (Wire.unpack (Nat.size (prime (first m + g))) n (ps.getD g []))[i]'(by simpa [Wire.unpack]) := by
    simp only [r, Nat.add_sub_cancel_left]; rw [List.getD_eq_getElem]
  have := (joined_spec m (r := r i) fun g hg => by
    rw [val]; refine ⟨by omega, ?_⟩
    have := ((hold g hg).2 _ (List.getElem_mem (l := Wire.unpack _ n (ps.getD g [])) (n := i) (by simpa [Wire.unpack]))).resolve_left
      (by have := @prime_range (first m + g); dsimp only; omega)
    exact_mod_cast this).2 g hg
  rw [List.getElem_ofFn, this, val]; rfl
variable [X : Ext]
/-- Factor::new and Residues::times on elements. The nominal size bits may be passed by a factor of 2. -/
def Nominal (bits b : ℕ) : Prop := b ≤ 2 ^ (bits + 1) ∧ (bits = 6 ∨ 13 ≤ bits ∧ bits ≤ 20)
def FactorOf (f : ring.residues.Factor) (d cols : ℕ) (v : ℕ → O) : Prop := ∃ e bits b, 2 ^ e = 16384 / d ∧ Nominal bits b ∧
  FactorIs f e cols (bits + Nat.clog 2 (2 ^ e * cols)) (coefs d v) ∧ ∀ k < cols, In d (v k) ∧ size (v k) ≤ b
omit X in
theorem coefs_le {v : ℕ → O} {b : ℕ} (h : ∀ k < n, size (v k) ≤ b) {i : ℕ} (hi : i < 16384 / d * n) : |coefs d v i| ≤ b := by
  have := (Moulin.Engine.natAbs_le_size (v (i / (16384 / d))) (d * (i % (16384 / d)))).trans (h _ (Nat.div_lt_of_lt_mul hi))
  unfold coefs; rw [abs_le]; omega
theorem factor_of {l : Slice I64} {cols v b} (shape : d = 1 ∧ cols = 1 ∨ d = 16 ∧ cols = 6) (h : Short l.val d cols v b)
    (deg : Usize) (hdeg : deg.val = 16384 / d) (bits : U32) (hb : Nominal bits b) :
    ring.residues.Factor.new deg l bits ⦃ f => FactorOf f d cols v ⦄ := by
  have small (i) (hi : i < 16384 / d * cols) : |coefs d v i| < 2 ^ 61 := by
    have := coefs_le h.small hi
    have : b ≤ 2 ^ 21 := hb.1.trans (Nat.pow_le_pow_right (by norm_num) (by have := hb.2; omega))
    omega
  have := hb.2
  rcases shape with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact spec_mono (factor_new (e := 14) (by omega) deg hdeg l h.ints (by omega) bits (by omega) small)
      fun f hf => ⟨14, bits, b, rfl, hb, hf, fun k hk => ⟨h.inside k hk, h.small k hk⟩⟩
  · exact spec_mono (factor_new (e := 10) (by omega) deg hdeg l h.ints (by omega) bits (by omega) small)
      fun f hf => ⟨10, bits, b, rfl, hb, hf, fun k hk => ⟨h.inside k hk, h.small k hk⟩⟩
omit X in
theorem size_prime : Nat.size (prime 0) = 50 ∧ Nat.size (prime 1) = 34 ∧ Nat.size (prime 2) = 34 ∧ Nat.size (prime 3) = 46 :=
  ⟨size_eq (by decide) (by decide), size_eq (by decide) (by decide), size_eq (by decide) (by decide), size_eq (by decide) (by decide)⟩
omit X in
theorem room {bits g len c : ℕ} (hb : bits = 6 ∨ 13 ≤ bits ∧ bits ≤ 20) (hg : g < 4) (h : len = 16384 ∧ c = 14 ∨ len = 6144 ∧ c = 13) :
    (len : ℤ) * (prime g / 2 * 2 ^ (bits + 1)) ≤ cap (primesFor (Nat.size (prime g) - 1 + (bits + c))) := by
  obtain ⟨s0, s1, s2, s3⟩ := size_prime
  have : bits ≤ 20 := by omega
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> interval_cases g <;> simp only [*] <;> interval_cases bits <;>
    first | omega | decide +kernel
theorem holds_times {r m f rows cols A v} (shape : d = 1 ∧ cols = 1 ∨ d = 16 ∧ cols = 6) (h : Holds r m d (rows * cols) A)
    (hf : FactorOf f d cols v) (hr : 0 < rows ∧ rows ≤ 32) :
    ring.residues.Residues.times r f ⦃ r => Holds r m d rows fun i => ∑ e ∈ range cols, A (cols * i + e) * v e ⦄ := by
  obtain ⟨e, bits, b, he, hb, hf, hv⟩ := hf
  have st : Stride d := by rcases shape with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [Stride]
  have res := h.res
  rw [← he, ← mul_assoc] at res
  have lt : 2 ^ e * rows * cols < 2 ^ 26 := by rw [he]; rcases shape with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  refine spec_mono (residues_times res hf ⟨hr.1, lt⟩) fun r ⟨_, _, H⟩ => ⟨?_, fun k hk => ?_⟩
  · have := H (2 ^ (bits + 1)) (fun i hi => (coefs_le (fun k hk => (hv k hk).2) (he ▸ hi)).trans (by exact_mod_cast hb.1)) fun g hg => by
      have := room (len := 2 ^ e * cols) (c := Nat.clog 2 (2 ^ e * cols)) hb.2 hg (by
        rw [he]; rcases shape with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [left; right] <;> exact ⟨rfl, by decide +kernel⟩)
      exact_mod_cast this
    rw [he] at this
    exact this.congr fun i hi => by rw [matVec_coefs st h.inside (fun k hk => (hv k hk).1) hi]
  · exact In_sum st.dvd _ _ fun j hj => (h.inside _ (by have := mem_range.1 hj; nlinarith)).mul st.dvd (hv j (mem_range.1 hj)).1
theorem holds_read {m} (hd : Stride d) (k : Usize) (hk : k.val = 16384 / d * n) (hn : 8 ∣ k.val ∧ k.val < 2 ^ 24) (l : Slice U8)
    (h : Fits (forms m k) (bytes l.val)) :
    ring.residues.Residues.read m k l ⦃ r => Holds r m d n (elem d (residuesIn m k (bytes l.val))) ⦄ := spec_mono (residues_read m k hn l (residuesIn_spec h)) fun _ hr =>
    ⟨hk ▸ hr.congr fun i _ => by rw [coefs_elem hd], fun k _ => in_elem hd _ k⟩
end Refine.MoulinUnaided.Engine
