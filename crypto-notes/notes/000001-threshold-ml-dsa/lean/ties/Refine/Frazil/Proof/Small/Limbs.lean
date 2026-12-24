import Refine.Frazil.Proof.Small.Words
import Refine.SeedEngine.Proof.Hash
import Refine.Mldsa.Proof.Wipe
/-! # Packed vectors -/
noncomputable section
namespace Refine.Frazil.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Classical
open Common (Bytes)
open Refine.Mldsa (read Gives)
open frazil.small (Modulus)
open Rust.Scalar Finset
variable {r : Modulus} {m : ℕ}

@[simp] theorem packed_val : small.PACKED.val = 33 := by simp [small.PACKED]
@[simp] theorem packed_length (p : ℕ) (v : List ℕ) : (packed p v).length = 33 := by simp [packed]

/-! ## Numbers on limbs of 32 bits -/
namespace Limbs
/-- The number on the first n limbs, and the one on the top k of nine. -/
def low (f : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ range n, f i * (2 ^ 32) ^ i
def top (f : ℕ → ℕ) : ℕ → ℕ | 0 => 0 | k + 1 => top f k * 2 ^ 32 + f (8 - k)
theorem low_succ (f n) : low f (n + 1) = low f n + f n * (2 ^ 32) ^ n := sum_range_succ ..
theorem low_congr {f g n} (h : ∀ i < n, f i = g i) : low f n = low g n := sum_congr rfl fun i hi => by rw [h i (mem_range.1 hi)]
theorem top_congr {f g} : ∀ {k}, k ≤ 9 → (∀ i, 9 - k ≤ i → f i = g i) → top f k = top g k
  | 0, _, _ => rfl
  | k + 1, hk, h => by rw [top, top, top_congr (by omega) fun i hi => h i (by omega), h _ (by omega)]
theorem top_all (f) : top f 9 = low f 9 := by simp only [top, low, sum_range_succ, sum_range_zero]; ring
theorem low_lt {f} : ∀ {n}, (∀ i < n, f i < 2 ^ 32) → low f n < (2 ^ 32) ^ n
  | 0, _ => by simp [low]
  | n + 1, h => by
    have a := low_lt (n := n) fun i hi => h i (by omega)
    have b := Nat.mul_le_mul_right ((2 ^ 32) ^ n) (Nat.succ_le_of_lt (h n (by omega)))
    rw [Nat.succ_mul] at b
    rw [low_succ, pow_succ' (2 ^ 32) n]; omega
theorem low_digit {f k} : ∀ {n}, (∀ i < n, f i < 2 ^ 32) → k < n → low f n / (2 ^ 32) ^ k % 2 ^ 32 = f k
  | n + 1, h, hk => by
    have h' : ∀ i < n, f i < 2 ^ 32 := fun i hi => h i (by omega)
    rw [low_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with c | rfl
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt c
      rw [show f (k + d + 1) * (2 ^ 32) ^ (k + d + 1) = f (k + d + 1) * (2 ^ 32) ^ d * 2 ^ 32 * (2 ^ 32) ^ k by ring,
        Nat.add_mul_div_right _ _ (by positivity), Nat.add_mul_mod_self_right, low_digit h' c]
    · rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (low_lt h'), zero_add, Nat.mod_eq_of_lt (h _ hk)]
theorem low_add {f g n k d} (hk : k < n) (h : ∀ i, g i = f i + if i = k then d else 0) : low g n = low f n + d * (2 ^ 32) ^ k := by
  simp only [low, h, add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq', mem_range, hk, if_true]

abbrev Nine := Array U64 9#usize
def at' (x : Nine) (i : ℕ) : ℕ := (x.val[i]!).val
def Low (x : Nine) : Prop := ∀ i < 9, at' x i < 2 ^ 32
def num (x : Nine) : ℕ := low (at' x) 9
theorem at_set (x : Nine) (k : Usize) (v : U64) (hk : k.val < 9) (i : ℕ) : at' (x.set k v) i = if i = k.val then v.val else at' x i := by
  have : k.val < x.val.length := by simpa using hk
  unfold at'
  split
  · subst i; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_self this]
  · simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm ‹_›)]
theorem at_get (x : Nine) {k : ℕ} (hk : k < x.val.length) : x.val[k].val = at' x k := by rw [at', getElem!_pos x.val k hk]
theorem at_zero (i : ℕ) : at' (Array.repeat 9#usize 0#u64) i = 0 := by
  unfold at'
  by_cases h : i < 9
  · interval_cases i <;> rfl
  · rw [getElem!_neg _ _ (by simpa using h)]; rfl
theorem zero_facts : Low (Array.repeat 9#usize 0#u64) ∧ num (Array.repeat 9#usize 0#u64) = 0 :=
  ⟨fun i _ => by rw [at_zero]; norm_num, by simp [num, low, at_zero]⟩

theorem limbs_times_spec (x : Nine) (m a : U64) (hx : Low x) (hm : m.val < 2 ^ 31) (ha : a.val < 2 ^ 32) :
    small.times x m a ⦃ y => Low y ∧ num y = (num x * m.val + a.val) % (2 ^ 32) ^ 9 ⦄ := by
  unfold small.times small.times_loop
  refine index_loop _ (fun k (s : Nine × U64) => Low s.1 ∧ s.2.val < 2 ^ 32 ∧ (∀ i, k ≤ i → at' s.1 i = at' x i) ∧
    low (at' s.1) k + s.2.val * (2 ^ 32) ^ k = low (at' x) k * m.val + a.val) _ _ _ _ (by simp) ⟨hx, ha, fun _ _ => rfl, by simp [low]⟩ ?_ ?_
  · rintro k it it' ⟨y, c⟩ hk e ⟨h1, h2, h3, h4⟩
    have hk : k.val < 9 := hk
    dsimp only at h1 h2 h3 h4
    simp only [small.times_loop.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨i1, e1⟩
    step as ⟨z, ez⟩
    step as ⟨i2, e2⟩
    step as ⟨c1, ec⟩
    step as ⟨w, hw⟩
    have ei : i.val = at' x k.val := by rw [hi, at_get, h3 _ le_rfl]
    have lt := hx _ hk
    have pr : at' x k.val * m.val ≤ 2 ^ 32 * 2 ^ 31 := Nat.mul_le_mul lt.le hm.le
    have ez' : z.val = at' x k.val * m.val + c.val := by
      simp only [ez, e1, core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, Refine.Mldsa.size64, ei]; omega
    have e2' : i2.val = z.val % 2 ^ 32 := by rw [e2]; exact and_low (by simp)
    rw [Nat.shiftRight_eq_div_pow] at ec
    refine ⟨_, rfl, fun j hj => ?_, by dsimp only; omega, fun j hj => ?_, ?_⟩
    · dsimp only; rw [hw, at_set _ _ _ hk]; split
      · omega
      · exact h1 j hj
    · dsimp only; rw [hw, at_set _ _ _ hk, if_neg (by omega), h3 j (by omega)]
    · dsimp only
      rw [low_succ, low_succ, hw, at_set _ _ _ hk, if_pos rfl, low_congr (g := at' y) fun j hj => by rw [at_set _ _ _ hk, if_neg (by omega)],
        e2', ec, pow_succ (2 ^ 32) k.val]
      have := Nat.mod_add_div z.val (2 ^ 32)
      generalize z.val % 2 ^ 32 = u, z.val / 2 ^ 32 = v, (2 ^ 32) ^ k.val = B at *
      have : (u + 2 ^ 32 * v) * B = (at' x k.val * m.val + c.val) * B := by rw [this, ez']
      linarith
  · rintro it it' ⟨y, c⟩ e ⟨h1, -, -, h4⟩
    simp only [small.times_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h1, ?_⟩
    have h4 : num y + c.val * (2 ^ 32) ^ 9 = num x * m.val + a.val := h4
    rw [← h4, Nat.add_mul_mod_self_right]
    exact (Nat.mod_eq_of_lt (low_lt h1)).symm

theorem divide_spec (x : Nine) (m : U64) (hx : Low x) (h0 : 0 < m.val) (hm : m.val < 2 ^ 31) :
    small.divide x m ⦃ c y => Low y ∧ c.val = num x % m.val ∧ num y = num x / m.val ⦄ := by
  unfold small.divide small.divide_loop
  refine index_loop _ (fun k (s : Nine × U64) => Low s.1 ∧ s.2.val < m.val ∧ (∀ i < 9 - k, at' s.1 i = at' x i) ∧
    top (at' s.1) k * m.val + s.2.val = top (at' x) k) _ _ _ _ (by simp) ⟨hx, h0, fun _ _ => rfl, by simp [top]⟩ ?_ ?_
  · rintro k it it' ⟨y, c⟩ hk e ⟨h1, h2, h3, h4⟩
    have hk : k.val < 9 := hk
    dsimp only at h1 h2 h3 h4
    simp only [small.divide_loop.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨z, ez⟩
    step as ⟨i3, e3⟩
    step as ⟨c1, ec⟩
    step as ⟨i4, e4⟩
    step as ⟨w, hw⟩
    have e1' : i1.val = 8 - k.val := by omega
    have e4' : i4.val = 8 - k.val := by omega
    have e2' : i2.val = at' x (8 - k.val) := by rw [e2, at_get, e1', h3 _ (by omega)]
    have lt := hx (8 - k.val) (by omega)
    have ei : i.val = c.val * 2 ^ 32 := by rw [hi, Nat.shiftLeft_eq, U64.size, U64.numBits]; exact Nat.mod_eq_of_lt (by simp; omega)
    have ez' : z.val = at' x (8 - k.val) + c.val * 2 ^ 32 := by
      rw [ez, UScalar.val_or, Nat.or_comm, ← UScalar.val_or, ← e2']; exact or_high (by omega) ei
    have q : i3.val < 2 ^ 32 := by
      rw [e3, Nat.div_lt_iff_lt_mul h0, ez']
      have := Nat.mul_le_mul_right (2 ^ 32) (Nat.succ_le_of_lt h2)
      rw [Nat.succ_mul] at this; omega
    refine ⟨_, rfl, fun j hj => ?_, by dsimp only; rw [ec]; exact Nat.mod_lt _ h0, fun j hj => ?_, ?_⟩
    · dsimp only; rw [hw, at_set _ _ _ (by omega)]; split
      · exact q
      · exact h1 j hj
    · dsimp only; rw [hw, at_set _ _ _ (by omega), if_neg (by omega), h3 j (by omega)]
    · dsimp only
      have : top (at' w) k.val = top (at' y) k.val := by
        clear h4
        have : ∀ n ≤ k.val, top (at' w) n = top (at' y) n := fun n hn => by
          induction n with
          | zero => rfl
          | succ n ih => rw [top, top, ih (by omega), hw, at_set _ _ _ (by omega), if_neg (by omega)]
        exact this _ le_rfl
      rw [top, top, this, ← h4, hw, at_set _ _ _ (by omega), if_pos e4'.symm, e3, ec]
      have := Nat.div_add_mod' z.val m.val
      rw [ez'] at this ⊢
      linarith
  · rintro it it' ⟨y, c⟩ e ⟨h1, h2, -, h4⟩
    simp only [small.divide_loop.body, e, bind_tc_ok]
    have h4 : top (at' y) 9 * m.val + c.val = top (at' x) 9 := h4
    have h2 : c.val < m.val := h2
    rw [top_all, top_all] at h4
    refine (spec_ok _).2 ⟨_, rfl, h1, ?_, ?_⟩
    · rw [num, ← h4, Nat.mul_add_mod', Nat.mod_eq_of_lt h2]
    · rw [num, num, ← h4, Nat.add_comm, Nat.add_mul_div_right _ _ h0, Nat.div_eq_of_lt h2, zero_add]
end Limbs
open Limbs

theorem countM_spec (h : IsSmallModulus r m) : Modulus.count r ⦃ n => n.val = countFor m ⦄ := by
  have ⟨h2, h31, hm, _⟩ := h
  unfold Modulus.count Modulus.count_loop
  step as ⟨a, ha⟩
  have a0 : ∀ i, at' a i = at' (Array.repeat 9#usize 0#u64) i + if i = 0 then 1 else 0 := fun i => by
    rw [ha, at_set _ _ _ (by simp), at_zero]; simp
  refine loop.spec_decr_nat (fun x : Nine × Usize => 256 - x.2.val)
    (fun x => Low x.1 ∧ num x.1 = m ^ x.2.val ∧ x.2.val ≤ countFor m) _ _ _ ?_
    ⟨fun i _ => by rw [a0, at_zero]; split <;> norm_num, by rw [num, low_add (by norm_num) a0, ← num, zero_facts.2]; simp, by simp⟩
  rintro ⟨x, n⟩ ⟨h1, h3, h4⟩
  dsimp only at h1 h3 h4 ⊢
  unfold Modulus.count_loop.body
  step as ⟨i, hi⟩
  have lt : num x < (2 ^ 32) ^ 9 := low_lt h1
  have ei : i.val = num x / (2 ^ 32) ^ 8 := by
    have := low_digit (k := 8) h1 (by norm_num)
    rw [hi, at_get, ← this, ← num]; omega
  split <;> rename_i c
  · have c : num x < 2 ^ 256 := by have : i.val = 0 := by rw [c]; rfl
                                   omega
    have n256 : n.val < 256 := by
      by_contra k
      have := (Nat.pow_le_pow_right (n := 2) (by norm_num) (not_lt.1 k)).trans (Nat.pow_le_pow_left h2 n.val)
      omega
    step with limbs_times_spec x r.m 0#u64 h1 (by omega) (by simp) as ⟨y, g1, g2⟩
    step as ⟨n1, hn⟩
    refine ⟨g1, ?_, ?_, by omega⟩
    · have : num x * m < 2 ^ 256 * 2 ^ 31 := Nat.mul_lt_mul'' c h31
      rw [g2, hm, hn, pow_succ m, ← h3]
      exact Nat.mod_eq_of_lt (by simp; omega)
    · rw [hn]
      exact (Nat.lt_clog_iff_pow_lt (by omega)).2 (h3 ▸ c)
  · have c : 2 ^ 256 ≤ num x := by have : i.val ≠ 0 := fun z => c (by scalar_tac)
                                   omega
    exact (spec_ok _).2 (le_antisymm h4 ((Nat.clog_le_iff_le_pow (by omega)).2 (h3 ▸ c)))

theorem packM_spec (h : IsSmallModulus r m) (v : Slice U64) (hv : ∀ x ∈ v.val, x.val < 2 ^ 32) :
    Modulus.pack r v ⦃ x => bytes x.val = packed m (nats v.val) ⦄ := by
  have ⟨h2, h31, hm, _⟩ := h
  unfold Modulus.pack
  have first : Modulus.pack_loop0 { start := 0#usize, «end» := Slice.len v } r v (Array.repeat 9#usize 0#u64) ⦃ y =>
      Low y ∧ num y = Nat.ofDigits m (nats v.val) % (2 ^ 32) ^ 9 ⦄ := by
    unfold Modulus.pack_loop0
    refine index_loop _ (fun k (y : Nine) => Low y ∧ num y = Nat.ofDigits m ((nats v.val).drop (v.val.length - k)) % (2 ^ 32) ^ 9)
      _ _ _ _ (by simp) ⟨zero_facts.1, by rw [zero_facts.2, List.drop_of_length_le (by simp)]; rfl⟩ ?_ ?_
    · rintro k it it' y hk e ⟨h1, h3⟩
      have hk : k.val < v.val.length := by simpa using hk
      simp only [Modulus.pack_loop0.body, e, bind_tc_ok]
      step as ⟨i2, e2⟩
      step as ⟨i3, e3⟩
      step as ⟨i4, e4⟩
      have e3' : i3.val = v.val.length - (k.val + 1) := by scalar_tac
      step with limbs_times_spec y r.m i4 h1 (by omega) (hv _ (e4 ▸ List.getElem_mem _)) as ⟨z, g1, g2⟩
      refine ⟨_, rfl, g1, ?_⟩
      rw [g2, h3, hm, ← e3', List.drop_eq_getElem_cons (i := i3.val) (by simp; omega), Nat.ofDigits_cons,
        show i3.val + 1 = v.val.length - k.val by omega, Nat.add_mod, Nat.mod_mul_mod, ← Nat.add_mod, e4]
      simp [nats, Nat.add_comm, Nat.mul_comm]
    · rintro it it' y e ⟨h1, h3⟩
      simp only [Modulus.pack_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h1, by simpa using h3⟩
  step with first as ⟨y, g1, g2⟩
  have second : Modulus.pack_loop1 { start := 0#usize, «end» := small.PACKED } y (Array.repeat 33#usize 0#u8) ⦃ o =>
      ∀ j < 33, (o.val[j]!).val = num y / 256 ^ j % 256 ⦄ := by
    unfold Modulus.pack_loop1
    refine spec_mono (fill_loop _ (fun j (b : U8) => b.val = num y / 256 ^ j % 256) _ _ _ (by simp) (by simp) ?_ ?_)
      fun o ho j hj => ho.1 j (by simp) (by simpa using hj)
    · rintro i it it' x - hi e - -
      have hi : i.val < 33 := by simpa using hi
      simp only [Modulus.pack_loop1.body, e, bind_tc_ok]
      step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      step as ⟨i3, e3⟩
      step as ⟨i4, e4⟩
      step as ⟨i5, e5⟩
      step as ⟨i6, e6⟩
      step as ⟨a, ha⟩
      refine ⟨i6, ?_, by rw [ha]⟩
      have d := low_digit (k := i.val / 4) g1 (by omega)
      rw [e6, UScalar.cast_val_eq, e5, e2, at_get, e1, ← d, ← num, e4, e3, Nat.shiftRight_eq_div_pow]
      rw [show 256 ^ i.val = (2 ^ 32) ^ (i.val / 4) * 2 ^ (8 * (i.val % 4)) by
        rw [← pow_mul, ← pow_add, show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul]; congr 1; omega, ← Nat.div_div_eq_div_mul]
      generalize num y / (2 ^ 32) ^ (i.val / 4) = z
      show _ % 256 = _
      have : i.val % 4 = 0 ∨ i.val % 4 = 1 ∨ i.val % 4 = 2 ∨ i.val % 4 = 3 := by omega
      rcases this with c | c | c | c <;> rw [c] <;> omega
    · intro it it' x e
      simp only [Modulus.pack_loop1.body, e, bind_tc_ok]
      exact (spec_ok _).2 rfl
  step with second as ⟨o, ho⟩
  step with Refine.Mldsa.zeroize_u64_spec y
  have : bytes o.val = le 33 (num y) := by
    refine List.ext_getElem (by simp) fun j h1 h3 => Fin.ext ?_
    have hj : j < 33 := by simpa using h3
    have := ho j hj
    rw [getElem!_pos o.val j (by simpa using hj)] at this
    simp [bytes, le, this, Fin.ofNat]
  rw [this, g2, packed, ← le_mod, Nat.mod_mod_of_dvd _ (by norm_num), le_mod]

theorem unpackM_spec (h : IsSmallModulus r m) (b : Slice U8) (n : Usize) (hb : 33 ≤ b.val.length) :
    Modulus.unpack r b n ⦃ x => x.map (nats ·.val) = unpacked m n.val ((bytes b.val).take 33) ⦄ := by
  have ⟨h2, h31, hm, _⟩ := h
  unfold Modulus.unpack
  have first : Modulus.unpack_loop0 { start := 0#usize, «end» := small.PACKED } b (Array.repeat 9#usize 0#u64) ⦃ y =>
      Low y ∧ num y = number ((bytes b.val).take 33) ⦄ := by
    unfold Modulus.unpack_loop0
    refine index_loop _ (fun k (y : Nine) => Low y ∧ num y = number ((bytes b.val).take k)) _ _ _ _ (by simp)
      ⟨zero_facts.1, by rw [zero_facts.2]; rfl⟩ ?_ ?_
    · rintro i it it' y hi e ⟨h1, h3⟩
      have hi : i.val < 33 := by simpa using hi
      simp only [Modulus.unpack_loop0.body, e, bind_tc_ok]
      step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      step as ⟨i3, e3⟩
      step as ⟨i4, e4⟩
      step as ⟨i5, e5⟩
      step as ⟨i6, e6⟩
      step as ⟨i7, e7⟩
      step as ⟨i8, e8⟩
      step as ⟨a, ha⟩
      have split : 256 ^ i.val = 2 ^ (8 * (i.val % 4)) * (2 ^ 32) ^ (i.val / 4) := by
        rw [← pow_mul, ← pow_add, show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul]; congr 1; omega
      have b8 : i1.val < 256 := i1.hBounds
      have lt : num y < 256 ^ i.val := by
        have := number_lt ((bytes b.val).take i.val)
        rwa [List.length_take, min_eq_left (by simp; omega), ← h3] at this
      have e7' : i7.val = at' y (i.val / 4) := by rw [e7, at_get, e6]
      have low7 : i7.val < 2 ^ (8 * (i.val % 4)) := by
        rw [e7', ← low_digit h1 (show i.val / 4 < 9 by omega), ← num]
        exact (Nat.mod_le ..).trans_lt ((Nat.div_lt_iff_lt_mul (by positivity)).2 (split ▸ lt))
      have cases : i.val % 4 = 0 ∨ i.val % 4 = 1 ∨ i.val % 4 = 2 ∨ i.val % 4 = 3 := by omega
      have e5' : i5.val = i1.val * 2 ^ (8 * (i.val % 4)) := by
        rw [e5, e2, U8.cast_U64_val_eq, e4, e3, Nat.shiftLeft_eq, U64.size, U64.numBits]
        refine Nat.mod_eq_of_lt ?_
        rcases cases with c | c | c | c <;> rw [c] <;> simp <;> omega
      have e8' : i8.val = i7.val + i1.val * 2 ^ (8 * (i.val % 4)) := by rw [e8]; exact or_high low7 e5'
      have new : ∀ j, at' a j = at' y j + if j = i.val / 4 then i1.val * 2 ^ (8 * (i.val % 4)) else 0 := fun j => by
        rw [ha, at_set _ _ _ (by omega), e6]
        split
        · subst j; rw [e8', e7']
        · rfl
      refine ⟨_, rfl, fun j hj => ?_, ?_⟩
      · rw [new]
        split
        · subst j; rw [← e7']; rcases cases with c | c | c | c <;> rw [c] at low7 ⊢ <;> omega
        · exact h1 j hj
      · rw [num, low_add (by omega) new, ← num, h3, List.take_add_one, List.getElem?_eq_getElem (by simp; omega), number, number]
        simp only [Option.toList_some, List.map_append, Nat.ofDigits_append, List.length_map, List.length_take, bytes_length,
          min_eq_left (show i.val ≤ b.val.length by omega), List.map_cons, List.map_nil, Nat.ofDigits_singleton, split]
        simp only [bytes, List.getElem_map, byte_val, ← e1]; ring
    · rintro it it' y e h
      simp only [Modulus.unpack_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
  step with first as ⟨y, g1, g2⟩
  unfold unpacked
  rw [← g2]
  have second : Modulus.unpack_loop1 { start := 0#usize, «end» := n } r y (alloc.vec.Vec.with_capacity U64 n) ⦃ z o =>
      Low z ∧ num z = num y / m ^ n.val ∧ nats o.val = (List.range n.val).map fun i => num y / m ^ i % m ⦄ := by
    unfold Modulus.unpack_loop1
    refine index_loop _ (fun k (s : Nine × alloc.vec.Vec U64) => Low s.1 ∧ num s.1 = num y / m ^ k ∧
      nats s.2.val = (List.range k).map fun i => num y / m ^ i % m) _ _ _ _ (by simp) ⟨g1, by simp, rfl⟩ ?_ ?_
    · rintro i it it' ⟨z, o⟩ hi e ⟨h1, h3, h4⟩
      dsimp only at h1 h3 h4
      have lo : o.val.length = i.val := by rw [← nats_length, h4]; simp
      simp only [Modulus.unpack_loop1.body, e, bind_tc_ok]
      step with divide_spec z r.m h1 (by omega) (by omega) as ⟨c, w, f1, f2, f3⟩
      step as ⟨o1, ho⟩
      refine ⟨_, rfl, f1, by dsimp only; rw [f3, h3, hm, Nat.div_div_eq_div_mul, pow_succ], ?_⟩
      dsimp only
      rw [ho, nats_append, h4, List.range_succ, List.map_append]
      simp [nats, f2, h3, hm]
    · rintro it it' ⟨z, o⟩ e h
      simp only [Modulus.unpack_loop1.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h⟩
  step with second as ⟨z, o, f1, f2, f3⟩
  have third : Modulus.unpack_loop2 { start := 0#usize, «end» := 9#usize } z 0#u64 ⦃ l => (l.val = 0 ↔ low (at' z) 9 = 0) ⦄ := by
    unfold Modulus.unpack_loop2
    refine index_loop _ (fun k (l : U64) => l.val = 0 ↔ low (at' z) k = 0) _ _ _ _ (by simp) (by simp [low]) ?_ ?_
    · rintro k it it' l hk e h1
      have hk : k.val < 9 := hk
      simp only [Modulus.unpack_loop2.body, e, bind_tc_ok]
      step as ⟨i, hi⟩
      step as ⟨l1, hl⟩
      refine ⟨_, rfl, ?_⟩
      rw [hl, UScalar.val_or, Nat.or_eq_zero_iff, h1, low_succ, hi, at_get]
      simp
    · rintro it it' l e h
      simp only [Modulus.unpack_loop2.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h⟩
  step with third as ⟨l, hl⟩
  rw [← num, f2, Nat.div_eq_zero_iff_lt (by positivity)] at hl
  split <;> rename_i c
  · rw [spec_ok, if_pos (hl.1 (by rw [c]; rfl)), Option.map_some, f3]
  · rw [spec_ok, if_neg fun k => c (by have := hl.2 k; scalar_tac)]; rfl

theorem unpacked_facts {n : ℕ} {b : Bytes} {l : List ℕ} (hm : 0 < m) (e : unpacked m n b = some l) : l.length = n ∧ ∀ x ∈ l, x < m := by
  unfold unpacked at e
  split at e
  · obtain rfl := Option.some.inj e
    exact ⟨by simp, fun x hx => by obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx; exact Nat.mod_lt _ hm⟩
  · cases e
theorem digit_of (hm : 0 < m) : ∀ (v : List ℕ), (∀ x ∈ v, x < m) → ∀ i (h : i < v.length), Nat.ofDigits m v / m ^ i % m = v[i]
  | a :: v, hv, 0, _ => by simp [Nat.ofDigits_cons, Nat.mod_eq_of_lt (hv a (by simp))]
  | a :: v, hv, i + 1, h => by
    rw [Nat.ofDigits_cons, pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt (hv a (by simp)), zero_add]
    exact digit_of hm v (fun x hx => hv x (by simp [hx])) i (by simpa using h)
theorem unpacked_packed (hm : 2 ≤ m) (v : List ℕ) (hv : ∀ x ∈ v, x < m) (h : m ^ v.length ≤ 2 ^ 264) :
    unpacked m v.length (packed m v) = some v := by
  have lt : Nat.ofDigits m v < m ^ v.length := Nat.ofDigits_lt_base_pow_length (by omega) hv
  rw [unpacked, packed, number_le, Nat.mod_eq_of_lt (lt.trans_le (h.trans_eq (by decide +kernel))), if_pos lt]
  exact congrArg some (List.ext_getElem (by simp) fun i _ hi => by simpa using digit_of (by omega) v hv i hi)

theorem ofDigits_range (b : ℕ) : ∀ (n N : ℕ), Nat.ofDigits b ((List.range n).map fun i => N / b ^ i % b) = N % b ^ n
  | 0, N => by simp [Nat.mod_one]
  | n + 1, N => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.ofDigits_cons]
    have : ((fun i => N / b ^ i % b) ∘ Nat.succ) = fun i => N / b / b ^ i % b := by
      funext i; simp only [Function.comp, pow_succ', Nat.div_div_eq_div_mul]
    rw [this, ofDigits_range b n (N / b), pow_zero, Nat.div_one, pow_succ', Nat.mod_mul]
theorem le_number : ∀ b : Bytes, le b.length (number b) = b
  | [] => rfl
  | a :: b => by
    have ih := le_number b
    have e : number (a :: b) = a.val + 256 * number b := by simp [number, Nat.ofDigits_cons]
    rw [List.length_cons, le_succ, e, Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt a.2, zero_add, ih]
    congr 1
    exact Fin.ext (by simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.2])
theorem packed_unpacked {n : ℕ} {b : Bytes} {v : List ℕ} (hb : b.length = 33) (e : unpacked m n b = some v) : packed m v = b := by
  unfold unpacked at e
  split at e
  · obtain rfl := Option.some.inj e
    rw [packed, ofDigits_range, Nat.mod_eq_of_lt ‹_›, ← hb, le_number]
  · cases e

end Refine.Frazil.Proof
