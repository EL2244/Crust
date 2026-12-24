import Fips204.Witness.Ring
/-! # Hashes, encodings, samplers and rounding on natural numbers -/
namespace Fips204.Twin
open Finset Pack
variable {β : Type} {n : ℕ} {p : Params}

/-- The bounds under which the witnesses run. They lie below the least bounds of Appendix C. -/
def bnd : Bound := ⟨136, 408, 280, 8⟩

noncomputable def forceB (l : Bytes) : (Bytes → β) → β :=
  l.rec (fun k => k []) fun a _ r k => now a.val fun x => r fun u => k (Fin.ofNat 256 x :: u)
theorem forceB_eq (l : Bytes) (k : Bytes → β) : forceB l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih => exact (now_eq a.val fun x => forceB l fun u => k (Fin.ofNat 256 x :: u)).trans ((ih _).trans (by simp))
/-- Passes H(x, n) to k. -/
noncomputable def hash (x : Bytes) (n : ℕ) (k : Bytes → β) : β :=
  now (hN x ((n + 135) / 136)) fun N => forceB (integerToBytes N n) k
theorem hash_eq (x : Bytes) (k : Bytes → β) : hash x n k = k (real.h x n) := by
  rw [hash, now_eq, forceB_eq, ← h_eq _ _ _ (by omega)]

/-- The number of H(x, n). -/
noncomputable def hashNum (x : Bytes) (n : ℕ) : ℕ := hN x ((n + 135) / 136) % 256 ^ n
theorem hashNum_eq (x : Bytes) : hashNum x n = number (real.h x n) := by
  rw [h_eq x ((n + 135) / 136) _ (by omega), integerToBytes, number_digits, hashNum]
/-- The number of m bytes from place a on. -/
def piece (N a m : ℕ) : ℕ := Nat.shiftRight N (8 * a) % 256 ^ m
theorem piece_eq (x : Bytes) (a m : ℕ) : piece (number x) a m = number (part x a m) := by
  rw [part, (number_split _ _).1, (number_split _ _).2, pow256 a, ← Nat.shiftRight_eq_div_pow]; rfl

/-! ## Vectors over the integers, as an offset less digits -/

def U (n y : ℕ) (f : ℕ → ℕ → ℕ) : Vector R n := Vector.ofFn fun r => Vector.ofFn fun x => (y : ℤ) - f r x
noncomputable def off (y c N : ℕ) : ℕ := now N fun N => mkq fun x => Nat.add y (Nat.mul 8380416 (dig c N x))
theorem P_off (y c N : ℕ) : P (off y c N) = toRq (Vector.ofFn fun x : Fin 256 => (y : ℤ) - dig c N x) := Vector.ext fun j hj => by
  rw [off, now_eq, P_getElem, dig_mkq _ hj, Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul, minus]
  simp [toRq, sub_eq_add_neg]
theorem V_off (y c : ℕ) (f : ℕ → ℕ) : V n (fun r => off y c (f r)) = modq (U n y fun r => dig c (f r)) :=
  Vector.ext fun i h => by simp [V_get, P_off, modq, U]
theorem bitUnpack_eq (v : Bytes) (a y : ℕ) : bitUnpack v a y = Vector.ofFn fun x => (y : ℤ) - dig (bitlen (a + y)) (number v) x :=
  Vector.ext fun j hj => (bitUnpack_get v a y ⟨j, hj⟩).trans (by simp [dig_eq])
theorem unpack_eq (v : ℕ → Bytes) (a y : ℕ) : (Vector.ofFn fun i : Fin n => bitUnpack (v i) a y) =
    U n y fun r => dig (bitlen (a + y)) (cut n (fun r => number (v r)) r) :=
  Vector.ext fun i h => by simp only [U, Vector.getElem_ofFn, cut_eq _ h, bitUnpack_eq]
/-- The rows f r, with c bits for each value. -/
noncomputable def enc (n c : ℕ) (f : ℕ → ℕ → ℕ) : Bytes := (List.range n).flatMap fun r =>
  now (mk c (fun x => Nat.mod (f r x) (Nat.pow 2 c)) 256) fun N => integerToBytes N (32 * c)
theorem enc_eq (c : ℕ) (g : ℤ → ℕ) (v : Vector R n) (f : ℕ → ℕ → ℕ) (h : ∀ r (_ : r < n) x (_ : x < 256), f r x = g v[r][x]) :
    v.toList.flatMap (packed c g) = enc n c f := by
  have e : v.toList = (List.finRange n).map fun r => v[r] := List.ext_getElem (by simp) fun i a b => by simp
  rw [enc, e, ← List.map_coe_finRange_eq_range, List.flatMap_map, List.flatMap_map]
  refine List.flatMap_congr fun r _ => ?_
  have m := number_packed c g v[r] (fun x => Nat.mod (f r x) (Nat.pow 2 c)) fun i => by rw [h r r.isLt i i.isLt]; rfl
  rw [now_eq, mk_eq, ← m]
  refine eq_of_number (by simp [packed_length, integerToBytes]) ?_
  rw [integerToBytes, number_digits, Nat.mod_eq_of_lt (packed_length c g v[r] ▸ number_lt _)]
noncomputable def all2 (n : ℕ) (f : ℕ → ℕ → Bool) : Bool := allN n fun r => allN 256 (f r)
theorem norm_iff (v : Vector R n) {B : ℕ} (hB : 0 < B) (f : ℕ → ℕ → Bool)
    (h : ∀ r (_ : r < n) x (_ : x < 256), f r x = true ↔ v[r][x].natAbs < B) : all2 n f = true ↔ norm v < B := by
  simp only [all2, allN_iff, norm_lt v hB]
  exact ⟨fun a i j => (h i i.isLt j j.isLt).1 (a i i.isLt j j.isLt), fun a i hi j hj => (h i hi j hj).2 (a ⟨i, hi⟩ ⟨j, hj⟩)⟩

/-! ## Samplers -/

noncomputable def packL (l : List ℕ) : ℕ := l.rec 0 fun a _ r => Nat.add a (Nat.shiftLeft r 24)
theorem packL_cons (a : ℕ) (l : List ℕ) : packL (a :: l) = a + 2 ^ 24 * packL l := by
  rw [mul_comm, ← Nat.shiftLeft_eq]; rfl
theorem packL_spec (l : List ℕ) (h : ∀ a ∈ l, a < 2 ^ 24) : packL l < 2 ^ (24 * l.length) ∧ ∀ j, dig 24 (packL l) j = l.getD j 0 := by
  induction l with
  | nil => exact ⟨by simp [packL], fun j => by simp [packL, dig_eq]⟩
  | cons a l ih =>
    obtain ⟨u, v⟩ := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    have ha := h a List.mem_cons_self
    rw [packL_cons]
    refine ⟨by rw [List.length_cons, mul_add, pow_add, mul_one]; generalize 2 ^ (24 * l.length) = T at u; omega, fun j => ?_⟩
    cases j with
    | zero => rw [dig_eq, mul_zero, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]; rfl
    | succ j => rw [List.getD_cons_succ, ← v, dig_eq, dig_eq, mul_add, mul_one, pow_add, mul_comm (2 ^ (24 * j)), ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt ha, zero_add]
/-- The number has 256 digits or more. -/
def full (N : ℕ) : Bool := Nat.blt 0 (Nat.shiftRight N 6120)
theorem first_of_full {α : Type} [Inhabited α] (l : List α) (g : α → ℕ) (h : ∀ a ∈ l, g a < 2 ^ 24) (f : full (packL (l.map g)) = true) :
    ∃ v, first256 l = some v ∧ ∀ j (_ : j < 256), v[j] ∈ l ∧ dig 24 (packL (l.map g)) j = g v[j] := by
  obtain ⟨u, v⟩ := packL_spec (l.map g) (by simpa using h)
  have hl : 256 ≤ l.length := by
    have g (N e m : ℕ) (a : Nat.blt 0 (Nat.shiftRight N e) = true) (b : N < 2 ^ m) : e < m := by
      have a : 0 < N >>> e := Nat.blt_eq.mp a
      rw [Nat.shiftRight_eq_div_pow, Nat.div_pos_iff] at a
      exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1 (a.2.trans_lt b)
    have := g _ _ _ f u
    rw [List.length_map] at this; omega
  refine ⟨_, if_pos hl, fun j hj => ?_⟩
  have : j < l.length := by omega
  simp [v, List.getD_eq_getElem?_getD, this]
noncomputable def keep (m : ℕ) : ℕ → ℕ := m.rec (fun _ => 0) fun _ r N => now (Nat.mod N 8388608) fun c =>
  now (Nat.shiftRight N 24) fun N => cond (Nat.blt c 8380417) (Nat.add c (Nat.shiftLeft (r N) 24)) (r N)
theorem keep_eq (m N : ℕ) : keep m N = packL (((List.range m).map fun j => Nat.mod (dig 24 N j) 8388608).filter (· < q)) := by
  induction m generalizing N with
  | zero => rfl
  | succ m ih =>
    have e (j : ℕ) : dig 24 (N >>> 24) j = dig 24 N (j + 1) := by
      rw [dig_eq, dig_eq, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add, mul_add, add_comm]
    have z : Nat.mod (dig 24 N 0) 8388608 = N % 8388608 := by
      rw [dig_eq]; show N / 1 % 2 ^ 24 % 8388608 = _; omega
    show now (N % 8388608) (fun c => now (N >>> 24) fun N => cond (Nat.blt c q) (c + keep m N <<< 24) (keep m N)) = _
    rw [now_eq, now_eq, ih, List.range_succ_eq_map, List.map_cons, List.map_map, z, List.filter_cons, Bool.cond_eq_ite]
    simp only [e, Nat.blt_eq, decide_eq_true_eq]
    split_ifs <;> rfl
noncomputable def entry (x : Bytes) : ℕ := now (gN x 5) (keep 280)
theorem entry_spec (x : Bytes) (h : full (entry x) = true) : rejNTTPoly real bnd x = some (P (entry x)) := by
  have e : entry x = packL (((kept (real.G x) 280).map (Nat.cast : ℕ → Fq)).map ZMod.val) := by
    have same : ((kept (real.G x) 280).map (Nat.cast : ℕ → Fq)).map ZMod.val = kept (real.G x) 280 := by
      rw [List.map_map, List.map_congr_left (g := id) fun a ha => ?_, List.map_id]
      exact ZMod.val_cast_of_lt (of_decide_eq_true (List.mem_filter.1 ha).2)
    rw [same, entry, now_eq, keep_eq, kept]
    refine congrArg (fun l => packL (List.filter (· < q) l)) (List.map_congr_left fun j hj => ?_)
    have := List.mem_range.1 hj
    rw [candidate, G_eq x 5 _ (by omega), G_eq x 5 _ (by omega), G_eq x 5 _ (by omega), dig_eq, pow_add, pow_add,
      ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, pow256, show 8 * (3 * j) = 24 * j by omega]
    generalize gN x 5 / 2 ^ (24 * j) = y
    show y % 2 ^ 24 % 8388608 = _
    omega
  rw [e] at h ⊢
  obtain ⟨v, a, b⟩ := first_of_full _ _ (fun a _ => a.val_lt.trans (by decide)) h
  rw [rejNTTPoly, kept_eq]
  exact a.trans (congrArg some (Vector.ext fun j hj => by rw [P_getElem, (b j hj).2, ZMod.natCast_zmod_val]))
noncomputable def matrix (p : Params) (rho : Bytes) (k : (ℕ → ℕ) → Bool) : Bool := forceB rho fun rho =>
  tab (p.k * p.l) (fun i => entry (rho ++ integerToBytes (i % p.l) 1 ++ integerToBytes (i / p.l) 1)) fun A =>
    allN (p.k * p.l) (fun i => full (A i)) && k A
theorem matrix_spec {rho k} (h : matrix p rho k = true) : ∃ A, expandA p real bnd rho = some (M p.k p.l A) ∧ k A = true := by
  rw [matrix, forceB_eq, tab_eq, Bool.and_eq_true, allN_iff] at h
  refine ⟨_, (every_eq_some _ _).2 fun r => (every_eq_some _ _).2 fun s => ?_, h.2⟩
  have hi : p.l * r + s < p.k * p.l := by have := r.isLt; have := s.isLt; nlinarith
  have f := h.1 _ hi
  simp only [M, Fin.getElem_fin, Vector.getElem_ofFn, V_get]
  rw [cut_eq _ hi, Nat.mul_add_mod, Nat.mod_eq_of_lt s.isLt, Nat.mul_add_div s.pos, Nat.div_eq_of_lt s.isLt, add_zero] at f ⊢
  exact entry_spec _ f
noncomputable def small (p : Params) (x : Bytes) : ℕ := hash x 408 fun y =>
  packL ((y.flatMap fun z => [z.val % 16, z.val / 16].filterMap (coeffFromHalfByte p)).map fun s : ℤ => (p.eta - s).toNat)
theorem small_spec (hp : Stock p) (x : Bytes) (h : full (small p x) = true) :
    rejBoundedPoly p real bnd x = some (Vector.ofFn fun j => (p.eta : ℤ) - dig 24 (small p x) j) := by
  have he : p.eta ≤ 4 := by rcases hp with rfl | rfl | rfl <;> decide
  have range (y : Bytes) : ∀ s ∈ y.flatMap fun z => [z.val % 16, z.val / 16].filterMap (coeffFromHalfByte p), s.natAbs ≤ p.eta := by
    intro s m
    obtain ⟨z, -, m⟩ := List.mem_flatMap.1 m
    obtain ⟨y, -, m⟩ := List.mem_filterMap.1 m
    rw [coeffFromHalfByte] at m
    split_ifs at m with c1 c2
    all_goals rw [← Option.some.inj m]; omega
  rw [small, hash_eq] at h ⊢
  obtain ⟨v, a, b⟩ := first_of_full _ _ (fun s m => by have := range _ s m; omega) h
  refine a.trans (congrArg some (Vector.ext fun j hj => ?_))
  have := range _ _ (b j hj).1
  rw [Vector.getElem_ofFn, (b j hj).2]; omega
noncomputable def smalls (p : Params) (n a : ℕ) (rho : Bytes) (k : (ℕ → ℕ) → Bool) : Bool :=
  tab n (fun r => small p (rho ++ integerToBytes (r + a) 2)) fun S => allN n (fun i => full (S i)) && k S
theorem smalls_spec (hp : Stock p) {a rho k} (h : smalls p n a rho k = true) : ∃ S, k S = true ∧
    every (fun r : Fin n => rejBoundedPoly p real bnd (rho ++ integerToBytes (r + a) 2)) = some (U n p.eta fun r => dig 24 (S r)) := by
  rw [smalls, tab_eq, Bool.and_eq_true, allN_iff] at h
  refine ⟨_, h.2, (every_eq_some _ _).2 fun r => ?_⟩
  have f := h.1 r r.isLt
  simp only [U, Fin.getElem_fin, Vector.getElem_ofFn]
  rw [cut_eq _ r.isLt] at f ⊢
  exact small_spec hp _ f
noncomputable def ballN (p : Params) (h : List Bool) (l : Bytes) : (ℕ → ℕ) → ℕ → ((ℕ → ℕ) → ℕ → Bool) → Bool :=
  l.rec (fun c i k => k c i) fun b _ r c i k => now b.val fun j => if i < 256 ∧ j ≤ i then
    now (if h.getD (i + p.tau - 256) false then 8380416 else 1) fun e => now (c j) fun x => now (i + 1) fun i' =>
      r (fun m => if m = j then e else if m = i then x else c m) i' k else r c i k
theorem ballN_spec (h : List Bool) (l : Bytes) (s : R × ℕ) (c : ℕ → ℕ) (k) (hc : ∀ m : Fin 256, (s.1[m] : Fq) = c m)
    (e : ballN p h l c s.2 k = true) :
    ∃ c', k c' (l.foldl (vstep p h) s).2 = true ∧ ∀ m : Fin 256, ((l.foldl (vstep p h) s).1[m] : Fq) = c' m := by
  induction l generalizing s c with
  | nil => exact ⟨c, e, hc⟩
  | cons b l ih =>
    have e : (if s.2 < 256 ∧ b.val ≤ s.2 then ballN p h l (fun m => if m = b.val then
        (if h.getD (s.2 + p.tau - 256) false then 8380416 else 1) else if m = s.2 then c b else c m) (s.2 + 1) k
        else ballN p h l c s.2 k) = true := by simpa only [ballN, now_eq] using e
    rw [List.foldl_cons, vstep]
    split_ifs at e ⊢ with h1 h2
    all_goals first | exact ih _ _ hc e | refine ih _ _ (fun m => ?_) e
    all_goals
      simp only [Fin.getElem_fin, Vector.getElem_set, Vector.getElem_setIfInBounds, eq_comm (a := m.val)]
      split_ifs
      · rfl
      · exact hc b
      · exact hc m
/-- Passes the transform of the challenge to k. -/
noncomputable def ball (p : Params) (Z : ℕ) (x : Bytes) (k : ℕ → Bool) : Bool := hash x 136 fun y =>
  ballN p ((y.take 8).flatMap fun z => (List.range 8).map z.val.testBit) (y.drop 8) (fun _ => 0) (256 - p.tau) fun f i => Nat.beq i 256 && now (nttN Z (mkq f)) k
theorem ball_spec {x k} (h : ball p zetasN x k = true) :
    ∃ c C, sampleInBall p real bnd x = some c ∧ ntt (toRq c) = P C ∧ k C = true := by
  rw [ball, hash_eq, ← funext fun z : Fin 256 => integerToBits_std z.val 8, ← bytesToBits_form, h_take _ (by omega)] at h
  obtain ⟨f, e, v⟩ := ballN_spec _ _ (.replicate _ 0, 256 - p.tau) (fun _ => 0) _ (by simp) h
  rw [Bool.and_eq_true, now_eq] at e
  refine ⟨_, _, by rw [sampleInBall_fold]; exact if_pos (Nat.eq_of_beq_eq_true e.1), ?_, e.2⟩
  rw [P_ntt]
  refine congrArg ntt (Vector.ext fun m hm => ?_)
  rw [P_getElem, dig_mkq _ hm, ← v ⟨m, hm⟩]
  simp [toRq, bnd]

/-! ## Rounding, with G = gamma2 and m cells -/

def cell (G x : ℕ) : ℕ := (x + G - 1) / (2 * G)
def useN (G m : ℕ) (h : Bool) (x : ℕ) : ℕ := now (cell G x) fun u =>
  cond h (cond (Nat.blt (u * (2 * G)) x && Nat.blt u m) ((u + 1) % m) ((u + m - 1) % m)) (u % m)
def lowOk (G m B x : ℕ) : Bool := now (cell G x) fun u =>
  cond (Nat.blt u m) (Nat.blt x (u * (2 * G) + B) && Nat.blt (u * (2 * G)) (x + B)) (Nat.blt (8380417 - x) B)
def cells (p : Params) : ℕ := (q - 1) / (2 * p.gamma2)
theorem round_spec (hp : Stock p) (r : Fq) : (highBits p r = (cell p.gamma2 r.val % cells p : ℕ)) ∧
    (∀ h, useN p.gamma2 (cells p) h r.val = (useHint p h r).toNat) ∧
    ∀ B, lowOk p.gamma2 (cells p) B r.val = true ↔ (lowBits p r).natAbs < B := by
  have v := r.val_lt
  have u : ∀ x, useHint p x r = if x ∧ lowBits p r > 0 then (highBits p r + 1) % cells p else
    if x ∧ lowBits p r ≤ 0 then (highBits p r - 1) % cells p else highBits p r := fun _ => by rw [useHint, lowBits, highBits]; rfl
  simp only [u, useN, lowOk, now_eq, Bool.cond_eq_ite, Bool.and_eq_true, Nat.blt_eq, cell, cells]
  rcases gamma2_cases hp with g | g
  · have c := dec_char (G := 95232) (.inl rfl) (by rw [g]; rfl) r
    rw [g]
    simp only [q] at v ⊢
    generalize highBits p r = a1, lowBits p r = a0, r.val = x at *
    refine ⟨by omega, fun h => by cases h <;> simp only [Bool.false_eq_true, false_and, true_and, if_true, if_false] <;>
      (try split_ifs) <;> omega, fun B => by split_ifs <;> simp only [Bool.and_eq_true, Nat.blt_eq] <;> omega⟩
  · have c := dec_char (G := 261888) (.inr rfl) (by rw [g]; rfl) r
    rw [g]
    simp only [q] at v ⊢
    generalize highBits p r = a1, lowBits p r = a0, r.val = x at *
    refine ⟨by omega, fun h => by cases h <;> simp only [Bool.false_eq_true, false_and, true_and, if_true, if_false] <;>
      (try split_ifs) <;> omega, fun B => by split_ifs <;> simp only [Bool.and_eq_true, Nat.blt_eq] <;> omega⟩
def near (B x : ℕ) : Bool := cond (Nat.ble x 4190208) (Nat.blt x B) (Nat.blt (8380417 - x) B)
theorem centre_spec (r : Fq) (B : ℕ) : (near B r.val = true ↔ (modpm r.val q).natAbs < B) ∧
    cond (Nat.ble r.val 4190208) (B - r.val) (B + (8380417 - r.val)) = ((B : ℤ) - modpm r.val q).toNat := by
  have v := r.val_lt
  simp only [near, Bool.cond_eq_ite, Nat.ble_eq, modpm, q] at v ⊢
  generalize r.val = x at *
  constructor <;> split_ifs <;> (try simp only [Nat.blt_eq]) <;> omega
theorem power2_spec (r : Fq) : (r.val + 4095) / 8192 = (power2Round r).1.toNat ∧
    4096 + (r.val + 4095) / 8192 * 8192 - r.val = (((2 ^ (d - 1) : ℕ) : ℤ) - (power2Round r).2).toNat := by
  have := power2Round_spec r
  rw [show ((2 ^ (d - 1) : ℕ) : ℤ) = 4096 from rfl]
  generalize power2Round r = y at *
  obtain ⟨a, b⟩ := y
  dsimp only at this ⊢
  omega

end Fips204.Twin
