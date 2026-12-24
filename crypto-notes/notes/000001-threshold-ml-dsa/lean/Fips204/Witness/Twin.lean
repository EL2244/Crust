import Fips204.Witness.Parts
/-! # KeyGen, Sign and Verify on natural numbers

Each twin passes its result to a test k. If the twin returns true, the definition of the standard returns that result at the real
hashes, and the test holds of it. -/
namespace Fips204.Twin
open Finset Pack
variable {n : ℕ} {p : Params}

/-- Names the table of f and records the vector that it holds. -/
theorem name_cut (f : ℕ → ℕ) {v : Vector Rq n} (e : V n f = v) {Q : (ℕ → ℕ) → Prop} (h : Q (cut n f)) : ∃ g, V n g = v ∧ Q g :=
  ⟨_, (V_cut f).trans e, h⟩
theorem val_V {g : ℕ → ℕ} {v : Vector Rq n} (e : V n g = v) (r : ℕ) (hr : r < n) (x : ℕ) (hx : x < 256) : val (g r) x = v[r][x].val := by
  rw [← e, V_get, val_eq]

noncomputable def keyT (p : Params) (Z : ℕ) (xi : Bytes) (k : (ℕ → ℕ) → Bytes → Bytes → Bool) : Bool :=
  hash (xi ++ integerToBytes p.k 1 ++ integerToBytes p.l 1) 128 fun x => matrix p (part x 0 32) fun A =>
  smalls p p.l 0 (part x 32 64) fun s1 => smalls p p.k p.l (part x 32 64) fun s2 =>
  tab p.l (fun r => nttN Z (off p.eta 24 (s1 r))) fun h =>
  tab p.k (fun r => addN (inttN Z (dot (fun s => A (p.l * r + s)) h p.l)) (off p.eta 24 (s2 r))) fun t =>
  forceB (part x 0 32 ++ enc p.k 10 fun r j => (val (t r) j + 4095) / 8192) fun pk => hash pk 64 fun tr =>
  now (bitlen (p.eta + p.eta)) fun c =>
  forceB (part x 0 32 ++ part x 96 32 ++ tr ++ enc p.l c (fun r => dig 24 (s1 r)) ++ enc p.k c (fun r => dig 24 (s2 r)) ++
    enc p.k 13 fun r j => now (val (t r) j) fun y => 4096 + (y + 4095) / 8192 * 8192 - y) (k A pk)
theorem key_spec (hp : Stock p) {xi k} (h : keyT p zetasN xi k = true) :
    ∃ A pk sk, keyGenInternal p real bnd xi = some (pk, sk) ∧
      expandA p real bnd (part sk 0 32) = some (M p.k p.l A) ∧ k A pk sk = true := by
  rw [keyT, hash_eq] at h
  obtain ⟨A, hA, h⟩ := matrix_spec h
  obtain ⟨s1, h, h1⟩ := smalls_spec hp h
  obtain ⟨s2, h, h2⟩ := smalls_spec hp h
  simp only [tab_eq, forceB_eq, hash_eq, now_eq] at h
  obtain ⟨t, et, h⟩ := name_cut (Q := fun t => k _ _ (_ ++ enc p.k 13 fun r j => 4096 + (val (t r) j + 4095) / 8192 * 8192 - val (t r) j) = true ∧
    t = cut p.k _) _ (by rw [V_add, V_intt, V_dot, V_cut, V_ntt, V_off, V_off]) ⟨h, rfl⟩
  rw [← h.2] at h
  have eu (m : ℕ) (s : ℕ → ℕ) : (U m p.eta fun r => dig 24 (s r)).toList.flatMap (bitPack · p.eta p.eta) =
      enc m (bitlen (p.eta + p.eta)) fun r => dig 24 (s r) := by
    rewrite [bitPack_fun]; exact enc_eq _ (fun x => ((p.eta : ℤ) - x).toNat) _ _ fun r _ x _ => by simp [U]
  have e1 : ((V p.k t).map (·.map fun r => (power2Round r).1)).toList.flatMap (simpleBitPack · (2 ^ (bitlen (q - 1) - d) - 1)) = _ :=
    (by rw [simpleBitPack_fun]; rfl : _ = List.flatMap (packed _ Int.toNat) _).trans <| enc_eq _ Int.toNat _ (fun r j => (val (t r) j + 4095) / 8192) fun r hr x hx => by
      rw [val_V rfl r hr x hx, (power2_spec _).1]; simp
  have e0 : ((V p.k t).map (·.map fun r => (power2Round r).2)).toList.flatMap (bitPack · (2 ^ (d - 1) - 1) (2 ^ (d - 1))) = _ :=
    (by rw [bitPack_fun]; rfl : _ = List.flatMap (packed _ fun x => (((2 ^ (d - 1) : ℕ) : ℤ) - x).toNat) _).trans <|
    enc_eq _ (fun x => (((2 ^ (d - 1) : ℕ) : ℤ) - x).toNat) _
      (fun r j => 4096 + (val (t r) j + 4095) / 8192 * 8192 - val (t r) j) fun r hr x hx => by
      rw [val_V rfl r hr x hx, (power2_spec _).2]; simp
  rw [bitlens.2.1] at e1
  rw [bitlens.2.2.2.2.2.2.1] at e0
  refine ⟨_, _, _, ?_, ?_, h.1⟩
  swap
  · have (r a b c d e : Bytes) (l : r.length = 32) : part (r ++ a ++ b ++ c ++ d ++ e) 0 32 = r := by
      simp only [List.append_assoc]; exact part_append_left _ _ l
    rw [this _ _ _ _ _ _ (part_h _ (by omega))]
    exact hA
  simp only [Nat.add_zero] at h1
  simp only [keyGenInternal, expandS, hA, h1, h2, ← et, pkEncode, skEncode, eu, e1, e0, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

/-! ## Sign -/

def bit (H x : ℕ) : Bool := Nat.beq (dig 1 H x) 1
def rows (n : ℕ) (H : ℕ → ℕ) : List Bytes := (List.range n).map fun r => (List.finRange 256).filter fun j => bit (H r) j
theorem rows_eq (H : ℕ → ℕ) (h : Vector R2 n) (e : ∀ r (_ : r < n) x (_ : x < 256), bit (H r) x = h[r][x]) :
    rows n H = h.toList.map places := List.ext_getElem (by simp [rows]) fun r a _ => by
  have hr : r < n := by simpa [rows] using a
  simp only [rows, List.getElem_map, List.getElem_range, Vector.getElem_toList, places]
  exact List.filter_congr fun j _ => e r hr j j.isLt
theorem bit_mk (f : ℕ → Bool) {x : ℕ} (hx : x < 256) : bit (mk 1 (fun x => (f x).toNat) 256) x = f x := by
  rw [bit, dig_eq, mk_eq, joined_digit (v := fun x => (f x).toNat) (fun i _ => by cases f i <;> decide) hx]
  cases f x <;> rfl
def hintBytes (p : Params) (L : List Bytes) : Bytes := L.flatten ++ List.replicate (p.omega - (L.map List.length).sum) 0 ++
  (List.range p.k).map fun i => .ofNat 256 ((L.take (i + 1)).map List.length).sum
theorem hintBytes_eq (h : Vector R2 p.k) : ((h.toList.map places).map List.length).sum = (h.toList.map (·.count true)).sum ∧
    ((h.toList.map (·.count true)).sum ≤ p.omega → hintBytes p (h.toList.map places) = hintBitPack p h) := by
  have e : List.length ∘ places = (·.count true) := funext places_length
  refine ⟨by rw [List.map_map, e], fun hw => ?_⟩
  simp only [hintBitPack_eq h hw, hintBytes, ← List.map_take, List.map_map, e, List.flatMap_def]

noncomputable def attemptT (p : Params) (Z : ℕ) (A s1 s2 t0 : ℕ → ℕ) (mu rho : Bytes) (kappa : ℕ) (k : Option Bytes → Bool) : Bool :=
  now p.gamma1 fun g => now p.gamma2 fun G => now (cells p) fun m => now (bitlen (g - 1 + g)) fun cz => now (bitlen (m - 1)) fun cw =>
  now (g - p.beta) fun Bz => now (G - p.beta) fun Br =>
  tab p.l (fun r => hashNum (rho ++ integerToBytes (kappa + r) 2) (32 * (1 + bitlen (g - 1)))) fun Y =>
  tab p.l (fun r => off g cz (Y r)) fun y => tab p.l (fun r => nttN Z (y r)) fun yh =>
  tab p.k (fun r => inttN Z (dot (fun s => A (p.l * r + s)) yh p.l)) fun w =>
  hash (mu ++ enc p.k cw fun r x => cell G (val (w r) x) % m) (p.lambda / 4) fun ct => ball p Z ct fun c =>
  tab p.l (fun r => addN (y r) (inttN Z (mulN c (s1 r)))) fun z =>
  cond (all2 p.l fun r x => near Bz (val (z r) x)) (tab p.k (fun r => subN (w r) (inttN Z (mulN c (s2 r)))) fun u =>
    cond (all2 p.k fun r x => lowOk G m Br (val (u r) x)) (tab p.k (fun r => inttN Z (mulN c (t0 r))) fun e =>
      tab p.k (fun r => addN (u r) (e r)) fun v =>
      tab p.k (fun r => mk 1 (fun x => (!Nat.beq (cell G (val (v r) x) % m) (cell G (val (u r) x) % m)).toNat) 256) fun H =>
      cond (all2 p.k (fun r x => near G (val (e r) x)) && Nat.ble ((rows p.k H).map List.length).sum p.omega)
        (k (some (ct ++ enc p.l cz (fun r x => now (val (z r) x) fun a => cond (Nat.ble a 4190208) (g - a) (g + (8380417 - a))) ++
          hintBytes p (rows p.k H)))) (k none)) (k none)) (k none)
theorem w1_eq (f : ℕ → ℕ → ℕ) (w : Vector R p.k) (h : ∀ r (_ : r < p.k) x (_ : x < 256), f r x = w[r][x].toNat) :
    enc p.k (bitlen (cells p - 1)) f = w1Encode p w := by
  rewrite [w1Encode, simpleBitPack_fun]; exact (enc_eq _ Int.toNat w f h).symm
theorem near_iff {g : ℕ → ℕ} {v : Vector Rq n} (e : V n g = v) {B : ℕ} (hB : 0 < B) :
    (all2 n fun r x => near B (val (g r) x)) = true ↔ norm (centre v) < B :=
  norm_iff _ hB _ fun r hr x hx => by rw [val_V e r hr x hx, (centre_spec _ _).1]; simp [centre]
theorem attempt_spec (hp : Stock p) {A s1 s2 t0 mu rho kappa k} (h : attemptT p zetasN A s1 s2 t0 mu rho kappa k = true) :
    ∃ x, attempt p real bnd (M p.k p.l A) (V p.l s1) (V p.k s2) (V p.k t0) mu rho kappa = some x ∧
      k (x.map fun x => sigEncode p x.1 (centre x.2.1) x.2.2) = true := by
  have pos : 0 < p.gamma1 - p.beta ∧ 0 < p.gamma2 - p.beta := by rcases hp with rfl | rfl | rfl <;> decide
  simp only [attemptT, now_eq, tab_eq, hash_eq, hashNum_eq] at h
  have ey : V p.l (cut p.l fun r => off p.gamma1 (bitlen (p.gamma1 - 1 + p.gamma1)) (cut p.l (fun r =>
      number (real.h (rho ++ integerToBytes (kappa + r) 2) (32 * (1 + bitlen (p.gamma1 - 1))))) r)) = modq (expandMask p real rho kappa) := by
    rw [V_cut, V_off, ← unpack_eq]; rfl
  generalize cut p.l (fun r => off _ _ _) = y at h ey
  have ew : V p.k (cut p.k fun r => inttN zetasN (dot (fun s => A (p.l * r + s)) (cut p.l fun r => nttN zetasN (y r)) p.l)) =
      (matrixVectorNTT (M p.k p.l A) ((V p.l y).map ntt)).map intt := by rw [V_cut, V_intt, V_dot, V_cut, V_ntt]
  generalize cut p.k (fun r => inttN _ (dot _ _ _)) = w at h ew
  rw [w1_eq _ ((V p.k w).map (·.map (highBits p))) fun r hr x hx => by
    rw [val_V rfl r hr x hx]; simp only [Vector.getElem_map, (round_spec hp _).1, Int.toNat_natCast]] at h
  obtain ⟨c, C, hc, ec, h⟩ := ball_spec h
  have ez : V p.l (cut p.l fun r => addN (y r) (inttN zetasN (mulN C (s1 r)))) =
      add (V p.l y) ((scalarVectorNTT (P C) (V p.l s1)).map intt) := by rw [V_cut, V_add, V_intt, V_mul]
  generalize cut p.l (fun r => addN _ _) = z at h ez
  have eu : V p.k (cut p.k fun r => subN (w r) (inttN zetasN (mulN C (s2 r)))) =
      sub (V p.k w) ((scalarVectorNTT (P C) (V p.k s2)).map intt) := by rw [V_cut, V_sub, V_intt, V_mul]
  generalize cut p.k (fun r => subN _ _) = u at h eu
  have ee : V p.k (cut p.k fun r => inttN zetasN (mulN C (t0 r))) = (scalarVectorNTT (P C) (V p.k t0)).map intt := by
    rw [V_cut, V_intt, V_mul]
  generalize cut p.k (fun r => inttN _ (mulN _ _)) = e at h ee
  have ev : V p.k (cut p.k fun r => addN (u r) (e r)) = add (V p.k u) (V p.k e) := by rw [V_cut, V_add]
  generalize cut p.k (fun r => addN _ _) = v at h ev
  rw [rows_eq _ (Vector.zipWith (Vector.zipWith (makeHint p)) (neg (V p.k e)) (add (V p.k u) (V p.k e))) fun r hr x hx => by
    rw [cut_eq _ hr, bit_mk _ hx, val_V ev r hr x hx, val_V rfl r hr x hx]
    simp only [neg, add, makeHint, Vector.getElem_zipWith, Vector.getElem_map, add_neg_cancel_right, (round_spec hp _).1]
    exact Bool.eq_iff_iff.2 (by rw [Bool.not_eq_true', ← Bool.not_eq_true, Nat.beq_eq, decide_eq_true_eq, ne_eq, Nat.cast_inj])] at h
  have lo : (all2 p.k fun r x => lowOk p.gamma2 (cells p) (p.gamma2 - p.beta) (val (u r) x)) = true ↔
      norm ((V p.k u).map (·.map (lowBits p))) < p.gamma2 - p.beta :=
    norm_iff _ pos.2 _ fun r hr x hx => by rw [val_V rfl r hr x hx, (round_spec hp _).2.2]; simp
  rw [← enc_eq _ (fun x => ((p.gamma1 : ℤ) - x).toNat) (centre (V p.l z)) _ fun r hr x hx => by
    rw [val_V rfl r hr x hx, (centre_spec _ _).2]; simp [centre]] at h
  simp only [Bool.cond_eq_ite, Bool.and_eq_true, near_iff rfl pos.1, near_iff rfl (show 0 < p.gamma2 by omega), lo, Nat.ble_eq,
    (hintBytes_eq _).1] at h
  simp only [attempt, ← ey, ← ew, hc, ec, ← ez, ← eu, ← ee, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  by_cases a : norm (centre (V p.l z)) < p.gamma1 - p.beta
  swap
  · rw [if_neg a] at h; rw [if_pos (by omega)]; exact ⟨_, rfl, h⟩
  by_cases b : norm ((V p.k u).map (·.map (lowBits p))) < p.gamma2 - p.beta
  swap
  · rw [if_pos a, if_neg b] at h; rw [if_pos (by omega)]; exact ⟨_, rfl, h⟩
  rw [if_pos a, if_pos b] at h
  rw [if_neg (by omega)]
  split at h
  · next c => rw [(hintBytes_eq _).2 c.2] at h; exact ⟨_, if_neg (not_or.2 ⟨not_le.2 c.1, not_lt.2 c.2⟩), by rw [Option.map_some, sigEncode, bitPack_fun]; exact h⟩
  · next c => exact ⟨_, if_pos ((not_and_or.1 c).imp not_lt.1 not_le.1), h⟩

noncomputable def loop (l : ℕ) (f : ℕ → (Option Bytes → Bool) → Bool) (k : Bytes → Bool) (n : ℕ) : ℕ → Bool :=
  n.rec (fun _ => false) fun _ r kappa => f kappa fun o => o.rec (now (kappa + l) r) k
theorem loop_spec {α : Type} {f k} {g : ℕ → Option (Option α)} {e : α → Bytes}
    (hf : ∀ kappa k, f kappa k = true → ∃ x, g kappa = some x ∧ k (x.map e) = true) (n kappa : ℕ) (h : loop p.l f k n kappa = true) :
    ∃ a, attempts p g n kappa = some a ∧ k (e a) = true := by
  induction n generalizing kappa with
  | zero => cases h
  | succ n ih =>
    obtain ⟨x, a, b⟩ := hf _ _ h
    rw [attempts, a]
    cases x with
    | none => exact ih _ ((now_eq _ _).symm.trans b)
    | some x => exact ⟨x, rfl, b⟩
noncomputable def signT (p : Params) (Z : ℕ) (A : ℕ → ℕ) (sk mu rnd : Bytes) (k : Bytes → Bool) : Bool :=
  now (32 * bitlen (2 * p.eta)) fun m => now (bitlen (p.eta + p.eta)) fun c => now (num sk) fun S =>
  tab p.l (fun i => piece S (128 + m * i) m) fun a => tab p.l (fun i => nttN Z (off p.eta c (a i))) fun s1 =>
  tab p.k (fun i => piece S (128 + m * (p.l + i)) m) fun a => tab p.k (fun i => nttN Z (off p.eta c (a i))) fun s2 =>
  tab p.k (fun i => piece S (128 + m * (p.l + p.k) + 32 * d * i) (32 * d)) fun a =>
  tab p.k (fun i => nttN Z (off 4096 13 (a i))) fun t0 =>
  hash (part sk 32 32 ++ rnd ++ mu) 64 fun rho => loop p.l (attemptT p Z A s1 s2 t0 mu rho) k 8 0
theorem sign_spec (hp : Stock p) {A sk mu rnd k} (hA : expandA p real bnd (part sk 0 32) = some (M p.k p.l A))
    (h : signT p zetasN A sk mu rnd k = true) :
    ∃ s, signMu p real bnd sk mu rnd = some s ∧ k s = true := by
  simp only [signT, now_eq, tab_eq, num_eq, piece_eq] at h
  rw [hash_eq] at h
  have e0 := unpack_eq (n := p.k) (fun i => part sk (128 + 32 * bitlen (2 * p.eta) * (p.l + p.k) + 32 * d * i) (32 * d))
    (2 ^ (d - 1) - 1) (2 ^ (d - 1))
  rw [bitlens.2.2.2.2.2.2.1, show U p.k (2 ^ (d - 1)) = U p.k 4096 from rfl] at e0
  have e1 := unpack_eq (n := p.l) (fun i => part sk (128 + 32 * bitlen (2 * p.eta) * i) (32 * bitlen (2 * p.eta))) p.eta p.eta
  have e2 := unpack_eq (n := p.k) (fun i => part sk (128 + 32 * bitlen (2 * p.eta) * (p.l + i)) (32 * bitlen (2 * p.eta))) p.eta p.eta
  generalize cut p.k (fun r => number (part sk (_ + 32 * d * r) _)) = t0 at h e0
  generalize cut p.k (fun r => number _) = s2 at h e2
  generalize cut p.l (fun r => number _) = s1 at h e1
  obtain ⟨x, e, h⟩ := loop_spec (e := fun x : Bytes × Vector Rq p.l × Vector R2 p.k => sigEncode p x.1 (centre x.2.1) x.2.2) (fun _ _ h => attempt_spec hp h) 8 0 h
  rw [V_cut, V_cut, V_cut, V_ntt, V_ntt, V_ntt, V_off, V_off, V_off] at e
  refine ⟨_, ?_, h⟩
  simp only [signMu, skDecode, hA, show bnd.tries = 8 from rfl, e0, e1, e2, e, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

/-! ## Verify -/

theorem dig_byte (y : Bytes) (j : ℕ) : dig 8 (number y) j = (y.getD j 0).val := by
  rw [dig_eq, ← pow256]
  by_cases h : j < y.length
  · rw [show 2 ^ 8 = 256 from rfl, number_byte y j h]; simp [h]
  · rw [Nat.div_eq_of_lt ((number_lt y).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))]; simp [not_lt.1 h]
def first (p : Params) (Y i : ℕ) : ℕ := cond (Nat.beq i 0) 0 (dig 8 Y (p.omega + (i - 1)))
noncomputable def hinted (p : Params) (Y : ℕ) : Bool :=
  allN p.k (fun i => now (first p Y i) fun a => now (dig 8 Y (p.omega + i)) fun b => Nat.ble a b && Nat.ble b p.omega &&
    allN p.omega fun j => !(Nat.blt a j && Nat.blt j b) || Nat.blt (dig 8 Y (j - 1)) (dig 8 Y j)) &&
  allN p.omega fun j => Nat.blt j (first p Y p.k) || Nat.beq (dig 8 Y j) 0
theorem first_eq (y : Bytes) (i : ℕ) : first p (number y) i = firstOf p y i := by
  cases i <;> simp [first, firstOf, lastOf, dig_byte, Nat.beq]
theorem hinted_iff (y : Bytes) : hinted p (number y) = true ↔ Hinted p y := by
  simp only [hinted, now_eq, first_eq, dig_byte, Bool.and_eq_true, Bool.or_eq_true, allN_iff, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq,
    Bool.not_eq_true', ← Bool.not_eq_true, Hinted, lastOf]
  constructor
  · rintro ⟨a, b⟩
    exact ⟨fun i hi => (a i hi).1, fun i hi j u v => ((a i hi).2 j (by have := (a i hi).1.2; omega)).resolve_left (not_not.2 ⟨u, v⟩),
      fun j u v => (b j v).resolve_left (by omega)⟩
  · rintro ⟨a, b, c⟩
    exact ⟨fun i hi => ⟨a i hi, fun j _ => or_iff_not_imp_left.2 fun u => b i hi j (not_not.1 u).1 (not_not.1 u).2⟩,
      fun j hj => or_iff_not_imp_left.2 fun u => c j (by omega) hj⟩
theorem t1_eq (pk : Bytes) : V p.k (fun i => mkq fun x => dig 10 (number (part pk (32 + 320 * i) 320)) x * 8192) =
    modq ((pkDecode p pk).2.map (·.map (· * 2 ^ d))) := Vector.ext fun i hi => Vector.ext fun j hj => by
  have := simpleBitUnpack_get (part pk (32 + 320 * i) 320) (2 ^ (bitlen (q - 1) - d) - 1) ⟨j, hj⟩
  rw [bitlens.2.1] at this
  simp only [Fin.getElem_fin] at this
  rw [V_get, P_getElem, dig_mkq _ hj, dig_eq]
  simp only [modq, toRq, pkDecode, Vector.getElem_map, Vector.getElem_ofFn, show 32 * (bitlen (q - 1) - d) = 320 by decide +kernel, this]
  push_cast; rfl
noncomputable def verifyT (p : Params) (Z : ℕ) (pk mu sig : Bytes) (v : Bool) : Bool :=
  now p.gamma1 fun g => now p.gamma2 fun G => now (cells p) fun m => now (bitlen (g - 1 + g)) fun cz => now (bitlen (m - 1)) fun cw =>
  now (g - p.beta) fun B => now (32 * (1 + bitlen (g - 1))) fun n => now (num pk) fun T => now (num sig) fun S =>
  cond (Nat.beq (len pk) p.pkLen && Nat.beq (len sig) p.sigLen)
    (now (piece S (p.lambda / 4 + n * p.l) (p.omega + p.k)) fun Y => cond (hinted p Y)
      (matrix p (part pk 0 32) fun A => ball p Z (part sig 0 (p.lambda / 4)) fun c =>
        tab p.l (fun i => piece S (p.lambda / 4 + n * i) n) fun z => tab p.l (fun i => nttN Z (off g cz (z i))) fun zh =>
        tab p.k (fun i => now (piece T (32 + 320 * i) 320) fun t =>
          inttN Z (subN (dot (fun s => A (p.l * i + s)) zh p.l) (mulN c (nttN Z (mkq fun x => dig 10 t x * 8192))))) fun w =>
        hash (mu ++ enc p.k cw fun r => now (first p Y r) fun a => now (dig 8 Y (p.omega + r) - a) fun n x =>
          useN G m (!allN n fun j => !Nat.beq (dig 8 Y (a + j)) x) (val (w r) x)) (p.lambda / 4) fun ct =>
        (all2 p.l (fun r x => now (dig cz (z r) x) fun a => Nat.blt a (g + B) && Nat.blt g (a + B)) &&
          decide (part sig 0 (p.lambda / 4) = ct)) == v) (!v)) (!v)
theorem verify_spec (hp : Stock p) {pk mu sig v} (h : verifyT p zetasN pk mu sig v = true) : verifyMu p real bnd pk mu sig = some v := by
  have pos : 0 < p.gamma1 - p.beta := by rcases hp with rfl | rfl | rfl <;> decide
  simp only [verifyT, now_eq, num_eq, piece_eq, len_eq, Bool.cond_eq_ite, Bool.and_eq_true, Nat.beq_eq] at h
  unfold verifyMu
  split_ifs at h with a b <;> try rw [hinted_iff] at b
  · obtain ⟨H, eH, tH⟩ := (hintBitUnpack_cases _).1 b
    obtain ⟨A, hA, h⟩ := matrix_spec h
    obtain ⟨c, C, hc, ec, h⟩ := ball_spec h
    simp only [tab_eq, hash_eq, beq_iff_eq] at h
    have et := t1_eq (p := p) pk
    have ez := unpack_eq (n := p.l) (fun i => part sig (p.lambda / 4 + 32 * (1 + bitlen (p.gamma1 - 1)) * i)
      (32 * (1 + bitlen (p.gamma1 - 1)))) (p.gamma1 - 1) p.gamma1
    generalize cut p.l (fun r => number _) = z at h ez
    obtain ⟨w, ew, hw⟩ := name_cut (Q := fun w => w = cut p.k fun i => inttN zetasN (subN (dot (fun s => A (p.l * i + s))
      (cut p.l fun i => nttN zetasN (off p.gamma1 (bitlen (p.gamma1 - 1 + p.gamma1)) (z i))) p.l)
      (mulN C (nttN zetasN (mkq fun x => dig 10 (number (part pk (32 + 320 * i) 320)) x * 8192))))) _
      (by rw [V_intt, V_sub, V_dot, V_mul, V_cut, V_ntt, V_ntt, V_off, et]) rfl
    rw [← hw, w1_eq _ (Vector.zipWith (Vector.zipWith (useHint p)) H (V p.k w)) fun r hr x hx => by
      rw [val_V rfl r hr x hx, (round_spec hp _).2.1, Vector.getElem_zipWith, Vector.getElem_zipWith]
      congr 2
      refine Bool.eq_iff_iff.2 (Iff.trans ?_ (tH ⟨r, hr⟩ ⟨x, hx⟩).symm)
      simp only [Bool.not_eq_true', ← Bool.not_eq_true, allN_iff, Nat.beq_eq, first_eq, dig_byte, not_forall, not_not, lastOf]
      exact ⟨fun ⟨j, a, b⟩ => ⟨_, by omega, by omega, Fin.ext b⟩, fun ⟨j, a, b, c⟩ =>
        ⟨j - _, Nat.sub_lt_sub_right a b, by rw [Nat.add_sub_cancel' a, c]⟩⟩] at h
    rw [if_neg (by omega)]
    simp only [sigDecode, eH, ez, show (pkDecode p pk).1 = part pk 0 32 from by rewrite [Fips204.pkDecode_fun]; rfl, hA, hc, ec, ← ew, Option.bind_eq_bind,
      Option.bind_some, Option.pure_def, ← h]
    refine congrArg some (Bool.eq_iff_iff.2 ?_)
    rw [decide_eq_true_eq, Bool.and_eq_true, decide_eq_true_eq, norm_iff _ pos _ fun r hr x hx => ?_]
    simp only [U, Vector.getElem_ofFn, Bool.and_eq_true, Nat.blt_eq]; omega
  · rw [if_neg (by omega), (Bool.not_eq_true' v).mp h]
    simp only [sigDecode, (hintBitUnpack_cases _).2 b]; rfl
  · rw [if_pos (by omega), (Bool.not_eq_true' v).mp h]; rfl

end Fips204.Twin
