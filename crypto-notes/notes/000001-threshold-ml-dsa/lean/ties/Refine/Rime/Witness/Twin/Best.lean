import Refine.Rime.Witness.Twin.Base
import Refine.Rime.Witness.Twin.BestLanes
/-! # The offset of least score

The costs of all turns of the first column beside one value u are made side by side. The product with the places at which the
sum has the value u then adds them up for all offsets at once. -/
namespace RimeTwin
open Common Finset Fips204.Twin Fips204.Pack ShortLived.Packed
open Fips204 (joined_digit)
open Rime (co turn least Phases)

/-- Value m of the 512 values a, -a of row r, as a number up to 2^16. -/
def ext (a r m : ℕ) : ℕ := cond (Nat.blt m 256) (dig 16 a (Nat.add (Nat.mul 256 r) m))
  (Nat.sub 65536 (dig 16 a (Nat.sub (Nat.add (Nat.mul 256 r) m) 256)))
def coN (v : ℕ) : ℕ := Nat.mod (Nat.div (Nat.add v 8) 16) 256
/-- The coarse phase of the sum under the turn i of the second column, and that of the first column in reverse order. -/
def xN (w a1 r i k : ℕ) : ℕ :=
  Nat.xor (coN (Nat.add (dig 16 w (Nat.add (Nat.mul 256 r) k)) (now (Nat.mod (Nat.sub (Nat.add k 512) i) 512) (ext a1 r)))) 128
def yN (a0 r j : ℕ) : ℕ := coN (now (Nat.mod (Nat.sub 767 j) 512) (ext a0 r))
/-- Bit t of each lane. O has a one in each lane. -/
def bitN (O z t : ℕ) : ℕ := Nat.land (Nat.shiftRight z t) O
def partN (O d t : ℕ) : ℕ := Nat.shiftLeft (Nat.land d (Nat.mul 63 (bitN O d t))) t
def squareN (O d : ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.add (partN O d 0) (partN O d 1)) (Nat.add (partN O d 2) (partN O d 3))) (Nat.add (partN O d 4) (partN O d 5))
def tentN (O h : ℕ) : ℕ := now (bitN O h 5) fun b =>
  Nat.land (Nat.add (Nat.xor h (Nat.mul 63 b)) b) (Nat.mul 63 (Nat.sub O (bitN O (Nat.add h (Nat.mul 192 O)) 8)))
/-- The cost of each lane of y beside the value u. -/
def costN (O y u : ℕ) : ℕ := now (Nat.land (Nat.add y (Nat.mul (Nat.add u 32) O)) (Nat.mul 255 O)) fun h => now (tentN O h) (squareN O)
/-- A one in each lane of x that holds u. -/
def sameN (O x u : ℕ) : ℕ := Nat.sub O (bitN O (Nat.add (Nat.xor x (Nat.mul u O)) (Nat.mul 255 O)) 8)
/-- The score of the offset 512 i + e stands in lane 1024 i + e + 255. -/
noncomputable def scores (w a0 a1 : ℕ) : ℕ := now (mk 24576 (fun _ => mk 24 (fun _ => 1) 1024) 8) fun O =>
  now (mk 24576 (fun _ => mk 24 (fun _ => 1) 256) 8) fun M => now (mk 24 (fun _ => 1) 768) fun O' =>
  sumN 6 fun r => now (mk 24 (yN a0 r) 768) fun y => now (mk 24576 (fun i => mk 24 (xN w a1 r i) 256) 8) fun x =>
    sumN 256 fun u => Nat.mul (Nat.land (sameN O x u) M) (costN O' y u)
/-- The offset κ has the score m, those before it have a larger one, and none has a smaller one. -/
noncomputable def bestIs (w a0 a1 κ m : ℕ) : Bool := now (scores w a0 a1) fun N => allN 8 fun i => allN 512 fun e =>
  now (dig 24 N (Nat.add (Nat.add (Nat.mul 1024 i) e) 255)) fun s => now (Nat.add (Nat.mul 512 i) e) fun j =>
    cond (Nat.blt j κ) (Nat.blt m s) (cond (Nat.beq j κ) (Nat.beq m s) (Nat.ble m s))

/-! ## Lanes -/
section
variable {n : ℕ} {f : ℕ → ℕ}
theorem fits_of (b : ℕ) (hb : b < 2 ^ 24) (h : ∀ j < n, f j ≤ b) : Fits n f := fun j hj => (h j hj).trans_lt hb
theorem bitN_le (z t : ℕ) : bitN 1 z t ≤ 1 := Nat.and_le_right
theorem bitN_lanes (h : Fits n f) {t : ℕ} (ht : t < 24) :
    bitN (joined 24 (fun _ => 1) n) (joined 24 f n) t = joined 24 (fun j => bitN 1 (f j) t) n := lanes_bit h ht
theorem partN_lanes (h : Fits n f) {t : ℕ} (ht : t < 24) :
    partN (joined 24 (fun _ => 1) n) (joined 24 f n) t = joined 24 (fun j => partN 1 (f j) t) n := by
  show (joined 24 f n &&& 63 * bitN _ _ t) <<< t = joined 24 (fun j => (f j &&& 63 * bitN 1 (f j) t) <<< t) n
  rw [bitN_lanes h ht, lanes_mul, lanes_and h (fits_of 63 (by decide) fun j _ => by have := bitN_le (f j) t; omega), Nat.shiftLeft_eq,
    mul_comm, lanes_mul]
  simp only [Nat.shiftLeft_eq, mul_comm]
theorem squareN_lanes (h : Fits n f) : squareN (joined 24 (fun _ => 1) n) (joined 24 f n) = joined 24 (fun j => squareN 1 (f j)) n := by
  simp (disch := decide) only [squareN, Nat.add_eq, partN_lanes h, lanes_add]
theorem tentN_lanes (h : ∀ j < n, f j ≤ 255) :
    tentN (joined 24 (fun _ => 1) n) (joined 24 f n) = joined 24 (fun j => tentN 1 (f j)) n := by
  have x (j) (hj : j < n) : f j ^^^ 63 * bitN 1 (f j) 5 < 2 ^ 8 :=
    Nat.xor_lt_two_pow (by have := h j hj; omega) (by have := bitN_le (f j) 5; omega)
  simp only [tentN, now_eq]
  show ((joined 24 f n ^^^ 63 * bitN _ _ 5) + bitN _ _ 5) &&& 63 * (_ - bitN _ (joined 24 f n + 192 * _) 8) = _
  rw [bitN_lanes (fits_of 255 (by decide) h) (by decide), lanes_mul, lanes_mul, lanes_add,
    lanes_xor (fits_of 255 (by decide) h) (fits_of 63 (by decide) fun j _ => by have := bitN_le (f j) 5; omega), lanes_add,
    bitN_lanes (fits_of 447 (by decide) fun j hj => by have := h j hj; omega) (by decide), lanes_sub fun j _ => bitN_le .., lanes_mul,
    lanes_and (fits_of 256 (by decide) fun j hj => by have := x j hj; have := bitN_le (f j) 5; omega)
      (fits_of 63 (by decide) fun j _ => by omega)]
  rfl
theorem costN_lanes (h : ∀ j < n, f j < 256) {u : ℕ} (hu : u < 256) :
    costN (joined 24 (fun _ => 1) n) (joined 24 f n) u = joined 24 (fun j => costN 1 (f j) u) n := by
  simp only [costN, now_eq]
  show squareN _ (tentN _ ((joined 24 f n + (u + 32) * _) &&& 255 * _)) = _
  rw [lanes_mul, lanes_mul, lanes_add, lanes_and (fits_of 600 (by decide) fun j hj => by have := h j hj; omega)
    (fits_of 255 (by decide) fun j _ => by omega), tentN_lanes fun j _ => Nat.and_le_right,
    squareN_lanes (fits_of 63 (by decide) fun j _ => by rw [tentN, now_eq]; exact Nat.and_le_right.trans (by simp only [Nat.mul_eq, Nat.sub_eq]; omega))]
  rfl
theorem sameN_lanes (h : ∀ j < n, f j < 256) {u : ℕ} (hu : u < 256) :
    sameN (joined 24 (fun _ => 1) n) (joined 24 f n) u = joined 24 (fun j => if f j = u then 1 else 0) n := by
  have x (j) (hj : j < n) : f j ^^^ u * 1 < 2 ^ 8 := Nat.xor_lt_two_pow (h j hj) (by omega)
  show _ - bitN _ ((joined 24 f n ^^^ u * _) + 255 * _) 8 = _
  rw [lanes_mul, lanes_mul, lanes_xor (fits_of 255 (by decide) fun j hj => by have := h j hj; omega) (fits_of 255 (by decide) fun j _ => by omega),
    lanes_add, bitN_lanes (fits_of 600 (by decide) fun j hj => by have := x j hj; omega) (by decide), lanes_sub fun j _ => bitN_le ..]
  refine joined_congr fun j hj => ?_
  have := x j hj
  have e : f j ^^^ u * 1 = 0 ↔ f j = u := by rw [mul_one, Nat.xor_eq_zero_iff]
  show 1 - (((f j ^^^ u * 1) + 255 * 1) >>> 8 &&& 1) = _
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  split_ifs with c
  · rw [e.2 c]
  · have := e.not.2 c; omega
theorem rows_mul (b c : ℕ) : joined b f n * c = joined b (fun i => f i * c) n :=
  (sum_mul ..).trans (sum_congr rfl fun _ _ => mul_right_comm ..)
theorem rows_short (F : ℕ → ℕ → ℕ) : joined 24576 (fun i => joined 24 (F i) 256) n =
    joined 24 (fun l => if l % 1024 < 256 then F (l / 1024) (l % 1024) else 0) (1024 * n) := by
  rw [← lanes_rows fun i k => if k < 256 then F i k else 0]
  refine joined_congr fun i _ => ?_
  rw [show 1024 = 256 + 768 from rfl, joined_add, joined_congr (w := fun _ => 0) (m := 768) fun k _ => if_neg (by omega),
    joined_congr (w := F i) (m := 256) fun k hk => if_pos hk]
  simp only [joined, zero_mul, sum_const_zero, mul_zero, add_zero]
/-- The test on rows of 256 values, which stand 1,024 lanes apart. -/
theorem sameN_rows {F : ℕ → ℕ → ℕ} (h : ∀ i k, F i k < 256) {u : ℕ} (hu : u < 256) :
    Nat.land (sameN (joined 24576 (fun _ => joined 24 (fun _ => 1) 1024) n) (joined 24576 (fun i => joined 24 (F i) 256) n) u)
      (joined 24576 (fun _ => joined 24 (fun _ => 1) 256) n) = joined 24576 (fun i => joined 24 (fun k => if F i k = u then 1 else 0) 256) n := by
  rw [lanes_rows fun _ _ => 1, rows_short, rows_short fun _ _ => 1, rows_short fun i k => if F i k = u then 1 else 0,
    sameN_lanes (fun j _ => by split_ifs; exacts [h .., by decide]) hu]
  refine (lanes_and (fits_of 1 (by decide) fun j _ => by split_ifs <;> decide) (fits_of 1 (by decide) fun j _ => by split_ifs <;> decide)).trans
    (joined_congr fun j _ => ?_)
  split_ifs <;> rfl
end
/-- The cost of a coarse phase g. -/
def cost (g : ℕ) : ℕ := if g < 32 then (32 - g) ^ 2 else (g - 224) ^ 2
theorem costN_one (y u : ℕ) : costN 1 y u = cost ((u + y) % 256) := by
  have all : ∀ g < 256, squareN 1 (tentN 1 ((g + 32) % 256)) = cost g := by decide +kernel
  simp only [costN, now_eq]
  show squareN 1 (tentN 1 ((y + (u + 32) * 1) &&& (2 ^ 8 - 1))) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, ← all _ (Nat.mod_lt _ (by decide)), show (y + (u + 32) * 1) % 2 ^ 8 = ((u + y) % 256 + 32) % 256 by omega]
theorem cost_le : ∀ g < 256, cost g ≤ 1024 := by decide +kernel
theorem cost_eq : ∀ g : ℕ, g < 256 → max ((32 : ℕ) - |if (g : ℤ) < 128 then (g : ℤ) else g - 256|) 0 ^ 2 = (cost g : ℤ) := by decide +kernel

/-! ## All scores -/
theorem coN_lt (v : ℕ) : coN v < 256 := Nat.mod_lt _ (by decide)
theorem xN_lt (w a r i k : ℕ) : xN w a r i k < 256 := Nat.xor_lt_two_pow (n := 8) (coN_lt _) (by decide)
/-- What lane P of row i holds. -/
def lane (w a0 a1 i P : ℕ) : ℕ := ∑ r ∈ range 6, ∑ k ∈ range 256,
  if k ≤ P ∧ P - k < 768 then cost ((xN w a1 r i k + yN a0 r (P - k)) % 256) else 0
theorem scores_eq (w a0 a1 : ℕ) : scores w a0 a1 = joined 24 (fun l => lane w a0 a1 (l / 1024) (l % 1024)) (1024 * 8) := by
  simp only [scores, now_eq, mk_eq, sumN_eq, Nat.mul_eq]
  have one (r u : ℕ) (hu : u ∈ range 256) : Nat.land (sameN (joined 24576 (fun _ => joined 24 (fun _ => 1) 1024) 8)
      (joined 24576 (fun i => joined 24 (xN w a1 r i) 256) 8) u) (joined 24576 (fun _ => joined 24 (fun _ => 1) 256) 8) *
      costN (joined 24 (fun _ => 1) 768) (joined 24 (yN a0 r) 768) u =
      joined 24 (fun l => ∑ k ∈ range 256, if k ≤ l % 1024 ∧ l % 1024 - k < 768 then
        (if xN w a1 r (l / 1024) k = u then 1 else 0) * cost ((u + yN a0 r (l % 1024 - k)) % 256) else 0) (1024 * 8) := by
    rw [sameN_rows (xN_lt w a1 r) (mem_range.1 hu), rows_mul, ← lanes_rows fun i P => ∑ k ∈ range 256, if k ≤ P ∧ P - k < 768 then
      (if xN w a1 r i k = u then 1 else 0) * cost ((u + yN a0 r (P - k)) % 256) else 0]
    refine joined_congr fun i hi => ?_
    rw [costN_lanes (f := yN a0 r) (fun j _ => coN_lt _) (mem_range.1 hu), lanes_prod]
    simp only [costN_one]
  rw [sum_congr rfl fun r _ => (sum_congr rfl (one r)).trans (lanes_sum ..), lanes_sum]
  refine joined_congr fun l _ => sum_congr rfl fun r _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  split_ifs
  · simp only [ite_mul, one_mul, zero_mul, sum_ite_eq, mem_range, xN_lt, if_true]
  · exact sum_const_zero
theorem lane_lt (w a0 a1 i P : ℕ) : lane w a0 a1 i P < 2 ^ 24 := by
  refine (sum_le_card_nsmul _ _ (256 * 1024) fun r _ => (sum_le_card_nsmul _ _ 1024 fun k _ => ?_).trans (by simp)).trans_lt (by simp)
  split_ifs
  exacts [cost_le _ (Nat.mod_lt _ (by decide)), Nat.zero_le _]

/-! ## The model's scores -/
theorem co_cast (v : ℕ) : co (v : ZMod (2 ^ 16)) = coN v := by
  rw [co, show (8 : ZMod (2 ^ 16)) = (8 : ℕ) from rfl, ← Nat.cast_add, ZMod.val_natCast]
  show (v + 8) % 2 ^ 16 / 16 % 256 = (v + 8) / 16 % 256
  omega
theorem turn_ext (a : ℕ) {e : ℕ} (he : e < 512) (r : Fin 6) (k : Fin 256) :
    turn (rests (2 ^ 16) 6 16 a) e (finProdFinEquiv (r, k)) = (ext a r ((k + 512 - e) % 512) : ℕ) := by
  have := k.isLt
  have lt (i) : dig 16 a i ≤ 65536 := (Nat.mod_lt _ (by decide)).le
  simp only [turn, (parts r k).1, (parts r k).2, rests, finProdFinEquiv_apply_val, Fin.val_sub, Fin.val_ofNat, ext, Bool.cond_eq_ite,
    Nat.blt_eq, Nat.add_eq, Nat.mul_eq, Nat.sub_eq, bne_iff_ne, ne_eq, decide_eq_decide]
  have neg (i) : ((65536 - dig 16 a i : ℕ) : ZMod (2 ^ 16)) = -(dig 16 a i : ℕ) := by
    rw [Nat.cast_sub (lt _), show ((65536 : ℕ) : ZMod (2 ^ 16)) = 0 from ZMod.natCast_self _, zero_sub]
  rw [Nat.cast_ite, neg]
  by_cases c : k.val < e % 256 <;> by_cases d : 256 ≤ e <;>
    simp only [c, d, iff_self, iff_true, iff_false, not_true, not_false_iff, if_true, if_false]
  · rw [if_pos (by omega), show 256 * r.val + (k + 512 - e) % 512 = (256 - e % 256 + k) % 256 + 256 * r by omega]
  · rw [if_neg (by omega), show 256 * r.val + (k + 512 - e) % 512 - 256 = (256 - e % 256 + k) % 256 + 256 * r by omega]
  · rw [if_neg (by omega), show 256 * r.val + (k + 512 - e) % 512 - 256 = (256 - e % 256 + k) % 256 + 256 * r by omega]
  · rw [if_pos (by omega), show 256 * r.val + (k + 512 - e) % 512 = (256 - e % 256 + k) % 256 + 256 * r by omega]
theorem score_eq (w a0 a1 : ℕ) (κ : Fin 4096) : (∑ p, let g : ℤ := (((co ((phasesOf w a0 a1).a κ p) ^^^ 128) + co ((phasesOf w a0 a1).b κ p)) % 256 : ℕ)
    max ((32 : ℕ) - |if g < 128 then g else g - 256|) 0 ^ 2) = lane w a0 a1 (κ / 512) (κ % 512 + 255) := by
  have := κ.isLt
  rw [lane, Nat.cast_sum, sum_range, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun r _ => ?_
  rw [Nat.cast_sum, sum_range]
  refine sum_congr rfl fun k _ => ?_
  have := k.isLt
  have v (N) : (fun p : Fin (6 * 256) => (Vector.ofFn (rests (2 ^ 16) 6 16 N))[p]) = rests (2 ^ 16) 6 16 N :=
    funext fun p => Vector.getElem_ofFn ..
  dsimp only
  rw [cost_eq _ (Nat.mod_lt _ (by decide : 0 < 256)), if_pos (by omega)]
  simp only [Phases.a, Phases.b, phasesOf, v, congrFun (v w)]
  rw [turn_ext _ (by omega), turn_ext _ (by omega), rests, ← Nat.cast_add, co_cast, co_cast, xN, yN, now_eq, now_eq, finProdFinEquiv_apply_val,
    add_comm k.val, show (k.val + 512 - κ.val % 512) % 512 = Nat.mod (Nat.sub 767 (κ.val % 512 + 255 - k.val)) 512 from by
      show _ = (767 - (κ.val % 512 + 255 - k.val)) % 512; omega]
  rfl
theorem least_at {n : ℕ} (f : Fin n → ℤ) (κ : Fin n) (lo : ∀ j < κ, f κ < f j) (hi : ∀ j, f κ ≤ f j) : least (List.finRange n) f = some κ := by
  have after (l : List (Fin n)) : l.foldl (fun b a => some (b.elim a fun b => if f a < f b then a else b)) (some κ) = some κ := by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.foldl_cons, Option.elim_some, if_neg (hi a).not_gt, ih]
  have before (l : List (Fin n)) (h : ∀ j ∈ l, j < κ) (b : Option (Fin n)) (hb : ∀ j ∈ b, j < κ) :
      ∀ j ∈ l.foldl (fun b a => some (b.elim a fun b => if f a < f b then a else b)) b, j < κ := by
    induction l generalizing b with
    | nil => exact hb
    | cons a l ih =>
      refine ih (fun j m => h j (.tail _ m)) _ fun j e => ?_
      obtain rfl := Option.some.inj e
      have ha := h a (.head _)
      cases b with
      | none => exact ha
      | some c => rw [Option.elim_some]; split_ifs; exacts [ha, hb c rfl]
  have lt : κ.val < (List.finRange n).length := by simp
  rw [least, ← List.take_append_drop κ (List.finRange n), List.drop_eq_getElem_cons lt, List.foldl_append, List.foldl_cons,
    show (List.finRange n)[κ.val] = κ by simp]
  generalize e : List.foldl _ none _ = b
  have := before ((List.finRange n).take κ) (fun j m => by
    obtain ⟨i, hi, rfl⟩ := List.mem_take_iff_getElem.1 m
    simpa [Fin.lt_def] using (lt_min_iff.1 hi).1) none nofun
  rw [e] at this
  cases b with
  | none => exact after _
  | some c => rw [Option.elim_some, if_pos (lo c (this c rfl))]; exact after _
theorem bestIs_spec {w a0 a1 m : ℕ} {κ : Fin 4096} (h : bestIs w a0 a1 κ m = true) : (phasesOf w a0 a1).best 21372 = κ := by
  have r : ((21372 ^ 2 + 49 * 2 ^ 26 / 12).sqrt * 24 / 10 * 4096 + q / 2) / q = 32 := by decide +kernel
  have s (j : Fin 4096) : let s := lane w a0 a1 (j / 512) (j % 512 + 255)
      if j.val < κ.val then m < s else if j.val = κ.val then m = s else m ≤ s := by
    have := j.isLt
    rw [bestIs, now_eq, allN_iff] at h
    have := allN_iff _ |>.1 (h (j / 512) (by omega)) (j % 512) (by omega)
    rw [now_eq, now_eq, scores_eq, dig_eq, joined_digit (fun l _ => lane_lt ..) (by simp only [Nat.add_eq, Nat.mul_eq]; omega)] at this
    simp only [Nat.add_eq, Nat.mul_eq, Nat.div_add_mod, Bool.cond_eq_ite, Nat.blt_eq, Nat.beq_eq,
      show (1024 * (j.val / 512) + j.val % 512 + 255) / 1024 = j.val / 512 by omega,
      show (1024 * (j.val / 512) + j.val % 512 + 255) % 1024 = j.val % 512 + 255 by omega] at this
    dsimp only
    split_ifs at this ⊢ <;> simpa using this
  have own := s κ
  simp only [lt_irrefl, if_false, if_true] at own
  simp only [Phases.best, r, score_eq, Fin.getElem_fin, Vector.getElem_ofFn]
  rw [least_at _ κ (fun j c => ?_) fun j => ?_, Option.getD_some]
  all_goals
    have := s j
    dsimp only at this ⊢
    split_ifs at this <;> omega
end RimeTwin
