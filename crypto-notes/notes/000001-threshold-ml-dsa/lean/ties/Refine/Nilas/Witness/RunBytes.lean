import Refine.Nilas.Witness.Run
import Refine.Nilas.Proof.Bridge
import Common.Tools.Encoding
/-! # Bytes that the crate writes, read back -/
noncomputable section
namespace Refine.Nilas.Witness
open Aeneas Aeneas.Std Result Common Rust Finset

theorem number_append (x y : Bytes) : number (x ++ y) = number x + 256 ^ x.length * number y := by
  induction x with
  | nil => simp [number]
  | cons a x ih => rw [List.cons_append, number_cons, number_cons, ih, List.length_cons, pow_succ]; ring
theorem bitPack_le {n : ℕ} (b : ℕ) (v : Fin n → ℕ) : bitPack b v = le (n * b / 8) (∑ i, v i * 2 ^ (b * i)) := by
  refine List.ext_getElem (by simp [bitPack]) fun j h1 h2 => ?_
  simp [bitPack, le]
theorem number_bitPack {n b : ℕ} (v : Fin n → ℕ) (h8 : n * b / 8 * 8 = n * b) (hv : ∀ i, v i < 2 ^ b) :
    number (bitPack b v) = ∑ i, v i * 2 ^ (b * i) := by
  rw [bitPack_le, number_le]
  apply Nat.mod_eq_of_lt
  have hp : (2 ^ b) ^ n = 256 ^ (n * b / 8) := by
    rw [← pow_mul, show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul, mul_comm 8, h8, mul_comm]
  rw [← hp, Common.bitPack_sum]
  exact Digits.sum_lt (Digits.nth_lt (by positivity) hv) n
theorem field_bitPack {n b : ℕ} (v : Fin n → ℕ) (y : Bytes) (h8 : n * b / 8 * 8 = n * b) (hv : ∀ i, v i < 2 ^ b)
    (i : ℕ) (hi : i < n) : field b (bitPack b v ++ y) i = v ⟨i, hi⟩ := by
  have hB : 0 < 2 ^ b := by positivity
  rw [field, number_append, number_bitPack v h8 hv, Common.bitPack_sum, bitPack_length]
  have hp : 256 ^ (n * b / 8) = 2 ^ (b * i) * (2 ^ b) ^ (n - i) := by
    rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul, ← pow_mul, ← pow_add, mul_comm 8, h8]
    congr 1
    rw [Nat.mul_sub, mul_comm n b]; have : b * i ≤ b * n := Nat.mul_le_mul_left _ hi.le; omega
  rw [hp, mul_assoc, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mod,
    show (2 ^ b) ^ (n - i) = 2 ^ b * (2 ^ b) ^ (n - i - 1) by rw [← pow_succ']; congr 1; omega, mul_assoc,
    Nat.mul_mod_right, add_zero, Nat.mod_mod, pow_mul, Digits.digit_sum (Digits.nth_lt hB hv) hi]
  simp [Digits.nth, hi]
theorem fix_append {n : ℕ} (f : Fin n → Fin 256) (y : Bytes) : fix n (List.ofFn f ++ y) = f := by
  funext i
  simp only [fix, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by simp)]
  simp
theorem drop_append_ofFn {n : ℕ} (f : Fin n → Fin 256) (y : Bytes) : (List.ofFn f ++ y).drop n = y := by
  rw [List.drop_append_of_le_length (by simp)]; simp

theorem body_field (v : Vec 6 Fq) (y : Bytes) (i : ℕ) (hi : i < 1536) : field 23 (bodyBytes v ++ y) i = (v ⟨i, hi⟩).val :=
  field_bitPack _ y (by norm_num) (fun j => (ZMod.val_lt _).trans (by norm_num [q])) i hi
theorem body_length (v : Vec 6 Fq) : (bodyBytes v).length = 4416 := by rw [bodyBytes, bitPack_length]
theorem pad_field {b : ℕ} (v : Pad b) (y : Bytes) (i : ℕ) (hi : i < 1536) : field b (padBytes v ++ y) i = (v ⟨i, hi⟩).val :=
  field_bitPack _ y (by omega) (fun j => ZMod.val_lt _) i hi
theorem pad_length {b : ℕ} (v : Pad b) : (padBytes v).length = 192 * b := by rw [padBytes, bitPack_length]; omega

theorem offerOf_bytes (cm : Dig) (v : Vec 6 Fq) : offerOf (List.ofFn cm ++ bodyBytes v) = (cm, v) := by
  refine Prod.ext (fix_append cm _) (funext fun i => ?_)
  simp only [offerOf, drop_append_ofFn]
  rw [show bodyBytes v = bodyBytes v ++ [] from (List.append_nil _).symm, body_field v [] i i.isLt, ZMod.natCast_zmod_val]
theorem commitmentOf_bytes {b : ℕ} (cm : Dig) (v : Pad b) : commitmentOf b (List.ofFn cm ++ padBytes v) = (cm, v) := by
  refine Prod.ext (fix_append cm _) (funext fun i => ?_)
  simp only [commitmentOf, drop_append_ofFn]
  rw [show padBytes v = padBytes v ++ [] from (List.append_nil _).symm, pad_field v [] i i.isLt, ZMod.natCast_zmod_val]

theorem chunk_drop {n : ℕ} (ds : List (Fin n → Fin 256)) (y : Bytes) (j : ℕ) (hj : j < ds.length) :
    ((ds.map List.ofFn).flatten ++ y).drop (n * j) = List.ofFn ds[j] ++ (((ds.drop (j + 1)).map List.ofFn).flatten ++ y) := by
  induction ds generalizing j with
  | nil => simp at hj
  | cons d ds ih =>
    rcases j with _ | j
    · simp
    · simp only [List.map_cons, List.flatten_cons, List.append_assoc, List.getElem_cons_succ, List.drop_succ_cons]
      rw [show n * (j + 1) = n + n * j by ring, ← List.drop_drop, drop_append_ofFn]
      exact ih j (by simpa using hj)
theorem chunk_fix {n : ℕ} (ds : List (Fin n → Fin 256)) (y : Bytes) (j : ℕ) (hj : j < ds.length) :
    fix n ((((ds.map List.ofFn).flatten ++ y).drop (n * j)).take n) = ds[j] := by
  rw [Refine.Nilas.fix_of_take, chunk_drop ds y j hj, fix_append]
theorem flat_length {n : ℕ} (ds : List (Fin n → Fin 256)) : ((ds.map List.ofFn).flatten).length = n * ds.length := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_ofFn, ih, List.length_cons]; ring
theorem digestsOf_joined (ds : List Dig) (y : Bytes) : digestsOf ds.length (joined ds ++ y) = ds :=
  List.ext_getElem (by simp [digestsOf]) fun j h1 h2 => by
    simp only [digestsOf, List.getElem_map, List.getElem_range]; exact chunk_fix ds y j h2
theorem joined_length (ds : List Dig) : (joined ds).length = 64 * ds.length := flat_length ds
theorem openings_flat (ops : List Seed) : openingsOf ops.length (ops.map List.ofFn).flatten = some ops := by
  rw [openingsOf, if_pos (flat_length ops)]
  congr 1
  refine List.ext_getElem (by simp) fun j h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_range]
  have := chunk_fix ops [] j h2
  rwa [List.append_nil] at this

/-! ## The coordinator's requests -/
theorem terms_plain : terms plainTerms = ⟨0, 0, []⟩ := by simp [terms, plainTerms, alloc.vec.Vec.new]
theorem plain_bytes : (terms plainTerms).bytes = List.replicate 17 0 := by rw [terms_plain]; decide
theorem termsOf_plain (y : Bytes) : termsOf ((terms plainTerms).bytes ++ y) = some (terms plainTerms, 17) := by
  rw [plain_bytes, termsOf, if_pos (by simp)]
  simp [terms_plain, number, List.getD, Nat.ofDigits]
theorem pairSet_val : nats pairSet.val = [1, 2] := by simp [pairSet, nats]
theorem replies_two (u v : alloc.vec.Vec U8) : replies (two u v) = [bytes u.val, bytes v.val] := by simp [replies, two]
theorem drop_add (x : Bytes) (a b : ℕ) : x.drop (a + b) = (x.drop a).drop b := by rw [List.drop_drop]
theorem getD_drop (x : Bytes) (a : ℕ) : x.getD a 0 = (x.drop a).getD 0 0 := by simp [List.getD_eq_getElem?_getD]

theorem openOf_request (ds : List Dig) (hd : ds.length = 2) (salt : Nilas.Salt) (sum : Vec 6 Fq) :
    openOf 2 (byteList [1, 2] ++ (joined ds ++ (List.ofFn salt ++ bodyBytes sum))) = some ([1, 2], ds, salt, sum) := by
  have l1 : (byteList [1, 2]).length = 2 := rfl
  have l2 : (joined ds).length = 128 := by rw [joined_length, hd]
  have l3 : (List.ofFn salt).length = 32 := List.length_ofFn
  have e3 := List.drop_left' (l₂ := joined ds ++ (List.ofFn salt ++ bodyBytes sum)) l1
  have e2 : (byteList [1, 2] ++ (joined ds ++ (List.ofFn salt ++ bodyBytes sum))).drop (2 + 128) =
      List.ofFn salt ++ bodyBytes sum := by rw [drop_add, e3, List.drop_left' l2]
  have e1 : (byteList [1, 2] ++ (joined ds ++ (List.ofFn salt ++ bodyBytes sum))).drop (2 + 128 + 32) =
      bodyBytes sum ++ [] := by rw [drop_add, e2, List.drop_left' l3, List.append_nil]
  rw [openOf, if_pos ⟨by simp [l1, l2, body_length], fun i hi => by
    rw [show 65 * 2 + 32 = 2 + 128 + 32 from rfl, e1, body_field sum [] i hi]; exact ZMod.val_lt _⟩]
  congr 1
  refine Prod.ext (by rw [List.take_left' l1]; rfl) (Prod.ext (by rw [e3, ← hd, digestsOf_joined])
    (Prod.ext (by rw [show 65 * 2 = 2 + 128 from rfl, e2, fix_append]) (funext fun i => ?_)))
  dsimp only
  rw [show 65 * 2 + 32 = 2 + 128 + 32 from rfl, e1, body_field sum [] i i.isLt, ZMod.natCast_zmod_val]

theorem revealOf_request {b : ℕ} (ds : List Dig) (hd : ds.length = 2) (salt : Nilas.Salt) (sum : Pad b) (ctx M : Bytes)
    (hc : ctx.length ≤ 255) : revealOf 2 b (List.ofFn salt ++ joined ds ++ padBytes sum ++ Nilas.le 1 ctx.length ++ ctx ++ M) =
      some (salt, ds, sum, ctx, M) := by
  have l2 : (joined ds).length = 128 := by rw [joined_length, hd]
  have l3 : (List.ofFn salt).length = 32 := List.length_ofFn
  have l4 : (padBytes sum).length = 192 * b := pad_length sum
  have l5 : Nilas.le 1 ctx.length = [⟨ctx.length, by omega⟩] := by
    simp [Nilas.le, Fin.ofNat, Nat.mod_eq_of_lt (show ctx.length < 256 by omega)]
  simp only [List.append_assoc, l5]
  generalize hx : List.ofFn salt ++ (joined ds ++ (padBytes sum ++ ([⟨ctx.length, by omega⟩] ++ (ctx ++ M)))) = x
  have e3 : x.drop 32 = joined ds ++ (padBytes sum ++ ([⟨ctx.length, by omega⟩] ++ (ctx ++ M))) := hx ▸ List.drop_left' l3
  have e1 : x.drop (32 + 64 * 2) = padBytes sum ++ ([⟨ctx.length, by omega⟩] ++ (ctx ++ M)) := by
    rw [drop_add, e3, List.drop_left' l2]
  have e4 : x.drop (32 + 64 * 2 + 192 * b) = [⟨ctx.length, by omega⟩] ++ (ctx ++ M) := by rw [drop_add, e1, List.drop_left' l4]
  have e5 : x.drop (32 + 64 * 2 + 192 * b + 1) = ctx ++ M := by rw [drop_add, e4]; rfl
  have hl : x.length = 32 + 64 * 2 + 192 * b + 1 + ctx.length + M.length := by
    rw [← hx]; simp only [List.length_append, l2, l3, l4, List.length_singleton]; omega
  have hg : (x.getD (32 + 64 * 2 + 192 * b) 0).val = ctx.length := by rw [getD_drop, e4]; rfl
  have h1 : fix 32 x = salt := hx ▸ fix_append salt _
  have h2 : digestsOf 2 (x.drop 32) = ds := by rw [e3]; exact hd ▸ digestsOf_joined ds _
  have h3 : (fun i : Fin (6 * 256) => (field b (x.drop (32 + 64 * 2)) i : ZMod (2 ^ b))) = sum := funext fun i => by
    rw [e1, pad_field sum _ i i.isLt, ZMod.natCast_zmod_val]
  simp only [revealOf]
  rw [hg, if_pos ⟨by omega, by omega⟩, h1, h2, h3, drop_add x _ ctx.length, e5, List.take_left, List.drop_left]

end Refine.Nilas.Witness
