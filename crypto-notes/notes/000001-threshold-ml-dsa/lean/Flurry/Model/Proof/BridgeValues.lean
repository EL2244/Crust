import Flurry.Model.Bridge
import Common.Threshold.Proof.Fixed
/-! # Lists of parties as sets and rows, and the tables that the model's tables give -/
namespace Flurry.Model.Bridge
open Common Classical
open Nilas (Terms le)
variable {W : Scene} {α : Type}

theorem in_num (j : Seat W) : In W (num j) := ⟨Nat.succ_pos _, j.isLt⟩
theorem seat_num (j : Seat W) : seat W (num j) = some j := by
  rw [seat, dif_pos (in_num j)]; rfl
theorem num_injective : Function.Injective (num (W := W)) := fun _ _ e => Fin.ext (Nat.succ.inj e)
theorem In.seat {r : ℕ} (e : In W r) : ∃ j : Seat W, num j = r :=
  ⟨⟨r - 1, by have := e.1; have := e.2; show r - 1 < W.L.n; omega⟩, by have := e.1; show r - 1 + 1 = r; omega⟩
@[simp] theorem pick_num [Zero α] (v : Seat W → α) (j : Seat W) : pick v (num j) = v j := by rw [pick, seat_num]; rfl
@[simp] theorem atOne_num [Zero α] (j : Seat W) (k : Seat W → Below W α) : atOne (num j) k = k j := by
  rw [atOne, seat_num]; rfl
@[simp] theorem atTwo_num [Zero α] (i j : Seat W) (k : Seat W → Seat W → Below W α) : atTwo (num i) (num j) k = k i j := by
  rw [atTwo, atOne_num, atOne_num]
@[simp] theorem mem_seats {D : List ℕ} {j : Seat W} : j ∈ seats W D ↔ num j ∈ D := by simp [seats]
theorem listed_seats {D : List ℕ} (up : D.Pairwise (· < ·)) (ins : ∀ j ∈ D, 1 ≤ j ∧ j ≤ W.L.n) : listed (seats W D) = D := by
  refine List.Pairwise.eq_of_mem_iff (r := (· < ·)) ((List.pairwise_lt_range' ..).filter _) up fun r => ?_
  simp only [listed, List.mem_filter, List.mem_range'_1, decide_eq_true_eq, mem_seats]
  refine ⟨fun ⟨_, j, hj, e⟩ => e ▸ hj, fun h => ?_⟩
  obtain ⟨j, rfl⟩ := In.seat (W := W) (ins r h)
  exact ⟨⟨(ins _ h).1, by have := (ins _ h).2; omega⟩, j, h, rfl⟩
theorem pick_byParty [Zero α] {D : List ℕ} (up : D.Pairwise (· < ·)) (ins : ∀ j ∈ D, 1 ≤ j ∧ j ≤ W.L.n) {v : List α}
    (len : v.length = D.length) : D.map (pick (byParty W D v)) = v := by
  refine List.ext_getElem (by simp [len]) fun k h1 h2 => ?_
  have hk : k < D.length := by simpa using h1
  obtain ⟨j, e⟩ := In.seat (W := W) (ins _ (List.getElem_mem hk))
  have nd : D.Nodup := up.imp ne_of_lt
  rw [List.getElem_map, ← e, pick_num, byParty, e, if_pos (List.getElem_mem hk), nd.idxOf_getElem, List.getD_eq_getElem _ _ h2]
@[simp] theorem cutTo_ofFn {n : ℕ} (x : Fin n → Fin 256) : cutTo n (List.ofFn x) = x := by
  funext i; simp [cutTo]
theorem digits_le (k n : ℕ) (h : n < 256 ^ k) : Nat.ofDigits 256 ((le k n).map Fin.val) = n := by
  induction k generalizing n with
  | zero => simp at h; simp [le, h]
  | succ k ih =>
    have e : le (k + 1) n = Fin.ofNat 256 n :: le k (n / 256) := by
      simp [le, List.ofFn_succ, pow_succ', Nat.div_div_eq_div_mul]
    rw [e, List.map_cons, Nat.ofDigits_cons, ih _ (by rw [pow_succ'] at h; omega)]
    show n % 256 + 256 * (n / 256) = n
    omega
theorem le_length (k n : ℕ) : (le k n).length = k := by simp [le]
theorem termsOf_bytes {τ : Terms} (a : τ.notBefore < 2 ^ 64) (b : τ.notAfter < 2 ^ 64) : termsOf τ.bytes = τ := by
  obtain ⟨x, y, z⟩ := τ
  simp only [termsOf, Terms.bytes, List.append_assoc]
  rw [List.take_left' (le_length ..), List.drop_left' (le_length ..), List.take_left' (le_length ..),
    digits_le 8 x (by simpa using a), digits_le 8 y (by simpa using b), ← List.append_assoc, ← List.append_assoc,
    List.drop_left' (by simp [le_length])]
@[simp] theorem plain_ofPlain (t : Vec 6 Fq) : plain (ofPlain t) = t := rfl
theorem lowPart_full {b : ℕ} (h : b ≤ 23) (x : Pad b) : lowPart b (full x) = x := by
  funext i
  have : (x i).val < 2 ^ 23 := (ZMod.val_lt _).trans_le (Nat.pow_le_pow_right (by norm_num) h)
  show ((((x i).val : ℕ) : ZMod (2 ^ 23)).val : ZMod (2 ^ b)) = x i
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt this, ZMod.natCast_zmod_val]
theorem heard_statement (ok : W.Ok) (lh : Dig) {x : Head} (q : Quorum W.L x.D) (len : x.pk.length = 1952) :
    heard W (x.statement lh) = (x.D, toVouch W x) := by
  have small : ∀ j ∈ x.D, j < 256 := fun j h => by have := (q.2.2 j h).2; have := ok.1.2.2.1; omega
  have few : x.D.length < 256 := by
    have : x.D.length ≤ (List.range 129).length := (List.subperm_of_subset (q.2.1.imp ne_of_lt) fun j h =>
      List.mem_range.2 (by have := (q.2.2 j h).2; have := ok.1.2.2.1; omega)).length_le
    simp at this; omega
  have e : x.statement lh = List.ofFn lh ++ Fin.ofNat 256 x.D.length ::
      (x.D.map (Fin.ofNat 256) ++ (List.ofFn x.kid ++ (x.pk ++ x.terms.bytes))) := by
    simp [Head.statement, Head.bytes, setBytes, le]
  have d : ((x.statement lh).getD 64 0).val = x.D.length := by
    rw [e, List.getD_append_right _ _ _ _ (by simp)]; simp [Nat.mod_eq_of_lt few]
  have r : (x.statement lh).drop 65 = x.D.map (Fin.ofNat 256) ++ (List.ofFn x.kid ++ (x.pk ++ x.terms.bytes)) := by
    rw [e, ← List.singleton_append, ← List.append_assoc, List.drop_left' (by simp)]
  have D : (((x.statement lh).drop 65).take x.D.length).map Fin.val = x.D := by
    rw [r, List.take_left' (by simp), List.map_map]
    exact (List.map_congr_left fun j h => Nat.mod_eq_of_lt (small j h)).trans (List.map_id _)
  have r1 : (x.statement lh).drop (65 + x.D.length) = List.ofFn x.kid ++ (x.pk ++ x.terms.bytes) := by
    rw [← List.drop_drop, r, List.drop_left' (by simp)]
  have r2 : (x.statement lh).drop (129 + x.D.length) = x.pk ++ x.terms.bytes := by
    rw [show 129 + x.D.length = 65 + x.D.length + 64 by omega, ← List.drop_drop, r1, List.drop_left' (by simp)]
  have r3 : (x.statement lh).drop (2081 + x.D.length) = x.terms.bytes := by
    rw [show 2081 + x.D.length = 129 + x.D.length + 1952 by omega, ← List.drop_drop, r2, List.drop_left' len]
  have k : cutTo 64 (List.ofFn x.kid ++ (x.pk ++ x.terms.bytes)) = x.kid := by
    funext i; rw [cutTo, List.getD_append _ _ _ _ (by simp)]; exact congrFun (cutTo_ofFn x.kid) i
  simp only [heard, d, D, r1, r2, r3, k, List.take_left' len, toVouch]
theorem spoken_toVouch (lh : Dig) {x : Head} (q : Quorum W.L x.D) : spoken lh (toVouch W x) = x.statement lh := by
  simp only [spoken, toVouch, listed_seats q.2.1 q.2.2, Head.statement, Head.bytes, List.append_assoc]
theorem wide_cut (v : Words) :
    wide (W := W) (fun j => v (Fin.ofNat 128 j)) = fun k => if k.val < W.L.n then v k else 0 := by
  funext k
  split_ifs with h
  · exact (pick_num _ (⟨k, h⟩ : Seat W)).trans (congrArg v (Fin.ext (Nat.mod_eq_of_lt k.isLt)))
  · rw [wide, pick, seat, dif_neg fun e => h e.2]; rfl

theorem nested_at (bits : Dig → ℕ) (f : Tables) (kid i label op) (h : bits kid ≤ 23) :
    nested bits f (.nonce (bits kid) kid i label op) = f (.nonce (bits kid) kid i label op) := by
  rw [nested, lowPart_full h]
theorem presents (ok : W.Ok) (lh : Dig) (bits : Dig → ℕ) (f : Tables) : Agree lh (nested bits f) (gameOracle lh W bits f) := by
  intro x hx
  cases x with
  | h y => rfl
  | share h i op => obtain ⟨rfl, e⟩ := hx; obtain ⟨i, rfl⟩ := e.seat; rw [read, atOne_num]; rfl
  | deal K h i j d => obtain ⟨rfl, e, e'⟩ := hx; obtain ⟨i, rfl⟩ := e.seat; obtain ⟨j, rfl⟩ := e'.seat; rw [read, atTwo_num]; rfl
  | pairKey s h i j => obtain ⟨rfl, e, e'⟩ := hx; obtain ⟨i, rfl⟩ := e.seat; obtain ⟨j, rfl⟩ := e'.seat; rw [read, atTwo_num]; rfl
  | key h D ds salt τ =>
    obtain ⟨rfl, q, len, fit⟩ := hx
    have l := ok.1.2.2.2.1
    show PMF.pure (f (.key h (listed (seats W D)) ((listed (seats W D)).map (pick (byParty W D ds))) (cutTo 32 (.ofFn salt))
      (termsOf τ.bytes))) = _
    rw [listed_seats q.2.1 q.2.2, pick_byParty q.2.1 q.2.2 len, cutTo_ofFn,
      termsOf_bytes (by have := fit.1; have := fit.2.1; omega) (by have := fit.2.1; omega)]; rfl
  | turn kid => exact congrArg PMF.pure (wide_cut _)
  | agree K kid i j sum => obtain ⟨i, rfl⟩ := hx.1.seat; obtain ⟨j, rfl⟩ := hx.2.seat; rw [read, atTwo_num]; rfl
  | keep K i v ds F =>
    obtain ⟨e, x, sh, rfl⟩ := hx; obtain ⟨i, rfl⟩ := e.seat
    rw [read, atOne_num, heard_statement ok lh sh.1 sh.2.2.1]
    show PMF.pure (f (.keep K (num i) (spoken lh (toVouch W x)) ((listed (seats W x.D)).map (pick (byParty W x.D ds))) F)) = _
    rw [spoken_toVouch lh sh.1, listed_seats sh.1.2.1 sh.1.2.2, pick_byParty sh.1.2.1 sh.1.2.2 sh.2.2.2]; rfl
  | gift K kid i j nu γ => obtain ⟨i, rfl⟩ := hx.1.seat; obtain ⟨j, rfl⟩ := hx.2.seat; rw [read, atTwo_num]; rfl
  | nonce b kid i label op =>
    obtain ⟨hb, e, rfl⟩ := hx; obtain ⟨i, rfl⟩ := e.seat
    rw [read, if_pos rfl, atOne_num]; rfl
  | spin kid mu S ds salt =>
    obtain ⟨q, len⟩ := hx
    show PMF.pure (wide fun j => f (.spin kid mu (listed (seats W S)) ((listed (seats W S)).map (pick (byParty W S ds)))
      (cutTo 32 (.ofFn salt))) (Fin.ofNat 128 j)) = _
    rw [listed_seats q.2.1 q.2.2, pick_byParty q.2.1 q.2.2 len, cutTo_ofFn, wide_cut]; rfl
  | bind b kid mu label S ds salt sum ct =>
    obtain ⟨hb, rfl, q, len⟩ := hx
    rw [read, if_pos rfl]
    show PMF.pure (f (.bind b kid mu [] (listed (seats W S)) ((listed (seats W S)).map (pick (byParty W S ds)))
      (cutTo 32 (.ofFn salt)) (lowPart b (full sum)) ct)) = _
    rw [listed_seats q.2.1 q.2.2, pick_byParty q.2.1 q.2.2 len, cutTo_ofFn, lowPart_full hb]; rfl
  | mask K kid β i j => obtain ⟨i, rfl⟩ := hx.1.seat; obtain ⟨j, rfl⟩ := hx.2.seat; rw [read, atTwo_num]; rfl
  | _ => exact hx.elim
end Flurry.Model.Bridge
