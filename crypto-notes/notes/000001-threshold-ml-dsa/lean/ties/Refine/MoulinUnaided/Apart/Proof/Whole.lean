import Refine.MoulinUnaided.Apart.Statement
import Refine.MoulinUnaided.Proof.Engine.Bridge
/-! # The samplers reach all lists of values -/
noncomputable section
namespace Refine.MoulinUnaided.Apart
open Classical Finset Common _root_.Moulin.Engine Refine.MoulinUnaided.Ring Refine.MoulinUnaided.Engine
open Refine.MoulinUnaided.Wire (Calls Stream Landed check purpose le ascii word)
open _root_.Moulin (Fp)
open moulin_mpc.ring.prime (Modulus)

/-- The stream whose words are x, and the stream of the first N bytes of f and then g. -/
def coded (b : ℕ) (x : ℕ → ℕ) : Stream := fun n => .ofNat 256 (x (n / ((b + 7) / 8)) / 256 ^ (n % ((b + 7) / 8)))
def splice (N : ℕ) (f g : Stream) : Stream := fun n => if n < N then f n else g (n - N)
theorem digits (w x : ℕ) : Nat.ofDigits 256 (List.ofFn fun k : Fin w => x / 256 ^ k.val % 256) = x % 256 ^ w := by
  induction w generalizing x with
  | zero => simp [Nat.mod_one]
  | succ w ih =>
    have := ih (x / 256)
    rw [List.ofFn_succ, Nat.ofDigits_cons, pow_succ', Nat.mod_mul]
    simp only [Fin.val_zero, pow_zero, Nat.div_one, Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul, this]
theorem word_coded {b x} (i) (h : x i < 2 ^ b) : word b (coded b x) i = x i := by
  have e : (List.ofFn fun k : Fin ((b + 7) / 8) => (coded b x ((b + 7) / 8 * i + k)).val) = List.ofFn fun k : Fin ((b + 7) / 8) => x i / 256 ^ k.val % 256 :=
    congrArg _ (funext fun k => by
      have := k.2
      simp only [coded, Nat.mul_add_div (show (b + 7) / 8 > 0 by omega), Nat.div_eq_of_lt k.2, Nat.mul_add_mod, Nat.mod_eq_of_lt k.2, add_zero]; rfl)
  have d : 2 ^ b ∣ 256 ^ ((b + 7) / 8) := by rw [show 256 = 2 ^ 8 by norm_num, ← pow_mul]; exact pow_dvd_pow _ (by omega)
  simp only [word]
  rw [e, digits, Nat.mod_mod_of_dvd _ d, Nat.mod_eq_of_lt h]
theorem word_splice {b n i} (f g) (h : i < n) : word b (splice ((b + 7) / 8 * n) f g) i = word b f i := by
  simp only [word]; congr 3; funext k
  have := k.2
  rw [splice, if_pos (by nlinarith)]
theorem past_splice (N f g) : past (splice N f g) N = g := funext fun i => by simp [past, splice]
theorem word_past (b f k t) : word b (past f ((b + 7) / 8 * k)) t = word b f (k + t) := by
  simp only [word, past]; congr 3; funext c; congr 2; ring
theorem last_zero {b m f} (h : word b f 0 < m) : lastTry b m f = 0 := Nat.eq_zero_of_le_zero (Nat.sInf_le (Or.inl h))
theorem after_eq {b m n f} (h : ∀ i < n, word b f i < m) : ∀ k ≤ n, after b m f k = past f ((b + 7) / 8 * k)
  | 0, _ => funext fun i => by simp [after, past]
  | k + 1, hk => by
    rw [after, after_eq h k (by omega), last_zero (by rw [word_past]; exact h _ (by omega))]
    funext i; simp only [past]; congr 1; ring
theorem kept_eq {b m n f} (h : ∀ i < n, word b f i < m) {i} (hi : i < n) (z) : kept b m f i z = word b f i := by
  have w : word b (after b m f i) 0 = word b f i := by rw [after_eq h i hi.le, word_past, add_zero]
  simp only [kept, last_zero (w ▸ h i hi), w, if_pos (h i hi)]
theorem pooled_eq {b m u f} (h : ∀ i, word b f i < m) {i} (hi : i < u) : pooled b m u f i = word b f i := by
  have e : (fun t => word b f t < m) = fun _ => True := funext fun t => eq_true (h t)
  rw [pooled, if_pos (by rwa [Nat.count_iff_forall.2 fun t _ => h t])]
  simp only [e, Nat.nth_true]
theorem joined_eq (m : Modulus) {x : ℤ} (hx : 0 ≤ x ∧ x < Ring.value m) {r : ℕ → ℤ} (h : ∀ g < count m, r (first m + g) = x % prime (first m + g)) :
    Engine.joined m r = x := by
  have pos (g) : (0 : ℤ) < prime g := by have := @prime_range g; omega
  have le := end_le m
  obtain ⟨b, e⟩ := joined_spec m (r := r) fun g hg => h g hg ▸ ⟨Int.emod_nonneg _ (pos _).ne', Int.emod_lt_of_pos _ (pos _)⟩
  have d : ((Ring.value m : ℕ) : ℤ) ∣ x - Engine.joined m r := by
    rw [Ring.value, Nat.cast_prod]
    refine Finset.prod_dvd_of_coprime (fun a ha c hc ne => ?_) fun g hg => Int.ModEq.dvd ((e g (mem_range.1 hg)).trans (h g (mem_range.1 hg)))
    have := mem_range.1 (mem_coe.1 ha); have := mem_range.1 (mem_coe.1 hc)
    exact Nat.isCoprime_iff_coprime.2 (prime_coprime (by omega) (by omega) (by simpa using ne))
  have := Int.eq_zero_of_abs_lt_dvd d (abs_lt.2 ⟨by omega, by omega⟩)
  omega
/-- The residues of a list modulo prime number g. -/
def residue (x : ℕ → ℤ) (g i : ℕ) : ℕ := (x i % prime g).toNat
theorem residue_is (x g i) : (residue x g i : ℤ) = x i % prime g ∧ residue x g i < prime g := by
  have pos : (0 : ℤ) < prime g := by have := @prime_range g; omega
  have := Int.emod_nonneg (x i) pos.ne'; have := Int.emod_lt_of_pos (x i) pos
  unfold residue; omega
theorem word_residue (x g i) : word (Nat.size (prime g)) (coded (Nat.size (prime g)) (residue x g)) i = residue x g i :=
  word_coded i ((residue_is x g i).2.trans (Nat.lt_size_self _))
theorem turns_reach (m : Modulus) (n x) : ∀ k h, ∃ f, rest m n f k = h ∧ ∀ g < k, ∀ i < n,
    kept (Nat.size (prime (first m + g))) (prime (first m + g)) (rest m n f g) i = residue x (first m + g) i
  | 0, h => ⟨h, rfl, nofun⟩
  | k + 1, h => by
    let p := prime (first m + k)
    obtain ⟨f, e, old⟩ := turns_reach m n x k (splice ((Nat.size p + 7) / 8 * n) (coded (Nat.size p) (residue x (first m + k))) h)
    have w (i) (hi : i < n) : word (Nat.size p) (rest m n f k) i = residue x (first m + k) i := by rw [e, word_splice _ _ hi, word_residue]
    have lt (i) (hi : i < n) : word (Nat.size p) (rest m n f k) i < p := w i hi ▸ (residue_is ..).2
    refine ⟨f, by rw [rest, after_eq lt n le_rfl, e, past_splice], fun g hg i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hg with hg | rfl
    exacts [old g hg i hi, by rw [kept_eq lt hi, w i hi]]
theorem kept_first {m n room s} (h : ∀ i < n, word (Wire.bitsOf m) s i < m) (le : n ≤ room) :
    ∃ l, Wire.kept m room s = (List.range n).map (word (Wire.bitsOf m) s) ++ l := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Wire.kept, List.range_add, List.map_append, List.filter_append, List.filter_eq_self.2]
  · exact ⟨_, rfl⟩
  · simp only [List.mem_map, List.mem_range, decide_eq_true_eq]; rintro _ ⟨i, hi, rfl⟩; exact h i hi
section
variable {m n : ℕ} [NeZero m] (x : Fin n → ZMod m) (g : Stream)
def lead : Stream := splice ((Wire.bitsOf m + 7) / 8 * n) (coded (Wire.bitsOf m) fun i => if h : i < n then (x ⟨i, h⟩).val else 0) g
theorem word_lead (i : Fin n) : word (Wire.bitsOf m) (lead x g) i = (x i).val := by
  rw [lead, word_splice _ _ i.2, word_coded, dif_pos i.2]
  rw [dif_pos i.2]; exact (ZMod.val_lt _).trans_le (Nat.le_pow_clog (by omega) _)
theorem lead_lt (i) (h : i < n) : word (Wire.bitsOf m) (lead x g) i < m := (word_lead x g ⟨i, h⟩).trans_lt (ZMod.val_lt _)
theorem kept_lead {room} (le : n ≤ room) : n ≤ (Wire.kept m room (lead x g)).length ∧ (fun i : Fin n => (((Wire.kept m room (lead x g)).getD i 0 : ℕ) : ZMod m)) = x := by
  obtain ⟨l, e⟩ := kept_first (lead_lt x g) le
  refine ⟨by simp [e], funext fun i => ?_⟩
  rw [e, List.getD_append _ _ _ _ (by simp), List.getD_eq_getElem _ _ (by simp)]
  simp [word_lead]
theorem uniform_lead : Wire.uniform m n (lead x g) = .ok (x, g) := by
  have a := kept_lead x g (room := 2 * n + 1024) (by omega)
  have s : sInf {k | n ≤ (Wire.kept m k (lead x g)).length} = n := le_antisymm (Nat.sInf_le (kept_lead x g le_rfl).1) (le_csInf ⟨n, (kept_lead x g le_rfl).1⟩
    fun k hk => hk.trans ((List.length_filter_le ..).trans (by simp)))
  simp only [Wire.uniform, Wire.draw, if_pos a.1, a.2, s]
  exact congrArg (fun y => Except.ok (x, y)) (past_splice ..)
end
/-- One turn of the draw of the challenge, and the state after m turns. -/
def turn (f : Stream) (s : (ℕ → ℤ) × ℕ) (i : ℕ) : (ℕ → ℤ) × ℕ :=
  let t := sInf {t | (f (s.2 + t)).val % 128 ≤ i ∨ t = 1023}; let k := min ((f (s.2 + t)).val % 128) i
  (Function.update (Function.update s.1 i (s.1 k)) k (1 - 2 * bit f (i - 96)), s.2 + t + 1)
def turns (f : Stream) (m : ℕ) : (ℕ → ℤ) × ℕ := (List.range' 96 m).foldl (turn f) (0, 4)
theorem turns_succ (f m) : turns f (m + 1) = turn f (turns f m) (96 + m) := by
  rw [turns, List.range'_concat, List.foldl_append, one_mul]; rfl
theorem turns_onto : ∀ m ≤ 32, ∀ x : ℕ → ℤ, (∀ i, x i = 0 ∨ x i = 1 ∨ x i = -1) → (∀ i, 96 + m ≤ i → x i = 0) → #{i ∈ range 128 | x i ≠ 0} = m →
    ∃ (k : ℕ → Fin 128) (s : ℕ → Fin 2), ∀ f : Stream, (∀ j < m, (f (4 + j)).val = k j ∧ bit f j = s j) → turns f m = (x, 4 + m)
  | 0, _, x, _, off, c => ⟨0, 0, fun f _ => Prod.ext (funext fun i => by
      by_contra ne
      have : i ∈ ({i ∈ range 128 | x i ≠ 0} : Finset ℕ) := mem_filter.2 ⟨mem_range.2 (by by_contra; exact ne (off i (by omega)).symm), Ne.symm ne⟩
      simp [card_eq_zero.1 c] at this) rfl⟩
  | m + 1, hm, x, vals, off, c => by
    obtain ⟨p, le, ne, top⟩ : ∃ p ≤ 96 + m, x p ≠ 0 ∧ (p = 96 + m ∨ x (96 + m) = 0) := by
      by_cases z : x (96 + m) = 0
      · obtain ⟨p, hp⟩ := card_pos.1 (c.symm ▸ Nat.succ_pos m : 0 < #{i ∈ range 128 | x i ≠ 0})
        have := (mem_filter.1 hp).2
        exact ⟨p, not_lt.1 fun lt => this (off p lt), this, .inr z⟩
      · exact ⟨_, le_rfl, z, .inl rfl⟩
    obtain ⟨k, s, old⟩ := turns_onto m (by omega) (Function.update x p 0) (fun i => by rw [Function.update_apply]; split; exacts [.inl rfl, vals i])
      (fun i hi => by
        rw [Function.update_apply]; split; · rfl
        rcases hi.eq_or_lt with rfl | lt
        exacts [top.resolve_left (by omega), off i (by omega)])
      (by
        have : ({i ∈ range 128 | Function.update x p 0 i ≠ 0} : Finset ℕ) = ({i ∈ range 128 | x i ≠ 0} : Finset ℕ).erase p := by
          ext i; by_cases e : i = p <;> simp [e]
        rw [this, card_erase_of_mem (mem_filter.2 ⟨mem_range.2 (by omega), ne⟩), c]; rfl)
    refine ⟨Function.update k m ⟨p, by omega⟩, Function.update s m (if x p = 1 then 0 else 1), fun f h => ?_⟩
    obtain ⟨a, b⟩ := h m (by omega)
    simp only [Function.update_self] at a b
    rw [turns_succ, old f fun j hj => by simpa [Function.update_of_ne hj.ne] using h j (by omega), turn]
    have z : sInf {t | (f (4 + m + t)).val % 128 ≤ 96 + m ∨ t = 1023} = 0 := Nat.eq_zero_of_le_zero (Nat.sInf_le (Or.inl (by simp only [add_zero]; omega)))
    simp only [z, add_zero, a, Nat.add_sub_cancel_left, b, show min (p % 128) (96 + m) = p by omega]
    refine Prod.ext (funext fun i => ?_) rfl
    simp only [Function.update_apply]
    split_ifs with e1 e2 e3
    · rw [e1, e2]; rfl
    · rw [e1]; rcases vals p with u | u | u <;> simp_all
    · rw [e3]; exact (top.resolve_left (by omega)).symm
    · rfl
theorem challenge_onto (x : ℕ → ℤ) (vals : ∀ i, x i = 0 ∨ x i = 1 ∨ x i = -1) (c : #{i ∈ range 128 | x i ≠ 0} = 32) : ∃ f, challengeOf f = poly 128 x := by
  let y (i : ℕ) := if i < 128 then x i else 0
  obtain ⟨k, s, h⟩ := turns_onto 32 le_rfl y (fun i => by simp only [y]; split; exacts [vals i, .inl rfl]) (fun i hi => if_neg (by omega))
    (c ▸ congrArg card (filter_congr fun i hi => by simp only [y, if_pos (mem_range.1 hi)]))
  have byte : ∀ (v : Fin 8 → Fin 2) (e : Fin 8), (∑ c : Fin 8, (v c).val * 2 ^ c.val) % 256 / 2 ^ e.val % 2 = v e := by decide +kernel
  have is (f) : challengeOf f = poly 128 (turns f 32).1 := rfl
  obtain ⟨f, hf⟩ : ∃ f : Stream, ∀ j < 32, (f (4 + j)).val = k j ∧ bit f j = s j := by
    refine ⟨fun n => if n < 4 then .ofNat 256 (∑ c : Fin 8, (s (8 * n + c)).val * 2 ^ c.val) else (k (n - 4)).castLE (by omega), fun j hj => ⟨by simp, ?_⟩⟩
    rw [bit, if_pos (by omega), Fin.val_ofNat]
    have := byte (fun c => s (8 * (j / 8) + c)) ⟨j % 8, by omega⟩
    simpa only [Nat.div_add_mod] using this
  refine ⟨f, ?_⟩
  rw [is, h f hf, poly, poly]
  exact sum_congr rfl fun i hi => congrArg (· • _) (show y i = x i from if_pos (by have := mem_range.1 hi; omega))
theorem whole : Whole := by
  refine ⟨fun b m x le lt => ?_, fun m n x hx => ⟨?_, ?_, ?_⟩, fun m n n' _ x y => ⟨⟨lead x 0, (kept_lead x 0 (by omega)).2⟩,
    lead x (lead y 0), lead y 0, uniform_lead .., by rw [uniform_lead]; rfl⟩, challenge_onto, fun d hd x k i hi => ?_⟩
  · have w i : word b (coded b x) i = x i := word_coded i ((lt i).trans_le le)
    exact ⟨⟨coded b x, fun i z => by rw [kept_eq (n := i + 1) (fun t _ => w t ▸ lt t) (by omega), w]⟩,
      coded b x, fun u i hi => by rw [pooled_eq (fun t => w t ▸ lt t) hi, w]⟩
  · obtain ⟨f, -, h⟩ := turns_reach m n x (count m) 0
    exact ⟨f, fun i hi => joined_eq m (hx i) fun g hg => by rw [Nat.add_sub_cancel_left, h g hg i hi, (residue_is ..).1]⟩
  · exact ⟨fun g => coded (Nat.size (prime g)) (residue x g), fun i => joined_eq m (hx i) fun g _ => by
      rw [kept_eq (n := i + 1) (fun t _ => word_residue x _ t ▸ (residue_is ..).2) (by omega), word_residue, (residue_is ..).1]⟩
  · refine ⟨fun g => coded (Nat.size (prime g)) (residue x g), fun i hi => joined_eq m (hx i) fun g _ => ?_⟩
    have : Nat.size (prime (first m + g)) ≤ 51 := Nat.size_le.2 (by have := @prime_range (first m + g); omega)
    have : 0 < Nat.size (prime (first m + g)) := Nat.size_pos.2 (by have := @prime_range (first m + g); omega)
    rw [pooled_eq (fun t => word_residue x _ t ▸ (residue_is ..).2), word_residue, (residue_is ..).1]
    exact hi.trans_le ((Nat.le_div_iff_mul_le (by omega)).2 (by nlinarith [show (Nat.size (prime (first m + g)) + 7) / 8 ≤ 8 by omega]))
  · have pos : 0 < d := by simp at hd; omega
    rw [elem, co_poly, Nat.mul_div_cancel_left _ pos, if_pos ⟨dvd_mul_right .., hi⟩]
end Refine.MoulinUnaided.Apart
