import Refine.Rime87.Proof.SessionBytes
/-! # The values that the coordinator reads: commitments, accept bits and responses -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Tie
variable [Form]
set_option linter.unusedSectionVars false
open Classical Finset Common Rime.Mldsa87.Encoding Rust
variable {K : ℕ}

theorem le_of_number (x : Bytes) : Rust.le x.length (Rust.number x) = x :=
  List.ext_getElem (by simp) fun j h1 h2 => Fin.ext (by simp [Rust.le, ← number_byte x j h2])
/-- Bit k of a list of flags, and 0 past its end. -/
def flagAt (f : Fin K → Bool) (k : ℕ) : ℕ := if h : k < K then (f ⟨k, h⟩).toNat else 0
theorem flagAt_lt (f : Fin K → Bool) (k : ℕ) : flagAt f k < 2 ^ 1 := by
  unfold flagAt; split_ifs
  · exact Bool.toNat_lt _
  · decide
theorem joined_flags (f : Fin K → Bool) {n : ℕ} (h : K ≤ n) : joined 1 (flagAt f) n = joined 1 (flagAt f) K :=
  (sum_subset (range_subset_range.2 h) fun k _ hk => by rw [flagAt, dif_neg (by simpa using hk), zero_mul]).symm
theorem flagBytes_le (f : Fin K → Bool) : flagBytes f = Rust.le ((K + 7) / 8) (joined 1 (flagAt f) K) := by
  refine List.map_congr_left fun m _ => Fin.ext ?_
  have e : ∑ k : Fin K with k.val / 8 = m ∧ f k, 2 ^ (k.val % 8) = joined 1 (fun j => flagAt f (8 * m + j)) 8 := by
    have a : ∑ k : Fin K with k.val / 8 = m ∧ f k, 2 ^ (k.val % 8) = ∑ k ∈ range K with k / 8 = m, flagAt f k * 2 ^ (k % 8) := by
      rw [sum_filter, sum_filter, ← Fin.sum_univ_eq_sum_range fun k => if k / 8 = m then flagAt f k * 2 ^ (k % 8) else 0]
      refine sum_congr rfl fun k _ => ?_
      by_cases c : k.val / 8 = m <;> cases h : f k <;> simp [flagAt, c, h]
    rw [a, sum_subset (s₂ := (range 8).image (8 * m + ·)) (fun k hk => mem_image.2 ⟨k % 8, mem_range.2 (by omega), by
        have := (mem_filter.1 hk).2; omega⟩) fun k hk hk' => ?_, sum_image fun _ _ _ _ h => by omega]
    · exact sum_congr rfl fun j hj => by rw [one_mul, show (8 * m + j) % 8 = j by have := mem_range.1 hj; omega]
    · obtain ⟨j, hj, rfl⟩ := mem_image.1 hk
      have := mem_range.1 hj
      rw [flagAt, dif_neg fun c => hk' (mem_filter.2 ⟨mem_range.2 c, by omega⟩), zero_mul]
  have b0 : joined 1 (flagAt f) (8 * m) < 2 ^ (1 * (8 * m)) := joined_lt fun i _ => flagAt_lt f i
  have b1 : joined 1 (fun j => flagAt f (8 * m + j)) 8 < 2 ^ (1 * 8) := joined_lt fun i _ => flagAt_lt f _
  show _ % 256 = _ % 256
  rw [e, ← joined_flags f (show K ≤ 8 * m + (8 + K) by omega), joined_add, joined_add, pow256, one_mul] at *
  rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt b0, zero_add]
  omega
@[simp] theorem flagBytes_length (f : Fin K → Bool) : (flagBytes f).length = (K + 7) / 8 := by simp [flagBytes]
theorem number_flags (f : Fin K → Bool) : Rust.number (flagBytes f) = joined 1 (flagAt f) K := by
  rw [flagBytes_le, number_le, pow256]
  exact Nat.mod_eq_of_lt ((joined_lt fun i _ => flagAt_lt f i).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
theorem flags_lt (f : Fin K → Bool) : Rust.number (flagBytes f) < 2 ^ (1 * K) := number_flags f ▸ joined_lt fun i _ => flagAt_lt f i
theorem flag_digit (f : Fin K → Bool) (k : Fin K) : Rust.number (flagBytes f) / 2 ^ (1 * k.val) % 2 ^ 1 = (f k).toNat := by
  rw [number_flags, joined_digit (fun i _ => flagAt_lt f i) k.isLt, flagAt, dif_pos k.isLt]
theorem flagBytes_inj {f g : Fin K → Bool} (h : flagBytes f = flagBytes g) : f = g := funext fun k => by
  have := flag_digit f k
  rw [h, flag_digit] at this
  cases a : f k <;> cases b : g k <;> simp_all
theorem flagBytes_of (x : Bytes) (hl : x.length = (K + 7) / 8) (h : Rust.number x < 2 ^ (1 * K)) :
    flagBytes (fun k : Fin K => decide (Rust.number x / 2 ^ (1 * k.val) % 2 ^ 1 = 1)) = x := by
  rw [flagBytes_le, joined_congr (w := fun i => Rust.number x / 2 ^ (1 * i) % 2 ^ 1) fun i hi => ?_, joined_digits,
    Nat.mod_eq_of_lt h, ← hl, le_of_number]
  rw [flagAt, dif_pos hi]
  dsimp only
  by_cases c : Rust.number x / 2 ^ (1 * i) % 2 ^ 1 = 1
  · rw [c]; rfl
  · rw [decide_eq_false c]; show 0 = _; omega

@[simp] theorem responseBytes_length (z : Vec 7 Fq) : (responseBytes z).length = 5152 := by simp [responseBytes, bitPack_length]
theorem field_response (z : Vec 7 Fq) (y : Bytes) (i : Fin (7 * 256)) : (streamOf (responseBytes z ++ y)).field 0 23 i = (z i).val := by
  rw [← field_take (n := 224) _ (by norm_num) i.isLt, List.take_left' (responseBytes_length z)]
  exact field_bitPack (n := 224) (by norm_num) (fun i => (z i).val) (fun i => (ZMod.val_lt _).trans (by decide)) i
theorem responseBytes_inj {z z' : Vec 7 Fq} (h : responseBytes z = responseBytes z') : z = z' :=
  funext fun i => ZMod.val_injective _ (by rw [← field_response z [], h, field_response])
theorem responseBytes_of (y : Bytes) (hl : 5152 ≤ y.length) (h : ∀ i < 256 * 7, (streamOf y).field 0 23 i < q) :
    responseBytes (fun i => ((streamOf y).field 0 23 i : ℕ)) = y.take 5152 := by
  rw [← bitPack_field (n := 224) (b := 23) (by norm_num) (y.take 5152) (by simp [hl])]
  unfold responseBytes
  congr 1; funext i
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (h i i.isLt)]
  exact (field_take (n := 224) (b := 23) _ (by norm_num) i.isLt).symm
/-- What a signer sends for one attempt after the accept bits. -/
def told (z : Option (Vec 7 Fq)) : Bytes := z.elim [] responseBytes
theorem told_none : told none = [] := rfl
theorem told_some (z : Vec 7 Fq) : told (some z) = responseBytes z := by rw [told, Option.elim_some]
theorem answerBytes_eq (z : Fin K → Option (Vec 7 Fq)) :
    answerBytes z = flagBytes (fun k => (z k).isSome) ++ (List.finRange K).flatMap fun k => told (z k) := rfl
theorem told_inj {ι : Type} (z z' : ι → Option (Vec 7 Fq)) (h : ∀ k, (z k).isSome = (z' k).isSome) :
    ∀ l : List ι, (l.flatMap fun k => told (z k)) = (l.flatMap fun k => told (z' k)) → ∀ k ∈ l, z k = z' k
  | [], _ => by simp
  | k :: l, e => by
    have := h k
    rw [List.flatMap_cons, List.flatMap_cons] at e
    have s : told (z k) = told (z' k) ∧ _ := List.append_inj e (by
      cases a : z k <;> cases b : z' k <;> simp_all [told_none, told_some])
    refine List.forall_mem_cons.2 ⟨?_, told_inj z z' h l s.2⟩
    have s1 := s.1
    revert this s1
    rcases z k with _ | a <;> rcases z' k with _ | b <;> intro this s1
    exacts [rfl, (nomatch this), (nomatch this), by rw [told_some, told_some] at s1; rw [responseBytes_inj s1]]
theorem answerBytes_inj {z z' : Fin K → Option (Vec 7 Fq)} (h : answerBytes z = answerBytes z') : z = z' := by
  rw [answerBytes_eq, answerBytes_eq] at h
  obtain ⟨a, b⟩ := List.append_inj h (by simp)
  exact funext fun k => told_inj z z' (congrFun (flagBytes_inj a)) _ b k (List.mem_finRange k)

variable {ρ : Row}
@[simp] theorem commitBytes_length (c : Dig × Masked.Wraps ρ × Dig) : (commitBytes c).length = 64 + 2560 * ρ.K + 64 := by
  simp [commitBytes, add_assoc]
theorem commitBytes_of (b : Bytes) (h : b.length = 64 + 2560 * ρ.K + 64) : ∃ c : Dig × Masked.Wraps ρ × Dig, b = commitBytes c := by
  refine ⟨⟨fix 64 b, fun k => (streamOf ((b.drop 64).take (2560 * ρ.K))).wrap 1 (2560 * k), fix 64 (b.drop (64 + 2560 * ρ.K))⟩, ?_⟩
  rw [commitBytes, wraps_of _ (by simp; omega), bytes_fix _ (by omega), bytes_fix_self _ (by simp; omega), ← List.drop_drop,
    List.append_assoc, List.take_append_drop, List.take_append_drop]
theorem commit_parts (c : Dig × Masked.Wraps ρ × Dig) : (commitBytes c).take 64 = c.1.bytes ∧
    ((commitBytes c).drop 64).take (2560 * ρ.K) = wraps c.2.1 ∧ ((commitBytes c).drop (64 + 2560 * ρ.K)).take 64 = c.2.2.bytes := by
  rw [commitBytes]
  refine ⟨by rw [List.append_assoc, List.take_left' (by simp)], by
    rw [List.append_assoc, List.drop_left' (by simp), List.take_left' (by simp)], ?_⟩
  rw [List.drop_left' (by simp), List.take_of_length_le (by simp)]
end Rime.Mldsa87.MaskedForm.Tie
