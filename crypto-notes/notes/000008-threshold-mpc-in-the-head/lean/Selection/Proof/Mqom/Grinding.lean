import Selection.Proof.Ratio.Lazy
import Selection.Proof.Mqom.Log
/-! The search for a counter, with an ideal cipher. -/
namespace Selection.Mqom
open Faest Faest.Enum Ratio
open Faest.Prog hiding pure bind
variable {P : Params}

theorem lsum_miss {n s : Nat} (hs : s ≤ n) (a : BitVec n) {l : List (BitVec n)} (hl : l.Nodup) :
    lsum l (fun b => ind ((a ^^^ b).extractLsb' 0 s ≠ 0)) ≤ 2 ^ n * (1 - 1 / 2 ^ s) := by
  have h1 := ((Reg.extract 0 s (by omega)).comp (Reg.xor_left a)).ind_eq 0
  have h2 : avg (fun b => ind ((a ^^^ b).extractLsb' 0 s ≠ 0)) + avg (fun b => ind ((a ^^^ b).extractLsb' 0 s = 0)) = 1 := by
    rw [← avg_add, avg_congr (g := fun _ => 1) fun b => ?_, avg_const]
    by_cases h : (a ^^^ b).extractLsb' 0 s = 0
    · rw [ind_true h, ind_false (fun h' => h' h), Rat.zero_add]
    · rw [ind_true h, ind_false h, Rat.add_zero]
  have h3 := lsum_le_of_subset hl (fun b _ => complete b) fun b _ => ind_nonneg ((a ^^^ b).extractLsb' 0 s ≠ 0)
  have h4 := two_pow_pos n
  rw [h1, avg, card_bitVec, card_bitVec] at h2
  push_cast at h2
  have key {x z u : Rat} (hz : 0 < z) (h : x / z + u = 1) : z * (1 - u) = x := by grind
  rw [key h4 h2]; exact h3

theorem div_of_eq {a F b : Rat} (h0 : 0 < F) (h : a = F * b) : a / F = b := by grind
theorem cancel {F a x r : Rat} (h0 : 0 < F) : F * r * (a / F * x) = a * (x * r) := by grind
def missRate (s : Nat) : Rat := 1 - 1 / 2 ^ (s + 1)
theorem missRate_nonneg {s : Nat} (hs : s = 7 ∨ s = 8 ∨ s = 17) : 0 ≤ missRate s := by
  rcases hs with rfl | rfl | rfl <;> decide +kernel
theorem miss_le {s : Nat} (hs : s = 7 ∨ s = 8 ∨ s = 17) {F x : Rat} (hF : 2 ^ 128 ≤ F + 2 ^ 33)
    (h : x ≤ 2 ^ 128 * (1 - 1 / 2 ^ s)) : 0 < F ∧ x ≤ F * missRate s := by
  rcases hs with rfl | rfl | rfl <;> unfold missRate <;> grind
theorem halve {y : Rat} (h : 0 < y) : 1 / y * (1 / 2) = 1 / (y * 2) := by grind
theorem mul_left_comm' (a b c : Rat) : a * (b * c) ≤ b * (a * c) := by grind

variable (s : Nat) (k₀ k₁ : BitVec 128) (g₀ g₁ : BitVec 96)

def Misses (E : Cipher 128 128) (J : List (BitVec 32)) : Prop :=
  ∀ j ∈ J, (E.enc k₀ (j ++ g₀) ^^^ E.enc k₁ (j ++ g₁)).extractLsb' 0 s ≠ 0

/-- The probability that a counter with these two blocks is rejected, if one that passes is accepted with probability `r`. -/
noncomputable def rejected (r : Rat) (a b : BitVec 128) : Rat := 1 - r + r * ind ((a ^^^ b).extractLsb' 0 s ≠ 0)

noncomputable def allRejected (r : Rat) (E : Cipher 128 128) : List (BitVec 32) → Rat
  | [] => 1
  | j :: J => rejected s r (E.enc k₀ (j ++ g₀)) (E.enc k₁ (j ++ g₁)) * allRejected r E J

theorem allRejected_le {r : Rat} (h0 : 0 ≤ r) (h1 : r ≤ 1) (hs : s = 7 ∨ s = 8 ∨ s = 17) (hk : k₀ ≠ k₁)
    {J : List (BitVec 32)} (hJ : J.Nodup) (t : Log)
    (ht : ∀ e ∈ t, e.inp.extractLsb' 96 32 ∉ J) (hl : t.length + 2 * J.length ≤ 2 ^ 33) :
    icm (fun E => ind (E.Holds t) * allRejected s k₀ k₁ g₀ g₁ r E J) ≤ wt t * (1 - r + r * missRate s) ^ J.length := by
  have hr (x : Rat) (hx : 0 ≤ x) : 0 ≤ 1 - r + r * x := by have := Rat.mul_nonneg h0 hx; grind
  induction J generalizing t with
  | nil => simp [allRejected, wt]
  | cons j J ih =>
    obtain ⟨hj, hJ⟩ := List.nodup_cons.1 hJ
    have top (g : BitVec 96) : (j ++ g).extractLsb' 96 32 = j := BitVec.extractLsb'_append_eq_left
    have new (k g) : t.findSome? (CipherQ.enc k (j ++ g)).known = none :=
      List.findSome?_eq_none_iff.2 fun e he => ite_eq_right fun h => ht e he (by rw [h.2, top]; exact .head _)
    have hp : (0 : Rat) ≤ (1 - r + r * missRate s) ^ J.length := Rat.pow_nonneg (hr _ (missRate_nonneg hs))
    simp only [allRejected]
    refine Rat.le_trans (le_of_eq' (icm_split (new k₀ g₀) fun a E =>
      rejected s r a (E.enc k₁ (j ++ g₁)) * allRejected s k₀ k₁ g₀ g₁ r E J)) ?_
    rw [wt_split (new k₀ g₀), ← lsum_mul_right]
    refine lsum_mono fun a _ => ?_
    generalize ht₁ : (CipherQ.enc k₀ (j ++ g₀)).call a :: t = t₁
    have new₁ : t₁.findSome? (CipherQ.enc k₁ (j ++ g₁)).known = none := by
      rw [← ht₁, List.findSome?_cons, show (CipherQ.enc k₁ (j ++ g₁)).known ((CipherQ.enc k₀ (j ++ g₀)).call a) = none
        from ite_eq_right fun h => hk h.1]; exact new k₁ g₁
    refine Rat.le_trans (le_of_eq' (icm_split new₁ fun b E => rejected s r a b * allRejected s k₀ k₁ g₀ g₁ r E J)) ?_
    have hF : (2 : Rat) ^ 128 ≤ (free (.enc k₁ (j ++ g₁)) t₁).length + 2 ^ 33 := by
      have h1 := length_free k₁ t₁
      have h2 : t₁.countP (·.key = k₁) ≤ t₁.length := List.countP_le_length
      have h3 : t₁.length = t.length + 1 := by rw [← ht₁]; rfl
      simp only [List.length_cons] at hl
      exact_mod_cast (show 2 ^ 128 ≤ (free (.enc k₁ 0) t₁).length + 2 ^ 33 by omega)
    have hn : (free (.enc k₁ (j ++ g₁)) t₁).Nodup := (nodup_blocks _).filter _
    have hm := lsum_miss (s := s) (by omega) a hn
    generalize hF' : ((free (.enc k₁ (j ++ g₁)) t₁).length : Rat) = F at hF
    obtain ⟨hpos, hm⟩ := miss_le hs hF hm
    replace hm : lsum (free (.enc k₁ (j ++ g₁)) t₁) (rejected s r a) ≤ F * (1 - r + r * missRate s) := by
      have := Rat.mul_le_mul_of_nonneg_left hm h0
      unfold rejected
      rw [lsum_add, lsum_const, lsum_mul_left, hF']
      grind
    have hw : 0 ≤ wt t₁ / F * (1 - r + r * missRate s) ^ J.length :=
      Rat.mul_nonneg (Rat.mul_nonneg (wt_nonneg _) (Rat.le_of_lt (Rat.inv_pos.2 hpos))) hp
    refine Rat.le_trans (lsum_mono (g := fun b => rejected s r a b *
      (wt t₁ / F * (1 - r + r * missRate s) ^ J.length)) fun b hb => ?_) ?_
    · have h3 := ih hJ ((CipherQ.enc k₁ (j ++ g₁)).call b :: t₁) (by
        rw [← ht₁]
        simp only [List.forall_mem_cons, CipherQ.call, top]
        exact ⟨hj, hj, fun e he h => ht e he (.tail _ h)⟩) (by rw [← ht₁]; simp only [List.length_cons] at hl ⊢; omega)
      have h2 := wt_free new₁ hb
      rw [hF'] at h2
      rw [div_of_eq hpos h2]
      refine Rat.le_trans ?_ (Rat.mul_le_mul_of_nonneg_left h3 (hr _ (ind_nonneg _)))
      rw [icm, icm, ← expect_mul_left]
      exact expect_mono _ fun E => mul_left_comm' ..
    · rw [lsum_mul_right, List.length_cons, Rat.pow_succ]
      exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hm hw) (le_of_eq' (cancel hpos))

theorem misses_le (hs : s = 7 ∨ s = 8 ∨ s = 17) (hk : k₀ ≠ k₁) {J : List (BitVec 32)} (hJ : J.Nodup) (t : Log)
    (ht : ∀ e ∈ t, e.inp.extractLsb' 96 32 ∉ J) (hl : t.length + 2 * J.length ≤ 2 ^ 33) :
    icm (fun E => ind (E.Holds t) * ind (Misses s k₀ k₁ g₀ g₁ E J)) ≤ wt t * missRate s ^ J.length := by
  have e (E) (J : List (BitVec 32)) : allRejected s k₀ k₁ g₀ g₁ 1 E J = ind (Misses s k₀ k₁ g₀ g₁ E J) := by
    induction J with
    | nil => exact (ind_true nofun).symm
    | cons j J ih =>
      rw [allRejected, ih, rejected, ind_congr (p := Misses s k₀ k₁ g₀ g₁ E (j :: J))
        (q := _ ∧ Misses s k₀ k₁ g₀ g₁ E J) List.forall_mem_cons, ind_and]
      grind
  have := allRejected_le s k₀ k₁ g₀ g₁ (r := 1) (by decide) Rat.le_refl hs hk hJ t ht hl
  simp only [e] at this
  rwa [show 1 - 1 + 1 * missRate s = missRate s by grind] at this

theorem derive_none (f : Fns P) {id n} (h : ev f (search id n) = none) :
    ∀ j < n, ev f (deriveChallenge id (.ofNat 32 (2 ^ 32 - 1 - j))) = none := by
  induction n with
  | zero => nofun
  | succ n ih =>
    simp only [search, ev_bind] at h
    split at h
    · cases h
    · intro j hj
      by_cases e : j = n
      · subst e; assumption
      · exact ih h j (by omega)

theorem pow_half {s : Nat} (hs : s = 7 ∨ s = 8 ∨ s = 17) (k : Nat) : missRate s ^ (2 ^ (s + 1) * k) ≤ 1 / 2 ^ k := by
  induction k with
  | zero => rw [Nat.mul_zero, Rat.pow_zero]; decide +kernel
  | succ k ih =>
    have h : missRate s ^ 2 ^ (s + 1) ≤ 1 / 2 := by rcases hs with rfl | rfl | rfl <;> decide +kernel
    have h0 : (0 : Rat) < 2 ^ k := two_pow_pos k
    rw [Nat.mul_succ, pow_add', Rat.pow_succ 2]
    have h1 := Rat.mul_le_mul_of_nonneg_right ih (Rat.pow_nonneg (n := 2 ^ (s + 1)) (missRate_nonneg hs))
    have h2 := Rat.mul_le_mul_of_nonneg_left h (show (0 : Rat) ≤ 1 / 2 ^ k by
      rw [Rat.div_def, Rat.one_mul]; exact Rat.le_of_lt (Rat.inv_pos.2 h0))
    refine Rat.le_trans h1 (Rat.le_trans h2 ?_)
    generalize (2 : Rat) ^ k = y at h0
    exact le_of_eq' (halve h0)

theorem icm_mono {κ n : Nat} {f g : Cipher κ n → Rat} (h : ∀ E, f E ≤ g E) : icm f ≤ icm g := expect_mono _ h

theorem search_fails (H : Hashes P) (id : BitVec 256) (n k : Nat) (hk : 2 ^ (P.w - 1 + 1) * k ≤ n) (hn : n ≤ 2 ^ 32) :
    icm (fun E => ind (ev ((cipherIn H).fns E) (search id n) = none)) ≤ 1 / 2 ^ k := by
  let x : BitVec 448 := H .xof5 (toBits id)
  let J := (List.range (2 ^ (P.w - 1 + 1) * k)).map fun j => BitVec.ofNat 32 (2 ^ 32 - 1 - j)
  have hw : P.w - 1 = 7 ∨ P.w - 1 = 8 ∨ P.w - 1 = 17 := by cases P <;> decide
  have h := misses_le (P.w - 1) (0b10#2 ++ x.extractLsb' 192 126) (0b11#2 ++ x.extractLsb' 320 126)
    (x.extractLsb' 0 96) (x.extractLsb' 96 96) hw
    (fun e => by
      have := congrArg (fun y : BitVec (2 + 126) => y.extractLsb' 126 2) e
      simp only [BitVec.extractLsb'_append_eq_left] at this; cases this) (J := J)
    (List.pairwise_map.2 (List.nodup_range.imp_of_mem fun ha hb hn e => by
      have := congrArg BitVec.toNat e
      simp only [List.mem_range, BitVec.toNat_ofNat] at ha hb this; omega)) [] nofun
    (by simp only [J, List.length_map, List.length_range, List.length_nil]; omega)
  rw [wt_nil, Rat.one_mul, List.length_map, List.length_range] at h
  refine Rat.le_trans (icm_mono fun E => ?_) (Rat.le_trans h (pow_half hw k))
  rw [ind_true (show E.Holds [] from nofun), Rat.one_mul]
  refine ind_mono fun hs j hj hz => ?_
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hj
  have := derive_none _ hs m (by simp at hm; omega)
  simp only [deriveChallenge, ev_bind] at this
  split at this
  · cases this
  · exact ‹¬_› hz

end Selection.Mqom
