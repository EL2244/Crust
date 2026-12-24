import ShortLived.Proof.Ledger
import ShortLived.Proof.Spectrum
/-! # The kept challenges

A slot keeps its challenge if it fits the budget after the slots before it, as kept. So a slot that the signer answers keeps
its challenge, and the kept challenges together stay under the budget at every root. The rule by which a party of Nilas
answers implies the signer's rule. -/
noncomputable section
namespace ShortLived
open Common Common.Challenge Classical Finset Function Matrix

/-- The kept forms of the first `n` challenges. -/
def keptUpTo (B : ℕ) (cs : ℕ → Fin 256 → ℤ) (n : ℕ) : List (Fin 256 → ℤ) := keptList B ((List.range n).map cs)
/-- The kept form of challenge `k`. -/
def keptAt (B : ℕ) (cs : ℕ → Fin 256 → ℤ) (k : ℕ) : Fin 256 → ℤ := if Fits B (keptUpTo B cs k ++ [cs k]) then cs k else 0
variable {B : ℕ} {cs : ℕ → Fin 256 → ℤ} {S : Signer}

theorem keptUpTo_succ (n : ℕ) : keptUpTo B cs (n + 1) = keptUpTo B cs n ++ [keptAt B cs n] := by
  simp only [keptUpTo, keptAt, keptList, List.range_succ, List.map_append, List.foldl_append, List.map_cons, List.map_nil,
    List.foldl_cons, List.foldl_nil]
  rfl
theorem keptUpTo_eq (n : ℕ) : keptUpTo B cs n = (List.range n).map (keptAt B cs) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [keptUpTo_succ, ih, List.range_succ, List.map_append]; rfl
theorem kept_eq {k : ℕ} (hk : k < S.cap) : kept S cs k = keptAt S.B cs k := by
  show (keptUpTo S.B cs S.cap).getD k 0 = _
  rw [keptUpTo_eq]; simp [hk]
theorem kept_out {k : ℕ} (hk : ¬ k < S.cap) : kept S cs k = 0 := by
  show (keptUpTo S.B cs S.cap).getD k 0 = _
  rw [keptUpTo_eq]; simp [hk]
theorem keptAt_cases (k : ℕ) : keptAt B cs k = cs k ∨ keptAt B cs k = 0 := by
  unfold keptAt; split_ifs <;> simp
/-- A kept challenge is the slot's challenge or 0. -/
theorem kept_cases (k : ℕ) : kept S cs k = cs k ∨ kept S cs k = 0 := by
  by_cases hk : k < S.cap
  · rw [kept_eq hk]; exact keptAt_cases k
  · exact .inr (kept_out hk)
theorem light_kept (hc : ∀ i, Light (cs i)) (k : ℕ) : Light (kept S cs k) := by
  rcases kept_cases (S := S) (cs := cs) k with h | h <;> rw [h]
  exacts [hc k, light_zero]
theorem charge_keptAt_le (k : ℕ) (j : Fin 128) : charge (keptAt B cs k) j ≤ charge (cs k) j := by
  rcases keptAt_cases (B := B) (cs := cs) k with h | h <;> rw [h]
  exact chargeZero _ j
theorem sum_map_range (f : ℕ → ℕ) (n : ℕ) : ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp
theorem fits_iff (k : ℕ) : Fits B (keptUpTo B cs k ++ [cs k]) ↔
    ∀ j, ∑ i ∈ range k, charge (keptAt B cs i) j + charge (cs k) j ≤ B * 2 ^ 32 := by
  refine forall_congr' fun j => ?_
  rw [keptUpTo_eq, List.map_append, List.sum_append, List.map_map, sum_map_range, List.map_singleton, List.sum_singleton]
  simp only [Function.comp]

/-- **An answered slot keeps its challenge.** The sessions hold the challenges `cs` of their slots, and the load of the
slots up to `k` fits the budget. -/
theorem kept_of_load (hc : ∀ i, Light (cs i)) {sessions : ℕ → Option Session}
    (hs : ∀ i e, sessions i = some e → e.c = cs i) {k : ℕ} (hk : k < S.cap) {e : Session} (he : sessions k = some e)
    (hl : ∀ j, load sessions k j ≤ S.B * 2 ^ 32) : kept S cs k = cs k := by
  rw [kept_eq hk, keptAt, if_pos ((fits_iff k).2 fun j => le_trans ?_ (hl j))]
  rw [load, sum_range_succ, he, Option.elim_some, hs k e he]
  refine add_le_add (sum_le_sum fun i _ => (charge_keptAt_le i j).trans ?_) le_rfl
  rcases h : sessions i with _ | e'
  · rw [Option.elim_none]; exact charge_le (hc i) j
  · rw [Option.elim_some, hs i e' h]

/-- The kept challenges stay under the budget at each of the 128 roots that the ledger reads. -/
theorem keptAt_sum (hc : ∀ i, Light (cs i)) (j : Fin 128) (n : ℕ) :
    ∑ i ∈ range n, Complex.normSq (atRoot (keptAt B cs i) j) ≤ B := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases h : Fits B (keptUpTo B cs n ++ [cs n])
    · have h1 := (Nat.cast_le (α := ℝ)).2 ((fits_iff n).1 h j)
      have h2 : ∑ i ∈ range (n + 1), (2 : ℝ) ^ 32 * Complex.normSq (atRoot (keptAt B cs i) j) ≤
          ∑ i ∈ range (n + 1), (charge (keptAt B cs i) j : ℝ) := sum_le_sum fun i _ => le_charge (by
        rcases keptAt_cases (B := B) (cs := cs) i with h | h <;> rw [h]
        exacts [hc i, light_zero]) j
      rw [← mul_sum, sum_range_succ (fun i => (charge (keptAt B cs i) j : ℝ)),
        show keptAt B cs n = cs n from if_pos h] at h2
      push_cast at h1
      nlinarith
    · rw [sum_range_succ, show keptAt B cs n = 0 from if_neg h]
      simpa [atRoot] using ih

theorem evalAt_zeta (c : Fin 256 → ℤ) (j : Fin 128) : evalAt c (zeta (j.castLE (by norm_num))) = atRoot c j := by
  refine sum_congr rfl fun k _ => ?_
  rw [zeta, om, ← pow_mul, ← Complex.exp_nat_mul]
  congr 2
  simp only [Fin.val_castLE]; push_cast; ring
/-- Each of the 256 roots is one of the 128 that the ledger reads, or the conjugate of one. -/
theorem spec_zeta (j : Fin 256) : ∃ i : Fin 128, ∀ c, spec c (zeta j) = Complex.normSq (atRoot c i) := by
  by_cases h : (j : ℕ) < 128
  · refine ⟨⟨j, h⟩, fun c => ?_⟩
    rw [← evalAt_zeta, spec, Complex.sq_norm]; rfl
  · refine ⟨⟨255 - j, by omega⟩, fun c => ?_⟩
    have e : zeta j = (starRingEnd ℂ) (zeta ((⟨255 - j, by omega⟩ : Fin 128).castLE (by norm_num))) := by
      have hj := j.isLt
      rw [zeta, zeta, map_pow, conj_om, ← pow_mul]
      simp only [Fin.val_castLE]
      rw [show 511 * (2 * (255 - (j : ℕ)) + 1) = 512 * (2 * (255 - j)) + (2 * j + 1) by omega, pow_add om (512 * _), pow_mul om 512,
        om_pow_512, one_pow, one_mul]
    have f : ∀ ζ, evalAt c ((starRingEnd ℂ) ζ) = (starRingEnd ℂ) (evalAt c ζ) := fun ζ => by simp [evalAt, map_sum]
    rw [← evalAt_zeta, spec, e, f, Complex.sq_norm, Complex.normSq_conj]

/-- **The kept challenges stay under the budget** at all roots. -/
theorem kept_under (hc : ∀ i, Light (cs i)) : Under S.B fun k : Fin S.cap => kept S cs k := fun j => by
  obtain ⟨i, hi⟩ := spec_zeta j
  refine le_trans (le_of_eq ?_) (keptAt_sum (B := S.B) hc i S.cap)
  rw [sum_range]
  exact sum_congr rfl fun k _ => by rw [hi]; exact congrArg (fun c => Complex.normSq (atRoot c i)) (kept_eq k.isLt)
theorem kept_gram (hc : ∀ i, Light (cs i)) (m : ℕ) :
    ((S.B : ℝ) • 1 - (stack m fun k : Fin S.cap => kept S cs k)ᵀ * stack m fun k : Fin S.cap => kept S cs k).PosSemidef :=
  gram_psd (kept_under hc)
theorem kept_cov (hc : ∀ i, Light (cs i)) (hB : 0 < S.B) (m : ℕ) {ω : ℝ} (hω : 0 ≤ ω) :
    (ω • (1 - (S.B : ℝ)⁻¹ • ((stack m fun k : Fin S.cap => kept S cs k) *
      (stack m fun k : Fin S.cap => kept S cs k)ᵀ))).PosSemidef :=
  cov_psd (by exact_mod_cast hB) hω (kept_under hc)

/-- **Nilas's rule implies the signer's.** Of `count` slots, those in `D` are answered and charged in the ledger, and slot `k`
is not. If the ledger, `worst` for each other slot with no answer and the charge of `k` fit the budget, so does the load. -/
theorem load_of_rule {sessions : ℕ → Option Session} (hc : ∀ i e, sessions i = some e → Light e.c) {count k : ℕ}
    {D : Finset ℕ} (hD : D ⊆ range count) (hk : k < count) (hkD : k ∉ D) {e : Session} (he : sessions k = some e)
    {ledger : Fin 128 → ℕ} {j : Fin 128} (hl : ∑ i ∈ D, ((sessions i).elim worst fun e => charge e.c j) ≤ ledger j)
    (rule : ledger j + worst * (count - #D - 1) + charge e.c j ≤ B * 2 ^ 32) : load sessions k j ≤ B * 2 ^ 32 := by
  set f : ℕ → ℕ := fun i => (sessions i).elim worst fun e => charge e.c j with hf
  have top : ∀ i, f i ≤ worst := fun i => by
    show (sessions i).elim worst (fun e => charge e.c j) ≤ worst
    rcases h : sessions i with _ | e'
    · rw [Option.elim_none]
    · exact charge_le (hc i e' h) j
  have sub : insert k D ⊆ range count := insert_subset (mem_range.2 hk) hD
  have h1 : load sessions k j ≤ ∑ i ∈ range count, f i := sum_le_sum_of_subset (range_subset_range.2 hk)
  have h2 : ∑ i ∈ range count \ insert k D, f i ≤ (count - #D - 1) * worst := by
    refine (sum_le_card_nsmul _ _ _ fun i _ => top i).trans (le_of_eq ?_)
    rw [card_sdiff_of_subset sub, card_range, card_insert_of_notMem hkD, smul_eq_mul, Nat.sub_add_eq]
  rw [← sum_sdiff sub, sum_insert hkD, show f k = charge e.c j by simp [hf, he]] at h1
  have h3 : ∑ i ∈ D, f i ≤ ledger j := hl
  rw [mul_comm] at h2
  omega
end ShortLived
