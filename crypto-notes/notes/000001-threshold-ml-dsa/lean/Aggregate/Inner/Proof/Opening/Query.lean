import Aggregate.Inner.Proof.Opening.CodeB
import Aggregate.Inner.Proof.Opening.Rounds
open Compressed

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Iop.Front
open scoped Classical

namespace Aggregate.Iop.Inner.Open

variable {K E : Type} [Field K] [Algebra (ZMod 2) K] [Field E] [Algebra K E] [CharP E 2]

attribute [local irreducible] chance

def RDead (cm : ℕ → K) (A : Run E) : Prop :=
  Dead (pts E cm) A.code 0 (fun x _ => A.y x) A.h A.w

def Pair (cm : ℕ → K) (A G : Run E) (zj : E) : Prop :=
  ∀ a b, InL (pts E cm) A.code 0 (fun x _ => A.y x) a →
    InL (pts E cm) G.code 0 (fun x _ => G.y x) b →
    val A.code.n A.w a + zj * val G.code.n G.w b ≠ A.h + zj * G.h

def fldOf {t : ℕ} (d : Fin t → Fin (2 ^ 21)) : ℕ → ℕ :=
  fun q => if h : q < t then (d ⟨q, h⟩ : ℕ) else 0

def trunc (n : ℕ) (H : ℕ → E) : ℕ → E := fun u => if u < 2 ^ n then H u else 0

noncomputable def qGap (cm : ℕ → K) (A : Run E) (H : ℕ → E) (q₀ : ℕ) (fld : ℕ → ℕ) (q : ℕ) : E :=
  enc A.code.n H (pts E cm (A.code.pos (q - q₀) (fld q))) + A.y (A.code.pos (q - q₀) (fld q))

omit [CharP E 2] in
theorem val_trunc (n : ℕ) (w : (ℕ → E) → E) (H : ℕ → E) : val n w (trunc n H) = val n w H :=
  sum_congr rfl fun u hu => by rw [trunc, if_pos (mem_range.mp hu)]

omit [CharP E 2] in
theorem val_add (n : ℕ) (w w' : (ℕ → E) → E) (H : ℕ → E) :
    val n (fun r => w r + w' r) H = val n w H + val n w' H := by
  simp only [val, add_mul, sum_add_distrib]

omit [CharP E 2] in
theorem val_smul (n : ℕ) (a : E) (w : (ℕ → E) → E) (H : ℕ → E) :
    val n (fun r => a * w r) H = a * val n w H := by
  simp only [val, mul_sum, mul_assoc]

theorem N_le {c : Code} (hc : c.Ok) : c.N ≤ 2 ^ 32 :=
  Nat.pow_le_pow_right (by norm_num) hc.2.2.2.2.2.1

theorem val_rows {cm : ℕ → K} (hcm : Cantor cm) (A : Run E) (hA : A.code.Ok) (t q₀ : ℕ)
    (fld : ℕ → ℕ) (gq : E) (H : ℕ → E) :
    val A.code.n (rowsTerm cm A.code t q₀ fld gq) H + rowsClaim A t q₀ fld gq =
      ∑ i ∈ range A.code.queries, gq ^ (2 + t - 1 - (q₀ + i)) * qGap cm A H q₀ fld (q₀ + i) := by
  have h1 : val A.code.n (rowsTerm cm A.code t q₀ fld gq) H =
      ∑ i ∈ range A.code.queries, gq ^ (2 + t - 1 - (q₀ + i)) *
        enc A.code.n H (pts E cm (A.code.pos i (fld (q₀ + i)))) := by
    simp only [val, rowsTerm, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    rw [← val_row hcm ((pos_lt hA (mem_range.mp hi) _).trans_le (N_le hA)), val, mul_sum]
    exact sum_congr rfl fun u _ => mul_assoc _ _ _
  rw [h1, rowsClaim, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [qGap, Nat.add_sub_cancel_left, mul_add]

theorem chance_qGap {cm : ℕ → K} (A : Run E) (hA : A.code.Ok) {t q₀ : ℕ}
    (ht : q₀ + A.code.queries ≤ t) (H : ℕ → E)
    (hH : ¬ InL (pts E cm) A.code 0 (fun x _ => A.y x) (trunc A.code.n H)) :
    chance {d : Fin t → Fin (2 ^ 21) |
      ∀ i < A.code.queries, qGap cm A H q₀ (fldOf d) (q₀ + i) = 0} ≤ A.code.miss := by
  have hS : Set.ncard {x : Fin A.code.N | ∀ j < 2 ^ 0, enc A.code.n
      (fun k => trunc A.code.n H (k + 2 ^ A.code.n * j)) (pts E cm x) = A.y x} < A.code.agree := by
    by_contra hn
    refine hH ⟨fun u hu => ?_, not_lt.mp hn⟩
    exact if_neg (not_lt.mpr hu)
  refine le_trans (chance_mono ?_) (strata_miss hA ht _ hS)
  intro d hd i hi
  refine ⟨⟨A.code.pos i (fldOf d (q₀ + i)), pos_lt hA hi _⟩, fun j hj => ?_, rfl⟩
  have hj0 : j = 0 := by simpa using hj
  have h := hd i hi
  rw [qGap, Nat.add_sub_cancel_left, CharTwo.add_eq_zero] at h
  rw [← h, hj0]
  refine sum_congr rfl fun k hk => ?_
  simp only [Nat.mul_zero, Nat.add_zero, trunc, if_pos (mem_range.mp hk)]

def missOf (A : Run E) (J : Option (Run E)) : ℚ :=
  max A.code.miss (((J.map Run.code).map Code.miss).getD 0)

def DeadJ (cm : ℕ → K) (A : Run E) (J : Option (Run E)) (zj : E) : Prop :=
  match J with
  | some g => Pair cm A g zj
  | none => RDead cm A

omit [CharP E 2] in
theorem joining_some {A g : Run E} {G : Option (Run E)} (h : joining A G = some g) :
    G = some g ∧ g.code.n = A.code.n := by
  simpa [joining, Option.filter_eq_some_iff] using h

theorem gap_form {cm : ℕ → K} (hcm : Cantor cm) (A : Run E) (G : Option (Run E)) (zj : E)
    (hA : A.code.Ok) (hAw : AffOn (Set.Iio A.code.n) A.w)
    (hG : ∀ g ∈ G, g.code.Ok ∧ AffOn (Set.Iio g.code.n) g.w)
    (hD : DeadJ cm A (joining A G) zj) (T : ℕ → E) :
    ∃ (g₀ : E) (δ : (ℕ → ℕ) → ℕ → E),
      (∀ fld gq, val (total A G) (afterQueries cm A (joining A G) zj fld gq).2 T +
        (afterQueries cm A (joining A G) zj fld gq).1 =
          g₀ + ∑ q ∈ range (count A G), gq ^ (2 + count A G - 1 - q) * δ fld q) ∧
      (g₀ = 0 → chance {d : Fin (count A G) → Fin (2 ^ 21) |
        ∀ q < count A G, δ (fldOf d) q = 0} ≤ missOf A (joining A G)) := by
  cases hJ : joining A G with
  | none =>
    have ht : total A G = A.code.n := by simp [total, hJ]
    have hc : count A G = A.code.queries := by simp [count, hJ]
    rw [hJ] at hD
    rw [ht, hc]
    refine ⟨val A.code.n A.w T + A.h, qGap cm A T 0, fun fld gq => ?_, fun h0 => ?_⟩
    · have := val_rows hcm A hA A.code.queries 0 fld gq T
      simp only [Nat.zero_add] at this
      simp only [afterQueries]
      rw [val_add, ← this]
      ring
    · have hH : ¬ InL (pts E cm) A.code 0 (fun x _ => A.y x) (trunc A.code.n T) := fun hT =>
        hD _ hT ((val_trunc _ _ _).trans (CharTwo.add_eq_zero.mp h0))
      refine le_trans (chance_mono ?_)
        ((chance_qGap A hA (t := A.code.queries) (q₀ := 0) (by omega) T hH).trans (le_max_left _ _))
      intro d hd i hi
      exact hd _ (by omega)
  | some g =>
    obtain ⟨hGg, hn⟩ := joining_some hJ
    obtain ⟨hg, hgw⟩ := hG g (by rw [hGg]; rfl)
    have ht : total A G = A.code.n + 1 := by simp [total, hJ]
    have hc : count A G = A.code.queries + g.code.queries := by simp [count, hJ]
    rw [hJ] at hD
    rw [ht, hc]
    refine ⟨val A.code.n A.w T + zj * val g.code.n g.w (fun u => T (u + 2 ^ A.code.n)) +
      (A.h + zj * g.h), fun fld q => if q < A.code.queries then qGap cm A T 0 fld q else
        qGap cm g (fun u => T (u + 2 ^ A.code.n)) A.code.queries fld q, fun fld gq => ?_,
      fun h0 => ?_⟩
    · have h1 := val_rows hcm A hA (A.code.queries + g.code.queries) 0 fld gq T
      have h2 := val_rows hcm g hg (A.code.queries + g.code.queries) A.code.queries fld gq
        (fun u => T (u + 2 ^ A.code.n))
      simp only [Nat.zero_add] at h1
      have a1 := hAw.add (aff_rowsTerm cm A.code (A.code.queries + g.code.queries) 0 fld gq)
      have a2 := (hgw.const_mul zj).add
        (aff_rowsTerm cm g.code (A.code.queries + g.code.queries) A.code.queries fld gq)
      rw [hn] at a2
      simp only [afterQueries]
      rw [val_join a1 a2, val_add, val_add, val_smul, sum_range_add]
      have e1 : ∑ q ∈ range A.code.queries, gq ^ (2 + (A.code.queries + g.code.queries) - 1 - q) *
          (if q < A.code.queries then qGap cm A T 0 fld q else
            qGap cm g (fun u => T (u + 2 ^ A.code.n)) A.code.queries fld q) = _ :=
        (sum_congr rfl fun q hq => by rw [if_pos (mem_range.mp hq)]).trans h1.symm
      have e2 : ∑ i ∈ range g.code.queries,
          gq ^ (2 + (A.code.queries + g.code.queries) - 1 - (A.code.queries + i)) *
          (if A.code.queries + i < A.code.queries then qGap cm A T 0 fld (A.code.queries + i) else
            qGap cm g (fun u => T (u + 2 ^ A.code.n)) A.code.queries fld (A.code.queries + i)) = _ :=
        (sum_congr rfl fun q _ => by rw [if_neg (by omega)]).trans h2.symm
      rw [e1, e2, hn]
      ring
    · by_cases hT : InL (pts E cm) A.code 0 (fun x _ => A.y x) (trunc A.code.n T)
      · have hH : ¬ InL (pts E cm) g.code 0 (fun x _ => g.y x)
            (trunc g.code.n fun u => T (u + 2 ^ A.code.n)) := fun hT' =>
          hD _ _ hT hT' (by rw [val_trunc, val_trunc]; exact CharTwo.add_eq_zero.mp h0)
        refine le_trans (chance_mono ?_) ((chance_qGap g hg
          (t := A.code.queries + g.code.queries) (q₀ := A.code.queries) le_rfl _ hH).trans
            (le_max_right _ _))
        intro d hd i hi
        have := hd (A.code.queries + i) (by omega)
        simpa only [if_neg (show ¬ A.code.queries + i < A.code.queries by omega)] using this
      · refine le_trans (chance_mono ?_) ((chance_qGap A hA
          (t := A.code.queries + g.code.queries) (q₀ := 0) (by omega) T hT).trans (le_max_left _ _))
        intro d hd i hi
        have := hd i (by omega)
        simpa only [if_pos hi, Nat.zero_add] using this

variable [Fintype E]

theorem chance_gq (t : ℕ) (g₀ e : E) (δ : ℕ → E) (h : g₀ ≠ 0 ∨ e ≠ 0 ∨ ∃ q < t, δ q ≠ 0) :
    chance {gq : E | g₀ + ∑ q ∈ range t, gq ^ (2 + t - 1 - q) * δ q + gq * e = 0} ≤
      (t + 1 : ℕ) / (Fintype.card E : ℚ) := by
  set p : E[X] := C g₀ + ∑ q ∈ range t, monomial (2 + t - 1 - q) (δ q) + monomial 1 e with hp
  have hne : p ≠ 0 := by
    intro h0
    have hco : ∀ n, p.coeff n = 0 := fun n => by rw [h0, coeff_zero]
    simp only [hp, coeff_add, finsetSum_coeff, coeff_monomial, coeff_C] at hco
    rcases h with h | h | ⟨q, hq, h⟩
    · have := hco 0
      rw [sum_eq_zero (fun q hq => if_neg (by have := mem_range.mp hq; omega))] at this
      simp at this
      exact h this
    · have := hco 1
      rw [sum_eq_zero (fun q hq => if_neg (by have := mem_range.mp hq; omega))] at this
      simp at this
      exact h this
    · have := hco (2 + t - 1 - q)
      rw [sum_eq_single q (fun q' hq' hne => if_neg (by have := mem_range.mp hq'; omega))
        (fun hn => absurd (mem_range.mpr hq) hn), if_neg (by omega), if_pos rfl,
        if_neg (by omega)] at this
      simp at this
      exact h this
  have hd : p.natDegree ≤ t + 1 := by
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
    · rw [natDegree_C]; omega
    · exact natDegree_sum_le_of_forall_le _ _ fun q _ => (natDegree_monomial_le _).trans (by omega)
    · exact (natDegree_monomial_le _).trans (by omega)
  refine le_trans (chance_mono ?_) (chance_roots p hne hd)
  intro gq hq
  have hq' : _ = (0 : E) := hq
  show eval gq p = 0
  simp only [hp, eval_add, eval_C, eval_finsetSum, eval_monomial, pow_one]
  rw [← hq', mul_comm e gq]
  congr 2
  exact sum_congr rfl fun q _ => mul_comm _ _

omit [CharP E 2] [Fintype E] in
theorem missOf_nonneg (A : Run E) (J : Option (Run E)) : 0 ≤ missOf A J :=
  le_trans (by unfold Code.miss; positivity) (le_max_left _ _)

theorem chance_queries {cm : ℕ → K} (hcm : Cantor cm) (A : Run E) (G : Option (Run E)) (zj : E)
    (hA : A.code.Ok) (hAw : AffOn (Set.Iio A.code.n) A.w)
    (hG : ∀ g ∈ G, g.code.Ok ∧ AffOn (Set.Iio g.code.n) g.w)
    (hD : DeadJ cm A (joining A G) zj) (I : Set (ℕ → E)) {L : ℕ} (hI : I.encard ≤ L)
    (e : (ℕ → E) → E) (he : ∀ T ∈ I, ∀ T' ∈ I, e T = 0 → e T' = 0 → T = T') :
    chance {d : (Fin (count A G) → Fin (2 ^ 21)) × E | ∃ T ∈ I,
      val (total A G) (afterQueries cm A (joining A G) zj (fldOf d.1) d.2).2 T +
        (afterQueries cm A (joining A G) zj (fldOf d.1) d.2).1 + d.2 * e T = 0} ≤
      missOf A (joining A G) + (L * (count A G + 1) : ℕ) / (Fintype.card E : ℚ) := by
  choose g₀ δ hf hm using gap_form hcm A G zj hA hAw hG hD
  have hU : chance {d : Fin (count A G) → Fin (2 ^ 21) | ∃ T ∈ I, e T = 0 ∧ g₀ T = 0 ∧
      ∀ q < count A G, δ T (fldOf d) q = 0} ≤ missOf A (joining A G) := by
    by_cases hex : ∃ T ∈ I, e T = 0 ∧ g₀ T = 0
    · obtain ⟨T, hT, h1, h2⟩ := hex
      refine le_trans (chance_mono ?_) (hm T h2)
      rintro d ⟨T', hT', h1', _, h3⟩
      rw [he T hT T' hT' h1 h1']
      exact h3
    · refine le_trans (chance_mono (B := ∅) ?_) (by rw [chance_empty]; exact missOf_nonneg _ _)
      rintro d ⟨T', hT', h1', h2', _⟩
      exact absurd ⟨T', hT', h1', h2'⟩ hex
  refine chance_pair _ (fun (d : Fin (count A G) → Fin (2 ^ 21)) (gq : E) => ∃ T ∈ I,
      val (total A G) (afterQueries cm A (joining A G) zj (fldOf d) gq).2 T +
        (afterQueries cm A (joining A G) zj (fldOf d) gq).1 + gq * e T = 0) hU (by positivity)
    fun d hd => ?_
  have := chance_family I hI (fun T => {gq : E | g₀ T + ∑ q ∈ range (count A G),
      gq ^ (2 + count A G - 1 - q) * δ T (fldOf d) q + gq * e T = 0})
    (p := (count A G + 1 : ℕ) / (Fintype.card E : ℚ)) (by positivity) fun T hT => by
      refine chance_gq _ _ _ _ ?_
      by_contra hn
      push Not at hn
      exact hd ⟨T, hT, hn.2.1, hn.1, hn.2.2⟩
  refine le_trans (chance_mono ?_) (this.trans (le_of_eq ?_))
  · rintro gq ⟨T, hT, h⟩
    exact ⟨T, hT, by rw [hf] at h; exact h⟩
  · push_cast; ring

theorem chance_join {cm : ℕ → K} (hcm : Cantor cm) (A g : Run E) (hA : A.code.Ok)
    (hg : g.code.Ok) (h : RDead cm A ∨ RDead cm g) :
    chance {zj : E | ¬ Pair cm A g zj} ≤ (A.code.L * g.code.L : ℕ) / (Fintype.card E : ℚ) := by
  have h1 := inL_encard (E := E) hcm hA 0 (fun x _ => A.y x)
  have h2 := inL_encard (E := E) hcm hg 0 (fun x _ => g.y x)
  have h3 : ({T | InL (pts E cm) A.code 0 (fun x _ => A.y x) T} ×ˢ
      {T | InL (pts E cm) g.code 0 (fun x _ => g.y x) T}).encard ≤ (A.code.L * g.code.L : ℕ) := by
    rw [Set.encard_prod]
    push_cast
    exact mul_le_mul' h1 h2
  have := chance_family _ h3 (fun p => {zj : E |
      val A.code.n A.w p.1 + zj * val g.code.n g.w p.2 = A.h + zj * g.h})
    (p := (1 : ℕ) / (Fintype.card E : ℚ)) (by positivity) fun p hp => by
      refine chance_of_ncard _ (Set.ncard_le_one_iff_subsingleton.mpr ?_)
      intro z hz z' hz'
      have e : _ = _ := hz
      have e' : _ = _ := hz'
      by_contra hne
      have hb : val g.code.n g.w p.2 = g.h := by
        have : (z - z') * (val g.code.n g.w p.2 - g.h) = 0 := by linear_combination e - e'
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne))
      rcases h with h | h
      · exact h p.1 hp.1 (by rw [hb] at e; exact add_right_cancel e)
      · exact h p.2 hp.2 hb
  refine le_trans (chance_mono ?_) (this.trans (le_of_eq ?_))
  · intro z hz
    simp only [Pair, Set.mem_ofPred_eq, not_forall, not_not] at hz
    obtain ⟨a, b, ha, hb, e⟩ := hz
    exact ⟨(a, b), ⟨ha, hb⟩, e⟩
  · push_cast; ring

end Aggregate.Iop.Inner.Open
