import Seed.Whole.Statement
import Seed.Whole.Proof.Numbers
import Seed.Proof.SessionHashed
/-! # The five bounds in the mean over H, at 25 parties -/
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 600
noncomputable section
namespace Seed.Session.Whole
open Classical Finset Common Seed.Session.Frame Seed.Session.Real
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col Sd Cn EK DK Ct VK : Type} {k : ℕ} {Y α : Type}
  [Fintype VK] [Fintype EK] [Fintype Ct] {w : Frame p Pr (kinds VK Sd Cn EK Ct) K G Col k} {Dg : Type}
  {Ss SK X O Rn Sg Dp Gs Lg : Type} [Fintype Pr] [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K]
  [Nonempty K] [Fintype G] [Nonempty G] [Fintype Y] [Nonempty Y] [Fintype Col] [Fintype Dg] [Nonempty Dg] [Fintype Sd]
  [Nonempty Sd] [Fintype Cn] [Nonempty Cn] [Fintype Ss] [Nonempty Ss] [Fintype Gs] [Nonempty Gs] [Fintype Lg]
  [Nonempty Lg] [Fintype Dp] [Nonempty Dp] [Fintype X] (sig : Option (Pr ⊕ P) → Sig Ss VK SK (Dp ⊕ O) Rn Sg)
  (real : Bool) (kem : Kem Sd Cn EK DK Ct K)

theorem mean_le {f g h : (Signable w Dg ⊕ X → Dp) → ℝ} {c : ℝ} (e : ∀ H, f H ≤ g H + h H + c) :
    meanH f ≤ meanH g + meanH h + c := by
  have z : (0 : ℝ) < Fintype.card (Signable w Dg ⊕ X → Dp) := by exact_mod_cast Fintype.card_pos
  simp only [meanH]
  rw [← add_div, div_add' _ _ _ z.ne', ← sum_add_distrib]
  refine div_le_div_of_nonneg_right ((sum_le_sum fun H _ => e H).trans_eq ?_) z.le
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_comm]
theorem mean_gap {f g h : (Signable w Dg ⊕ X → Dp) → ℝ} (e : ∀ H, |f H - g H| ≤ h H) :
    |meanH f - meanH g| ≤ meanH h := by
  simp only [meanH]
  rw [← sub_div, ← sum_sub_distrib, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun H _ => e H)) (Nat.cast_nonneg _)
theorem mean_add (f g : (Signable w Dg ⊕ X → Dp) → ℝ) : meanH (fun H => f H + g H) = meanH f + meanH g := by
  simp only [meanH, sum_add_distrib, add_div]

theorem links_le (h : Sizes w Dg Dp Gs Lg kem) : #(links w) ≤ 1250 * 2 ^ 20 := by
  have c : ∀ s, #(p.committee s) ≤ 25 := fun s => (h.ok.setup.2.1 s).2.1
  have one : ∀ π, #{l ∈ links w | l.1 = π} ≤ 50 := fun π => by
    have a : #{ρ | w.attempt ρ = w.attempt π} ≤ 25 := le_trans (card_le_card_of_injOn (t := p.committee (w.attempt π)) w.point
      (fun ρ hρ => by rw [← (mem_filter.1 (mem_coe.1 hρ)).2]; exact h.ok.point ρ) fun ρ hρ ρ' hρ' e =>
        card_le_one.1 (h.once.2 (w.attempt π) (w.point ρ')) ρ (mem_filter.2 ⟨mem_univ _, (mem_filter.1 hρ).2, e⟩) ρ'
          (mem_filter.2 ⟨mem_univ _, (mem_filter.1 hρ').2, rfl⟩)) (c _)
    refine le_trans (card_le_card_of_injOn (t := ({ρ | w.attempt ρ = w.attempt π} : Finset Pr).disjSum
      (p.committee (w.attempt π))) (·.2) (fun l hl => ?_) fun l hl l' hl' e =>
        Prod.ext ((mem_filter.1 hl).2.trans (mem_filter.1 hl').2.symm) e) ?_
    · obtain ⟨b, rfl⟩ := mem_filter.1 (mem_coe.1 hl)
      have := (mem_filter.1 b).2
      obtain ⟨π, ρ | j⟩ := l
      · exact inl_mem_disjSum.2 (mem_filter.2 ⟨mem_univ _, this⟩)
      · exact inr_mem_disjSum.2 this
    · rw [card_disjSum]
      have := c (w.attempt π)
      omega
  have := card_le_mul_card_image_of_maps_to (s := links w) (t := univ) (f := (·.1)) (fun _ _ => mem_univ _) 50
    fun π _ => by convert one π
  have := h.counts.1
  rw [card_univ] at *
  omega

variable (V Pr) in
/-- The terms for false fits, for the degree check and for a guess of a short key. -/
def checks (q : ℕ) : ℝ := (q + Fintype.card Pr * Fintype.card V * (25 : ℕ) ^ 2) * (1 / 3329 ^ 21) +
  split (Pr := Pr) 25 3268760 (1 / 3329 ^ 36) q + q / 2 ^ 256
theorem terms_le (h : Sizes w Dg Dp Gs Lg kem) {q : ℕ} (hq : 2 ^ 64 ≤ q) (𝒜 : Prog (KCall w Dg) (KCall.Reply Y) α) (T : ℝ) :
    collide Dg 25 (6 * q) (2 ^ 40) + added real kem 25 (6 * q) (2 ^ 40) (1 / 2 ^ 249) 𝒜 + T + guess P Pr Gs Lg 1 q +
      checks V Pr q ≤ ∑ l ∈ links w, |kem.cca (toCca real kem l 𝒜) true - kem.cca (toCca real kem l 𝒜) false| + T +
        (1302 * 2 ^ 20 * kem.fails + q / 2 ^ 221 + q ^ 2 / 2 ^ 369 - clash Dp 25 (3 * q)) := by
  have hq' : (2 : ℝ) ^ 64 ≤ q := by exact_mod_cast hq
  have hL : (#(links w) : ℝ) ≤ 1250 * 2 ^ 20 := by exact_mod_cast links_le kem h
  have hr : (Fintype.card Pr : ℝ) ≤ 25 * 2 ^ 20 := by exact_mod_cast h.counts.1
  have ha : (Fintype.card P : ℝ) ≤ 2 ^ 20 := by exact_mod_cast h.counts.2.1
  have hv : (Fintype.card V : ℝ) ≤ 2 ^ 15 := by exact_mod_cast h.counts.2.2
  have hn : (Fintype.card (Pr ⊕ P) : ℝ) ≤ 26 * 2 ^ 20 := by rw [Fintype.card_sum]; push_cast; linarith
  have f0 : 0 ≤ kem.fails := by unfold Kem.fails Seed.share; positivity
  have s := squares (c := 2 ^ 40) hq' (by positivity) le_rfl
  have l := lines (c := 2 ^ 40) hq' (by positivity) le_rfl hL (Nat.cast_nonneg _) hn hr
    (Nat.cast_nonneg _) ha (Nat.cast_nonneg _) hv
  have m1 := mul_le_mul_of_nonneg_right hL f0
  have m2 := mul_le_mul_of_nonneg_right hn f0
  simp only [collide, added, guess, checks, split, clash, add_assoc (|_|), sum_add_distrib, sum_const, nsmul_eq_mul,
    h.short.1, h.short.2.1, h.short.2.2, h.long.1, h.long.2, h.digests.1, h.digests.2]
  generalize ∑ l ∈ links w, |kem.cca (toCca real kem l 𝒜) true - kem.cca (toCca real kem l 𝒜) false| = A
  generalize (Fintype.card (Pr ⊕ P) : ℝ) = n at *
  push_cast
  have e1 : (25 + 2 : ℝ) = 27 := by norm_num
  have e2 : (25 + 1 : ℝ) = 26 := by norm_num
  simp only [e1, e2]
  linarith

omit sig in
theorem calls_hash {𝒜 : HXAdversary w Dg Y Ss X O Rn Sg Gs Lg Dp α} {o : XCall w Dg (X ⊕ O) Rn Sg Gs Lg → Bool} {o' n}
    (h : 𝒜.Calls o' n) (e : ∀ x, o x → o' (.inl x)) (H) : (withHash H 𝒜).Calls o n := by
  rw [← one_mul n]
  refine Prog.Calls.via (k := 1) (fun x => ?_) h
  cases x with
  | inl x =>
    refine (Prog.Calls.call x).mono ?_
    have := e x
    cases a : o x <;> simp_all
  | inr m => trivial

theorem forged_le (h : Sizes w Dg Dp Gs Lg kem) {𝒜 : HXAdversary w Dg Y Ss X O Rn Sg Gs Lg Dp α} {q}
    (hq : Counted 𝒜 q) : meanH (fun H => hforge sig H real kem (toSigned (withHash H 𝒜))) ≤
      forges sig real kem 𝒜 + keysMeet sig + clash Dp 25 (3 * q) :=
  (hjoined (Y := Y) (Gs := Gs) (Lg := Lg) sig kem α real 25 q (by norm_num)
    fun s => (h.ok.setup.2.1 s).2.1).2 𝒜 hq.2.1

theorem bounds : Bounds Y w Dg X Gs Lg sig kem := fun h => by
  have x := fun H => (hclaim (Y := Y) (Gs := Gs) (Lg := Lg) (X := X) sig H kem).2.2 25 3268760 1 _ _ _ h.ok h.once
    h.spread (by rw [h.field.1]; norm_num) h.fits.1 h.fits.2
  have s0 : ∀ q, 0 ≤ split (Pr := Pr) 25 3268760 (1 / 3329 ^ 36) q := fun q => by unfold split; positivity
  refine ⟨links_le kem h, fun real 𝒜 q hq => ?_, fun 𝒜 q hq => ?_⟩
  · have y := fun H => (x H).1 real (withHash H 𝒜) q (2 ^ 40) q q (calls_hash hq.2.1 (fun _ _ => rfl) H)
      (calls_hash hq.2.2 (fun x a => by
        rcases x with (_ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ <;> first | rfl | cases a) H)
      (calls_hash hq.2.1 (fun _ _ => rfl) H)
      (calls_hash hq.2.1 (fun _ _ => rfl) H)
    have t := fun H => terms_le real kem h hq.1 (unsign (hashing sig H) (toSigned (withHash H 𝒜)))
      (hforge sig H real kem (toSigned (withHash H 𝒜)))
    have f := forged_le sig real kem h hq
    have a : (0 : ℝ) ≤ q * (1 / 3329 ^ 21) := by positivity
    have b : (0 : ℝ) ≤ Fintype.card Pr * Fintype.card V * (25 : ℕ) ^ 2 * (1 / 3329 ^ 21) := by positivity
    have c : (0 : ℝ) ≤ q / 2 ^ 256 := by positivity
    have fin : ∀ E, (∀ H, xPlay (hashing sig H) real kem (withHash H 𝒜) E ≤ checks V Pr q +
        (collide Dg 25 (6 * q) (2 ^ 40) + added real kem 25 (6 * q) (2 ^ 40) (1 / 2 ^ 249)
          (unsign (hashing sig H) (toSigned (withHash H 𝒜))) + hforge sig H real kem (toSigned (withHash H 𝒜)) +
          guess P Pr Gs Lg 1 q)) → play sig real kem 𝒜 E ≤ schemes sig real kem 𝒜 + q / 2 ^ 221 + q ^ 2 / 2 ^ 369 :=
      fun E e => by
      have := mean_le fun H => ((e H).trans_eq (add_comm _ _)).trans (t H)
      simp only [play, schemes, hits]
      linarith
    refine ⟨fin _ fun H => (y H).2.1.trans ?_, fin _ fun H => (y H).2.2.1.trans ?_, fin _ fun H => (y H).2.2.2.trans ?_⟩ <;>
      refine add_le_add ?_ le_rfl <;> simp only [checks, add_mul] <;> linarith
  · have y := fun H => (x H).2 (withHash H 𝒜) q (2 ^ 40) q q q (calls_hash hq.2.1 (fun _ _ => rfl) H)
      (calls_hash hq.2.2 (fun x a => by
        rcases x with (_ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ <;> first | rfl | cases a) H)
      (calls_hash hq.2.1 (fun _ _ => rfl) H)
      (calls_hash hq.2.1 (fun _ _ => rfl) H) (calls_hash hq.2.1 (fun _ _ => rfl) H)
    have t := fun b H => terms_le b kem h hq.1 (unsign (hashing sig H) (toSigned (withHash H 𝒜)))
      (hforge sig H b kem (toSigned (withHash H 𝒜)))
    have f := fun b => forged_le sig b kem h hq
    have f1 := f true
    have f0 := f false
    have c : (q : ℝ) / Fintype.card K + q / Fintype.card F ^ p.a + split (Pr := Pr) 25 3268760 (1 / 3329 ^ 36) q ≤
        2 * checks V Pr q := by
      have b : (0 : ℝ) ≤ Fintype.card Pr * Fintype.card V * (25 : ℕ) ^ 2 * (1 / 3329 ^ 21) := by positivity
      have a : (0 : ℝ) ≤ q * (1 / 3329 ^ 21) := by positivity
      have c : (0 : ℝ) ≤ q / 2 ^ 256 := by positivity
      have := s0 q
      rw [h.short.1, h.field.1, h.field.2, div_eq_mul_one_div (q : ℝ) (_ ^ 21)]
      simp only [checks, add_mul]
      push_cast at *
      linarith
    have e : (q : ℝ) / 2 ^ 220 = 2 * (q / 2 ^ 221) ∧ (q : ℝ) ^ 2 / 2 ^ 368 = 2 * (q ^ 2 / 2 ^ 369) := ⟨by ring, by ring⟩
    refine (mean_gap y).trans ((mean_le (c := 2 * (1302 * 2 ^ 20 * kem.fails + q / 2 ^ 221 + q ^ 2 / 2 ^ 369 -
      clash Dp 25 (3 * q))) (g := fun H => (∑ l ∈ links w,
        |kem.cca (toCca true kem l (unsign (hashing sig H) (toSigned (withHash H 𝒜)))) true -
          kem.cca (toCca true kem l (unsign (hashing sig H) (toSigned (withHash H 𝒜)))) false|) + ∑ l ∈ links w,
        |kem.cca (toCca false kem l (unsign (hashing sig H) (toSigned (withHash H 𝒜)))) true -
          kem.cca (toCca false kem l (unsign (hashing sig H) (toSigned (withHash H 𝒜)))) false|)
      (h := fun H => hforge sig H true kem (toSigned (withHash H 𝒜)) + hforge sig H false kem (toSigned (withHash H 𝒜)))
      fun H => ?_).trans ?_)
    · have t1 := t true H
      have t0 := t false H
      rw [Fintype.sum_bool]
      linarith
    · rw [mean_add, mean_add, e.1, e.2]
      simp only [schemes, hits]
      linarith

omit sig in
theorem withheld : Withheld Y w Dg Ss X O Rn Sg Dp Gs Lg := fun all α 𝒜 q h => by
  refine ⟨h.1.trans (by omega), Prog.Calls.via (k := 2) (fun x => ?_) h.2.1, ?_⟩
  · unfold guard
    split
    · exact ⟨by simp, fun o => by dsimp only; split_ifs; exacts [⟨by simp, fun _ => trivial⟩, trivial]⟩
    · exact (Prog.Calls.call_one _).mono (by simp)
  · rw [← one_mul (2 ^ 40)]
    refine Prog.Calls.via (k := 1) (fun x => ?_) h.2.2
    unfold guard
    split
    · exact ⟨by simp, fun o => by dsimp only; split_ifs; exacts [⟨by simp, fun _ => trivial⟩, trivial]⟩
    · exact (Prog.Calls.call _).mono (by simp)
end Seed.Session.Whole
