import LowerBounds.Copies.Statement.Sizes
import LowerBounds.Copies.Proof.Weighted
import LowerBounds.Copies.Proof.Rules
/-! # Proof of the bound for rules that read sizes

Windows on a circle ask no party more than `X` times. A party that has answered fewer than `X` sessions of size `s` holds the
record of a lone run, so it answers. All windows complete, and their weights add up to `Q`. -/
noncomputable section
namespace LowerBounds.Copies
open Classical Finset Common LowerBounds.Leak Function
open scoped ENNReal NNReal
variable {Ω K St Out : Type} {ℓ m : ℕ}

theorem completed_le (rule : SizeRule m) (s : ℕ) : ∀ (L : List (Finset (Fin m))) (seen : Sizes m),
    completed rule s L seen ≤ L.length
  | [], _ => le_rfl
  | G :: rest, seen => by
    have := completed_le rule s rest (noted rule s G seen)
    simp only [completed, List.length_cons]
    split_ifs <;> omega

/-- In a lone run that completes `X` sessions, each member accepts after each number of sessions below `X`. -/
theorem accepts_of_lone (rule : SizeRule m) (s : ℕ) (G : Finset (Fin m)) : ∀ (X : ℕ) (seen : Sizes m),
    completed rule s (List.replicate X G) seen = X → ∀ k < X, ∀ i ∈ G, rule i (seen i ++ List.replicate k s) s
  | 0, _, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | X + 1, seen, h, k, hk => by
    have hle := completed_le rule s (List.replicate X G) (noted rule s G seen)
    rw [List.length_replicate] at hle
    simp only [List.replicate_succ, completed] at h
    split_ifs at h with hall
    · intro i hi
      rcases k with _ | k
      · simpa using hall i hi
      · have := accepts_of_lone rule s G X (noted rule s G seen) (by omega) k (by omega) i hi
        simpa [noted, hi, hall i hi, List.replicate_succ] using this
    · omega

namespace Capped
variable {S : Capped Ω K Unit St (Finset (Fin m)) Out ℓ} {w : Out → ℝ≥0} {rule : SizeRule m} {sizes : St → Sizes m} {T h : ℕ}

/-- Under a plan that asks no party more than `X` times, each step shows a response of the session's weight. -/
theorem plan_run (hS : S.ReadsSizes w rule sizes T h) (key : Vec ℓ ℤ) (plan : ℕ → Finset (Fin m)) (n X : ℕ)
    (hcard : ∀ t < n, #(plan t) = h) (hmany : ∀ i, #{t ∈ range n | i ∈ plan t} ≤ X)
    (hr : ∀ i k, k < X → rule i (List.replicate k (T - 1 + h)) (T - 1 + h)) :
    ∀ (k : ℕ) (x : Config Unit St (Seen Out ℓ)), x.2.length + k = n →
      (sizes (x.1 ()) = fun i => List.replicate #{t ∈ range x.2.length | i ∈ plan t} (T - 1 + h)) →
      ∀ x' ∈ ((S.net key).run (fun seen => plan seen.length) k x).support,
        total (weighed w x'.2) = total (weighed w x.2) + k * ((T - 1 + h : ℕ) / (T * h) : ℝ≥0)
  | 0, x, _, _, x', hx => by simp [Net.run] at hx; simp [hx]
  | k + 1, x, hlen, hsz, x', hx => by
    have hnext : ∀ i, #{t ∈ range (x.2.length + 1) | i ∈ plan t} =
        #{t ∈ range x.2.length | i ∈ plan t} + if i ∈ plan x.2.length then 1 else 0 := fun i => by
      rw [range_add_one, filter_insert]
      split_ifs
      · exact card_insert_of_notMem (by simp)
      · rfl
    have hall : ∀ i ∈ plan x.2.length, rule i (sizes (x.1 ()) i) (T - 1 + h) := fun i hi => by
      rw [hsz]
      refine hr i _ ?_
      have h1 := hnext i
      have h2 : #{t ∈ range (x.2.length + 1) | i ∈ plan t} ≤ #{t ∈ range n | i ∈ plan t} :=
        card_le_card (filter_subset_filter _ (range_subset_range.2 (by omega)))
      have h3 := hmany i
      rw [if_pos hi] at h1
      omega
    have hc := hcard x.2.length (by omega)
    rw [Capped.run_succ, PMF.mem_support_bind_iff] at hx
    obtain ⟨⟨st, o, y⟩, hr', hx⟩ := hx
    obtain ⟨hy, hw⟩ := hS.respond _ _ _ hc hall _ hr'
    have hnote := hS.note _ _ _ hc _ hr'
    obtain ⟨y, rfl⟩ := Option.isSome_iff_exists.1 hy
    obtain ⟨c, -, hx⟩ := (PMF.mem_support_bind_iff _ _ _).1 hx
    have ih := plan_run hS key plan n X hcard hmany hr k _ (by simp [Capped.after]; omega) (by
      simp only [Capped.after, List.length_append, List.length_singleton]
      have eu : ∀ (inst : DecidableEq Unit) (b : St), @update Unit (fun _ => St) inst x.1 (S.who x.2.length) b () = b :=
        fun inst b => @update_self Unit (fun _ => St) inst (S.who x.2.length) b x.1
      rw [eu, hS.keep, hnote]
      funext i
      have e : sizes (x.1 (S.who x.2.length)) i = List.replicate #{t ∈ range x.2.length | i ∈ plan t} (T - 1 + h) :=
        congrFun hsz i
      by_cases hi : i ∈ plan x.2.length
      · have := hall i hi
        rw [noted, if_pos ⟨hi, this⟩, e, hnext, if_pos hi, List.replicate_succ']
      · rw [noted, if_neg fun h => hi h.1, e, hnext, if_neg hi, add_zero]) x' hx
    rw [ih]
    simp only at hw
    simp only [Capped.after, weighed, total, List.filterMap_append, List.map_append, List.sum_append]
    simp [hw]; ring
end Capped

/-- The windows weigh `Q` or more. -/
theorem windows_weigh {Q T h m X : ℕ} (hT : 0 < T) (hh : 0 < h) (hhm : h ≤ m)
    (hX : (Q : ℝ) * (T / (T - 1 + h : ℕ)) * h ^ 2 / m + 1 ≤ X) :
    (Q : ℝ≥0) ≤ (m * X / h : ℕ) * ((T - 1 + h : ℕ) / (T * h) : ℝ≥0) := by
  have hnat : m * X < m * X / h * h + h := Nat.lt_div_mul_add hh
  set n := m * X / h
  have hs0 : 0 < T - 1 + h := by omega
  set s := T - 1 + h
  have hm : (0 : ℝ) < m := by exact_mod_cast hh.trans_le hhm
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hs : (0 : ℝ) < s := by exact_mod_cast hs0
  have h1 : (m : ℝ) * X < n * h + h := by exact_mod_cast hnat
  have h2 : (h : ℝ) ≤ m := by exact_mod_cast hhm
  have h3 : (Q : ℝ) * T * h ^ 2 + s * m ≤ X * (s * m) := by
    rw [← div_le_iff₀ (mul_pos hs hm)]
    exact le_of_eq_of_le (by field_simp) hX
  have h4 : (Q : ℝ) * (T * h) * h ≤ n * s * h := by nlinarith [mul_lt_mul_of_pos_left h1 hs, mul_le_mul_of_nonneg_left h2 hs.le]
  rw [← NNReal.coe_le_coe]
  push_cast
  rw [← mul_div_assoc, le_div_iff₀ (mul_pos hT' hh')]
  exact le_of_mul_le_mul_right h4 hh'

theorem sizeRules : SizeRules := by
  intro Ω K St Out ℓ τ Q η B m T h X v S w rule sizes hW hS hQ hT hh hhm hlone hX
  obtain ⟨window, hcard, hmany⟩ := windows m h X hhm
  have hr : ∀ i k, k < X → rule i (List.replicate k (T - 1 + h)) (T - 1 + h) := fun i k hk => by
    obtain ⟨G, hi, -, hG⟩ := exists_subsuperset_card_eq (subset_univ {i}) (n := h) (by rw [card_singleton]; exact hh) (by simpa using hhm)
    simpa using accepts_of_lone rule _ G X _ (hlone G hG) k hk i (hi (mem_singleton_self i))
  refine ⟨fun t => if ht : t < m * X / h then window ⟨t, ht⟩ else ∅, le_trans (PMF.toOuterMeasure_mono _ ?_)
    (weightedRecovery _ _ _ _ _ _ ℓ τ Q (m * X / h) η B v S w _ hW hQ)⟩
  rintro z ⟨hz, hsup⟩
  refine ⟨?_, hz⟩
  simp only [Capped.play, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hsup
  obtain ⟨ω, -, x, hx, rfl⟩ := hsup
  have := Capped.plan_run hS (S.key ω) (fun t => if ht : t < m * X / h then window ⟨t, ht⟩ else ∅) (m * X / h) X
    (fun t ht => by simp [ht, hcard]) (fun i => by
      refine le_trans (card_le_card (t := image Fin.val {j | i ∈ window j}) fun t ht => ?_)
        (card_image_le.trans (hmany i))
      obtain ⟨h1, h2⟩ := mem_filter.1 ht
      rw [mem_range] at h1
      rw [dif_pos h1] at h2
      exact mem_image.2 ⟨⟨t, h1⟩, by simpa using h2, rfl⟩) hr _ (S.first ω, []) (by simp)
    (by simpa using hS.empty ω) x hx
  rw [this]
  exact (windows_weigh hT hh hhm hX).trans le_add_self
end LowerBounds.Copies
