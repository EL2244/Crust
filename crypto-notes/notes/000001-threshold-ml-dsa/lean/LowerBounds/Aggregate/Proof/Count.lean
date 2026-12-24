import LowerBounds.Aggregate.Proof.Rare
import LowerBounds.Aggregate.Proof.Tools
/-! # The count

A fixed string leads the verifier to fixed sets of points, one for each signer, of total size at most `QV`. The signers
are independent, and each lands in its set with small probability. A union over all strings bounds the chance that
the verifier finds all `N` points. -/
noncomputable section
namespace LowerBounds.Aggregate
open Classical Function Finset LowerBounds.Oracle

/-- The inequality of means. -/
theorem prod_le_mean_pow {N : ℕ} (hN : 0 < N) (a : Fin N → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ∏ i, a i ≤ ((∑ i, a i) / N) ^ N := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have h := Real.geom_mean_le_arith_mean_weighted univ (fun _ => (1 : ℝ) / N) a
    (fun _ _ => by positivity) (by simp; field_simp) (fun i _ => ha i)
  have h0 : 0 ≤ ∏ i, a i ^ ((1 : ℝ) / N) := prod_nonneg fun i _ => Real.rpow_nonneg (ha i) _
  have h2 := pow_le_pow_left₀ h0 h N
  rw [← prod_pow] at h2
  have e1 : ∀ i, (a i ^ ((1 : ℝ) / N)) ^ N = a i := fun i => by
    rw [one_div]; exact Real.rpow_inv_natCast_pow (ha i) hN.ne'
  simp only [e1] at h2
  refine h2.trans (le_of_eq ?_)
  congr 1; rw [← mul_sum]; ring

/-- The strings of at most `len` bits. -/
def strings (len : ℕ) : Finset (List Bool) := univ.image fun p : Σ k : Fin (len + 1), Fin k → Bool => List.ofFn p.2

theorem mem_strings {len : ℕ} {a : List Bool} (h : a.length ≤ len) : a ∈ strings len :=
  mem_image.2 ⟨⟨⟨a.length, Nat.lt_succ_of_le h⟩, a.get⟩, mem_univ _, List.ofFn_get a⟩

theorem card_strings (len : ℕ) : (strings len).card < 2 ^ (len + 1) := by
  refine card_image_le.trans_lt ?_
  rw [card_univ, Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun k => 2 ^ k) (len + 1)]
  induction len with
  | zero => simp
  | succ n ih => rw [sum_range_succ, pow_succ 2 (n + 1)]; omega

/-- Under distinct digests, the sets of values that a list names have total size at most its length. -/
theorem sum_under {D W : Type} {N : ℕ} (T : List (D × W)) {μ : Fin N → D} (hμ : Injective μ) :
    ∑ j, (under T (μ j)).card ≤ T.length :=
  calc _ ≤ ∑ j, (T.toFinset.filter fun q => q.1 = μ j).card := sum_le_sum fun _ _ => card_image_le
    _ = (univ.biUnion fun j => T.toFinset.filter fun q => q.1 = μ j).card := by
      rw [card_biUnion]
      intro i _ j _ hij
      simp only [Function.onFun]
      rw [disjoint_filter]; intro q _ h1 h2; exact hij (hμ (h1.symm.trans h2))
    _ ≤ T.toFinset.card := card_le_card (biUnion_subset.2 fun _ _ => filter_subset _ _)
    _ ≤ T.length := List.toFinset_card_le _

/-- If `N` sizes sum to at most `QV`, the product of `size · b` is at most `(b QV / N)^N`, and it is 0 if `QV < N`. -/
theorem prod_sizes {N QV : ℕ} (hN : 0 < N) (c : Fin N → ℕ) (hc : ∑ j, c j ≤ QV) {b : ℝ} (hb : 0 ≤ b) :
    ∏ j, (c j * b) ≤ if N ≤ QV then (b * (QV / N)) ^ N else 0 := by
  split_ifs with h
  · refine (prod_le_mean_pow hN _ fun j => by positivity).trans (pow_le_pow_left₀ (by positivity) ?_ N)
    rw [← sum_mul, mul_comm, mul_div_assoc]
    gcongr; exact_mod_cast hc
  · obtain ⟨j, hj⟩ : ∃ j, c j = 0 := by
      by_contra hne
      push Not at hne
      have : ∑ _j : Fin N, 1 ≤ ∑ j, c j := sum_le_sum fun j _ => Nat.one_le_iff_ne_zero.2 (hne j)
      simp at this; omega
    rw [prod_eq_zero (mem_univ j) (by simp [hj])]

namespace Scheme
variable {K P Y W C S M D F : Type} {N L : ℕ} (G : Signer K P Y W C S) (A : Scheme K W C S M D N) (pick : F → M)
variable [Fintype Y] [Fintype W] [Fintype C] [Fintype D] [Fintype F] [Nonempty Y] [Nonempty C] [Nonempty F]

/-- **The count.** Suppose that a signer returns a fine value inside a set `V` with probability at most `|V| b`. Then the
verifier calls the fine points of all named signers with probability at most `(number of strings) (b QV / T)^T`. -/
theorem Pr_found (T Q QV len : ℕ) (hT : 0 < T) (Fine : K → (W → C) → W → Prop) {b : ℝ}
    (hb : 0 ≤ b) (hret : ∀ k g (V : Finset W), (Pr fun ys : Fin L → Y => ∃ s, G.sign k g ys = some s ∧
      G.point (G.pub k) s ∈ V ∧ Fine k g (G.point (G.pub k) s)) ≤ V.card * b) :
    (Pr fun z : Coins A.Ω (D × W) C A.R Y F N L => A.Succeeds G T Q QV len z ∧ Injective (A.mu z.ω) ∧
      ∀ j ∈ A.named (A.st z) (A.out z (A.sigs G z)), ∃ s, A.sigs G z j = some s ∧
      (A.mu z.ω j, G.point (G.pub (A.key z.ω j)) s) ∈ A.vq z (A.sigs G z) ∧
      Fine (A.key z.ω j) (fun w => z.H (A.mu z.ω j, w)) (G.point (G.pub (A.key z.ω j)) s)) ≤
    (strings len).card * if T ≤ QV then (b * (QV / T)) ^ T else 0 := by
  have nn : (0 : ℝ) ≤ if T ≤ QV then (b * (QV / T)) ^ T else 0 := by split_ifs <;> positivity
  refine Coins.nonces.Pr_le fun z => ?_
  by_cases hI : Injective (A.mu z.ω)
  swap
  · exact (Pr_mono (F := fun _ => False) fun ys hy => hI hy.2.1).trans (Pr_false.trans_le (by positivity))
  let V : List Bool → Fin N → Finset W := fun a j => under (asked z.H (A.ver (A.st z) a)) (A.mu z.ω j)
  let E : List Bool → Fin N → (Fin L → Y) → Prop := fun a j ys =>
    ∃ s, G.sign (A.key z.ω j) (fun w => z.H (A.mu z.ω j, w)) ys = some s ∧ G.point (G.pub (A.key z.ω j)) s ∈ V a j ∧
      Fine (A.key z.ω j) (fun w => z.H (A.mu z.ω j, w)) (G.point (G.pub (A.key z.ω j)) s)
  let Ok : List Bool → Prop := fun a =>
    (asked z.H (A.ver (A.st z) a)).length ≤ QV ∧ T ≤ (A.named (A.st z) a).card
  calc _ ≤ Pr fun ys : Fin N → Fin L → Y => ∃ a ∈ strings len, Ok a ∧ ∀ j ∈ A.named (A.st z) a, E a j (ys j) := by
        refine Pr_mono fun ys hy => ⟨_, mem_strings hy.1.2.2.2.1, ⟨hy.1.2.2.1, hy.1.2.2.2.2⟩, fun j hj => ?_⟩
        obtain ⟨s, hs, hq, hf⟩ := hy.2.2 j hj
        exact ⟨s, hs, mem_under.2 hq, hf⟩
    _ ≤ ∑ a ∈ strings len, Pr fun ys : Fin N → Fin L → Y => Ok a ∧ ∀ j ∈ A.named (A.st z) a, E a j (ys j) :=
        Pr_exists _ _
    _ ≤ ∑ _a ∈ strings len, if T ≤ QV then (b * (QV / T)) ^ T else 0 := by
        refine sum_le_sum fun a _ => ?_
        by_cases ha : Ok a
        swap
        · exact (Pr_mono (F := fun _ => False) fun ys hy => ha hy.1).trans (Pr_false.trans_le nn)
        obtain ⟨U, hU, hc⟩ := exists_subset_card_eq ha.2
        let f : Fin T → Fin N := U.orderEmbOfFin hc
        have hf : Injective f := (U.orderEmbOfFin hc).injective
        have e : (Pr fun ys : Fin T → Fin L → Y => ∀ i, E a (f i) (ys i)) = ∏ i, Pr (E a (f i)) := by
          convert Pr_pi fun i => E a (f i)
        refine (Pr_mono fun ys hy i => hy.2 (f i) (hU (U.orderEmbOfFin_mem hc i))).trans
          (((Lens.sub hf).Pr_get fun ys : Fin T → Fin L → Y => ∀ i, E a (f i) (ys i)).trans_le (e.trans_le ?_))
        exact (prod_le_prod₀ (fun i _ => Pr_nonneg _) fun i _ => hret _ _ _).trans
          (prod_sizes hT _ ((sum_under _ (hI.comp hf)).trans ha.1) hb)
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- The framing lemma, the rare events and the count together. -/
theorem core {T Q QV len : ℕ} {δ ε κ ν m β b β' : ℝ} (hT : 0 < T) (hm : 0 ≤ m) (hb : 0 ≤ b)
    (hS : A.Sound G pick L T Q QV len δ ε) (hD : A.Digests pick κ ν) (hE : A.Spread G m β)
    (Fine : K → (W → C) → W → Prop) (hret : ∀ k g (V : Finset W), (Pr fun ys : Fin L → Y => ∃ s, G.sign k g ys = some s ∧
      G.point (G.pub k) s ∈ V ∧ Fine k g (G.point (G.pub k) s)) ≤ V.card * b)
    (hfine : ∀ j, (Pr fun z : Coins A.Ω (D × W) C A.R Y F N L => (∀ i, G.mass (A.key z.ω j) (A.xs G z j i) ≤ m) ∧
      ∃ s, A.sigs G z j = some s ∧
        ¬ Fine (A.key z.ω j) (fun w => z.H (A.mu z.ω j, w)) (G.point (G.pub (A.key z.ω j)) s)) ≤ β') :
    1 - δ - κ - N * (ε + (L * β + β' + L * (Q : ℝ) * m + (Q + N : ℝ) * ν)) ≤
      (strings len).card * if T ≤ QV then (b * (QV / T)) ^ T else 0 := by
  have hF := A.Pr_found G (F := F) (L := L) T Q QV len hT Fine hb hret
  have hC := A.Pr_clash (Y := Y) (L := L) pick hD
  let Bad : Fin N → Coins A.Ω (D × W) C A.R Y F N L → Prop := fun j z =>
    (A.Succeeds G T Q QV len z ∧ Injective (A.mu z.ω) ∧ (∀ i, ¬ A.Guessed G z Q j i) ∧ ¬ A.Stale G pick z Q j ∧ A.Miss G z j) ∨
    (∃ i, m < G.mass (A.key z.ω j) (A.xs G z j i)) ∨
    ((∀ i, G.mass (A.key z.ω j) (A.xs G z j i) ≤ m) ∧ ∃ s, A.sigs G z j = some s ∧
        ¬ Fine (A.key z.ω j) (fun w => z.H (A.mu z.ω j, w)) (G.point (G.pub (A.key z.ω j)) s)) ∨
    (∃ i, G.mass (A.key z.ω j) (A.xs G z j i) ≤ m ∧ A.Guessed G z Q j i) ∨ A.Stale G pick z Q j
  have hB : ∀ j, Pr (Bad j) ≤ ε + (L * β + β' + L * (Q : ℝ) * m + (Q + N : ℝ) * ν) := fun j => by
    have h1 := (A.Pr_miss G pick T Q QV len j).trans (hS.unframed j)
    have h2 := A.Pr_heavy G (F := F) (L := L) hE j
    have h3 := A.Pr_guessed G (F := F) (L := L) Q hm j
    have h4 := A.Pr_stale G pick (L := L) Q hD j
    have h5 := hfine j
    refine (Pr_or _ _).trans (add_le_add h1 ((Pr_or _ _).trans ?_))
    refine (add_le_add h2 ((Pr_or _ _).trans (add_le_add h5 ((Pr_or _ _).trans (add_le_add h3 h4))))).trans ?_
    linarith
  have hall := (Pr_exists_fin Bad).trans (sum_le_sum fun j _ => hB j)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hall
  have key := (Pr_mono (E := fun z : Coins A.Ω (D × W) C A.R Y F N L => A.Succeeds G T Q QV len z) fun z hz => ?_).trans
    ((Pr_or _ _).trans (add_le_add hF ((Pr_or _ _).trans (add_le_add hC hall))))
  · linarith [hS.complete]
  by_cases hI : Injective (A.mu z.ω)
  swap
  · exact Or.inr (Or.inl hI)
  by_cases hb : ∃ j, Bad j z
  · exact Or.inr (Or.inr hb)
  refine Or.inl ⟨hz, hI, fun j hn => ?_⟩
  have hj : ¬ Bad j z := fun e => hb ⟨j, e⟩
  simp only [Bad, not_or] at hj
  obtain ⟨h1, h2, h3, h4, h5⟩ := hj
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 (hz.1.1 j hn)
  have hl : ∀ i, G.mass (A.key z.ω j) (A.xs G z j i) ≤ m := fun i => not_lt.1 fun e => h2 ⟨i, e⟩
  refine ⟨s, hs, by_contra fun e => h1 ⟨hz, hI, fun i g => h4 ⟨i, hl i, g⟩, h5, hn, s, hs, e⟩, by_contra fun e => ?_⟩
  exact h3 ⟨hl, s, hs, e⟩
end Scheme

/-- From the count to bits. -/
theorem long_of_count {N QV len : ℕ} {b p : ℝ} (hN : 0 < N) (hb : 0 < b) (hp : 0 < p)
    (h : p ≤ (strings len).card * if N ≤ QV then (b * (QV / N)) ^ N else 0) : Long N QV len (Real.logb 2 (1 / b)) p := by
  have hQ : N ≤ QV := by
    by_contra hQ
    rw [if_neg hQ, mul_zero] at h; linarith
  refine ⟨hQ, ?_⟩
  rw [if_pos hQ] at h
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hq : (0 : ℝ) < QV / N := div_pos (by exact_mod_cast hN.trans_le hQ) hn
  have h2 : p ≤ 2 ^ (len + 1) * (b * (QV / N)) ^ N :=
    h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (card_strings len).le) (by positivity))
  have h3 := Real.logb_le_logb_of_le (b := 2) (by norm_num) hp h2
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num),
    Real.logb_mul hb.ne' hq.ne'] at h3
  rw [one_div, one_div, Real.logb_inv, Real.logb_inv]
  push_cast at h3
  nlinarith
end LowerBounds.Aggregate
