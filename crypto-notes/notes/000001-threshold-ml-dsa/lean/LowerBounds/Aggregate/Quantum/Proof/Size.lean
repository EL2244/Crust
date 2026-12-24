import LowerBounds.Aggregate.Quantum.Proof.Frame
import LowerBounds.Aggregate.Proof.Size
/-! # The count over the points that have weight, and the theorem -/
noncomputable section
namespace LowerBounds.Aggregate.Quantum
open Classical Function Finset
variable {K Pk Y W C S M D F : Type} {N L : ℕ} (G : Signer K Pk Y W C S) (A : Scheme K W C S M D N) (pick : F → M)
variable [Fintype Y] [Nonempty Y]

omit [Nonempty Y] in
theorem Pr_returned {b : ℝ} (hb : 0 ≤ b) (k : K) (g : W → C) (V : Finset W) : (Pr fun ys : Fin L → Y => ∃ s, G.sign k g ys = some s ∧
    G.point (G.pub k) s ∈ V ∧ G.returns L k g (G.point (G.pub k) s) ≤ b) ≤ V.card * b :=
  calc _ ≤ Pr fun ys : Fin L → Y => ∃ x ∈ V.filter (fun x => G.returns L k g x ≤ b),
        ∃ s, G.sign k g ys = some s ∧ G.point (G.pub k) s = x := Pr_mono fun ys ⟨s, h1, h2, h3⟩ => ⟨_, mem_filter.2 ⟨h2, h3⟩, s, h1, rfl⟩
    _ ≤ _ := Pr_exists _ _
    _ ≤ ∑ _x ∈ V.filter (fun x => G.returns L k g x ≤ b), b := sum_le_sum fun x hx => (mem_filter.1 hx).2
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_le _ _) hb

/-- **The count.** Each string fixes a set of at most `n` points. -/
theorem Pr_count {T len n : ℕ} (hT : 0 < T) {b : ℝ} (hb : 0 ≤ b) (key : Fin N → K) {μ : Fin N → D} (hI : Injective μ) (H : D × W → C)
    (V : List Bool → Finset (D × W)) (hV : ∀ a, (V a).card ≤ n) (nm : List Bool → Finset (Fin N)) :
    (Pr fun ys : Fin N → Fin L → Y => ∃ a, a.length ≤ len ∧ T ≤ (nm a).card ∧ ∀ j ∈ nm a, ∃ s,
      G.sign (key j) (fun w => H (μ j, w)) (ys j) = some s ∧ (μ j, G.point (G.pub (key j)) s) ∈ V a ∧
      G.returns L (key j) (fun w => H (μ j, w)) (G.point (G.pub (key j)) s) ≤ b) ≤
    (strings len).card * if T ≤ n then (b * (n / T)) ^ T else 0 := by
  have nn : (0 : ℝ) ≤ if T ≤ n then (b * (n / T)) ^ T else 0 := by split_ifs <;> positivity
  let E : List Bool → Fin N → (Fin L → Y) → Prop := fun a j ys => ∃ s, G.sign (key j) (fun w => H (μ j, w)) ys = some s ∧
    G.point (G.pub (key j)) s ∈ under (V a).toList (μ j) ∧ G.returns L (key j) (fun w => H (μ j, w)) (G.point (G.pub (key j)) s) ≤ b
  calc _ ≤ Pr fun ys : Fin N → Fin L → Y => ∃ a ∈ strings len, T ≤ (nm a).card ∧ ∀ j ∈ nm a, E a j (ys j) :=
        Pr_mono fun ys ⟨a, h1, h2, h3⟩ => ⟨a, mem_strings h1, h2, fun j hj =>
          (h3 j hj).imp fun s hs => ⟨hs.1, mem_under.2 (mem_toList.2 hs.2.1), hs.2.2⟩⟩
    _ ≤ ∑ a ∈ strings len, Pr fun ys : Fin N → Fin L → Y => T ≤ (nm a).card ∧ ∀ j ∈ nm a, E a j (ys j) := Pr_exists _ _
    _ ≤ ∑ _a ∈ strings len, if T ≤ n then (b * (n / T)) ^ T else 0 := by
        refine sum_le_sum fun a _ => ?_
        by_cases ha : T ≤ (nm a).card
        swap
        · exact (Pr_mono (F := fun _ => False) fun ys hy => ha hy.1).trans (Pr_false.trans_le nn)
        obtain ⟨U, hU, hc⟩ := exists_subset_card_eq ha
        let f : Fin T → Fin N := U.orderEmbOfFin hc
        have hf : Injective f := (U.orderEmbOfFin hc).injective
        have e : (Pr fun ys : Fin T → Fin L → Y => ∀ i, E a (f i) (ys i)) = ∏ i, Pr (E a (f i)) := by
          convert Pr_pi fun i => E a (f i)
        refine (Pr_mono fun ys hy i => hy.2 (f i) (hU (U.orderEmbOfFin_mem hc i))).trans
          (((Lens.sub hf).Pr_get fun ys : Fin T → Fin L → Y => ∀ i, E a (f i) (ys i)).trans_le (e.trans_le ?_))
        exact (prod_le_prod₀ (fun i _ => Pr_nonneg _) fun i _ => Pr_returned G hb _ _ _).trans
          (prod_sizes hT _ ((sum_under _ (hI.comp hf)).trans ((length_toList _).trans_le (hV a))) hb)
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- The rare events of signer `j`: a heavy value, a fresh digest that is listed, or a likely returned value. -/
def Bad (m b : ℝ) (z : Coins A.Ω (D × W) C A.R Y F N L) (j : Fin N) : Prop :=
  (∃ i, m < G.mass (A.key z.ω j) (A.xs G z j i)) ∨ (∃ l, A.mu z.ω l = A.star pick z j) ∨ ∃ s, A.sigs G z j = some s ∧
    b < G.returns L (A.key z.ω j) (fun w => z.H (A.mu z.ω j, w)) (G.point (G.pub (A.key z.ω j)) s)

variable [Fintype W] [Fintype C] [Fintype D] [Fintype F] [Nonempty C] [Nonempty F]
theorem Pr_Bad {κ ν m β b β' : ℝ} (hD : A.Digests pick κ ν) (hE : A.Spread G m β) (hR : A.Returns G L b β') (j : Fin N) :
    (Pr fun z : Coins A.Ω (D × W) C A.R Y F N L => Bad G A pick m b z j) ≤ L * β + (N * ν + β') := by
  refine (Pr_or _ _).trans (add_le_add (A.Pr_heavy G hE j) ((Pr_or _ _).trans (add_le_add ?_ ?_)))
  · have := A.Pr_stale G pick (L := L) 0 hD j
    rw [Nat.cast_zero, zero_add] at this
    exact (Pr_mono fun z hz => .inr hz).trans this
  · let d : D := A.mu (Classical.arbitrary _) j
    let Φ : Coins A.Ω (D × W) C A.R Y F N L → Coins A.Ω (D × W) C A.R Y F N L := fun z =>
      { z with H := fun q => z.H (Equiv.swap d (A.mu z.ω j) q.1, q.2) }
    have hΦ : Involutive Φ := fun z => by simp [Φ]
    refine le_trans ?_ (hR j)
    rw [← (Coins.worldRowNonces d j : Lens (Coins A.Ω (D × W) C A.R Y F N L) _).Pr_get]
    refine Pr_le_of_inj hΦ.injective fun z ⟨s, hs, hf⟩ => ⟨s, ?_, ?_⟩
    · simpa [Φ, Coins.worldRowNonces, Coins.worldRow, Scheme.sigs, Scheme.sigOn] using hs
    · simpa [Φ, Coins.worldRowNonces, Coins.worldRow] using hf

theorem Long.more {T n n' len : ℕ} {b p : ℝ} (h : Long T n len b p) (hT : 0 < T) (hn : n ≤ n') : Long T n' len b p := by
  have t0 : (0 : ℝ) < T := by exact_mod_cast hT
  have n0 : (0 : ℝ) < n := by exact_mod_cast hT.trans_le h.1
  exact ⟨h.1.trans hn, le_trans (sub_le_sub_right (mul_le_mul_of_nonneg_left (sub_le_sub_left (Real.logb_le_logb_of_le (by norm_num)
    (by positivity) (div_le_div_of_nonneg_right (by exact_mod_cast hn) t0.le)) _) t0.le) _) h.2⟩
theorem le_square {q d h QV : ℕ} (hd : d ≤ q) (hQ : q + h ≤ QV) : 16 * d * q + 4 * h ≤ 16 * QV ^ 2 := by
  have := Nat.pow_le_pow_left hQ 2
  nlinarith [Nat.mul_le_mul_right q hd, Nat.le_mul_self h, Nat.zero_le (q * h)]
end LowerBounds.Aggregate.Quantum

namespace LowerBounds.Aggregate.Quantum
open Classical Function Finset
theorem size_holds : Size := by
  intro K Pk Y W C S M D F _ _ _ _ _ _ _ _ N G A P pick L T Q q d h len δ ε κ ν m β b β' hT hm hb hC hS hD hE hR p hp
  obtain ⟨n, n', hQ, c⟩ := hC.limits
  suffices key : Long T (16 * d * q + 4 * h) len (Real.logb 2 (1 / b)) p from
    ⟨key, fun QV hV => Long.more key hT (le_square c.dq hV)⟩
  refine long_of_count hT hb hp ?_
  set cnt : ℝ := (strings len).card * if T ≤ 16 * d * q + 4 * h then (b * ((16 * d * q + 4 * h : ℕ) / T)) ^ T else 0
  have cnt0 : 0 ≤ cnt := mul_nonneg (Nat.cast_nonneg _) (by split_ifs <;> positivity)
  let found : Coins A.Ω (D × W) C A.R Y F N L → ℝ := fun z => if Injective (A.mu z.ω) then (P.branch z.H z.ω fun st u =>
    ∃ a, Lim T len (A.sigs G z) a (P.named st a) ∧ ∀ j ∈ P.named st a, ¬ Bad G A pick m b z j ∧
      spot G A z.ω j (A.sigs G z j) ∈ P.heavy d z.H st u a).toReal else 0
  let Ok : Fin N → Coins A.Ω (D × W) C A.R Y F N L → Prop := fun j z => Injective (A.mu z.ω) ∧ ¬ Bad G A pick m b z j
  have one (z : Coins A.Ω (D × W) C A.R Y F N L) (k : W → C) : 4 * succeeds G A P T len z ≤
      3 + (if ¬ Injective (A.mu z.ω) then 1 else 0) + found z +
        ∑ j, ((if Bad G A pick m b z j then 1 else 0) + 4 * if Ok j z then accepts G A P T len j z k else 0) := by
    rw [succeeds, Parties.pr_run c]
    by_cases hI : Injective (A.mu z.ω)
    · refine (Parties.markov c z.H z.ω (A.sigs G z) (fun j => moved G A z k j (A.sigs G z)) (fun j => spot G A z.ω j (A.sigs G z j))
        (fun j y e => update_of_ne e _ _) (Lim T len (A.sigs G z)) (Bad G A pick m b z)).trans (le_of_eq ?_)
      simp only [found, Ok, hI, not_true, if_true, if_false, add_zero, true_and]
      refine congrArg _ (sum_congr rfl fun j _ => ?_)
      by_cases hB : Bad G A pick m b z j <;> simp [hB, accepts]
    · have := Parties.chance_le_one c z.H z.H z.H z.ω (A.sigs G z) (Good T len (A.sigs G z))
      have nn : 0 ≤ ∑ j, ((if Bad G A pick m b z j then (1 : ℝ) else 0) + 4 * if Ok j z then accepts G A P T len j z k else 0) :=
        sum_nonneg fun j _ => by simp only [Ok, hI, false_and, if_false]; split_ifs <;> norm_num
      simp only [found, hI, not_false_eq_true, if_true, if_false] at nn ⊢
      linarith
  have hF : Ex found ≤ cnt := by
    rw [Coins.nonces.Ex_set]
    refine Ex_le_of_le fun z => ?_
    by_cases hI : Injective (A.mu z.ω)
    · refine le_trans (le_of_eq (congrArg Ex (funext fun ys => if_pos hI))) (Parties.Ex_branch c z.H z.ω _ cnt0 fun st u hu => ?_)
      refine le_trans (Pr_mono fun ys ⟨a, h1, h2⟩ => ⟨a, h1.2.1, h1.2.2, fun j hj => ?_⟩)
        (Pr_count G hT hb.le (A.key z.ω) hI z.H (P.heavy d z.H st u) (Parties.card_heavy c z.H st hu) (P.named st))
      obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 (h1.1 j hj)
      have h3 := (h2 j hj).2
      rw [hs] at h3
      exact ⟨s, hs, h3, not_lt.1 fun e => (h2 j hj).1 (.inr (.inr ⟨s, hs, e⟩))⟩
    · exact Ex_le_of_le fun ys => (if_neg hI).trans_le cnt0
  have hJ (j : Fin N) : (Ex fun z : Coins A.Ω (D × W) C A.R Y F N L => Ex fun k : W → C =>
      (if Bad G A pick m b z j then 1 else 0) + 4 * if Ok j z then accepts G A P T len j z k else 0) ≤
      4 * ε + L * β + β' + N * ν + 8 * Q * √(L * m + ν) := by
    have h1 := Pr_Bad G A pick hD hE hR j
    have h2 : (Ex fun z : Coins A.Ω (D × W) C A.R Y F N L => Ex fun k : W → C =>
        if Ok j z then accepts G A P T len j z k else 0) ≤ ε + 2 * (n + n' + (q + h) : ℕ) * √(L * m + ν) := by
      convert Ex_accepts G A pick c (T := T) (len := len) hm hD j (hS.unframed j) (Ok j) fun z hz =>
        ⟨hz.1, fun l e => hz.2 (.inr (.inl ⟨l, e⟩)), fun i => not_lt.1 fun e => hz.2 (.inl ⟨i, e⟩)⟩
    have h3 : ((n + n' + (q + h) : ℕ) : ℝ) * √(L * m + ν) ≤ Q * √(L * m + ν) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hQ) (Real.sqrt_nonneg _)
    rw [Pr_eq_Ex] at h1
    simp only [Ex_add, Ex_const, Ex_const_mul]
    linarith
  have all := Ex_mono fun z => (Ex_const (Z := W → C) _).ge.trans (Ex_mono (one z))
  simp only [Ex_add, Ex_const, Ex_const_mul, Ex_sum] at all hJ
  have hall := sum_le_sum fun j (_ : j ∈ univ) => hJ j
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hall
  have hκ : (Ex fun z : Coins A.Ω (D × W) C A.R Y F N L => if ¬ Injective (A.mu z.ω) then 1 else 0) ≤ κ := by
    have := A.Pr_clash (Y := Y) (C := C) (L := L) pick hD
    rw [Pr_eq_Ex] at this
    convert this
  have hδ : 1 - δ ≤ Ex (succeeds (Y := Y) (F := F) (L := L) G A P T len) := hS.complete
  simp only [p]
  linarith
end LowerBounds.Aggregate.Quantum
