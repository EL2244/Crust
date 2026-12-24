import Aggregate.Inner.Proof.Machine.R3C

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

namespace Aggregate.Iop.Inner.R3

open Aggregate.Iop.Front Aggregate.Iop.Complete Aggregate.Iop.Inner.Trees Aggregate.Iop.Inner.Sum

set_option linter.unusedSectionVars false

section Twist
variable {E : Type} [Field E] [CharP E 2]

def QT (n : ℕ) (T pa : ℕ → E) (g : E) (p : ℕ → E) : E :=
  (∑ i ∈ range 23, g ^ (2 ^ i - 1) * eqPt n (fun k => pa k ^ 2 ^ i) p) *
    ext n (fun x => T x ^ 2 ^ 22) p

theorem aff_twist (n : ℕ) (pa : ℕ → E) (g : E) : AffOn (Set.Iio n)
    fun p => ∑ i ∈ range 23, g ^ (2 ^ i - 1) * eqPt n (fun k => pa k ^ 2 ^ i) p :=
  AffOn.sum _ fun _ _ => (AffOn.eqPt_right n _).const_mul _

theorem deg_QT (n : ℕ) (T pa : ℕ → E) (g : E) : MDeg 2 (QT n T pa g) :=
  (mdeg_of_aff (aff_twist n pa g)).mul (mdeg_of_aff (aff_ext' n _))

theorem twist_total (n : ℕ) (T pa : ℕ → E) (g : E) (p : ℕ → E) :
    wSum wtOne (QT n T pa g) (List.range n).reverse p = ∑ i ∈ range 23,
      g ^ (2 ^ i - 1) * ext n (fun x => T x ^ 2 ^ (22 - i)) pa ^ 2 ^ i := by
  rw [wSum_one (List.reverse_perm _) fun p p' h => by
    unfold QT
    rw [(aff_twist n pa g).reads p p' h, (aff_ext' n _).reads p p' h]]
  have h1 : ∀ x ∈ range (2 ^ n), QT n T pa g (bitsOf x) =
      ∑ i ∈ range 23, g ^ (2 ^ i - 1) * (eqv n (fun k => pa k ^ 2 ^ i) x * T x ^ 2 ^ 22) := by
    intro x hx
    unfold QT
    rw [ext_bits (mem_range.1 hx) fun _ _ => rfl, sum_mul]
    exact sum_congr rfl fun i _ => by rw [eqPt_bits, mul_assoc]
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [ext_frob, ← mul_sum]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  beta_reduce
  rw [← pow_mul, ← pow_add, Nat.sub_add_cancel (by have := mem_range.1 hi; omega)]

variable [Fintype E]

theorem twist_end (n : ℕ) (T pa : ℕ → E) (g : E) (r : ℕ → E) :
    hor g ((List.range 23).map fun i => ∏ k ∈ range n, (root2^[i] (r k + 1) + pa k)) *
      ext n T (fun k => root2^[22] (r k + 1) + 1) ^ 2 ^ 22 = QT n T pa g r := by
  unfold QT
  rw [hor_range, ext_frob]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    congr 1
    unfold eqPt
    rw [← prod_pow]
    refine prod_congr rfl fun k _ => ?_
    rw [add_frob, root2_iter]
    ring
  · refine ext_congr (fun k _ => ?_) fun _ _ => rfl
    rw [add_frob, root2_iter, one_pow, add_assoc, CharTwo.add_self_eq_zero, add_zero]

end Twist

variable {K : Type} [Field K] [Algebra (ZMod 2) K] (M : Rm K) {E : Type} [Field E] [CharP E 2]
  [Fintype E]

noncomputable def twistT (pa bb uu : ℕ → E) : Prot (CellOut E) :=
  draw E fun g =>
  (machRounds plainRound ((List.range (nr M + 4)).reverse)
    (hor g ((List.range 23).map fun i => uu (22 - i)))).bind fun r =>
  send E fun v =>
  check (hor g ((List.range 23).map fun i =>
    ∏ k ∈ range (nr M + 4), (root2^[i] (r.2 k + 1) + pa k)) * v ^ 2 ^ 22 = r.1) <|
  limbsT M pa bb v fun k => root2^[22] (r.2 k + 1) + 1

noncomputable def leavesT (s : E × (ℕ → E)) : Prot (CellOut E) :=
  (overCoords (eqRound 2) ((List.range (nr M + 4)).reverse) (s.1 + 1, s.2)).bind fun o =>
  send ((ℕ → E) × (ℕ → E)) fun bu =>
  check (∑ k ∈ range 23, eqv 5 (drop (nr M + 4) o.2) k * bu.1 k * bu.2 k = o.1) <|
  twistT M o.2 bu.1 bu.2

theorem r3_eq (pc : ℕ → E) (u : E) : M.r3 pc u =
    (cellLayer (nr M) 0 1 (u + 1, pc)).bind fun s₁ => (cellLayer (nr M) 1 2 s₁).bind fun s₂ =>
    (cellLayer (nr M) 3 2 s₂).bind fun s₃ => (cellLayer (nr M) 5 2 s₃).bind fun s₄ =>
    (cellLayer (nr M) 7 2 s₄).bind (leavesT M) := rfl

variable {M} {b : Tab K} {η : ℕ → E} {D : Data E}

theorem twist_sound {κ : ℚ} (hκ : (2 ^ 22 : ℚ) / Fintype.card E ≤ κ) (pa bb uu : ℕ → E) {k₀ : ℕ}
    (hk : k₀ < 23) (h : uu k₀ ≠ ext (nr M + 4) (fun x => U M η b x ^ 2 ^ k₀) pa) :
    Doomed (ENNReal.ofReal κ) (M.R3True D η b) (twistT M pa bb uu) := by
  refine doomed_draw_of _ ((chance_monomials 23 (fun i => 2 ^ i - 1)
    (fun i => (uu (22 - i) + ext (nr M + 4) (fun x => U M η b x ^ 2 ^ (22 - i)) pa) ^ 2 ^ i)
    (2 ^ 22) (fun i hi => ?_) (fun i _ j _ e => ?_) (i₀ := 22 - k₀) (by omega) ?_).trans
    (small le_rfl hκ)) fun g hg => ?_
  · exact (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  · have hi := Nat.one_le_two_pow (n := i)
    have hj := Nat.one_le_two_pow (n := j)
    exact Nat.pow_right_injective le_rfl (show 2 ^ i = 2 ^ j by omega)
  · rw [show 22 - (22 - k₀) = k₀ by omega]
    exact pow_ne_zero _ (by rwa [Ne, add_eq_zero'])
  refine Doomed.bind (fun r hr => ?_) (over_sound plain_sound (deg_QT (nr M + 4) (U M η b) pa g)
    (small (d := 2) (by norm_num) hκ) (List.nodup_reverse.2 List.nodup_range) _ ?_)
  · intro v
    rw [doomed_check]
    intro hc
    refine limbs_bad _ _ _ _ fun hv => hr ?_
    rw [← hc, hv, twist_end]
  · rw [twist_total]
    intro he
    apply hg
    dsimp only at he
    rw [hor_range] at he
    simp only [Set.mem_ofPred_eq, add_frob, mul_add, sum_add_distrib]
    exact add_eq_zero'.2 he

theorem twist_pass (hM : M.Ok) (hD : M.Wired D) {κ : ℚ} (hκ : (2 ^ 22 : ℚ) / Fintype.card E ≤ κ)
    (pa bb uu : ℕ → E) {k₀ : ℕ} (hk : k₀ < 23) (h : bb k₀ ≠ ext (nr M + 4) (Bk M b k₀) pa) :
    Doomed (ENNReal.ofReal κ) (M.R3True D η b) (twistT M pa bb uu) := by
  refine all_draw fun g => all_bind _ fun r v => ?_
  rw [doomed_check]
  exact fun _ => limbs_sound hM hD hκ _ _ _ _ hk h

theorem twist_live (hM : M.Ok) (hD : M.Wired D) {δ : ℚ} (h0 : 0 ≤ δ) (h1 : δ < 1) (pa : ℕ → E) :
    ¬ Doomed (ENNReal.ofReal δ) (M.R3True D η b) (twistT M pa
      (fun k => ext (nr M + 4) (Bk M b k) pa)
      fun k => ext (nr M + 4) (fun x => U M η b x ^ 2 ^ k) pa) := by
  refine nd_all_draw h0 h1 fun g => ?_
  refine nd_bind (fun r hr => ?_) (over_live' plain_live (deg_QT (nr M + 4) (U M η b) pa g) h0 h1
    (List.nodup_reverse.2 List.nodup_range) _ ((hor_range g 23
      fun i => ext (nr M + 4) (fun x => U M η b x ^ 2 ^ (22 - i)) pa).trans
      (twist_total _ _ _ _ _).symm))
  refine nd_send (ext (nr M + 4) (U M η b) fun k => root2^[22] (r.2 k + 1) + 1)
    (nd_check ((twist_end _ _ _ _ _).trans hr.symm) (limbs_live hM hD h0 h1 _ _))

variable (M b η) in
noncomputable def QB (p : ℕ → E) : E :=
  ∑ k ∈ range 23, eqv 5 (drop (nr M + 4) p) k * ext (nr M + 4) (Bk M b k) p *
    ext (nr M + 4) (fun x => U M η b x ^ 2 ^ k) p

theorem deg_QB : MDeg 2 (QB M b η) := fun p j => Deg.sum _ fun k _ =>
  mdeg_three ((AffOn.eqv 5 k).drop (nr M + 4)) (aff_ext' _ _) (aff_ext' _ _)
    (fun i => by
      by_cases h : i < nr M + 4
      · left; simp; omega
      · right; left; simpa using h) p j

theorem leaves_total (P : ℕ → E) :
    wSum wtEq (QB M b η) (List.range (nr M + 4)).reverse P = ext (nr M + 9) (Lf M η b) P + 1 := by
  rw [leaves_split, wSum_desc,
    ← sum_subset (s₁ := range 23) (s₂ := range 32) (range_subset_range.2 (by norm_num))]
  · have h1 : ∀ x ∈ range (2 ^ (nr M + 4)),
        (∏ i ∈ range (nr M + 4), wtEq (P i) (x.testBit i)) * QB M b η (Sys.mixPt (nr M + 4) x P) =
        ∑ k ∈ range 23, eqv 5 (drop (nr M + 4) P) k *
          (eqv (nr M + 4) P x * (Bk M b k x * U M η b x ^ 2 ^ k)) := by
      intro x hx
      have hx := mem_range.1 hx
      have hm : ∀ i < nr M + 4, Sys.mixPt (nr M + 4) x P i = bitsOf x i := fun i hi => if_pos hi
      unfold QB
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [ext_bits hx hm, ext_bits hx hm, eqv_congr (p := drop (nr M + 4) (Sys.mixPt _ x P))
        (p' := drop (nr M + 4) P) fun i _ => if_neg (by omega)]
      show eqv (nr M + 4) P x * _ = _
      ring
    rw [sum_congr rfl h1, sum_comm]
    exact sum_congr rfl fun k _ => by rw [← mul_sum]; rfl
  · intro k _ hk
    rw [ext_congr (p' := P) (T' := fun _ => 0) (fun _ _ => rfl) fun x _ => by
      rw [bk_high M b k x (by simpa using hk), zero_mul]]
    simp [ext]

theorem leaves_sound (hM : M.Ok) (hD : M.Wired D) {κ : ℚ} (hκ : (2 ^ 22 : ℚ) / Fintype.card E ≤ κ)
    (s : E × (ℕ → E)) (h : s.1 ≠ ext (nr M + 9) (Lf M η b) s.2) :
    Doomed (ENNReal.ofReal κ) (M.R3True D η b) (leavesT M s) := by
  refine Doomed.bind (fun o ho => ?_) (over_sound (eq_sound 2) (deg_QB (M := M) (b := b) (η := η))
    (small (d := 2) (by norm_num) hκ) (List.nodup_reverse.2 List.nodup_range) _ ?_)
  · intro bu
    rw [doomed_check]
    intro hc
    by_cases hu : ∀ k < 23, bu.2 k = ext (nr M + 4) (fun x => U M η b x ^ 2 ^ k) o.2
    · by_cases hb : ∀ k < 23, bu.1 k = ext (nr M + 4) (Bk M b k) o.2
      · refine absurd ?_ ho
        rw [← hc]
        exact sum_congr rfl fun k hk => by rw [hu k (mem_range.1 hk), hb k (mem_range.1 hk)]
      · push Not at hb
        obtain ⟨k, hk, h⟩ := hb
        exact twist_pass hM hD hκ _ _ _ hk h
    · push Not at hu
      obtain ⟨k, hk, h⟩ := hu
      exact twist_sound hκ _ _ _ hk h
  · rw [leaves_total]
    exact fun he => h (add_right_cancel he)

theorem leaves_live (hM : M.Ok) (hD : M.Wired D) {δ : ℚ} (h0 : 0 ≤ δ) (h1 : δ < 1)
    (s : E × (ℕ → E)) (h : s.1 = ext (nr M + 9) (Lf M η b) s.2) :
    ¬ Doomed (ENNReal.ofReal δ) (M.R3True D η b) (leavesT M s) := by
  refine nd_bind (fun o ho => ?_) (over_live' (eq_live 2) (deg_QB (M := M) (b := b) (η := η)) h0 h1
    (List.nodup_reverse.2 List.nodup_range) _ (by rw [leaves_total, ← h]))
  exact nd_send (fun k => ext (nr M + 4) (Bk M b k) o.2,
      fun k => ext (nr M + 4) (fun x => U M η b x ^ 2 ^ k) o.2)
    (nd_check ho.symm (twist_live hM hD h0 h1 _))

end Aggregate.Iop.Inner.R3

namespace Aggregate.Iop.Inner

open Aggregate.Iop.Inner.R3 Aggregate.Iop.Complete

theorem r3_owes (K E : Type) [Field K] [Algebra (ZMod 2) K] [Field E] [Fintype E] [CharP E 2] :
    R3Owes K E := by
  intro M D η b pc u hM hD
  rw [r3_eq, cells_in, ← R3.lifts]
  refine ⟨fun κ hκ h => ?_, fun δ h0 h1 h => ?_⟩
  · exact Doomed.bind (fun s₁ h₁ => Doomed.bind (fun s₂ h₂ => Doomed.bind (fun s₃ h₃ =>
      Doomed.bind (fun s₄ h₄ => Doomed.bind (fun s₅ h₅ => leaves_sound hM hD hκ s₅ h₅)
        (layer_sound (nr M) 7 2 le_rfl _ hκ s₄ h₄)) (layer_sound (nr M) 5 2 le_rfl _ hκ s₃ h₃))
        (layer_sound (nr M) 3 2 le_rfl _ hκ s₂ h₂)) (layer_sound (nr M) 1 2 le_rfl _ hκ s₁ h₁))
      (layer_sound (nr M) 0 1 (by norm_num) _ hκ (u + 1, pc) h)
  · have h1 := lt_one h1
    exact nd_bind (fun s₁ h₁ => nd_bind (fun s₂ h₂ => nd_bind (fun s₃ h₃ =>
      nd_bind (fun s₄ h₄ => nd_bind (fun s₅ h₅ => leaves_live hM hD h0 h1 s₅ h₅)
        (layer_live (nr M) 7 2 _ h0 h1 s₄ h₄)) (layer_live (nr M) 5 2 _ h0 h1 s₃ h₃))
        (layer_live (nr M) 3 2 _ h0 h1 s₂ h₂)) (layer_live (nr M) 1 2 _ h0 h1 s₁ h₁))
      (layer_live (nr M) 0 1 _ h0 h1 (u + 1, pc) h)

end Aggregate.Iop.Inner
