import DepthBound.Walk
import DepthBound.Flow
/-! Lemma 10. -/
open Finset Classical Matrix
noncomputable section
namespace DepthBound

theorem sqrt_add_le (a b : ℝ) (a0 : 0 ≤ a) (b0 : 0 ≤ b) : √(a + b) ≤ √a + √b :=
  Real.sqrt_le_iff.2 ⟨by positivity, by
    nlinarith [Real.sq_sqrt a0, Real.sq_sqrt b0, mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]⟩

/-- The triangle inequality in ℓ2 over r. -/
theorem l2_triangle {ρ ι : Type} [Fintype ρ] (I : Finset ι) {x A : ρ → ℝ} {b : ι → ρ → ℝ} (x0 : ∀ r, 0 ≤ x r)
    (k : ∀ r, x r ≤ A r + ∑ γ ∈ I, b γ r) : √(∑ r, x r ^ 2) ≤ √(∑ r, A r ^ 2) + ∑ γ ∈ I, √(∑ r, b γ r ^ 2) := by
  have e : ∀ f : ρ → ℝ, √(∑ r, f r ^ 2) = nm fun r => (f r : ℂ) := fun f => by
    rw [← Real.sqrt_sq (nm_nonneg fun r => (f r : ℂ)), nm_sq]; simp
  refine (Real.sqrt_le_sqrt (Finset.sum_le_sum fun r _ => pow_le_pow_left₀ (x0 r) (k r) 2)).trans ?_
  simp only [e]
  refine le_trans (le_of_eq ?_) ((nm_add _ (∑ γ ∈ I, fun r => (b γ r : ℂ))).trans (add_le_add le_rfl (nm_sum I _)))
  congr 1; funext r; simp

/-- The arithmetic of Lemma 10. -/
theorem share {ρ ι : Type} [Fintype ρ] (I : Finset ι) {x : ρ → ℝ} {ν c : ι → ℝ} {m : ρ → ι → ℝ} {hit : ρ → ι → Prop}
    {a D T c0 : ℝ} (a0 : 0 ≤ a) (x0 : ∀ r, 0 ≤ x r) (ν0 : ∀ γ, 0 ≤ ν γ) (m0 : ∀ r γ, 0 ≤ m r γ) (cc : ∀ γ, 0 ≤ c γ)
    (k : ∀ r, √(x r) ≤ ∑ γ ∈ I, √((if hit r γ then a else 0) * ν γ + m r γ))
    (hD : ∀ r, ((I.filter (hit r)).card : ℝ) ≤ D) (D0 : 0 ≤ D) (uq : ∀ r r' γ, hit r γ → hit r' γ → r = r')
    (hT : ∑ γ ∈ I, ν γ ≤ T) (hm : ∀ γ, ∑ r, m r γ ≤ c γ * ν γ) (hc : ∑ γ ∈ I, c γ ≤ c0) :
    √(∑ r, x r) ≤ √(D * a * T) + √(c0 * T) := by
  have i0 : ∀ r γ, 0 ≤ (if hit r γ then a else 0) * ν γ := fun r γ => mul_nonneg (by split_ifs <;> simp [a0]) (ν0 γ)
  have t := l2_triangle I (x := fun r => √(x r)) (A := fun r => ∑ γ ∈ I, √((if hit r γ then a else 0) * ν γ))
    (b := fun γ r => √(m r γ)) (fun r => Real.sqrt_nonneg _) fun r => (k r).trans (by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun γ _ => sqrt_add_le _ _ (i0 r γ) (m0 r γ))
  simp only [Real.sq_sqrt (x0 _), Real.sq_sqrt (m0 _ _)] at t
  refine t.trans (add_le_add (Real.sqrt_le_sqrt ?_) ?_)
  · have one : ∀ r, (∑ γ ∈ I, √((if hit r γ then a else 0) * ν γ)) ^ 2 ≤ D * ∑ γ ∈ I, (if hit r γ then a else 0) * ν γ :=
      fun r => by
        rw [← Finset.sum_filter_of_ne (p := hit r) fun γ _ ne => by_contra fun c => ne (by simp [c])]
        refine sq_sum_le_card_mul_sum_sq.trans (mul_le_mul (hD r) ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _) D0)
        simp only [Real.sq_sqrt (i0 _ _)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun γ _ _ => i0 r γ
    refine (Finset.sum_le_sum fun r _ => one r).trans ?_
    rw [← Finset.mul_sum, mul_assoc, Finset.sum_comm]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (mul_le_mul_of_nonneg_left hT a0)) D0
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun γ _ => ?_
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (ν0 γ)
    by_cases e : ∃ r, hit r γ
    · obtain ⟨r, e⟩ := e
      rw [Finset.sum_eq_single r (fun r' _ ne => if_neg fun e' => ne (uq _ _ _ e' e)) (by simp), if_pos e]
    · rw [Finset.sum_eq_zero fun r _ => if_neg fun e' => e ⟨r, e'⟩]; exact a0
  · refine (Finset.sum_le_sum fun γ _ => (Real.sqrt_le_sqrt (hm γ)).trans_eq (Real.sqrt_mul (cc γ) _)).trans
      ((Real.sum_sqrt_mul_sqrt_le I cc ν0).trans ?_)
    rw [Real.sqrt_mul ((Finset.sum_nonneg fun γ _ => cc γ).trans hc)]
    exact mul_le_mul (Real.sqrt_le_sqrt hc) (Real.sqrt_le_sqrt hT) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

variable {Pos X Sym Dg Y W : Type} {h R : ℕ} [Fintype Pos] [Fintype X] [Fintype Y] [Nonempty Y] [Fintype W]
  {F : Format Pos X Sym Dg Y h R} {B : ∀ r, F.Pre r → Finset Y} (C : Core W X Y) {T D : ℕ} {p ε : ℝ}

namespace Core
variable (part : ℕ → W → X → ℕ)
omit [Fintype X] [Fintype Y] [Nonempty Y] in
theorem wid_le (q : ∀ w, ∑ s ∈ range C.S, C.wid s w ≤ T) {s : ℕ} (hs : s < C.S) (w : W) :
    ∑ s' ∈ range s, C.wid s' w + C.wid s w ≤ T :=
  (Finset.sum_range_succ _ s).ge.trans ((Finset.sum_le_sum_of_subset (range_mono hs)).trans (q w))
/-- The steps of a batch share its width. -/
theorem steps_le (P Q : ℕ → W × DB X Y → Prop) (s m : ℕ) :
    ∑ j ∈ range m, C.fex P Q part s j (fun w _ => (C.sub part s j w).card) ≤ C.fex P Q part s 0 fun w _ => C.wid s w := by
  refine (Finset.sum_le_sum fun j _ => C.fex_step P Q part s j fun _ => Nat.cast_nonneg _).trans ?_
  rw [fex_sum]
  refine C.fex_mono P Q part fun w _ _ => ?_
  have : ∑ j ∈ range m, (C.sub part s j w).card ≤ (C.ask s w).card := by
    rw [← Finset.card_biUnion (t := fun j => C.sub part s j w) fun j _ j' _ ne =>
      Finset.disjoint_filter.2 fun x _ a b => ne (Eq.trans (Eq.symm a) b)]
    exact Finset.card_le_card (Finset.biUnion_subset.2 fun j _ => filter_subset _ _)
  exact_mod_cast this.trans (C.ask_le s w)

/-- Batch s is nonempty, and d nonempty batches came before it. -/
def Nth (s d : ℕ) (w : W) : Prop := C.wid s w ≠ 0 ∧ ((range s).filter fun s' => C.wid s' w ≠ 0).card = d
omit [Fintype X] [Fintype Y] [Nonempty Y]
theorem nth_log (s d : ℕ) : C.LogOnly s (C.Nth s d) := fun w w' k => by
  unfold Nth
  rw [k s le_rfl, Finset.filter_congr fun s' m => by rw [k s' (mem_range.1 m).le]]
theorem nth_lt {s s' : ℕ} {w : W} (lt : s < s') (ne : C.wid s w ≠ 0) :
    ((range s).filter fun t => C.wid t w ≠ 0).card < ((range s').filter fun t => C.wid t w ≠ 0).card :=
  Finset.card_lt_card ⟨filter_subset_filter _ (range_mono lt.le), fun k => by
    simpa using k (mem_filter.2 ⟨mem_range.2 lt, ne⟩)⟩
theorem nth_once {s s' d : ℕ} {w : W} (a : C.Nth s d w) (b : C.Nth s' d w) : s = s' := by
  rcases lt_trichotomy s s' with l | l | l
  exacts [absurd (a.2.trans b.2.symm) (C.nth_lt l a.1).ne, l, absurd (b.2.trans a.2.symm) (C.nth_lt l b.1).ne]
theorem nth_cover (d : ∀ w, ((range C.S).filter fun s => C.wid s w ≠ 0).card ≤ D) {s : ℕ} (hs : s < C.S) {w : W}
    (ne : C.wid s w ≠ 0) : ∃ d < D, C.Nth s d w := ⟨_, (C.nth_lt hs ne).trans_le (d w), ne, rfl⟩
theorem sub_wid {s j : ℕ} {w : W} (ne : (C.sub part s j w).Nonempty) : C.wid s w ≠ 0 :=
  ((ne.mono (filter_subset _ _)).card_pos.trans_le (C.ask_le s w)).ne'
end Core

theorem entAt_sum (A : Finset X) (Γ : DB X Y) :
    ∑ r, entAt F (F.e r) A Γ ≤ (univ.filter fun x => Γ x ≠ none).card := by
  unfold entAt
  rw [← Finset.card_biUnion (t := fun r => univ.filter fun x => x ∉ A ∧ Γ x ≠ none ∧ F.pos x = F.e r) fun r _ r' _ ne =>
    Finset.disjoint_filter.2 fun x _ a b => ne (e_inj (congrArg F.cls (a.2.2.symm.trans b.2.2)))]
  exact Finset.card_le_card (Finset.biUnion_subset.2 fun r _ x m => mem_filter.2 ⟨mem_univ _, (mem_filter.1 m).2.2.1⟩)

variable (fl : F.Flat p) (small : T * p ≤ 1 / 2 ^ 20) (q : ∀ w, ∑ s ∈ range C.S, C.wid s w ≤ T)
include fl small q
/-- Lemma 10, from stage s0 to stage s1. Φ s w is the filter, and E0 s d says that batch s is the d-th that matters. -/
theorem rounds_flow {Nm : X → Pos → Dg → Prop} (lk : Links F Nm) (few : ∀ r τ, ((B r τ).card : ℝ) ≤ ε * Fintype.card Y)
    (P Q : ℕ → W × DB X Y → Prop) {s0 s1 : ℕ} (le : s0 ≤ s1) (le' : s1 ≤ C.S) (Φ : ℕ → W → (X → Prop) → Prop)
    (start : ∀ r, On (fun b => ¬ G F B Nm (Φ s0 b.1) r b.2) (C.flow P Q s0))
    (back : ∀ s ∈ Ico s0 s1, ∀ r w' w Γ, C.stage (s + 1) w' w ≠ 0 → P (s + 1) (w', Γ) →
      G F B Nm (Φ (s + 1) w') r Γ → G F B Nm (Φ s w) r Γ)
    {D' : ℕ} (E0 : ℕ → ℕ → W → Prop) (kept : ∀ s d, C.Kept s (E0 s d))
    (cover : ∀ s ∈ Ico s0 s1, ∀ w, C.wid s w ≠ 0 → ∃ d < D', E0 s d w)
    (uq0 : ∀ s d d' w, E0 s d w → E0 s d' w → d = d') (once : ∀ s s' d w, E0 s d w → E0 s' d w → s = s')
    {T' : ℝ} (hT : ∑ s ∈ Ico s0 s1, C.fex P Q (fun _ _ _ => 0) s 0 (fun w _ => C.wid s w) ≤ T') :
    √(∑ r, nm (cut (fun b => G F B Nm (Φ s1 b.1) r b.2) (C.flow P Q s1)) ^ 2)
      ≤ √(6 * D' * T' * ε) + √((6.03 * Fintype.card Pos + 21 * (h - 1 : ℕ)) * D' * T' * T * p) := by
  have p0 := fl.nonneg
  have e0 := eps_nonneg few
  let part : ℕ → W → X → ℕ := fun _ _ x => F.cls (F.pos x)
  let E : ℕ → ℕ → ℕ × ℕ → W → Prop := fun s j γ w => j = γ.2 ∧ E0 s γ.1 w
  let K : ℕ → ℕ → W → ℝ := fun s j w => (C.sub part s j w).card
  let N : ℕ → ℝ := fun j => (univ.filter fun b => (F.cls b : ℕ) = j).card
  let β : Fin (R + 1) → ℕ → ℕ → W → DB X Y → ℝ := fun r s j w Γ =>
    if j < F.cls (F.e r) then (6.03 * N j + 21) * entAt F (F.e r) (C.sub part s j w) Γ * p else 0
  have K0 : ∀ s j w, 0 ≤ K s j w := fun _ _ _ => Nat.cast_nonneg _
  have N0 : ∀ j, 0 ≤ N j := fun _ => Nat.cast_nonneg _
  have β0 : ∀ r s j w Γ, 0 ≤ β r s j w Γ := fun r s j w Γ => by
    have := N0 j
    simp only [β]; split_ifs <;> positivity
  have uq : ∀ s j γ γ' w, E s j γ w → E s j γ' w → γ = γ' := fun s j γ γ' w a b =>
    Prod.ext (uq0 _ _ _ _ a.2 b.2) (a.1.symm.trans b.1)
  refine (share (range D' ×ˢ range h) (a := 6 * ε) (D := D') (T := T') (hit := fun r γ => γ.2 = F.cls (F.e r))
    (c0 := (6.03 * Fintype.card Pos + 21 * (h - 1 : ℕ)) * D' * T * p)
    (ν := fun γ => ∑ s ∈ Ico s0 s1, ∑ j ∈ range h, C.fex P Q part s j fun w _ => if E s j γ w then K s j w else 0)
    (m := fun r γ => ∑ s ∈ Ico s0 s1, ∑ j ∈ range h, C.fex P Q part s j fun w Γ => if E s j γ w then K s j w * β r s j w Γ else 0)
    (c := fun γ => (6.03 * N γ.2 + if γ.2 < h - 1 then 21 else 0) * (T * p)) (by positivity)
    (fun r => sq_nonneg _)
    (fun γ => Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun j _ => C.fex_nonneg P Q part s j fun w _ => by
      split_ifs; exacts [K0 _ _ _, le_rfl])
    (fun r γ => Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun j _ => C.fex_nonneg P Q part s j fun w Γ => by
      split_ifs; exacts [mul_nonneg (K0 _ _ _) (β0 _ _ _ _ _), le_rfl])
    (fun γ => by have := N0 γ.2; split_ifs <;> positivity) (fun r => ?_) (fun r => ?_) (Nat.cast_nonneg _)
    (fun r r' γ a b => e_inj (Fin.ext (a.symm.trans b))) ?_ (fun γ => ?_) ?_).trans (le_of_eq (by congr 2 <;> ring))
  · rw [Real.sqrt_sq (nm_nonneg _)]
    refine ((C.faccumulate P Q part (m := h) (fun _ _ x _ => (F.cls _).2) le (fun s w => G F B Nm (Φ s w) r)
      (fun s hs => back s hs r) (range D' ×ˢ range h) E
      (fun s j γ t lt w' w k => by simp only [E, kept s γ.1 t lt w' w k]) (fun s hs j hj w ne => ?_) uq
      (fun s j s' j' γ w a b => ⟨once _ _ _ _ a.2 b.2, a.1.trans b.1.symm⟩)
      (fun s j w Γ => K s j w * ((if j = F.cls (F.e r) then 6 * ε else 0) + β r s j w Γ))
      (fun s j w Γ => mul_nonneg (K0 _ _ _) (add_nonneg (by split_ifs <;> positivity) (β0 _ _ _ _ _)))
      (fun s j w Γ Γ' o => ?_) fun s hs j hj w Γ0 => ?_).trans_eq
      (by rw [cut_off (start r), zero_add])).trans (Finset.sum_le_sum fun γ _ => le_of_eq ?_)
    · obtain ⟨d', lt, k⟩ := cover s hs w (C.sub_wid part ne)
      exact ⟨(d', j), mem_product.2 ⟨mem_range.2 lt, mem_range.2 hj⟩, rfl, k⟩
    · have : entAt F (F.e r) (C.sub part s j w) Γ = entAt F (F.e r) (C.sub part s j w) Γ' :=
        congrArg card (Finset.filter_congr fun x _ => and_congr_right fun c => by rw [o x c])
      simp only [β, this]
    · have le : ((C.sub part s j w).card : ℝ) ≤ T := by
        exact_mod_cast (Finset.card_filter_le _ _).trans ((C.ask_le s w).trans 
          (le_of_add_le_right (C.wid_le q ((mem_Ico.1 hs).2.trans_le le') w)))
      have := grow_g (Φ := Φ s w) (fun x _ => C.u_good s w x) fl lk few (j := ⟨j, hj⟩) (A := C.sub part s j w)
        (fun x m => Fin.ext (mem_filter.1 m).2) ((mul_le_mul_of_nonneg_right le p0).trans small) r Γ0
      simpa only [Fin.ext_iff, Fin.lt_def, Ncls] using this
    · congr 1
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, C.fex_lin]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ => congrArg _ (funext₂ fun w Γ => ?_)
      by_cases e : E s j γ w
      · simp only [e, if_true, ← e.1]; ring
      · simp [e]
  · have : ((range D' ×ˢ range h).filter fun γ : ℕ × ℕ => γ.2 = (F.cls (F.e r) : ℕ)).card ≤ (range D').card :=
      Finset.card_le_card_of_injOn Prod.fst (fun γ m => (mem_product.1 (mem_filter.1 m).1).1) fun γ m γ' m' e =>
        Prod.ext e ((mem_filter.1 m).2.trans (mem_filter.1 m').2.symm)
    rw [card_range] at this
    exact Nat.cast_le.2 (by convert this)
  · refine le_trans ?_ ((Finset.sum_le_sum fun s _ => (C.steps_le part P Q s h).trans_eq
      (congrFun (C.fex_part P Q part _ s) _)).trans hT)
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [C.fex_sum]
    refine C.fex_mono P Q part fun w _ _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_of_le_one_left (K0 _ _ _) (by
      exact_mod_cast Finset.card_le_one.2 fun γ a γ' b => uq _ _ _ _ _ (mem_filter.1 a).2 (mem_filter.1 b).2)
  · rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun s hs => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [C.fex_sum, C.fex_mul]
    refine C.fex_mono P Q part fun w Γ ne => ?_
    by_cases e : E s j γ w
    · simp only [e, if_true, ← e.1]
      rw [← Finset.mul_sum, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (K0 _ _ _)
      have n0 := N0 j
      have tot : (∑ r, (entAt F (F.e r) (C.sub part s j w) Γ : ℝ)) ≤ T := by
        exact_mod_cast (entAt_sum _ Γ).trans ((C.fentries P Q part ne).trans ((add_le_add le_rfl
          ((Finset.card_filter_le _ _).trans (C.ask_le s w))).trans (C.wid_le q ((mem_Ico.1 hs).2.trans_le le') w)))
      split_ifs with lt
      · refine (Finset.sum_le_sum (g := fun r => (6.03 * N j + 21) * (entAt F (F.e r) (C.sub part s j w) Γ * p))
          fun r _ => ?_).trans ?_
        · simp only [β]; split_ifs
          exacts [(mul_assoc _ _ _).le, by positivity]
        · rw [← Finset.mul_sum, ← Finset.sum_mul]; gcongr
      · rw [Finset.sum_eq_zero fun r _ => if_neg (by have := (F.cls (F.e r)).2; omega)]; positivity
    · simp [e]
  · have n1 : ∑ j ∈ range h, N j = Fintype.card Pos := by
      simp only [N]
      exact_mod_cast (Finset.card_eq_sum_card_fiberwise (f := fun b => (F.cls b : ℕ)) (s := univ) (t := range h)
        fun b _ => mem_range.2 (F.cls b).2).symm
    have n2 : ∑ j ∈ range h, (if j < h - 1 then (21 : ℝ) else 0) = 21 * (h - 1 : ℕ) := by
      rw [← Finset.sum_filter, show (range h).filter (· < h - 1) = range (h - 1) by ext; simp; omega]
      simp [mul_comm]
    rw [← Finset.sum_mul, Finset.sum_product]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, n1, n2, Finset.sum_const, card_range, nsmul_eq_mul]
    exact le_of_eq (by ring)

/-- Lemma 10 for the whole run and the filter that is always true. -/
theorem rounds_le (d : ∀ w, ((range C.S).filter fun s => C.wid s w ≠ 0).card ≤ D)
    (few : ∀ r τ, ((B r τ).card : ℝ) ≤ ε * Fintype.card Y) :
    √(∑ r, compressed C.final fun _ Γ => G F B F.Names (fun _ => True) r Γ)
      ≤ √(6 * D * T * ε) + √((6.03 * Fintype.card Pos + 21 * (h - 1 : ℕ)) * D * T ^ 2 * p) := by
  simp only [C.final_eq]
  refine (rounds_flow C fl small q links_plain few _ _ (Nat.zero_le _) le_rfl (fun _ _ _ => True)
    (fun r b k ⟨z, _, _, _, y, e, _⟩ => by rw [C.flow_zero _ _ k] at e; cases e) (fun _ _ _ _ _ _ _ _ => id) C.Nth
    (fun s d => (C.nth_log s d).kept) (fun s hs w => C.nth_cover d (mem_Ico.1 hs).2)
    (fun _ _ _ _ a b => a.2.symm.trans b.2) (fun _ _ _ _ => C.nth_once) (T' := T) ?_).trans_eq (by congr 2; ring)
  rw [← range_eq_Ico]
  exact C.fex_budget _ _ _ _ (f := fun s w => C.wid s w) (fun _ _ => Nat.cast_nonneg _)
    (fun s t lt w' w k => congrArg _ (C.keep t w' w k s lt)) (fun w => by exact_mod_cast q w) (Nat.cast_nonneg _)

end DepthBound
