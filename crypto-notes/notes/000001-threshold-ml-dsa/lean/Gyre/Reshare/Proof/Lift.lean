import Gyre.Reshare.Proof.Deal
import Gyre.Engine.Proof.Lift
/-! # Shifts of the extracted values of one batch, on the coins of its honest dealers -/
noncomputable section
namespace Gyre.Reshare
open Common Gyre.Circuit Classical Finset Polynomial
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Coins Suite Note Ext header walk together
  programIn batch notesBefore spend readyIn prepareAll keyRest forget)
open Gyre.Engine (balanced balanced_add total_balanced total_add nth_lt nth_ge nth_add)
variable {p : Setup}

theorem Name.Fit.com {n : Name p} (h : n.Fit) : n.com.Fit := by
  cases n with
  | born => exact h
  | moved => exact h.2
theorem Task.Fit.com {x : Task p} (h : x.Fit) : x.com.Fit := by
  obtain ⟨k, r⟩ := x
  cases k with
  | keygen c => exact h
  | sign n w B => exact Name.Fit.com (n := n) h
  | reshare n c => exact Name.Fit.com (n := n) h
theorem dealt_shift {c : Committee p} (hc : c.Ok) (hf : c.Fit) {ω ω' : Coins p} {m : ℕ} {t} {a : Fq}
    (h : ω'.of m t = ω.of m t + a • c.offCoef) : dealt ω' c m t = dealt ω c m t + a • c.offCoef := by
  funext k
  have := congrFun (Committee.cut_offCoef hc hf) k
  simp only [dealt, Committee.cut, h, Pi.add_apply, Pi.smul_apply] at this ⊢
  split
  · rfl
  · rename_i hk; rw [if_neg hk] at this; rw [← this]; simp

/-- An additive map from shifts of the values to shifts of the coins. -/
theorem exists_section (sid : Sid p) (hc : sid.1.com.Ok) (hf : sid.1.com.Fit) (D : Finset (Party p))
    (h : Party p → Option (Header p)) (hD : D ⊆ sid.1.com.members)
    (hh : ∀ i ∈ D, i ∉ p.C → (h i).bind (·.points) = none ∧ ∃ m ∈ sid.2 i, m < p.procs)
    (hC : ∀ i ∈ D, i ∈ p.C → ∃ k ∈ h i, k.points.isSome)
    (hM : ∀ i ∈ D, ∀ j ∈ D, i ∉ p.C → j ∉ p.C → sid.2 i = sid.2 j → i = j) (γ : Party p → Ext Fq) :
    ∃ sh : (Fin (size sid D) → Fq) →+ Coins p, ∀ e,
      (∀ ω : Coins p, (fun x : Fin (size sid D) => tapeClear (ω + sh e) sid D h x.val) =
        (fun x : Fin (size sid D) => tapeClear ω sid D h x.val) + e) ∧
      (∀ m, (∀ i ∈ D, i ∉ p.C → sid.2 i ≠ some m) → Coins.of (sh e) m = 0) ∧
      (∀ m t, ∃ a : Fq, Coins.of (sh e) m t = a • sid.1.com.offCoef) ∧
      ∀ ω : Coins p, ∀ i ∈ D, i ∉ p.C → ∀ m ∈ sid.2 i, header (rowsOf sid) (dealt (ω + sh e) sid.1.com m) (γ i) =
        header (rowsOf sid) (dealt ω sid.1.com m) (γ i) := by
  set c := sid.1.com with hcdef
  let M := sid.2
  let r := rowsOf sid
  have hr : r ≤ p.rows := min_le_left _ _
  let d := #D - c.f
  have hd : d = #D - c.f := rfl
  have hle : d ≤ #(D \ p.C) := by
    have h1 := card_sdiff_add_card_inter D p.C
    have h2 : #(D ∩ p.C) ≤ c.f := (card_le_card fun i hi => by
      rw [mem_inter] at hi ⊢; exact ⟨hi.2, hD hi.1⟩).trans hf
    omega
  obtain ⟨A, hA, hAd⟩ := exists_subset_card_eq hle
  have hAD : ∀ i ∈ A, i ∈ D ∧ i ∉ p.C := fun i hi => mem_sdiff.1 (hA hi)
  obtain ⟨sol, hsol⟩ := exists_solve c.point A (hc.inj fun i hi => hD (hAD i hi).1) d hAd
  let amt (e : Fin (size sid D) → Fq) (i : Party p) : Rows p Fq :=
    balanced (γ i) fun t => sol (fun g => nth e (t * d + g)) i
  have amt_add (e e' : Fin (size sid D) → Fq) (i) : amt (e + e') i = amt e i + amt e' i := by
    simp only [amt]; rw [← balanced_add]; congr 1; funext t
    have : (fun g => nth (e + e') (t * d + g)) = (fun g => nth e (t * d + g)) + fun g => nth e' (t * d + g) := by
      funext g; exact nth_add _ _ _
    rw [this, map_add]; rfl
  let sh : (Fin (size sid D) → Fq) →+ Coins p := AddMonoidHom.mk'
    (fun e m t => (∑ i ∈ A, if M i = some m.val then amt e i t else 0) • c.offCoef) (by
      intro e e'; funext m t
      simp only [Pi.add_apply, ← add_smul, ← sum_add_distrib]
      congr 1; refine sum_congr rfl fun i _ => ?_
      split <;> simp [amt_add])
  have sh_of (e) (i) (hi : i ∈ D) (hi' : i ∉ p.C) (m) (hm : M i = some m) (hm' : m < p.procs) (t) :
      Coins.of (sh e) m t = (if i ∈ A then amt e i t else 0) • c.offCoef := by
    rw [Coins.of, nth_lt _ _ hm']
    show (∑ j ∈ A, if M j = some m then amt e j t else 0) • c.offCoef = _
    congr 1
    have hne : ∀ j ∈ A, j ≠ i → (if M j = some m then amt e j t else 0) = 0 := fun j hj hne =>
      if_neg fun hj' => hne (hM j (hAD j hj).1 i hi (hAD j hj).2 hi' (hj'.trans hm.symm))
    by_cases hiA : i ∈ A
    · rw [sum_eq_single_of_mem i hiA hne, if_pos hm, if_pos hiA]
    · rw [if_neg hiA]; exact sum_eq_zero fun j hj => hne j hj fun h => hiA (h ▸ hj)
  have dealt_of (ω : Coins p) (e) (i) (hi : i ∈ D) (hi' : i ∉ p.C) (m) (hm : M i = some m) (hm' : m < p.procs) (t) :
      dealt (ω + sh e) c m t = dealt ω c m t + (if i ∈ A then amt e i t else 0) • c.offCoef :=
    dealt_shift hc hf (by rw [Engine.Coins.of_add, Pi.add_apply, sh_of e i hi hi' m hm hm'])
  refine ⟨sh, fun e => ⟨fun ω => ?_, fun m hm => ?_, fun m t => ?_, fun ω i hi hiC m hm => ?_⟩⟩
  · funext x
    have hx : x.val < r * d := x.isLt
    have hd0 : 0 < d := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hx
    have htr : x.val / d < r := Nat.div_lt_of_lt_mul (hx.trans_eq (mul_comm _ _))
    have ht : x.val / d < p.rows := by omega
    have ht' : x.val / d < p.rows + 16 := by omega
    have key : ∀ i ∈ D, (rowPoly (ω + sh e) sid h i ⟨_, ht'⟩).eval 0 = (rowPoly ω sid h i ⟨_, ht'⟩).eval 0 +
        if i ∈ A then sol (fun g => nth e (x.val / d * d + g)) i else 0 := by
      intro i hi
      by_cases hiC : i ∈ p.C
      · obtain ⟨k, hk, hk'⟩ := hC i hi hiC
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hk'
        have : i ∉ A := fun hiA => (hAD i hiA).2 hiC
        simp [rowPoly, Option.mem_def.1 hk, hv, this]
      · obtain ⟨h1, m, hm, hm'⟩ := hh i hi hiC
        have hr (ω : Coins p) : rowPoly ω sid h i ⟨_, ht'⟩ = (dealt ω c m ⟨_, ht'⟩).poly := by
          rw [rowPoly_own ω sid h1, Option.mem_def.1 hm, Option.getD_some, trim, if_neg fun h => htr.not_ge h.1]
        rw [hr, hr, Engine.Poly.eval_zero_poly, Engine.Poly.eval_zero_poly, dealt_of ω e i hi hiC m hm hm', Pi.add_apply]
        simp [Committee.offCoef_zero, amt, balanced, ht]
    simp only [tapeClear, tapePoly, eval_finsetSum, eval_mul, eval_C, Pi.add_apply, ← hcdef, ← hd, nth_lt _ _ ht']
    rw [sum_congr rfl fun i hi => by rw [key i hi, mul_add], sum_add_distrib]
    congr 1
    have hAD' : A ⊆ D := fun i hi => (hAD i hi).1
    simp only [mul_ite, mul_zero]
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.2 hAD', hsol _ _ (Nat.mod_lt _ hd0), Nat.div_add_mod',
      nth_lt _ _ x.isLt]
  · unfold Coins.of nth; split
    · funext t
      show (∑ i ∈ A, if M i = some m then amt e i t else 0) • c.offCoef = _
      rw [sum_eq_zero fun i hi => if_neg (hm i (hAD i hi).1 (hAD i hi).2), zero_smul]; rfl
    · rfl
  · by_cases hm : m < p.procs
    · exact ⟨_, by unfold Coins.of; rw [nth_lt _ _ hm]; rfl⟩
    · exact ⟨0, by unfold Coins.of; rw [nth_ge _ _ (by omega)]; simp⟩
  · obtain ⟨-, m', hm1, hm'⟩ := hh i hi hiC
    obtain rfl : m = m' := by rw [Option.mem_def] at hm hm1; simpa [hm] using hm1
    simp only [header]; congr 1; funext k
    have : (fun t => trim r (dealt (ω + sh e) c m) t k) = (fun t => trim r (dealt ω c m) t k) +
        fun t => (if i ∈ A then amt e i t else 0) * c.offCoef k := by
      funext t
      by_cases ht : r ≤ t.val ∧ t.val < p.rows
      · have h0 : (fun g => nth e (t * d + g)) = 0 := funext fun g =>
          nth_ge (n := size sid D) _ _ ((Nat.mul_le_mul_right d ht.1).trans (Nat.le_add_right _ _))
        simp [trim, ht, amt, balanced, h0]
      · simp only [trim, ht, if_false, Pi.add_apply]; rw [dealt_of ω e i hi hiC m hm hm']; rfl
    show total _ (fun t => trim r (dealt (ω + sh e) c m) t k) = total _ fun t => trim r (dealt ω c m) t k
    rw [this, total_add]
    by_cases hiA : i ∈ A
    · simp only [hiA, if_true, amt, total_balanced, add_zero]
    · have h0 := total_balanced (p := p) (γ i) 0 0
      simp only [mul_zero] at h0
      simp only [hiA, if_false, zero_mul, h0, add_zero]

/-- Bijections that touch disjoint coordinates compose, where each fact may also read a part `base` that none of them changes. -/
theorem exists_compose_over {X I C B : Type} {T : C → Type} (get : (c : C) → X → T c) (base : X → B) (touch : I → C → Prop)
    (Fact : I → X → X → Prop) (L : List I) (hL : L.Nodup)
    (apart : ∀ i ∈ L, ∀ i' ∈ L, ∀ c, touch i c → touch i' c → i = i')
    (congr : ∀ i ∈ L, ∀ x x' y y', base x = base y → (∀ c, touch i c → get c x = get c y) →
      (∀ c, touch i c → get c x' = get c y') → Fact i x x' → Fact i y y')
    (one : ∀ i ∈ L, ∃ Λ : X ≃ X, ∀ x, (∀ c, ¬ touch i c → get c (Λ x) = get c x) ∧ Fact i x (Λ x) ∧ base (Λ x) = base x) :
    ∃ Θ : X ≃ X, ∀ x, (∀ c, (∀ i ∈ L, ¬ touch i c) → get c (Θ x) = get c x) ∧ (∀ i ∈ L, Fact i x (Θ x)) ∧ base (Θ x) = base x := by
  induction L with
  | nil => exact ⟨Equiv.refl X, fun x => ⟨fun _ _ => rfl, by simp, rfl⟩⟩
  | cons i L ih =>
    obtain ⟨hi, hL⟩ := List.nodup_cons.1 hL
    obtain ⟨Θ, hΘ⟩ := ih hL (fun j hj j' hj' => apart j (.tail _ hj) j' (.tail _ hj')) (fun j hj => congr j (.tail _ hj))
      fun j hj => one j (.tail _ hj)
    obtain ⟨Λ, hΛ⟩ := one i (.head _)
    refine ⟨Θ.trans Λ, fun x => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hΘ x
    obtain ⟨g1, g2, g3⟩ := hΛ (Θ x)
    have hd : ∀ j ∈ L, ∀ c, touch i c → ¬ touch j c := fun j hj c hc hc' => hi (apart i (.head _) j (.tail _ hj) c hc hc' ▸ hj)
    refine ⟨fun c hc => (g1 c (hc i (.head _))).trans (h1 c fun j hj => hc j (.tail _ hj)), fun j hj => ?_, g3.trans h3⟩
    rcases List.mem_cons.1 hj with rfl | hj
    · exact congr j (.head _) _ _ _ _ h3 (fun c hc => h1 c fun j' hj' => hd j' hj' c hc) (fun _ _ => rfl) g2
    · exact congr j (.tail _ hj) _ _ _ _ rfl (fun _ _ => rfl) (fun c hc => (g1 c fun hc' => hd j hj c hc' hc).symm) (h2 j hj)
end Gyre.Reshare
