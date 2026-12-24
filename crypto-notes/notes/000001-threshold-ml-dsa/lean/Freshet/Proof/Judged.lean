import Freshet.Proof.Entropy
/-! # The proof of Theorem 5(b): Simmons's bound in each case, and the chain rule over voters and receivers -/
open Finset
open scoped BigOperators
set_option synthInstance.maxSize 512
namespace Freshet.Judged
open Space

variable {Ω : Type} [Fintype Ω] (S : Space Ω) {N : ℕ} (X : Votes Ω N)

theorem law_marg_fst {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (Z : Ω → α) (V : Ω → β)
    (z : α) : ∑ v, S.law (fun ω => (Z ω, V ω)) (z, v) = S.law Z z := by
  rw [show S.law Z z = S.law (fun ω => ((Z ω, V ω)).1) z from rfl, S.law_map (fun ω => (Z ω, V ω)) Prod.fst z,
    Fintype.sum_prod_type, Finset.sum_eq_single z]
  · simp
  · intro b _ hb; exact Finset.sum_eq_zero fun v _ => by simp [hb]
  · simp

theorem law_pair_le {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (Z : Ω → α) (V : Ω → β)
    (z : α) (v : β) : S.law (fun ω => (Z ω, V ω)) (z, v) ≤ S.law Z z := by
  rw [← law_marg_fst S Z V z]
  exact Finset.single_le_sum (f := fun v => S.law (fun ω => (Z ω, V ω)) (z, v)) (fun v _ => S.law_nonneg _ _)
    (mem_univ v)

theorem law_pair_le' {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (Z : Ω → α) (V : Ω → β)
    (z : α) (v : β) : S.law (fun ω => (V ω, Z ω)) (v, z) ≤ S.law Z z := by
  have e : S.law (fun ω => (V ω, Z ω)) (v, z) = S.law (fun ω => (Z ω, V ω)) (z, v) := by
    simp only [law, Prod.mk.injEq]
    exact Finset.sum_congr rfl fun ω _ => by by_cases h1 : V ω = v <;> by_cases h2 : Z ω = z <;> simp [h1, h2]
  rw [e]; exact law_pair_le S Z V z v

theorem law_swap {α β : Type} [DecidableEq α] [DecidableEq β] (Z : Ω → α) (V : Ω → β) (z : α) (v : β) :
    S.law (fun ω => (V ω, Z ω)) (v, z) = S.law (fun ω => (Z ω, V ω)) (z, v) := by
  simp only [law, Prod.mk.injEq]
  exact Finset.sum_congr rfl fun ω _ => by by_cases h1 : V ω = v <;> by_cases h2 : Z ω = z <;> simp [h1, h2]

/-- **One case.** In a case of the claim, the information between the cheater's vote and the receiver's state, given
what the cheater knows, is at least `log(1/ε')`. -/
theorem simmons_case (f : ℕ) (ε h : ℝ)
    (hcomp : ∀ r i ω, X.judge r i (X.pub ω) (X.state r ω) (X.vote i ω) = true)
    (hsound : ∀ r i D Sv, Votes.Case f r i D Sv →
      ∀ σ : X.Pub × (Fin N → Option X.Ks) × (Fin N → Option X.Vt) → X.Vt → ℝ, (∀ z v, 0 ≤ σ z v) →
      (∀ z, ∑ v, σ z v = 1) →
      ∑ ω, S.w ω * ∑ v, σ (X.knows D Sv ω) v *
        (if X.judge r i (X.pub ω) (X.state r ω) v = true ∧ v ≠ X.vote i ω then 1 else 0) ≤ ε)
    (hmin : ∀ i (D Sv : Finset (Fin N)), i ∉ Sv → D ⊆ Sv → D.card ≤ f → Sv.card ≤ 2 * f →
      ∀ z v, S.law (fun ω => (X.knows D Sv ω, X.vote i ω)) (z, v) ≤ (2 : ℝ)⁻¹ ^ h * S.law (X.knows D Sv) z)
    (r i : Fin N) (D Sv : Finset (Fin N)) (hc : Votes.Case f r i D Sv) :
    Real.log (1 / (ε + (2 : ℝ)⁻¹ ^ h)) ≤ S.info (X.vote i) (X.state r) (X.knows D Sv) := by
  set Z := X.knows D Sv
  set V := X.vote i
  set K := X.state r
  obtain ⟨hir, hrD, hiS, hDS, hD, hS⟩ := hc
  have hmin' := hmin i D Sv hiS hDS (by omega) hS
  -- some vote, for the law given a condition of chance zero
  have hΩ : Nonempty Ω := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have := S.one
    simp at this
  obtain ⟨ω0⟩ := hΩ
  set v0 := V ω0
  set σ : X.Pub × (Fin N → Option X.Ks) × (Fin N → Option X.Vt) → X.Vt → ℝ := fun z v =>
    if S.law Z z = 0 then (if v = v0 then 1 else 0) else S.law (fun ω => (Z ω, V ω)) (z, v) / S.law Z z
  have hσ0 : ∀ z v, 0 ≤ σ z v := fun z v => by
    simp only [σ]; split_ifs
    · exact zero_le_one
    · exact le_rfl
    · exact div_nonneg (S.law_nonneg _ _) (S.law_nonneg _ _)
  have hσ1 : ∀ z, ∑ v, σ z v = 1 := fun z => by
    simp only [σ]; split_ifs with hz
    · simp
    · rw [← Finset.sum_div, law_marg_fst S Z V z, div_self hz]
  have hsnd := hsound r i D Sv ⟨hir, hrD, hiS, hDS, hD, hS⟩ σ hσ0 hσ1
  -- The cheater's vote is true with chance at most 2^-h.
  have htrue : ∑ ω, S.w ω * σ (Z ω) (V ω) ≤ (2 : ℝ)⁻¹ ^ h := by
    rw [S.sum_eq_law (fun ω => (Z ω, V ω)) (fun p => σ p.1 p.2)]
    calc ∑ p, S.law (fun ω => (Z ω, V ω)) p * σ p.1 p.2 ≤ ∑ p, S.law (fun ω => (Z ω, V ω)) p * (2 : ℝ)⁻¹ ^ h := by
          refine Finset.sum_le_sum fun p _ => ?_
          by_cases hz : S.law Z p.1 = 0
          · have : S.law (fun ω => (Z ω, V ω)) p = 0 :=
              le_antisymm (hz ▸ law_pair_le S Z V p.1 p.2) (S.law_nonneg _ _)
            rw [this]; simp
          · have hzpos : 0 < S.law Z p.1 := lt_of_le_of_ne (S.law_nonneg _ _) (Ne.symm hz)
            have : σ p.1 p.2 ≤ (2 : ℝ)⁻¹ ^ h := by
              simp only [σ, if_neg hz]; rw [div_le_iff₀ hzpos]; exact hmin' p.1 p.2
            exact mul_le_mul_of_nonneg_left this (S.law_nonneg _ _)
      _ = (2 : ℝ)⁻¹ ^ h := by rw [← Finset.sum_mul, S.sum_law, one_mul]
  -- All passing votes of the cheater: at most ε + 2^-h.
  have hall : ∑ ω, S.w ω * ∑ v, σ (Z ω) v * (if X.judge r i (X.pub ω) (K ω) v = true then 1 else 0) ≤ ε + (2 : ℝ)⁻¹ ^ h := by
    have hsplit : ∀ ω, ∑ v, σ (Z ω) v * (if X.judge r i (X.pub ω) (K ω) v = true then 1 else 0) ≤
        ∑ v, σ (Z ω) v * (if X.judge r i (X.pub ω) (K ω) v = true ∧ v ≠ V ω then 1 else 0) + σ (Z ω) (V ω) := by
      intro ω
      rw [← Finset.add_sum_erase _ _ (mem_univ (V ω)), ← Finset.add_sum_erase _ _ (mem_univ (V ω))]
      have e : ∑ v ∈ univ.erase (V ω), σ (Z ω) v * (if X.judge r i (X.pub ω) (K ω) v = true then 1 else 0) =
          ∑ v ∈ univ.erase (V ω), σ (Z ω) v * (if X.judge r i (X.pub ω) (K ω) v = true ∧ v ≠ V ω then 1 else 0) :=
        Finset.sum_congr rfl fun v hv => by rw [if_congr (and_iff_left (Finset.ne_of_mem_erase hv)) rfl rfl]
      rw [e]
      have h1 : σ (Z ω) (V ω) * (if X.judge r i (X.pub ω) (K ω) (V ω) = true then 1 else 0) ≤ σ (Z ω) (V ω) := by
        split_ifs <;> nlinarith [hσ0 (Z ω) (V ω)]
      have h2 : σ (Z ω) (V ω) * (if X.judge r i (X.pub ω) (K ω) (V ω) = true ∧ V ω ≠ V ω then 1 else 0) = 0 := by simp
      linarith
    calc _ ≤ ∑ ω, S.w ω * (∑ v, σ (Z ω) v * (if X.judge r i (X.pub ω) (K ω) v = true ∧ v ≠ V ω then 1 else 0) +
          σ (Z ω) (V ω)) := Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hsplit ω) (S.nonneg ω)
      _ = _ + ∑ ω, S.w ω * σ (Z ω) (V ω) := by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun ω _ => by ring
      _ ≤ ε + (2 : ℝ)⁻¹ ^ h := add_le_add hsnd htrue
  -- Simmons: the passing chance of the cheater is at least exp(-I).
  have hsim := S.simmons V K Z (fun w => X.judge r i w.2.2.1 w.2.1 w.1 = true) (fun w hw => by
    obtain ⟨ω, hω⟩ : ∃ ω, (V ω, K ω, Z ω) = w := by
      by_contra hne
      push Not at hne
      have : S.law (fun ω => (V ω, K ω, Z ω)) w = 0 := Finset.sum_eq_zero fun ω _ => by simp [hne ω]
      linarith
    rw [← hω]
    exact hcomp r i ω)
  have hmatch : (∑ w : X.Vt × X.Ks × (X.Pub × (Fin N → Option X.Ks) × (Fin N → Option X.Vt)),
      if X.judge r i w.2.2.1 w.2.1 w.1 = true then
        S.law (fun ω => (V ω, Z ω)) (w.1, w.2.2) * S.law (fun ω => (K ω, Z ω)) (w.2.1, w.2.2) / S.law Z w.2.2 else 0) =
      ∑ ω, S.w ω * ∑ v, σ (Z ω) v * (if X.judge r i (X.pub ω) (K ω) v = true then 1 else 0) := by
    have hR : (∑ ω, S.w ω * ∑ v, σ (Z ω) v * (if X.judge r i (X.pub ω) (K ω) v = true then 1 else 0)) =
        ∑ p : X.Ks × (X.Pub × (Fin N → Option X.Ks) × (Fin N → Option X.Vt)), S.law (fun ω => (K ω, Z ω)) p *
          ∑ v, σ p.2 v * (if X.judge r i p.2.1 p.1 v = true then 1 else 0) :=
      S.sum_eq_law (fun ω => (K ω, Z ω)) (fun p => ∑ v, σ p.2 v * (if X.judge r i p.2.1 p.1 v = true then 1 else 0))
    rw [hR, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hz : S.law Z p.2 = 0
    · have h0 : S.law (fun ω => (K ω, Z ω)) p = 0 :=
        le_antisymm (hz ▸ law_pair_le' S Z K p.2 p.1) (S.law_nonneg _ _)
      simp [h0]
    · have e : S.law (fun ω => (V ω, Z ω)) (v, p.2) = S.law (fun ω => (Z ω, V ω)) (p.2, v) := law_swap S Z V p.2 v
      simp only [σ, if_neg hz, e]
      split_ifs <;> ring
  have hexp : Real.exp (-S.info V K Z) ≤ ε + (2 : ℝ)⁻¹ ^ h := hsim.trans (hmatch.le.trans hall)
  have hpos : 0 < ε + (2 : ℝ)⁻¹ ^ h := lt_of_lt_of_le (Real.exp_pos _) hexp
  rw [one_div, Real.log_inv]
  have := Real.log_le_log (Real.exp_pos _) hexp
  rw [Real.log_exp] at this
  linarith

end Freshet.Judged

namespace Freshet.Judged
open Space
variable {Ω : Type} [Fintype Ω] (S : Space Ω) {N : ℕ} (X : Votes Ω N)

/-- A vote joins what the cheater knows. -/
theorem condH_add_vote {α : Type} [Fintype α] [DecidableEq α] (Y : Ω → α) (D Sv : Finset (Fin N)) (j : Fin N)
    (hj : j ∉ Sv) (v0 : X.Vt) :
    S.condH Y (fun ω => (X.vote j ω, X.knows D Sv ω)) = S.condH Y (X.knows D (insert j Sv)) := by
  refine S.condH_congr Y _ _ (fun p => (p.2.1, p.2.2.1, fun k => if k = j then some p.1 else p.2.2.2 k))
    (fun z => ((z.2.2 j).getD v0, (z.1, z.2.1, fun k => if k = j then none else z.2.2 k))) (fun ω => ?_) (fun ω => ?_)
  · simp only [Votes.knows, Prod.mk.injEq, true_and]
    funext k
    by_cases hk : k = j
    · subst hk; simp
    · simp [hk, Finset.mem_insert]
  · simp only [Votes.knows, Prod.mk.injEq, Finset.mem_insert, true_or, if_true, Option.getD_some, true_and,
      and_true]
    funext k
    by_cases hk : k = j
    · subst hk; simp [hj]
    · simp [hk]

/-- A state joins what the cheater knows. -/
theorem condH_add_state {α : Type} [Fintype α] [DecidableEq α] (Y : Ω → α) (D Sv : Finset (Fin N)) (j : Fin N)
    (hj : j ∉ D) (k0 : X.Ks) :
    S.condH Y (fun ω => (X.state j ω, X.knows D Sv ω)) = S.condH Y (X.knows (insert j D) Sv) := by
  refine S.condH_congr Y _ _ (fun p => (p.2.1, (fun k => if k = j then some p.1 else p.2.2.1 k), p.2.2.2))
    (fun z => ((z.2.1 j).getD k0, (z.1, (fun k => if k = j then none else z.2.1 k), z.2.2))) (fun ω => ?_) (fun ω => ?_)
  · simp only [Votes.knows, Prod.mk.injEq, and_true, true_and]
    funext k
    by_cases hk : k = j
    · subst hk; simp
    · simp [hk, Finset.mem_insert]
  · simp only [Votes.knows, Prod.mk.injEq, Finset.mem_insert, true_or, if_true, Option.getD_some, true_and,
      and_true]
    funext k
    by_cases hk : k = j
    · subst hk; simp [hj]
    · simp [hk]

/-- Knowing nothing beyond the public data. -/
theorem condH_pub {α : Type} [Fintype α] [DecidableEq α] (Y : Ω → α) :
    S.condH Y X.pub = S.condH Y (X.knows ∅ ∅) :=
  S.condH_congr Y _ _ (fun p => (p, fun _ => none, fun _ => none)) (fun z => z.1) (fun ω => by simp [Votes.knows])
    (fun ω => rfl)

end Freshet.Judged

namespace Freshet.Judged
open Space
variable {Ω : Type} [Fintype Ω] (S : Space Ω) {N : ℕ} (X : Votes Ω N)

theorem judgedAlone_core : Claim := by
  intro Ω _ S N f X ε h hcomp hsound hmin
  have step := simmons_case S X f ε h hcomp hsound hmin
  set L := Real.log (1 / (ε + (2 : ℝ)⁻¹ ^ h))
  -- some vote and some state, for the maps that undo a join
  have hΩ : Nonempty Ω := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have := S.one
    simp at this
  obtain ⟨ω0⟩ := hΩ
  constructor
  · -- The state of a receiver: the chain over 2f voters.
    intro r hN
    rcases Nat.eq_zero_or_pos f with hf | hf
    · subst hf; simp only [mul_zero, Nat.cast_zero, zero_mul]; exact S.condH_nonneg _ _
    have chain : ∀ (o : List (Fin N)) (Sv : Finset (Fin N)), o.Nodup → r ∉ o → (∀ j ∈ o, j ∉ Sv) →
        Sv.card + o.length ≤ 2 * f →
        o.length * L + S.condH (X.state r) (X.knows ∅ (Sv ∪ o.toFinset)) ≤ S.condH (X.state r) (X.knows ∅ Sv) := by
      intro o
      induction o with
      | nil => intro Sv _ _ _ _; simp
      | cons j rest ih =>
        intro Sv hnd hr hSv hcard
        have hjr : j ≠ r := fun e => hr (e ▸ List.mem_cons_self)
        have hjS : j ∉ Sv := hSv j List.mem_cons_self
        have hcase : Votes.Case f r j ∅ Sv := ⟨hjr, by simp, hjS, by simp, by simp; omega, by simp at hcard; omega⟩
        have hstep := step r j ∅ Sv hcase
        rw [S.condH_split (X.state r) (X.vote j) (X.knows ∅ Sv), S.info_symm,
          condH_add_vote S X _ ∅ Sv j hjS (X.vote j ω0)]
        have hrest := ih (insert j Sv) (List.nodup_cons.mp hnd).2 (fun e => hr (List.mem_cons_of_mem _ e))
          (fun x hx => by
            rw [Finset.mem_insert]; rintro (rfl | hxS)
            · exact (List.nodup_cons.mp hnd).1 hx
            · exact hSv x (List.mem_cons_of_mem _ hx) hxS)
          (by rw [Finset.card_insert_of_notMem hjS]; simp at hcard; omega)
        have e : insert j Sv ∪ rest.toFinset = Sv ∪ (j :: rest).toFinset := by
          ext x; simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_cons]; tauto
        rw [e] at hrest
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
        linarith
    let o := ((Finset.univ.erase r).sort (· ≤ ·)).take (2 * f)
    have hlen : o.length = 2 * f := by
      simp only [o, List.length_take, Finset.length_sort, Finset.card_erase_of_mem (Finset.mem_univ r),
        Finset.card_univ, Fintype.card_fin]
      omega
    have hnd : o.Nodup := (Finset.sort_nodup _ _).sublist (List.take_sublist _ _)
    have hro : r ∉ o := fun hm => by
      have := (Finset.mem_sort _).mp (List.mem_of_mem_take hm)
      simp at this
    have hc := chain o ∅ hnd hro (by simp) (by simp [hlen])
    rw [condH_pub S X (X.state r)]
    have hnn := S.condH_nonneg (X.state r) (X.knows ∅ (∅ ∪ o.toFinset))
    rw [hlen] at hc
    push_cast at hc
    linarith
  · -- The vote of a party: the chain over f receivers, then its min-entropy.
    intro i Sv R hiS hRS hR hS
    have chain : ∀ (rs : List (Fin N)) (D : Finset (Fin N)), rs.Nodup → (∀ x ∈ rs, x ∈ Sv) → D ⊆ Sv →
        (∀ x ∈ rs, x ∉ D) → D.card + rs.length ≤ f →
        rs.length * L + S.condH (X.vote i) (X.knows (D ∪ rs.toFinset) Sv) ≤ S.condH (X.vote i) (X.knows D Sv) := by
      intro rs
      induction rs with
      | nil => intro D _ _ _ _ _; simp
      | cons ra rest ih =>
        intro D hnd hsub hD hnot hcard
        have hraS : ra ∈ Sv := hsub ra List.mem_cons_self
        have hraD : ra ∉ D := hnot ra List.mem_cons_self
        have hcase : Votes.Case f ra i D Sv :=
          ⟨fun e => hiS (e ▸ hraS), hraD, hiS, hD, by simp at hcard; omega, hS⟩
        have hstep := step ra i D Sv hcase
        rw [S.condH_split (X.vote i) (X.state ra) (X.knows D Sv),
          condH_add_state S X _ D Sv ra hraD (X.state ra ω0)]
        have hrest := ih (insert ra D) (List.nodup_cons.mp hnd).2 (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
          (Finset.insert_subset hraS hD)
          (fun x hx => by
            rw [Finset.mem_insert]; rintro (rfl | hxD)
            · exact (List.nodup_cons.mp hnd).1 hx
            · exact hnot x (List.mem_cons_of_mem _ hx) hxD)
          (by rw [Finset.card_insert_of_notMem hraD]; simp at hcard; omega)
        have e : insert ra D ∪ rest.toFinset = D ∪ (ra :: rest).toFinset := by
          ext x; simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_cons]; tauto
        rw [e] at hrest
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
        linarith
    have hc := chain R.toList ∅ (Finset.nodup_toList R) (fun x hx => hRS (Finset.mem_toList.mp hx)) (by simp)
      (by simp) (by simp [hR])
    simp only [Finset.length_toList, hR, Finset.toList_toFinset, Finset.empty_union] at hc
    have hmin' := S.condH_ge_minent (X.vote i) (X.knows R Sv) ((2 : ℝ)⁻¹ ^ h) (by positivity)
      (hmin i R Sv hiS hRS (by omega) hS)
    have hlog : -Real.log ((2 : ℝ)⁻¹ ^ h) = h * Real.log 2 := by
      rw [Real.log_rpow (by norm_num), Real.log_inv]; ring
    rw [hlog] at hmin'
    linarith

end Freshet.Judged
