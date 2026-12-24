import QuorumLock.Proof.Hiding.Rows
/-! # The ideal run depends on the rows alone -/
open Finset
open scoped BigOperators ENNReal

namespace QuorumLock
open Shared.QueryTrees

variable {P : Params} {H : P.Slot × P.Msg → Fin P.K → P.F}

theorem val_det {votes : P.Slot → P.Honest → Option P.Msg} {s : P.Slot} {g : P.Msg} {k : P.Kind} (hd : Determined H (votes s) s g k)
    {φ φ' : P.Slot → P.Free} (h : rowsOf H votes φ = rowsOf H votes φ') (ψ : P.Known) (i : P.Party) :
    P.val ψ (φ s) (H (s, g)) i k = P.val ψ (φ' s) (H (s, g)) i k := by
  rw [val_eq, val_eq]
  rcases hd with ⟨j, hj, rfl⟩ | hd
  · have : P.Z (P.x j) = 0 := Finset.prod_eq_zero hj (sub_self _)
    simp only [ptK, this, zero_mul]
  · obtain ⟨G, hG⟩ := det_value (xh P) (votes s) (fun g => H (s, g)) _ hd (powers P.E (P.x i))
    rw [hG (φ s), hG (φ' s), show shownRow (xh P) (votes s) (fun g => H (s, g)) (φ s) =
      shownRow (xh P) (votes s) (fun g => H (s, g)) (φ' s) from congrFun h s]

open Classical in
theorem val_undet {votes : P.Slot → P.Honest → Option P.Msg} {s : P.Slot} {g : P.Msg} {k : P.Kind} (hd : ¬ Determined H (votes s) s g k)
    (ψ : P.Known) (i : P.Party) (hi : i ∉ P.Corrupt) (r : P.Slot → P.Honest → Fin P.E → P.F) (y : P.F) :
    (univ.filter fun φ : P.Slot → P.Free => rowsOf H votes φ = r ∧ y = P.val ψ (φ s) (H (s, g)) i k).card * Fintype.card P.F ≤
      (univ.filter fun φ : P.Slot → P.Free => rowsOf H votes φ = r).card := by
  unfold Determined at hd
  push Not at hd
  have hz : P.Z (ptK P k) * P.Z (P.x i) ≠ 0 := by
    refine mul_ne_zero ?_ (Z_ne P i hi)
    rcases k with j | k
    · exact Z_ne P j fun hj => hd.1 j hj rfl
    · exact Z0_ne P
  rw [← undetF H votes s _ hd.2 (powers P.E (P.x i)) (powers_ne_zero (by unfold Params.E; omega) _) r
    ((y - ∑ k', mult (H (s, g)) k' * ψ k' (ptK P k) (P.x i)) /
      (P.Z (ptK P k) * P.Z (P.x i)))]
  refine Nat.mul_le_mul_right _ (Finset.card_le_card fun φ hφ => ?_)
  simp only [mem_filter, mem_univ, true_and] at hφ ⊢
  refine ⟨hφ.1, ?_⟩
  rw [hφ.2, val_eq, eq_div_iff hz]; ring

theorem row_fun {votes : P.Slot → P.Honest → Option P.Msg} {s : P.Slot} {i : P.Honest} {g : P.Msg} (hv : votes s i = some g)
    {φ φ' : P.Slot → P.Free} (h : rowsOf H votes φ = rowsOf H votes φ') (ψ : P.Known) (b : P.F) :
    P.combined ψ (φ s) (H (s, g)) (P.x i.1) b = P.combined ψ (φ' s) (H (s, g)) (P.x i.1) b := by
  have hd : InSpan (xh P) (votes s) (fun g => H (s, g)) (tensor (D := P.D) (mult (H (s, g))) (P.x i.1)) :=
    Submodule.subset_span ⟨i, g, hv, rfl⟩
  obtain ⟨G, hG⟩ := det_value (xh P) (votes s) (fun g => H (s, g)) _ hd (powers P.E b)
  rw [combined_eq, combined_eq, hG (φ s), hG (φ' s), show shownRow (xh P) (votes s) (fun g => H (s, g)) (φ s) =
      shownRow (xh P) (votes s) (fun g => H (s, g)) (φ' s) from congrFun h s]

theorem determined_mono {v v' : P.Honest → Option P.Msg} (h : ∀ j g, v j = some g → v' j = some g) {s g k}
    (hd : Determined H v s g k) : Determined H v' s g k := by
  rcases hd with hd | hd
  · exact Or.inl hd
  · refine Or.inr (Submodule.span_mono ?_ hd)
    rintro a ⟨j, g', hj, e⟩; exact ⟨j, g', h j g' hj, e⟩

open Classical in
theorem split_fib {V A B : Type} [Fintype V] [Fintype B] (f : V → A) (f' : V → B) (G : B → A) (hG : ∀ x, f x = G (f' x))
    (bad : V → Prop) (c N : ℕ)
    (h : ∀ r', (univ.filter fun x => f' x = r' ∧ bad x).card * c ≤ N * (univ.filter fun x => f' x = r').card) (r : A) :
    (univ.filter fun x => f x = r ∧ bad x).card * c ≤ N * (univ.filter fun x => f x = r).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := f') (t := univ) (fun _ _ => mem_univ _),
    Finset.card_eq_sum_card_fiberwise (s := univ.filter fun x => f x = r) (f := f') (t := univ) (fun _ _ => mem_univ _),
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun r' _ => ?_
  by_cases e : G r' = r
  · have e1 : ((univ.filter fun x => f x = r ∧ bad x).filter fun x => f' x = r') = univ.filter fun x => f' x = r' ∧ bad x := by
      ext x; simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨by rw [hG, h.1, e], h.2⟩, h.1⟩⟩
    have e2 : ((univ.filter fun x => f x = r).filter fun x => f' x = r') = univ.filter fun x => f' x = r' := by
      ext x; simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨by rw [hG, h, e], h⟩⟩
    rw [e1, e2]; exact h r'
  · have e1 : ((univ.filter fun x => f x = r ∧ bad x).filter fun x => f' x = r') = ∅ := by
      ext x; simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨⟨h1, -⟩, h2⟩; exact e (by rw [← h2, ← hG, h1])
    rw [e1]; simp

variable (H) (T : P.Input → P.Salt × P.Payload) (e : P.Label → P.Salt × P.Payload)

def RowsInv (σ : SimState P) : Prop := ∀ s i g sa u k, σ.voted s i = some (g, sa, u) → u k = false → Determined H (σ.votes s) s g k

variable {H T e}

theorem sim_congr (σ : SimState P) (hI : RowsInv H σ) {φ φ' : P.Slot → P.Free} (h : rowsOf H σ.votes φ = rowsOf H σ.votes φ')
    (q : Query P) (hq : ∀ s i g p, q ≠ .lock s i g p) :
    (⟨φ, H, T, e⟩ : Coins P).step σ (q.toSim fun _ => none) = (⟨φ', H, T, e⟩ : Coins P).step σ (q.toSim fun _ => none) ∧
      ((⟨φ, H, T, e⟩ : Coins P).step σ (q.toSim fun _ => none)).2.voted = σ.voted := by
  cases q with
  | lock s i g p => exact absurd rfl (hq s i g p)
  | saltHash x => exact ⟨rfl, rfl⟩
  | multHash s g => exact ⟨rfl, rfl⟩
  | deal s ψ => simp only [Query.toSim, Coins.step]; split_ifs <;> simp
  | lockHash x =>
    obtain ⟨s, g, sa, i, k, y⟩ := x
    simp only [Query.toSim, Coins.step]
    have key : ∀ {φ φ' : P.Slot → P.Free}, rowsOf H σ.votes φ = rowsOf H σ.votes φ' →
        (∃ (hi : i ∉ P.Corrupt) (ψ : P.Known) (u : P.Kind → Bool), σ.ψ s = some ψ ∧ σ.voted s ⟨i, hi⟩ = some (g, sa, u) ∧ u k = true ∧
          y = P.val ψ (φ s) (H (s, g)) i k ∧ Determined H (σ.votes s) s g k) →
        (∃ (hi : i ∉ P.Corrupt) (ψ : P.Known) (u : P.Kind → Bool), σ.ψ s = some ψ ∧ σ.voted s ⟨i, hi⟩ = some (g, sa, u) ∧ u k = true ∧
          y = P.val ψ (φ' s) (H (s, g)) i k ∧ Determined H (σ.votes s) s g k) := by
      rintro φ φ' h ⟨hi, ψ, u, h1, h2, h3, h4, h5⟩
      exact ⟨hi, ψ, u, h1, h2, h3, h4.trans (val_det h5 h ψ i), h5⟩
    split_ifs with c1 c2 c2
    · rcases k with _ | ⟨⟩ | ⟨⟩ <;> exact ⟨rfl, rfl⟩
    · exact absurd (key h c1) c2
    · exact absurd (key h.symm c2) c1
    · exact ⟨rfl, rfl⟩
  | tag s i j =>
    simp only [Query.toSim, Coins.step]
    split
    · rename_i ψ g sa u h1 h2
      refine ⟨?_, rfl⟩
      cases hu : u (.inl j) with
      | true => simp
      | false => rw [val_det (hI s i g sa u _ h2 hu) h ψ i.1]
    · exact ⟨rfl, rfl⟩

open Classical in
noncomputable def lockSt (H : P.Slot × P.Msg → Fin P.K → P.F) (e : P.Label → P.Salt × P.Payload) (σ : SimState P) (s : P.Slot)
    (i : P.Honest) (g : P.Msg) (lk : P.Honest → Option P.Payload) : SimState P :=
  { σ with
    voted := Function.update σ.voted s (Function.update (σ.voted s) i (some (g, (e (s, i, none)).1,
      fun k => decide (¬ Determined H (Function.update (σ.votes s) i (some g)) s g k))))
    leaked := Function.update σ.leaked s fun j => (lk j).or (σ.leaked s j) }

theorem lockSt_vs (σ : SimState P) (s : P.Slot) (i : P.Honest) (g : P.Msg) (lk : P.Honest → Option P.Payload) :
    (lockSt H e σ s i g lk).votes = Function.update σ.votes s (Function.update (σ.votes s) i (some g)) := by
  funext s' j
  by_cases hs : s' = s
  · subst hs
    by_cases hj : j = i
    · subst hj; simp [lockSt, SimState.votes]
    · simp [lockSt, SimState.votes, Function.update_of_ne hj]
  · simp [lockSt, SimState.votes, Function.update_of_ne hs]

theorem lock_congr (σ : SimState P) {s : P.Slot} {i : P.Honest} (ho : σ.Accepts s i) (g : P.Msg) (lk : P.Honest → Option P.Payload)
    {φ φ' : P.Slot → P.Free} (h : rowsOf H (lockSt H e σ s i g lk).votes φ = rowsOf H (lockSt H e σ s i g lk).votes φ') :
    (⟨φ, H, T, e⟩ : Coins P).step σ (.lock s i g lk) = (⟨φ', H, T, e⟩ : Coins P).step σ (.lock s i g lk) ∧
      ((⟨φ, H, T, e⟩ : Coins P).step σ (.lock s i g lk)).2 = lockSt H e σ s i g lk := by
  classical
  obtain ⟨ψ, hψ⟩ := Option.ne_none_iff_exists'.1 ho.1
  have hv : (lockSt H e σ s i g lk).votes s = Function.update (σ.votes s) i (some g) := by rw [lockSt_vs]; simp
  have hrow : (fun b => P.combined ψ (φ s) (H (s, g)) (P.x i.1) b) = fun b => P.combined ψ (φ' s) (H (s, g)) (P.x i.1) b :=
    funext fun b => row_fun (by rw [hv]; simp) h ψ b
  have hval : ∀ k, Determined H (Function.update (σ.votes s) i (some g)) s g k →
      P.val ψ (φ s) (H (s, g)) i.1 k = P.val ψ (φ' s) (H (s, g)) i.1 k := fun k hk =>
    val_det (votes := (lockSt H e σ s i g lk).votes) (by rw [hv]; exact hk) h ψ i.1
  simp only [Coins.step, hψ, ho.2]
  refine ⟨?_, by simp only [lockSt, hψ]⟩
  rw [hrow]
  by_cases h1 : Determined H (Function.update (σ.votes s) i (some g)) s g (.inr (.inl ())) <;>
    by_cases h2 : Determined H (Function.update (σ.votes s) i (some g)) s g (.inr (.inr ())) <;>
    simp [h1, h2, hval]

theorem lockSt_inv (σ : SimState P) (hI : RowsInv H σ) {s : P.Slot} {i : P.Honest} (ho : σ.voted s i = none) (g : P.Msg)
    (lk : P.Honest → Option P.Payload) : RowsInv H (lockSt H e σ s i g lk) := by
  intro s' j g' sa u k hv hu
  rw [lockSt_vs]
  by_cases hs : s' = s
  · subst hs
    rw [Function.update_self]
    by_cases hj : j = i
    · subst hj
      simp only [lockSt, Function.update_self, Option.some.injEq, Prod.mk.injEq] at hv
      obtain ⟨rfl, -, rfl⟩ := hv
      simpa using hu
    · simp only [lockSt, Function.update_self, Function.update_of_ne hj] at hv
      refine determined_mono (fun j' g'' h' => ?_) (hI s' j g' sa u k hv hu)
      rw [Function.update_of_ne (by rintro rfl; simp [SimState.votes, ho] at h')]; exact h'
  · simp only [lockSt, Function.update_of_ne hs] at hv ⊢
    exact hI s' j g' sa u k hv hu

end QuorumLock
