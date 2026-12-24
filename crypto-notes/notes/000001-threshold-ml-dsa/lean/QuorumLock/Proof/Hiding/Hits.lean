import QuorumLock.Proof.Hiding.Fibres
/-! # Guessing a value that the rows leave open -/
open Finset
open scoped BigOperators ENNReal

namespace QuorumLock
open Shared.QueryTrees

variable {P : Params} {H : P.Slot × P.Msg → Fin P.K → P.F} {T : P.Input → P.Salt × P.Payload} {e : P.Label → P.Salt × P.Payload}

def PendQ (voted : P.Slot → P.Honest → Option (P.Msg × P.Salt × (P.Kind → Bool))) (q : P.LockInput) : Prop :=
  ∃ hi : q.2.2.2.1 ∉ P.Corrupt, voted q.1 ⟨q.2.2.2.1, hi⟩ = none
open Classical in
noncomputable def pend (voted : P.Slot → P.Honest → Option (P.Msg × P.Salt × (P.Kind → Bool))) (l : List P.LockInput) : ℕ :=
  l.countP fun q => decide (PendQ voted q)

open Classical in
noncomputable def cnt {V : Type} [Fintype V] (p : V → Prop) : ℕ := (univ.filter p).card
theorem cnt_eq {V : Type} [Fintype V] (p : V → Prop) {d : DecidablePred p} : (@Finset.filter _ p d univ).card = cnt p := by
  unfold cnt; congr
theorem cnt_mono {V : Type} [Fintype V] {p q : V → Prop} (h : ∀ x, p x → q x) : cnt p ≤ cnt q := by
  unfold cnt
  refine Finset.card_le_card fun x hx => ?_
  simp only [mem_filter, mem_univ, true_and] at hx ⊢; exact h x hx

theorem card_or_le {V : Type} [Fintype V] (S A B C : V → Prop) (c a b : ℕ) (h : ∀ x, S x → A x → B x ∨ C x)
    (hB : cnt (fun x => S x ∧ B x) * c ≤ a * cnt S) (hC : cnt (fun x => S x ∧ C x) * c ≤ b * cnt S) :
    cnt (fun x => S x ∧ A x) * c ≤ (a + b) * cnt S := by
  classical
  have : (univ.filter fun x => S x ∧ A x) ⊆ (univ.filter fun x => S x ∧ B x) ∪ univ.filter fun x => S x ∧ C x := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and, mem_union] at hx ⊢
    exact (h x hx.1 hx.2).imp (⟨hx.1, ·⟩) (⟨hx.1, ·⟩)
  have h2 := Nat.mul_le_mul_right c ((Finset.card_le_card this).trans (Finset.card_union_le _ _))
  simp only [cnt_eq] at h2
  rw [add_mul] at h2 ⊢; omega

theorem val_undet' {votes : P.Slot → P.Honest → Option P.Msg} {s : P.Slot} {g : P.Msg} {k : P.Kind} (hd : ¬ Determined H (votes s) s g k)
    (ψ : P.Known) (i : P.Party) (hi : i ∉ P.Corrupt) (r : P.Slot → P.Honest → Fin P.E → P.F) (y : P.F) :
    cnt (fun φ : P.Slot → P.Free => rowsOf H votes φ = r ∧ y = P.val ψ (φ s) (H (s, g)) i k) * Fintype.card P.F ≤
      cnt (fun φ : P.Slot → P.Free => rowsOf H votes φ = r) := by
  simpa only [cnt_eq] using val_undet hd ψ i hi r y

theorem split_fib' {V A B : Type} [Fintype V] [Fintype B] (f : V → A) (f' : V → B) (G : B → A)
    (hG : ∀ x, f x = G (f' x)) (bad : V → Prop) (c N : ℕ)
    (h : ∀ r', cnt (fun x => f' x = r' ∧ bad x) * c ≤ N * cnt (fun x => f' x = r')) (r : A) :
    cnt (fun x => f x = r ∧ bad x) * c ≤ N * cnt (fun x => f x = r) := by
  simpa only [cnt_eq] using split_fib f f' G hG bad c N (fun r' => by simpa only [cnt_eq] using h r') r

open Classical in
theorem card_false {V : Type} [Fintype V] (S A : V → Prop) (c N : ℕ) (h : ∀ x, S x → ¬ A x) :
    cnt (fun x => S x ∧ A x) * c ≤ N * cnt S := by
  have : cnt (fun x => S x ∧ A x) = 0 := by
    unfold cnt; rw [Finset.card_eq_zero]; ext x; simpa using h x
  rw [this]; simp

open Classical in
theorem pend_test (votes : P.Slot → P.Honest → Option P.Msg) (s : P.Slot) (i : P.Honest) (g : P.Msg) (sa : P.Salt) (ψ : P.Known)
    (r : P.Slot → P.Honest → Fin P.E → P.F) : ∀ l : List P.LockInput,
    cnt (fun φ : P.Slot → P.Free => rowsOf H votes φ = r ∧ ∃ k, ¬ Determined H (votes s) s g k ∧
        (s, g, sa, i.1, k, P.val ψ (φ s) (H (s, g)) i.1 k) ∈ l) * Fintype.card P.F ≤
      (l.countP fun q => decide (q.1 = s ∧ q.2.2.2.1 = i.1)) *
        cnt (fun φ : P.Slot → P.Free => rowsOf H votes φ = r)
  | [] => by simp [cnt]
  | (s', g', sa', i', k', y') :: l => by
    rw [List.countP_cons, add_comm (List.countP _ _)]
    refine card_or_le _ _ (fun φ => (s' = s ∧ i' = i.1) ∧ ¬ Determined H (votes s) s g k' ∧ y' = P.val ψ (φ s) (H (s, g)) i.1 k')
      _ _ _ _ ?_ ?_ (pend_test votes s i g sa ψ r l)
    · rintro φ - ⟨k, hk, hm⟩
      rcases List.mem_cons.1 hm with h | h
      · simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, -, -, rfl, rfl, h⟩ := h
        exact Or.inl ⟨⟨rfl, rfl⟩, hk, h.symm⟩
      · exact Or.inr ⟨k, hk, h⟩
    · by_cases h1 : (s' = s ∧ i' = i.1) ∧ ¬ Determined H (votes s) s g k'
      · rw [if_pos (decide_eq_true h1.1), one_mul]
        refine le_trans (Nat.mul_le_mul_right _ (cnt_mono fun φ hφ => ?_)) (val_undet' h1.2 ψ i.1 i.2 r y')
        exact ⟨hφ.1, hφ.2.2.2⟩
      · exact card_false _ _ _ _ fun φ _ h => h1 ⟨h.1, h.2.1⟩

open Classical in
theorem pend_lock (σ : SimState P) {s : P.Slot} {i : P.Honest} (ho : σ.voted s i = none) (g : P.Msg) (lk : P.Honest → Option P.Payload) :
    ∀ l : List P.LockInput, (l.countP fun q => decide (q.1 = s ∧ q.2.2.2.1 = i.1)) + pend (lockSt H e σ s i g lk).voted l ≤
      pend σ.voted l
  | [] => by simp [pend]
  | q :: l => by
    have ih := pend_lock σ ho g lk l
    unfold pend at ih ⊢
    rw [List.countP_cons, List.countP_cons, List.countP_cons]
    by_cases h1 : q.1 = s ∧ q.2.2.2.1 = i.1
    · have a : PendQ σ.voted q := by
        obtain ⟨s', g', sa', i', k'⟩ := q
        obtain ⟨rfl, rfl⟩ := h1
        exact ⟨i.2, ho⟩
      have b : ¬ PendQ (lockSt H e σ s i g lk).voted q := by
        rintro ⟨hi, h⟩
        have : (⟨q.2.2.2.1, hi⟩ : P.Honest) = i := Subtype.ext h1.2
        rw [this, h1.1] at h; simp [lockSt] at h
      simp only [h1, a, b, and_self, decide_true, decide_false, if_true, Bool.false_eq_true, if_false]; omega
    · have a : PendQ (lockSt H e σ s i g lk).voted q → PendQ σ.voted q := by
        rintro ⟨hi, h⟩
        refine ⟨hi, ?_⟩
        by_cases hs : q.1 = s
        · have hj : (⟨q.2.2.2.1, hi⟩ : P.Honest) ≠ i := fun e => h1 ⟨hs, congrArg Subtype.val e⟩
          rw [hs] at h ⊢; simpa [lockSt, Function.update_of_ne hj] using h
        · simpa [lockSt, Function.update_of_ne hs] using h
      by_cases b : PendQ (lockSt H e σ s i g lk).voted q
      · simp only [h1, b, a b, decide_true, decide_false, if_true, Bool.false_eq_true, if_false]; omega
      · simp only [h1, b, decide_false, Bool.false_eq_true, if_false]; omega

def PointHit (c : Coins P) (st : IdealState P) (log : List P.LockInput) (q : Query P) : Prop := ValueHit c st log q ∨ EarlyHit c st log q

theorem ideal_nolock (c : Coins P) (st : IdealState P) (q : Query P) (hq : ∀ s i g p, q ≠ .lock s i g p) :
    idealStep c st q = ((c.step st.2 (q.toSim fun _ => none)).1, (st.1, (c.step st.2 (q.toSim fun _ => none)).2)) := by
  cases q <;> first | rfl | exact absurd rfl (hq _ _ _ _)

open Classical in
theorem hit_fib (t : Alg (Query P) (Answer P) Bool) : ∀ (n : ℕ) (st : IdealState P) (log : List P.LockInput)
    (r : P.Slot → P.Honest → Fin P.E → P.F), RowsInv H st.2 → t.Bound Query.HashCall n →
    cnt (fun φ : P.Slot → P.Free => rowsOf H st.2.votes φ = r ∧
        occurs ⟨φ, H, T, e⟩ (PointHit ⟨φ, H, T, e⟩) t st log) * Fintype.card P.F ≤
      (n + pend st.2.voted log) * cnt (fun φ : P.Slot → P.Free => rowsOf H st.2.votes φ = r) := by
  induction t with
  | ret b => intro n st log r _ _; simp [occurs, cnt]
  | ask q k ih =>
    intro n st log r hI hb
    by_cases hq : ∀ s i g p, q ≠ .lock s i g p
    · by_cases hne : ∃ φ0, rowsOf H st.2.votes φ0 = r
      swap
      · exact card_false _ _ _ _ fun φ h _ => hne ⟨φ, h⟩
      obtain ⟨φ0, h0⟩ := hne
      set X := idealStep ⟨φ0, H, T, e⟩ st q with hX
      have hvt : X.2.2.voted = st.2.voted := by rw [hX, ideal_nolock _ _ _ hq]; exact (sim_congr st.2 hI rfl q hq).2
      have hvs : X.2.2.votes = st.2.votes := by funext s i; simp only [SimState.votes, hvt]
      have hI' : RowsInv H X.2.2 := by unfold RowsInv; rw [hvs, hvt]; exact hI
      have later : ∀ m, (k X.1).Bound Query.HashCall m → cnt (fun φ : P.Slot → P.Free => rowsOf H st.2.votes φ = r ∧
          occurs ⟨φ, H, T, e⟩ (PointHit ⟨φ, H, T, e⟩) (k X.1) X.2 (logAdd q log)) * Fintype.card P.F ≤
          (m + pend st.2.voted (logAdd q log)) * cnt (fun φ : P.Slot → P.Free => rowsOf H st.2.votes φ = r) := by
        intro m hm
        have := ih X.1 m X.2 (logAdd q log) r hI' hm
        rwa [hvs, hvt] at this
      have cov : ∀ φ, rowsOf H st.2.votes φ = r → occurs ⟨φ, H, T, e⟩ (PointHit ⟨φ, H, T, e⟩) (.ask q k) st log →
          ValueHit ⟨φ, H, T, e⟩ st log q ∨ occurs ⟨φ, H, T, e⟩ (PointHit ⟨φ, H, T, e⟩) (k X.1) X.2 (logAdd q log) := by
        intro φ hφ h
        have ex : idealStep ⟨φ, H, T, e⟩ st q = X := by
          rw [hX, ideal_nolock _ _ _ hq, ideal_nolock _ _ _ hq, (sim_congr st.2 hI (hφ.trans h0.symm) q hq).1]
        simp only [occurs, ex] at h
        rcases h with (h | h) | h
        · exact Or.inl h
        · cases q <;> first | exact h.elim | exact absurd rfl (hq _ _ _ _)
        · exact Or.inr h
      cases q with
      | lock s i g p => exact absurd rfl (hq s i g p)
      | lockHash c =>
        obtain ⟨m, rfl, hk⟩ := (Alg.bound_ask.1 hb).1 trivial
        obtain ⟨s, g, sa, i, kk, y⟩ := c
        by_cases hp : PendQ st.2.voted (s, g, sa, i, kk, y)
        · refine (card_or_le _ _ _ _ _ _ _ cov (card_false _ _ _ 0 ?_) (later m (hk _))).trans (le_of_eq ?_)
          · rintro φ - ⟨hi, ψ, u, -, h2, -⟩
            obtain ⟨hi', h3⟩ := hp
            rw [h2] at h3; cases h3
          · simp only [pend, logAdd, List.countP_cons, hp, decide_true, if_true]; ring
        · refine (card_or_le _ _ _ _ _ 1 _ cov ?_ (later m (hk _))).trans (le_of_eq ?_)
          · by_cases hh : ∃ ψ, st.2.ψ s = some ψ ∧ i ∉ P.Corrupt ∧ ¬ Determined H (st.2.votes s) s g kk
            · obtain ⟨ψ, h1, h2, h3⟩ := hh
              rw [one_mul]
              refine le_trans (Nat.mul_le_mul_right _ (cnt_mono fun φ hφ => ?_)) (val_undet' h3 ψ i h2 r y)
              obtain ⟨a, -, ψ', u, b1, -, -, b4, -⟩ := hφ
              rw [h1] at b1; cases b1; exact ⟨a, b4⟩
            · refine card_false _ _ _ _ ?_
              rintro φ - ⟨hi, ψ, u, b1, -, -, -, b5⟩
              exact hh ⟨ψ, b1, hi, b5⟩
          · simp only [pend, logAdd, List.countP_cons, hp, decide_false, Bool.false_eq_true, if_false]; ring
      | saltHash c =>
        obtain ⟨m, rfl, hk⟩ := (Alg.bound_ask.1 hb).1 trivial
        refine (card_or_le _ _ _ _ _ _ _ cov (card_false _ _ _ 0 fun _ _ h => h) (later m (hk _))).trans ?_
        exact Nat.mul_le_mul_right _ (by simp only [logAdd]; omega)
      | _ =>
        refine (card_or_le _ _ _ _ _ _ _ cov (card_false _ _ _ 0 fun _ _ h => h)
          (later n ((Alg.bound_ask.1 hb).2 (fun h => h) _))).trans ?_
        exact Nat.mul_le_mul_right _ (by simp only [logAdd]; omega)
    · push Not at hq
      obtain ⟨s, i, g, p, rfl⟩ := hq
      have hk := (Alg.bound_ask.1 hb).2 (fun h => h)
      by_cases ho : st.2.Accepts s i
      swap
      · simp only [occurs, idealStep, if_neg ho, PointHit, ValueHit, EarlyHit, ho, false_and, or_self, false_or, logAdd]
        exact ih _ n st log r hI (hk _)
      obtain ⟨ψ, hψ⟩ := Option.ne_none_iff_exists'.1 ho.1
      set pv := Function.update (st.1 s) i (some (g, p))
      set σ' := lockSt H e st.2 s i g (leakOf pv g)
      refine split_fib' _ (rowsOf H σ'.votes) (fun r' => Function.update r' s (Function.update (r' s) i 0)) (fun φ => ?_)
        _ _ _ (fun r' => ?_) r
      · rw [lockSt_vs]; funext s' j
        by_cases hs : s' = s
        · subst hs
          by_cases hj : j = i
          · subst hj; funext τ; simp [rowsOf, shownRow, SimState.votes, ho.2]
          · funext τ; simp [rowsOf, shownRow, Function.update_of_ne hj]
        · simp [rowsOf, Function.update_of_ne hs]
      by_cases hne : ∃ φ0, rowsOf H σ'.votes φ0 = r'
      swap
      · exact card_false _ _ _ _ fun φ h _ => hne ⟨φ, h⟩
      obtain ⟨φ0, h0⟩ := hne
      set a0 := ((⟨φ0, H, T, e⟩ : Coins P).step st.2 (.lock s i g (leakOf pv g))).1
      have hvs : σ'.votes s = Function.update (st.2.votes s) i (some g) := by rw [lockSt_vs]; simp
      refine (card_or_le _ _ _ _ _ _ _ (fun φ hφ h => ?_) (pend_test σ'.votes s i g (e (s, i, none)).1 ψ r' log)
        (ih a0 n (Function.update st.1 s pv, σ') log r' (lockSt_inv st.2 hI ho.2 g _) (hk _))).trans
        (Nat.mul_le_mul_right _ ?_)
      · obtain ⟨c1, c2⟩ := lock_congr (T := T) st.2 ho g (leakOf pv g) (hφ.trans h0.symm)
        have ex : idealStep ⟨φ, H, T, e⟩ st (.lock s i g p) = (a0, (Function.update st.1 s pv, σ')) := by
          simp only [idealStep, if_pos ho]
          rw [c2, c1]
        simp only [occurs, ex, logAdd] at h
        rcases h with (h | ⟨-, ψ', h1, kk, h2, h3⟩) | h
        · exact h.elim
        · rw [hψ] at h1; cases h1
          exact Or.inl ⟨kk, by rw [hvs]; exact h2, h3⟩
        · exact Or.inr h
      · have := pend_lock (H := H) (e := e) st.2 ho.2 g (leakOf pv g) log
        simp only [σ'] at this ⊢; omega

theorem bound_hit : BoundHit := by
  classical
  intro P B Q H T e hb
  have hc := hit_fib (H := H) (T := T) (e := e) B Q IdealState.init [] 0 (fun _ _ _ _ _ _ h => by cases h) hb
  have hall : ∀ φ : P.Slot → P.Free, rowsOf H (IdealState.init (P := P)).2.votes φ = 0 := fun φ => by
    funext s i τ; simp [rowsOf, shownRow, SimState.votes, IdealState.init]
  simp only [hall, true_and, cnt, Finset.filter_true, Finset.card_univ, pend, List.countP_nil, add_zero] at hc
  rw [Ex_unif]
  set S := univ.filter fun φ : P.Slot → P.Free => occurs ⟨φ, H, T, e⟩ (PointHit ⟨φ, H, T, e⟩) B IdealState.init []
  have hsum : (∑ φ : P.Slot → P.Free, ind (occurs ⟨φ, H, T, e⟩
      (fun st log q => ValueHit ⟨φ, H, T, e⟩ st log q ∨ EarlyHit ⟨φ, H, T, e⟩ st log q) B IdealState.init [])) = (S.card : ℝ≥0∞) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun φ _ => ?_
    show ind (occurs _ (PointHit _) _ _ _) = _
    simp only [ind]; split_ifs <;> simp
  rw [hsum]
  apply ENNReal.div_le_of_le_mul
  have hc' : (S.card : ℝ≥0∞) * Fintype.card P.F ≤ Q * Fintype.card (P.Slot → P.Free) := by exact_mod_cast hc
  calc (S.card : ℝ≥0∞) = S.card * Fintype.card P.F * (Fintype.card P.F : ℝ≥0∞)⁻¹ := by
        rw [mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), mul_one]
    _ ≤ Q * Fintype.card (P.Slot → P.Free) * (Fintype.card P.F : ℝ≥0∞)⁻¹ := by gcongr
    _ = _ := by ring

end QuorumLock
