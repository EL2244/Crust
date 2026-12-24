import Nunatak.Engine.Proof.Facts.Claims
import Nunatak.Engine.Proof.Adder.Relations
/-! # The tables of a proof, lane by lane -/
noncomputable section
namespace Nunatak.Engine.Facts
open Classical Finset Function Common Nunatak Nunatak.Protocol Nunatak.Engine
open Nunatak.Adder (Bit Local bit)

/-! ## Lists -/

theorem filter_mod16 (m x : ℕ) (hx : x < 16) :
    (List.range (16 * m)).filter (fun c => decide (c % 16 = x)) = (List.range m).map (fun i => 16 * i + x) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 16 * (m + 1) = 16 * m + 16 by ring, List.range_add, List.filter_append, ih, List.filter_map,
      List.range_succ (n := m), List.map_append]
    congr 1
    have : (List.range 16).filter ((fun c => decide (c % 16 = x)) ∘ (16 * m + ·)) = [x] := by
      rw [List.filter_congr (q := fun y => decide (y = x)) (fun y hy => by
        simp only [List.mem_range] at hy
        simp [Nat.add_mod, Nat.mod_eq_of_lt hy])]
      rw [List.filter_eq, List.count_eq_one_of_mem List.nodup_range (List.mem_range.2 hx)]
      rfl
    rw [this]; simp

theorem flatMap_const_range {α β : Type} (l : List α) (b : List β) :
    l.flatMap (fun _ => b) = (List.replicate l.length b).flatten := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih, List.replicate_succ]

theorem forall₂_flatMap_iff {α β γ : Type} {R : α → β → Prop} (l : List γ) (f : γ → List α) (g : γ → List β)
    (hl : ∀ a ∈ l, (f a).length = (g a).length) :
    List.Forall₂ R (l.flatMap f) (l.flatMap g) ↔ ∀ a ∈ l, List.Forall₂ R (f a) (g a) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.mem_cons, forall_eq_or_imp]
    rw [Engine.Adder.forall₂_append_iff (hl a (by simp)), ih (fun b hb => hl b (by simp [hb]))]

theorem getD_flatMap_slot (rs : List (List Bit × Bit)) (pr : List ℕ) (hpr : rs.map (·.1.length) = pr) :
    ∀ j t, j < pr.length → t < pr.getD j 0 →
      (rs.flatMap (·.1)).getD (Check.slot pr j t) 0 = (rs.getD j ([], 0)).1.getD t 0 := by
  induction rs generalizing pr with
  | nil => intro j t hj; subst hpr; simp at hj
  | cons r rs ih =>
    subst hpr
    intro j t hj ht
    cases j with
    | zero =>
      simp only [List.map_cons, List.getD_cons_zero] at ht
      simp only [Check.slot, List.take_zero, List.sum_nil, zero_add, List.flatMap_cons, List.getD_cons_zero]
      rw [List.getD_append _ _ _ _ ht]
    | succ j =>
      simp only [List.map_cons, List.getD_cons_succ, List.length_cons] at ht hj
      simp only [Check.slot, List.map_cons, List.take_succ_cons, List.sum_cons, List.flatMap_cons, List.getD_cons_succ]
      rw [List.getD_append_right _ _ _ _ (by omega), show r.1.length + ((List.map (·.1.length) rs).take j).sum + t - r.1.length
        = Check.slot (rs.map (·.1.length)) j t by simp [Check.slot]; omega]
      exact ih _ rfl j t (by omega) ht

theorem slot_lt (pr : List ℕ) (j t : ℕ) (hj : j < pr.length) (ht : t < pr.getD j 0) : Check.slot pr j t < pr.sum := by
  have h1 := List.sum_take_add_sum_drop pr j
  rw [List.drop_eq_getElem_cons hj, List.sum_cons] at h1
  rw [List.getD_eq_getElem _ _ hj] at ht
  simp only [Check.slot]
  omega

theorem sum_zipWith_eq (a b : List Bit) (n : ℕ) (ha : a.length = n) (hb : b.length = n) :
    (List.zipWith (· * ·) a b).sum = ∑ t ∈ range n, a.getD t 0 * b.getD t 0 := by
  induction a generalizing b n with
  | nil => subst ha; simp
  | cons x a ih =>
    cases b with
    | nil => subst ha; simp at hb
    | cons y b =>
      subst ha
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hb
      rw [List.zipWith_cons_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ', ih b _ rfl hb]
      simp [add_comm]

theorem div_mod_lane (x ns s : ℕ) (hs : s < ns) : (x * ns + s) / ns = x ∧ (x * ns + s) % ns = s := by
  have hns : 0 < ns := by omega
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hns, Nat.div_eq_of_lt hs, zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]

/-- The relations of two lists of relations of one shape `pr` hold one by one exactly when each relation's sum of products
and linear parts is zero, read by slot. -/
theorem forall₂_holds_iff (r₁ r₂ : List (List Bit × Bit)) (pr : List ℕ) (h₁ : r₁.map (·.1.length) = pr)
    (h₂ : r₂.map (·.1.length) = pr) :
    List.Forall₂ Engine.Adder.Holds r₁ r₂ ↔ ∀ j < pr.length,
      (∑ t ∈ range (pr.getD j 0), (r₁.flatMap (·.1)).getD (Check.slot pr j t) 0 * (r₂.flatMap (·.1)).getD (Check.slot pr j t) 0)
        + (r₁.map (·.2)).getD j 0 + (r₂.map (·.2)).getD j 0 = 0 := by
  have hl₁ : r₁.length = pr.length := by rw [← h₁, List.length_map]
  have hl₂ : r₂.length = pr.length := by rw [← h₂, List.length_map]
  have len₁ : ∀ j (hj : j < r₁.length), (r₁.get ⟨j, hj⟩).1.length = pr.getD j 0 := by
    intro j hj; subst h₁; simp [List.getD_eq_getElem?_getD, hj]
  have len₂ : ∀ j (hj : j < r₂.length), (r₂.get ⟨j, hj⟩).1.length = pr.getD j 0 := by
    intro j hj; subst h₂; simp [List.getD_eq_getElem?_getD, hj]
  have key : ∀ j (hj₁ : j < r₁.length) (hj₂ : j < r₂.length),
      (∑ t ∈ range (pr.getD j 0), (r₁.flatMap (·.1)).getD (Check.slot pr j t) 0 * (r₂.flatMap (·.1)).getD (Check.slot pr j t) 0)
        + (r₁.map (·.2)).getD j 0 + (r₂.map (·.2)).getD j 0 =
      (List.zipWith (· * ·) (r₁.get ⟨j, hj₁⟩).1 (r₂.get ⟨j, hj₂⟩).1).sum + (r₁.get ⟨j, hj₁⟩).2 + (r₂.get ⟨j, hj₂⟩).2 := by
    intro j hj₁ hj₂
    have hj : j < pr.length := by omega
    rw [sum_zipWith_eq _ _ _ (len₁ j hj₁) (len₂ j hj₂)]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun t ht => ?_
        simp only [Finset.mem_range] at ht
        rw [getD_flatMap_slot r₁ pr h₁ j t hj ht, getD_flatMap_slot r₂ pr h₂ j t hj ht]
        simp [List.getD_eq_getElem?_getD, hj₁, hj₂]
      · simp [List.getD_eq_getElem?_getD, hj₁]
    · simp [List.getD_eq_getElem?_getD, hj₂]
  rw [List.forall₂_iff_get]
  constructor
  · rintro ⟨_, H⟩ j hj
    rw [key j (by omega) (by omega)]
    exact (H j (by omega) (by omega)).2
  · intro H
    refine ⟨by omega, fun j hj₁ hj₂ => ⟨by rw [len₁, len₂], ?_⟩⟩
    rw [← key j hj₁ hj₂]
    exact H j (by omega)

theorem tablesOf_eqs (L : ℕ → List (List Bit × Bit)) (pr : List ℕ) (h : (L 0).map (·.1.length) = pr) :
    (tablesOf L).1 = pr ∧ (∀ p, (tablesOf L).2.1 p = ((L (p / pr.sum)).flatMap (·.1)).getD (p % pr.sum) 0) ∧
      ∀ p, (tablesOf L).2.2 p = ((L (p / pr.length)).map (·.2)).getD (p % pr.length) 0 := by
  subst h; exact ⟨rfl, fun _ => rfl, fun _ => rfl⟩

/-- Lane-major tables of two lists of relations of one shape in every lane: the relations hold exactly when they hold in
each lane. -/
theorem holdsOn_tablesOf (L₁ L₂ : ℕ → List (List Bit × Bit)) (pr : List ℕ)
    (h₁ : ∀ x < 16, (L₁ x).map (·.1.length) = pr) (h₂ : ∀ x < 16, (L₂ x).map (·.1.length) = pr) :
    HoldsOn (tablesOf L₁) (tablesOf L₂) ↔ ∀ x < 16, List.Forall₂ Engine.Adder.Holds (L₁ x) (L₂ x) := by
  obtain ⟨hpr, eu₁, el₁⟩ := tablesOf_eqs L₁ pr (h₁ 0 (by norm_num))
  obtain ⟨-, eu₂, el₂⟩ := tablesOf_eqs L₂ pr (h₂ 0 (by norm_num))
  unfold HoldsOn Check.Holds
  rw [hpr]
  simp only [eu₁, eu₂, el₁, el₂]
  refine forall_congr' fun x => imp_congr_right fun hx => ?_
  rw [forall₂_holds_iff _ _ pr (h₁ x hx) (h₂ x hx)]
  refine forall_congr' fun j => imp_congr_right fun hj => ?_
  obtain ⟨hd, hm⟩ := div_mod_lane x pr.length j hj
  rw [hd, hm]
  refine Iff.of_eq (congrArg (· = (0 : Bit)) (congrArg (· + _) (congrArg (· + _)
    (Finset.sum_congr rfl fun t ht => ?_))))
  simp only [Finset.mem_range] at ht
  obtain ⟨hd', hm'⟩ := div_mod_lane x pr.sum _ (slot_lt pr j t hj ht)
  rw [hd', hm']

/-! ## Lanes of a batch -/

theorem lane_eq (nonce commit : ℕ → List (List Bit × Bit)) (f K x : ℕ) (hx : x < 16) :
    lane nonce f commit K x = ((List.range (80 * f)).map (fun i => 16 * i + x)).flatMap nonce ++
      ((List.range (96 * K)).map (fun i => 16 * i + x)).flatMap commit := by
  unfold lane
  rw [show f * Side.coords .nonce = 16 * (80 * f) by simp only [Side.coords]; ring,
    show K * Side.coords .commit = 16 * (96 * K) by simp only [Side.coords]; ring, filter_mod16 _ _ hx, filter_mod16 _ _ hx]

theorem map_len_flatMap {γ : Type} (l : List γ) (g : γ → List (List Bit × Bit)) (sh : List ℕ)
    (hg : ∀ a, (g a).map (·.1.length) = sh) : (l.flatMap g).map (·.1.length) = (List.replicate l.length sh).flatten := by
  rw [List.map_flatMap]
  simp only [hg]
  exact flatMap_const_range l sh

theorem lane_shape (rel : Family) (sh : Side → List ℕ) (hrel : rel.Shaped sh) (f K x : ℕ) (hx : x < 16) :
    (lane (fun c => rel .nonce (split .nonce c).1 (split .nonce c).2) f
      (fun c => rel .commit (split .commit c).1 (split .commit c).2) K x).map (·.1.length) = laneShape f K sh := by
  rw [lane_eq _ _ _ _ _ hx, List.map_append, map_len_flatMap _ _ _ (fun c => hrel _ _ _),
    map_len_flatMap _ _ _ (fun c => hrel _ _ _)]
  simp [laneShape]

theorem range16_iff (m : ℕ) (P : ℕ → Prop) : (∀ x < 16, ∀ i < m, P (16 * i + x)) ↔ ∀ c < 16 * m, P c := by
  constructor
  · intro h c hc
    have := h (c % 16) (Nat.mod_lt _ (by norm_num)) (c / 16) (by omega)
    rwa [Nat.div_add_mod] at this
  · intro h x hx i hi; exact h _ (by omega)

theorem toCap_val (j : ℕ) (hj : j < cap) : (toCap j).val = j := by simp [toCap, Nat.mod_eq_of_lt hj]

theorem split_all (s : Side) (n : ℕ) (P : Fin cap → Fin s.coords → Prop) :
    (∀ c < n * s.coords, P (split s c).1 (split s c).2) ↔ ∀ k : Fin cap, k.val < n → ∀ i, P k i := by
  have hco : 0 < s.coords := by cases s <;> simp [Side.coords]
  constructor
  · intro h k hk i
    have hc : k.val * s.coords + i.val < n * s.coords := by
      have := i.isLt; nlinarith
    have := h _ hc
    have e1 : (split s (k.val * s.coords + i.val)).1 = k := by
      apply Fin.ext
      simp only [split]
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hco, Nat.div_eq_of_lt i.isLt, zero_add, toCap_val _ k.isLt]
    have e2 : (split s (k.val * s.coords + i.val)).2 = i := by
      apply Fin.ext
      simp only [split]
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
    rwa [e1, e2] at this
  · intro h c hc
    apply h
    simp only [split, toCap]
    calc (c / s.coords) % cap ≤ c / s.coords := Nat.mod_le _ _
      _ < n := by rw [Nat.div_lt_iff_lt_mul hco]; exact hc

theorem length_flatMap_eq {α β γ : Type} (l : List γ) (g₁ : γ → List α) (g₂ : γ → List β)
    (h : ∀ a, (g₁ a).length = (g₂ a).length) : (l.flatMap g₁).length = (l.flatMap g₂).length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, List.length_append, h a, ih]

theorem flatMap_congr' {α γ : Type} (l : List γ) (f g : γ → List α) (h : ∀ a ∈ l, f a = g a) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, h a (by simp), ih (fun b hb => h b (by simp [hb]))]

theorem lanes : Lanes := by
  refine ⟨fun rq rel sh hrel => ?_, fun rq rel₁ rel₂ sh h₁ h₂ => ?_, fun t₁ t₂ => ?_, fun rq rel rel' h => ?_⟩
  · exact lane_shape rel sh hrel _ _ 0 (by norm_num)
  · unfold batchTables
    rw [holdsOn_tablesOf _ _ (laneShape rq.plan.fresh rq.plan.attempts.length sh)
      (fun x hx => lane_shape rel₁ sh h₁ _ _ x hx) (fun x hx => lane_shape rel₂ sh h₂ _ _ x hx)]
    have hlen : ∀ (s : Side) (k : Fin cap) (c : Fin s.coords), (rel₁ s k c).length = (rel₂ s k c).length := by
      intro s k c
      have := congrArg List.length ((h₁ s k c).trans (h₂ s k c).symm)
      simpa using this
    have step : ∀ x < 16, (List.Forall₂ Engine.Adder.Holds
        (lane (fun c => rel₁ .nonce (split .nonce c).1 (split .nonce c).2) rq.plan.fresh
          (fun c => rel₁ .commit (split .commit c).1 (split .commit c).2) rq.plan.attempts.length x)
        (lane (fun c => rel₂ .nonce (split .nonce c).1 (split .nonce c).2) rq.plan.fresh
          (fun c => rel₂ .commit (split .commit c).1 (split .commit c).2) rq.plan.attempts.length x) ↔
        (∀ i < 80 * rq.plan.fresh, List.Forall₂ Engine.Adder.Holds
            (rel₁ .nonce (split .nonce (16 * i + x)).1 (split .nonce (16 * i + x)).2)
            (rel₂ .nonce (split .nonce (16 * i + x)).1 (split .nonce (16 * i + x)).2)) ∧
        (∀ i < 96 * rq.plan.attempts.length, List.Forall₂ Engine.Adder.Holds
            (rel₁ .commit (split .commit (16 * i + x)).1 (split .commit (16 * i + x)).2)
            (rel₂ .commit (split .commit (16 * i + x)).1 (split .commit (16 * i + x)).2))) := by
      intro x hx
      rw [lane_eq _ _ _ _ _ hx, lane_eq _ _ _ _ _ hx]
      have hA : (((List.range (80 * rq.plan.fresh)).map (fun i => 16 * i + x)).flatMap
            fun c => rel₁ .nonce (split .nonce c).1 (split .nonce c).2).length =
          (((List.range (80 * rq.plan.fresh)).map (fun i => 16 * i + x)).flatMap
            fun c => rel₂ .nonce (split .nonce c).1 (split .nonce c).2).length := by
        exact length_flatMap_eq _ _ _ (fun c => hlen _ _ _)
      rw [Engine.Adder.forall₂_append_iff hA, forall₂_flatMap_iff _ _ _ (fun a _ => hlen _ _ _),
        forall₂_flatMap_iff _ _ _ (fun a _ => hlen _ _ _)]
      simp only [List.forall_mem_map, List.mem_range]
    rw [forall_congr' fun x => forall_congr' fun hx => step x hx]
    have e : (∀ x < 16, (∀ i < 80 * rq.plan.fresh, List.Forall₂ Engine.Adder.Holds
            (rel₁ .nonce (split .nonce (16 * i + x)).1 (split .nonce (16 * i + x)).2)
            (rel₂ .nonce (split .nonce (16 * i + x)).1 (split .nonce (16 * i + x)).2)) ∧
        (∀ i < 96 * rq.plan.attempts.length, List.Forall₂ Engine.Adder.Holds
            (rel₁ .commit (split .commit (16 * i + x)).1 (split .commit (16 * i + x)).2)
            (rel₂ .commit (split .commit (16 * i + x)).1 (split .commit (16 * i + x)).2))) ↔
        (∀ x < 16, ∀ i < 80 * rq.plan.fresh, List.Forall₂ Engine.Adder.Holds
            (rel₁ .nonce (split .nonce (16 * i + x)).1 (split .nonce (16 * i + x)).2)
            (rel₂ .nonce (split .nonce (16 * i + x)).1 (split .nonce (16 * i + x)).2)) ∧
        (∀ x < 16, ∀ i < 96 * rq.plan.attempts.length, List.Forall₂ Engine.Adder.Holds
            (rel₁ .commit (split .commit (16 * i + x)).1 (split .commit (16 * i + x)).2)
            (rel₂ .commit (split .commit (16 * i + x)).1 (split .commit (16 * i + x)).2)) :=
      ⟨fun h => ⟨fun x hx => (h x hx).1, fun x hx => (h x hx).2⟩, fun h x hx => ⟨h.1 x hx, h.2 x hx⟩⟩
    rw [e, range16_iff (P := fun c => List.Forall₂ Engine.Adder.Holds
        (rel₁ .nonce (split .nonce c).1 (split .nonce c).2) (rel₂ .nonce (split .nonce c).1 (split .nonce c).2)),
      range16_iff (P := fun c => List.Forall₂ Engine.Adder.Holds
        (rel₁ .commit (split .commit c).1 (split .commit c).2) (rel₂ .commit (split .commit c).1 (split .commit c).2)),
      show 16 * (80 * rq.plan.fresh) = rq.plan.fresh * Side.coords .nonce by simp only [Side.coords]; ring,
      show 16 * (96 * rq.plan.attempts.length) = rq.plan.attempts.length * Side.coords .commit by
        simp only [Side.coords]; ring,
      split_all .nonce _ (fun k i => List.Forall₂ Engine.Adder.Holds (rel₁ .nonce k i) (rel₂ .nonce k i)),
      split_all .commit _ (fun k i => List.Forall₂ Engine.Adder.Holds (rel₁ .commit k i) (rel₂ .commit k i))]
    constructor
    · rintro ⟨hn, hc⟩ s k hk c
      cases s
      · exact hn k hk c
      · exact hc k hk c
    · intro h
      exact ⟨fun k hk c => h .nonce k hk c, fun k hk c => h .commit k hk c⟩
  · simp only [FalseRel, HoldsOn, Check.Holds, Check.slot, not_forall, exists_prop, add_assoc]
  · unfold batchTables
    congr 1
    funext x
    unfold lane
    congr 1
    · refine flatMap_congr' _ _ _ fun c hc => ?_
      simp only [List.mem_filter, List.mem_range] at hc
      have hk : (split .nonce c).1.val < rq.plan.items .nonce := by
        simp only [split, toCap, Plan.items]
        calc (c / Side.coords .nonce) % cap ≤ c / Side.coords .nonce := Nat.mod_le _ _
          _ < rq.plan.fresh := by rw [Nat.div_lt_iff_lt_mul (by simp [Side.coords])]; exact hc.1
      show rel .nonce (split .nonce c).1 (split .nonce c).2 = rel' .nonce (split .nonce c).1 (split .nonce c).2
      rw [h .nonce _ hk]
    · refine flatMap_congr' _ _ _ fun c hc => ?_
      simp only [List.mem_filter, List.mem_range] at hc
      have hk : (split .commit c).1.val < rq.plan.items .commit := by
        simp only [split, toCap, Plan.items]
        calc (c / Side.coords .commit) % cap ≤ c / Side.coords .commit := Nat.mod_le _ _
          _ < rq.plan.attempts.length := by rw [Nat.div_lt_iff_lt_mul (by simp [Side.coords])]; exact hc.1
      show rel .commit (split .commit c).1 (split .commit c).2 = rel' .commit (split .commit c).1 (split .commit c).2
      rw [h .commit _ hk]
end Nunatak.Engine.Facts
