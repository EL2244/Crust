import Refine.GlazeLasting.Proof.Coin.Honest.Ideal
/-! # What each cell holds after r rounds on true bits -/
noncomputable section
namespace Refine.GlazeLasting.Coin
open Glaze (F)
open Finset

/-- Entry i of a half is the product of the bits from this place to i. -/
def since (tree : Bool) (r i : ℕ) : ℕ := if tree then i >>> r <<< r else if i ≤ r then 0 else i
def base (n x : ℕ) : ℕ := if x < half n then 0 else half n
def rank (S : ℕ) : ℕ := if S ∈ [0, 1, 2, 4, 8] then 0 else if S ∈ [3, 5, 6, 9, 10, 12] then 1 else 2
theorem tree_facts : ∀ i < 12, ∀ r < 13, if i.testBit r then 1 ≤ i >>> r <<< r ∧ i >>> r <<< r ≤ i ∧ (i >>> r <<< r - 1) >>> r <<< r = i >>> (r + 1) <<< (r + 1) ∧
    i >>> (r + 1) <<< (r + 1) < i >>> r <<< r else i >>> (r + 1) <<< (r + 1) = i >>> r <<< r := by decide +kernel
theorem since_zero : ∀ n < 24, 4 ≤ n → ∀ tree, ∀ r < 13, joinRound n tree ≤ r + 1 → ∀ i < half n, since tree r i = 0 := by decide +kernel

variable (n d : ℕ) (tree : Bool) (far : ℕ) (b : ℕ → Bool) (l h : ℕ)
/-- The leading ones of the upper half. -/
def ups : ℕ := ((List.range (n - half n)).takeWhile fun i => b (half n + i)).length
def cI (I : ℕ) : F := hat 3 (fun x => ((comb d)[x + 8 * h]! : ℕ)) I
def G (r x : ℕ) : F :=
  if x < 23 then ind (∀ j, base n x + since tree r (x - base n x) ≤ j → j ≤ x → b j) else if x < 31 then ind ((x - 23) &&& l = x - 23)
  else if x < 47 then ind ((x - 31) &&& h = x - 31) else if x = 47 then ind (∀ j < half n, b j) * gamma n far (ups n b)
  else ind ((x - 47) &&& l = x - 47) * cI d h (x - 47)
def Ready (r x : ℕ) : Prop := x < n ∨ (∃ S < 8, x = low S ∧ rank S ≤ r) ∨ (∃ S < 2 ^ (d - 3), x = high S ∧ rank S ≤ r) ∨ (x = term 0 ∧ joinRound n tree ≤ r) ∨
  ∃ I, 1 ≤ I ∧ I < 8 ∧ x = term I ∧ 3 ≤ r
def Inv (r : ℕ) (c : ℕ → F) : Prop := ∀ x, Ready n d tree r x → c x = G n d tree far b l h r x
variable {n d tree far b l h} {r : ℕ} {c : ℕ → F}
theorem G_chain {a i} (hx : a + i < 23) (hb : base n (a + i) = a) : G n d tree far b l h r (a + i) = ind (∀ j, a + since tree r i ≤ j → j ≤ a + i → b j) := by
  rw [G, if_pos hx, hb, Nat.add_sub_cancel_left]
theorem G_low {S} (hS : S < 8) : G n d tree far b l h r (low S) = ind (S &&& l = S) := by
  rw [G, low, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
theorem G_high {S} (hS : S < 16) : G n d tree far b l h r (high S) = ind (S &&& h = S) := by
  rw [G, high, if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
theorem G_join : G n d tree far b l h r (term 0) = ind (∀ j < half n, b j) * gamma n far (ups n b) := by simp [G, term]
theorem G_term {I} (hI : 1 ≤ I) : G n d tree far b l h r (term I) = ind (I &&& l = I) * cI d h I := by
  rw [G, term, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left]
theorem G_late {x} (hx : 23 ≤ x) (r r') : G n d tree far b l h r x = G n d tree far b l h r' x := by
  unfold G; rw [if_neg (show ¬ x < 23 by omega), if_neg (show ¬ x < 23 by omega)]

/-- One of the two halves. -/
def Half (n a len : ℕ) : Prop := (a = 0 ∧ len = half n) ∨ (a = half n ∧ len = n - half n)
variable (hn : 4 ≤ n ∧ n ≤ 23) (hd : d = 6 ∨ d = 7) (hr : r < 13) (hl : l < 8) (hh : h < 2 ^ (d - 3)) (I : Inv n d tree far b l h r c)
include hn in
theorem Half.at {a len i} (H : Half n a len) (hi : i < len) : a + i < n ∧ base n (a + i) = a ∧ i < 12 := by
  unfold base; rcases H with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> unfold half at * <;> split <;> omega
include hn I in
theorem entry {a len i} (H : Half n a len) (hi : i < len) : c (a + i) = ind (∀ j, a + since tree r i ≤ j → j ≤ a + i → b j) := by
  have := H.at hn hi
  rw [I _ (.inl this.1), G_chain (by omega) this.2.1]
include hn hr I in
theorem chained_step {a len} (H : Half n a len) : ∀ T ∈ chained tree (r + 1) a len, prod c T = G n d tree far b l h (r + 1) T.target := by
  intro T hT
  obtain ⟨i, hi, hT⟩ := List.mem_flatMap.1 hT
  rw [List.mem_range'_1] at hi
  have at' := H.at hn (show i < len by omega)
  have key (k f) (h1 : 1 ≤ k ∧ k ≤ i ∧ f < k) (e1 : since tree r (k - 1) = f) (e2 : since tree r i = k) (e3 : since tree (r + 1) i = f) :
      prod c (and (a + k - 1) (a + i) (a + i)) = G n d tree far b l h (r + 1) (a + i) := by
    rw [show a + k - 1 = a + (k - 1) by omega, prod_and (entry hn I H (by omega)) (entry hn I H (by omega)), G_chain (by omega) at'.2.1, e1, e2, e3]
    exact ind_congr ⟨fun q j u v => if w : j < a + k then q.1 j u (by omega) else q.2 j (by omega) v,
      fun q => ⟨fun j u v => q j u (by omega), fun j u v => q j (by omega) v⟩⟩
  cases tree
  · simp only [Bool.false_eq_true, if_false] at hT
    split at hT
    · rename_i e
      rw [List.mem_singleton.1 hT]
      exact key i 0 (by omega) (by simp [since, e]) (by simp [since, e]) (by simp [since, e])
    · cases hT
  · simp only [if_true, Nat.add_sub_cancel] at hT
    split at hT
    · rename_i e
      have f := tree_facts i at'.2.2 r hr
      rw [if_pos e] at f
      rw [List.mem_singleton.1 hT]
      exact key _ _ ⟨f.1, f.2.1, f.2.2.2⟩ f.2.2.1 rfl rfl
    · cases hT
include hn hr in
theorem chained_rest {a len i} (H : Half n a len) (hi : i < len) (no : ∀ T ∈ chained tree (r + 1) a len, T.target ≠ a + i) : since tree (r + 1) i = since tree r i := by
  have at' := H.at hn hi
  cases tree
  · have : i ≠ r + 1 := fun e => no _ (List.mem_flatMap.2 ⟨i, List.mem_range'_1.2 (by omega), by simp [e]; rfl⟩) (by rw [e]; rfl)
    simp only [since, Bool.false_eq_true, if_false]; split <;> split <;> omega
  · have f := tree_facts i at'.2.2 r hr
    split at f
    · rename_i e
      exact absurd rfl (no (and (a + i >>> r <<< r - 1) (a + i) (a + i)) (List.mem_flatMap.2 ⟨i, List.mem_range'_1.2 (by omega), by simp [e]⟩))
    · exact f
include hn hr I in
theorem prefix_at (hj : joinRound n tree ≤ r + 1) {a len i} (H : Half n a len) (hi : i < len) : c (a + i) = ind (∀ j ≤ i, b (a + j)) := by
  have : i < half n := by rcases H with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> unfold half at * <;> omega
  rw [entry hn I H hi, since_zero n (by omega) hn.1 tree r hr hj i this]
  exact ind_congr ⟨fun q j hj => q _ (by omega) (by omega), fun q j u v => by have := q (j - a) (by omega); rwa [show a + (j - a) = j by omega] at this⟩
include hn hr I in
theorem join_step (hj : r + 1 = joinRound n tree) : prod c ⟨along (half n - 1) (half n) (upper n far 1), along (half n - 1) (half n) (upper n far 2), term 0⟩ =
    G n d tree far b l h (r + 1) (term 0) := by
  have k := lead (fun i => b (half n + i)) (n - half n)
  have z : gamma n far 0 = 0 := by rw [gamma, if_neg (by unfold half; omega)]; simp
  have u (p) (hp : p ≠ 0) : ∑ i ∈ range (n - half n), (gamma n far (i + 1) ^ p - gamma n far i ^ p) * c (half n + i) = gamma n far (ups n b) ^ p := by
    rw [sum_congr rfl fun i hi => by rw [prefix_at hn hr I hj.ge (.inr ⟨rfl, rfl⟩) (mem_range.1 hi), ← ind_congr (k.2 i (mem_range.1 hi))],
      telescope (fun i => gamma n far i ^ p) k.1, z, zero_pow hp, sub_zero]; rfl
  have lo := prefix_at hn hr I hj.ge (a := 0) (i := half n - 1) (.inl ⟨rfl, rfl⟩) (by unfold half; omega)
  simp only [Nat.zero_add] at lo
  rw [G_join, upper, upper, prod_along lo ((u 1 one_ne_zero).trans (pow_one _)) (u 2 two_ne_zero)]
  congr 1
  exact ind_congr ⟨fun q j hj => q j (by omega), fun q j hj => q j (by unfold half at *; omega)⟩
include hd hh I in
theorem form_sum (h2 : 2 ≤ r) (f : ℕ → F) : ∑ S ∈ range (2 ^ (d - 3)), hat (d - 3) f S * c (high 0 + S) = f h := by
  have lt : 2 ^ (d - 3) ≤ 16 := by rcases hd with rfl | rfl <;> simp
  rw [← unhat (e := d - 3) (by rcases hd with rfl | rfl <;> simp) hh f]
  refine sum_congr rfl fun S hS => ?_
  have hS := mem_range.1 hS
  rw [show high 0 + S = high S from rfl, I _ (.inr (.inr (.inl ⟨S, hS, rfl, by unfold rank; split_ifs <;> omega⟩))), G_high (by omega)]
def triples : List (ℕ × ℕ × ℕ) := [(3, 2, 1), (5, 4, 1), (6, 4, 2), (9, 8, 1), (10, 8, 2), (12, 8, 4), (7, 3, 4), (7, 4, 3), (11, 8, 3), (13, 8, 5), (14, 8, 6), (15, 5, 10)]
theorem joins : ∀ v < 16, ∀ y ∈ triples, (y.2.1 &&& v = y.2.1 ∧ y.2.2 &&& v = y.2.2 ↔ y.1 &&& v = y.1) := by decide +kernel
include hd hl hh I in
theorem points_step : ∀ T ∈ points d (r + 1), prod c T = G n d tree far b l h (r + 1) T.target := by
  have lt : h < 16 := by rcases hd with rfl | rfl <;> simp at hh <;> omega
  have lo {S x y} (m : (S, x, y) ∈ triples) (u : S < 8 ∧ x < 8 ∧ y < 8) (v : rank x ≤ r ∧ rank y ≤ r) : prod c (and (low x) (low y) (low S)) = G n d tree far b l h (r + 1) (low S) := by
    rw [prod_and ((I _ (.inr (.inl ⟨x, u.2.1, rfl, v.1⟩))).trans (G_low u.2.1)) ((I _ (.inr (.inl ⟨y, u.2.2, rfl, v.2⟩))).trans (G_low u.2.2)), G_low u.1]
    exact ind_congr (joins l (by omega) _ m)
  have hi {S x y} (m : (S, x, y) ∈ triples) (u : S < 16 ∧ x < 2 ^ (d - 3) ∧ y < 2 ^ (d - 3) ∧ x < 16 ∧ y < 16) (v : rank x ≤ r ∧ rank y ≤ r) :
      prod c (and (high x) (high y) (high S)) = G n d tree far b l h (r + 1) (high S) := by
    rw [prod_and ((I _ (.inr (.inr (.inl ⟨x, u.2.1, rfl, v.1⟩)))).trans (G_high u.2.2.2.1)) ((I _ (.inr (.inr (.inl ⟨y, u.2.2.1, rfl, v.2⟩)))).trans (G_high u.2.2.2.2)),
      G_high u.1]
    exact ind_congr (joins h lt _ m)
  have both {u w : List (ℕ × ℕ × ℕ)} (hu : ∀ y ∈ u, y ∈ triples ∧ (y.1 < 8 ∧ y.2.1 < 8 ∧ y.2.2 < 8) ∧ rank y.2.1 ≤ r ∧ rank y.2.2 ≤ r)
      (hw : ∀ y ∈ w, y ∈ triples ∧ (y.1 < 16 ∧ y.2.1 < 2 ^ (d - 3) ∧ y.2.2 < 2 ^ (d - 3) ∧ y.2.1 < 16 ∧ y.2.2 < 16) ∧ rank y.2.1 ≤ r ∧ rank y.2.2 ≤ r) :
      ∀ T ∈ u.map (fun y => and (low y.2.1) (low y.2.2) (low y.1)) ++ w.map (fun y => and (high y.2.1) (high y.2.2) (high y.1)),
        prod c T = G n d tree far b l h (r + 1) T.target := fun T hT => by
    rcases List.mem_append.1 hT with m | m <;> obtain ⟨y, hy, rfl⟩ := List.mem_map.1 m
    exacts [lo (hu y hy).1 (hu y hy).2.1 (hu y hy).2.2, hi (hw y hy).1 (hw y hy).2.1 (hw y hy).2.2]
  unfold points
  dsimp only
  split
  · obtain rfl : r = 0 := by omega
    exact both (by decide) (by rcases hd with rfl | rfl <;> decide)
  split
  · obtain rfl : r = 1 := by omega
    exact both (by decide) (by rcases hd with rfl | rfl <;> decide)
  split
  · intro T hT
    obtain ⟨J, hJ, rfl⟩ := List.mem_map.1 hT
    rw [List.mem_range'_1] at hJ
    have x := (I _ (.inr (.inl ⟨J, by omega, rfl, by unfold rank; split_ifs <;> omega⟩))).trans (G_low (by omega))
    rw [G_term hJ.1, form, form, prod_along x ((form_sum hd hh I (by omega) _).trans (pow_one _)) (form_sum hd hh I (by omega) _)]; rfl
  · nofun
theorem point_targets : ∀ d ∈ [6, 7], ∀ r < 2, (∀ S < 8, rank S = r + 1 → low S ∈ (points d (r + 1)).map (·.target)) ∧
    ∀ S < 2 ^ (d - 3), rank S = r + 1 → high S ∈ (points d (r + 1)).map (·.target) := by decide +kernel
include hn hd hr hl hh I in
theorem inv_step : Inv n d tree far b l h (r + 1) ((products n d tree far (r + 1)).foldl (fun c' T => Function.update c' T.target (prod c T)) c) := by
  intro x hx
  rw [fold_at (·.target) (prod c) (G n d tree far b l h (r + 1)) x _ c fun T hT => ?_]
  · split
    · rfl
    rename_i no
    simp only [products, List.mem_append, not_exists, not_and, or_imp, forall_and] at no
    obtain ⟨⟨⟨n1, n2⟩, n3⟩, n4⟩ := no
    have pt (y) (hy : y ∈ (points d (r + 1)).map (·.target)) : y ≠ x := by obtain ⟨T, hT, rfl⟩ := List.mem_map.1 hy; exact n4 T hT
    have rk (S) : rank S ≤ 2 := by unfold rank; split_ifs <;> omega
    have tg := point_targets d (by simpa using hd) r
    rcases hx with u | ⟨S, u, rfl, v⟩ | ⟨S, u, rfl, v⟩ | ⟨rfl, v⟩ | ⟨J, u, u', rfl, v⟩
    · by_cases w : x < half n
      · have := chained_rest hn hr (a := 0) (.inl ⟨rfl, rfl⟩) w (by simpa using n1)
        rw [I _ (.inl u), ← Nat.zero_add x, G_chain (by omega) (by simp [base, w]), G_chain (by omega) (by simp [base, w]), this]
      · obtain ⟨i, rfl⟩ : ∃ i, x = half n + i := ⟨x - half n, by omega⟩
        have := chained_rest hn hr (.inr ⟨rfl, rfl⟩) (show i < n - half n by omega) n2
        rw [I _ (.inl u), G_chain (by omega) (by simp [base]), G_chain (by omega) (by simp [base]), this]
    · have : rank S ≠ r + 1 := fun e => pt _ ((tg (by have := rk S; omega)).1 S u e) rfl
      exact (I _ (.inr (.inl ⟨S, u, rfl, by omega⟩))).trans (G_late (by unfold low; omega) _ _)
    · have : rank S ≠ r + 1 := fun e => pt _ ((tg (by have := rk S; omega)).2 S u e) rfl
      exact (I _ (.inr (.inr (.inl ⟨S, u, rfl, by omega⟩)))).trans (G_late (by unfold high; omega) _ _)
    · have : r + 1 ≠ joinRound n tree := fun e => n3 _ (by rw [if_pos e]; exact .head _) rfl
      exact (I _ (.inr (.inr (.inr (.inl ⟨rfl, by omega⟩))))).trans (G_late (by unfold term; omega) _ _)
    · have : r + 1 ≠ 3 := fun e => n4 _ (by rw [e]; exact List.mem_map.2 ⟨J, List.mem_range'_1.2 (by omega), rfl⟩) rfl
      exact (I _ (.inr (.inr (.inr (.inr ⟨J, u, u', rfl, by omega⟩))))).trans (G_late (by unfold term; omega) _ _)
  · simp only [products, List.mem_append] at hT
    rcases hT with ((u | u) | u) | u
    · exact chained_step hn hr I (.inl ⟨rfl, rfl⟩) T u
    · exact chained_step hn hr I (.inr ⟨rfl, rfl⟩) T u
    · split at u
      · rename_i e; rw [List.mem_singleton.1 u]; exact join_step hn hr I e
      · cases u
    · exact points_step hd hl hh I T u

end Refine.GlazeLasting.Coin
