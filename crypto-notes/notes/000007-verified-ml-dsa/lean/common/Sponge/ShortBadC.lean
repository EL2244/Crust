import Sponge.ShortBadB
/-! The coins of a new answer. -/
namespace MlDsa.Sponge
open Skel Skel.Dist Skel.Prog Classical
open Problems (Y bytesOf unifT)

attribute [local irreducible] front mid wide inner
theorem add_le_add' {a b c d : Rat} (h : a ≤ b) (h' : c ≤ d) : a + c ≤ b + d := by grind
theorem states_length (s : Sim) : s.states.length = 2 * s.pairs.length := by
  unfold Sim.states
  induction s.pairs with
  | nil => rfl
  | cons e l ih => simp only [List.flatMap_cons, List.length_cons, List.length_append, List.length_nil] at ih ⊢; omega
theorem E_le_add {F G : St → Rat} {c : Rat} (h : ∀ u, F u ≤ c + G u) : (unifT St).E F ≤ c + (unifT St).E G := by
  have e : (unifT St).mass = 1 := mass_unif Problems.PF.univ_ne
  have := E_mono (unifT St) h
  rwa [E_add, E_const, e, Rat.one_mul] at this
theorem num_wide {e m k N f w x y z : Rat} (he : 0 ≤ e) (hx : x ≤ e + (2 * k + 1) * (e * e)) (hy : y ≤ f + 2 + w + 2 * N * e) :
    x + ((3 * m + y) * e + (m * (m + 1 + 2 * (k + 1)) + 2 * N * m) * (e * e) + z) ≤
      (3 * (m + 1) + f + w) * e + ((m + 1) * (m + 1 + 1 + 2 * k) + 2 * N * (m + 1)) * (e * e) + z := by
  have h1 := Rat.mul_le_mul_of_nonneg_right hy he
  have h2 := Rat.mul_nonneg he he
  grind
theorem num_block {e m k N f w x y z a b : Rat} (he : 0 ≤ e) (hk : 0 ≤ k) (hN : 0 ≤ N) (hx : x ≤ e + (a * e + b * e))
    (hy : y ≤ f + 1 + w - a - b) :
    x + ((3 * m + y) * e + (m * (m + 1 + 2 * (k + 1)) + 2 * N * m) * (e * e) + z) ≤
      (3 * (m + 1) + f + w) * e + ((m + 1) * (m + 1 + 1 + 2 * k) + 2 * N * (m + 1)) * (e * e) + z := by
  have h1 := Rat.mul_le_mul_of_nonneg_right hy he
  have h2 := Rat.mul_nonneg he he
  have h3 := Rat.mul_nonneg hk h2
  have h4 := Rat.mul_nonneg hN h2
  grind
theorem cast_succ (m : Nat) : ((m + 1 : Nat) : Rat) = m + 1 := Rat.natCast_add ..

theorem E_pot {N m k : Nat} {τ : Tab} (s' : St → Sim) (h : ∀ u, (s' u).pairs.length = k) :
    (unifT St).E (fun u => pot N (s' u) τ m) = (3 * m + (unifT St).E fun u => (s' u).free + (s' u).waits τ) * e32 +
      (m * (m + 1 + 2 * k) + 2 * N * m) * (e32 * e32) + (2 * N - τ.length) * newCost N := by
  have e : (unifT St).mass = 1 := mass_unif Problems.PF.univ_ne
  simp only [pot, h, E_add, E_mul_right, E_const, e, Rat.one_mul, Rat.add_assoc]

variable {L N m : Nat} {s : Sim} {τ : Tab}
/-- An answer with 64 new bytes. -/
theorem coin_wide {p : PQ} (hp : ¬s.makes L p) (hτ : τ.length ≤ 2 * N) (a : St → St) (ha : ∀ u, wide (a u) = wide u) (s' : St → Sim)
    (h1 : ∀ u, (s' u).pairs.length = s.pairs.length + 1) (h2 : ∀ u, (s' u).free ≤ s.free + 2)
    (h3 : ∀ u, (s' u).waits τ ≤ s.waits τ + lsum τ fun e => if mid u = mid e.2 then 1 else 0) :
    (unifT St).E (fun u => (if NewS L s p (a u) then 0 else 1) + pot N (s' u) τ m) ≤ pot N s τ (m + 1) := by
  have x : (unifT St).E (fun u => if NewS L s p (a u) then 0 else 1) ≤ e32 + (2 * s.pairs.length + 1) * (e32 * e32) := by
    have c : (unifT St).E (fun u => if wide u ∈ (p.2 :: s.states).map wide then 1 else 0) ≤ _ :=
      union_le (unifT St) (p.2 :: s.states) _ (fun y u => wide u = wide y) (fun _ => e32 * e32) (fun u h => by obtain ⟨y, hy, k⟩ := List.mem_map.1 h; exact ⟨y, hy, k.symm⟩) fun y _ => wide_e (wide y)
    rw [lsum_const, List.length_cons, states_length, cast_succ, two_cast] at c
    refine Rat.le_trans (E_mono _ fun u => ?_) (Rat.le_trans (le_of_eq' (E_add ..)) (add_le_add' (inner_e (inner zero)) c))
    have z1 := bit_nonneg (inner u = inner zero)
    have z2 := bit_nonneg (wide u ∈ (p.2 :: s.states).map wide)
    split
    · exact Rat.add_nonneg z1 z2
    · rename_i k
      by_cases i : inner u = inner zero
      · rw [if_pos i]; grind
      · rw [if_neg i, if_pos (Classical.not_not.1 fun j => k ⟨by rwa [inner_wide, ha, ← inner_wide], by rw [if_neg hp, ha]; exact j⟩),
          Rat.zero_add]
  have t : (unifT St).E (fun u => lsum τ fun e => if mid u = mid e.2 then 1 else 0) ≤ 2 * N * e32 := by
    rw [E_lsum, ← two_cast]
    exact Rat.le_trans (lsum_le_length _ fun e _ => mid_e (mid e.2)) (Rat.mul_le_mul_of_nonneg_right (cast_le hτ) e32_nonneg)
  have y : (unifT St).E (fun u => (s' u).free + (s' u).waits τ) ≤ s.free + 2 + s.waits τ + 2 * N * e32 :=
    Rat.le_trans (E_le_add (G := fun u => lsum τ fun e => if mid u = mid e.2 then 1 else 0) fun u => by
      have := h2 u; have := h3 u; grind) (Rat.add_le_add_left.2 t)
  rw [E_add, E_pot s' h1, pot, cast_succ, cast_succ]
  exact num_wide e32_nonneg x y

theorem free_cons {x a : St} {l : List (St × List Bytes)} (h : Sim.fronts ⟨(x, a) :: s.pairs, l⟩ = s.fronts) :
    Sim.free ⟨(x, a) :: s.pairs, l⟩ ≤ s.free + 2 := by
  unfold Sim.free
  rw [h]
  show lsum (x :: a :: s.states) _ ≤ _
  rw [lsum_cons, lsum_cons]
  split <;> split <;> grind
theorem waits_other {x a : St} {q : List Bytes} : Sim.waits ⟨(x, a) :: s.pairs, (a, q) :: s.nodes⟩ τ ≤
    s.waits τ + lsum τ fun e => if mid a = mid e.2 then 1 else 0 := by
  unfold Sim.waits
  rw [← lsum_add]
  refine lsum_le fun e _ => ?_
  have z := bit_nonneg (mid a = mid e.2)
  have t := twins_nonneg s e.2
  split
  · split <;> grind
  · rename_i k
    rw [if_neg fun j : e.1 ∈ s.labels => k ((List.sublist_cons_self ..).filterMap _ |>.subset j), Sim.twins, lsum_cons, Rat.add_comm]
    refine Rat.add_le_add_left.2 ?_
    split
    · rename_i j; rw [if_pos j.2.symm]
    · exact z
/-- A node of SHAKE128, from the value v of the oracle at its label k. -/
theorem coin_block {x v : St} {q : List Bytes} {k : XQ} (hp : s.makes L (true, x)) (hq : is128 q = true) (hk : parse q = some k)
    (hl : k ∉ s.labels) (he : (k, v) ∈ τ) (hf : front 168 v ∉ s.fronts) :
    (unifT St).E (fun u => (if NewS L s (true, x) (over (front 168 v) u) then 0 else 1) +
      pot N ⟨(x, over (front 168 v) u) :: s.pairs, (over (front 168 v) u, q) :: s.nodes⟩ τ m) ≤ pot N s τ (m + 1) := by
  have io : ∀ u, inner (over (front 168 v) u) = inner u := inner_over (Nat.le_of_eq (length_front (by decide) v))
  have one : ∀ (P : Prop) [Decidable P] (Q : St → Prop) {_ : ∀ u, Decidable (Q u)} (y : St), (∀ u, Q u → P ∧ inner u = inner y) →
      (unifT St).E (fun u => if Q u then 1 else 0) ≤ (if P then 1 else 0) * e32 := fun P _ Q _ y h => by
    by_cases c : P
    · rw [if_pos c, Rat.one_mul]
      refine Rat.le_trans (E_mono _ fun u => ?_) (inner_e (inner y))
      split
      · rename_i j; rw [if_pos (h u j).2]
      · exact bit_nonneg _
    · rw [if_neg c, Rat.zero_mul]
      exact le_of_eq' ((E_congr _ fun u => if_neg fun j => c (h u j).1).trans (E_zero _))
  have c1 : (unifT St).E (fun u => if over (front 168 v) u ∈ x :: s.states then 1 else 0) ≤ _ :=
    union_le (unifT St) (x :: s.states) _ (fun y u => over (front 168 v) u = y)
    (fun y => (if front 168 y = front 168 v then 1 else 0) * e32) (fun u h => ⟨_, h, rfl⟩)
    fun y _ => one _ _ y fun u j => ⟨by rw [← j, front_over], by rw [← j, io]⟩
  have c2 : (unifT St).E (fun u => if ∃ n ∈ s.nodes, is128 n.2 = false ∧ wide (over (front 168 v) u) = wide n.1 then 1 else 0) ≤ _ :=
    union_le (unifT St) s.nodes _ (fun n u => is128 n.2 = false ∧ wide (over (front 168 v) u) = wide n.1)
    (fun n => (if is128 n.2 = false ∧ mid v = mid n.1 then 1 else 0) * e32) (fun u h => h)
    fun n _ => one _ _ n.1 fun u j => ⟨⟨j.1, by rw [← mid_over v u]; unfold mid; rw [j.2]⟩, by rw [← io, inner_wide, j.2, ← inner_wide]⟩
  rw [lsum_mul_right] at c1 c2
  have X : (unifT St).E (fun u => if NewS L s (true, x) (over (front 168 v) u) then 0 else 1) ≤
      e32 + ((lsum (x :: s.states) fun y => if front 168 y = front 168 v then 1 else 0) * e32 + s.twins v * e32) := by
    refine Rat.le_trans (E_mono _ fun u => ?_) (Rat.le_trans (le_of_eq' ((E_add ..).trans (congrArg _ (E_add ..))))
      (add_le_add' (inner_e (inner zero)) (add_le_add' c1 c2)))
    have z1 := bit_nonneg (inner u = inner zero)
    have z2 := bit_nonneg (over (front 168 v) u ∈ x :: s.states)
    have z3 := bit_nonneg (∃ n ∈ s.nodes, is128 n.2 = false ∧ wide (over (front 168 v) u) = wide n.1)
    split
    · exact Rat.add_nonneg z1 (Rat.add_nonneg z2 z3)
    · rename_i j
      by_cases i : inner u = inner zero
      · rw [if_pos i]; grind
      by_cases i' : over (front 168 v) u ∈ x :: s.states
      · rw [if_pos i']; grind
      · rw [if_neg i, if_neg i', if_pos (Classical.not_not.1 fun w => j ⟨by rwa [io], by
          rw [if_pos hp]; exact ⟨i', fun n hn a b => w ⟨n, hn, a, b⟩⟩⟩), Rat.zero_add, Rat.zero_add]
  have fr : ∀ a : St, front 168 a = front 168 v → Sim.free ⟨(x, a) :: s.pairs, (a, q) :: s.nodes⟩ +
      (lsum (x :: s.states) fun y => if front 168 y = front 168 v then 1 else 0) ≤ s.free + 1 := fun a ha => by
    have e : Sim.fronts ⟨(x, a) :: s.pairs, (a, q) :: s.nodes⟩ = front 168 v :: s.fronts := by
      simp only [Sim.fronts, List.filter_cons, hq, if_true, List.map_cons, ha]
    unfold Sim.free
    rw [e]
    show lsum (x :: a :: s.states) _ + _ ≤ _
    have pt : ∀ y : St, (if front 168 y ∈ front 168 v :: s.fronts then (0 : Rat) else 1) + (if front 168 y = front 168 v then 1 else 0) ≤
        if front 168 y ∈ s.fronts then 0 else 1 := fun y => by
      by_cases c : front 168 y = front 168 v
      · rw [if_pos c, c, if_pos List.mem_cons_self, if_neg hf, Rat.zero_add]
      · rw [if_neg c, Rat.add_zero]
        simp only [List.mem_cons, c, false_or]; exact Rat.le_refl
    have r := lsum_le (u := s.states) fun y _ => pt y
    have r' := pt x
    have r'' : (if front 168 x ∈ s.fronts then (0 : Rat) else 1) ≤ 1 := by split <;> decide
    rw [lsum_add] at r
    rw [lsum_cons, lsum_cons, lsum_cons, ha, if_pos List.mem_cons_self]
    grind
  have wa : ∀ a : St, Sim.waits ⟨(x, a) :: s.pairs, (a, q) :: s.nodes⟩ τ + s.twins v ≤ s.waits τ := fun a => by
    have e1 : Sim.labels ⟨(x, a) :: s.pairs, (a, q) :: s.nodes⟩ = k :: s.labels := by simp only [Sim.labels, List.filterMap_cons, hk]
    have e2 : ∀ w, Sim.twins ⟨(x, a) :: s.pairs, (a, q) :: s.nodes⟩ w = s.twins w := fun w => by
      rw [Sim.twins, lsum_cons, if_neg fun j => Bool.noConfusion (hq.symm.trans j.1), Rat.zero_add]; rfl
    unfold Sim.waits
    simp only [e1, e2]
    refine lsum_drop he (fun y _ => ?_) (by rw [if_pos List.mem_cons_self, if_neg hl, Rat.zero_add])
    split
    · split
      · exact Rat.le_refl
      · exact twins_nonneg s _
    · rename_i j; rw [if_neg fun w => j (List.mem_cons_of_mem _ w)]
  have y := E_le_add (G := fun _ => 0) (c := s.free + 1 + s.waits τ - (lsum (x :: s.states) fun y => if front 168 y = front 168 v then 1 else 0) -
      s.twins v) (F := fun u => Sim.free ⟨(x, over (front 168 v) u) :: s.pairs, (over (front 168 v) u, q) :: s.nodes⟩ +
      Sim.waits ⟨(x, over (front 168 v) u) :: s.pairs, (over (front 168 v) u, q) :: s.nodes⟩ τ) fun u => by
    have := fr _ (front_over v u); have := wa (over (front 168 v) u); grind
  rw [E_zero, Rat.add_zero] at y
  rw [E_add, E_pot (k := s.pairs.length + 1) _ fun _ => rfl, pot, cast_succ, cast_succ]
  exact num_block e32_nonneg Rat.natCast_nonneg Rat.natCast_nonneg X y
end MlDsa.Sponge
