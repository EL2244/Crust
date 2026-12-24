import Quantum.Proof.WalkChain
import Quantum.Proof.WalkCollide
import MoulinUnaided.Whole.Coins.Counts
open Compressed
noncomputable section
set_option linter.unusedSectionVars false
open Classical Finset
namespace Common.Walk
open Common.Walk.LinkRun
variable {C V B T : Type} [Fintype C] [Fintype V] [Nonempty V] [Fintype B] {c d n : ℕ}

namespace ApartRun
variable {f : C → V → T} {γ : ℝ} {p p' : C → C → Prop} {D D' E Rc : DB C V} {j : C} {u : V}
def Pair (f : C → V → T) (p : C → C → Prop) (D : DB C V) : Prop :=
  ∃ a ∈ entries D, ∃ b ∈ entries D, a.1 ≠ b.1 ∧ f a.1 a.2 = f b.1 b.2 ∧ p a.1 b.1
omit [Nonempty V] in
theorem Pair.mono (h : Pair f p D) (hD : entries D ⊆ entries D') (hp : ∀ a ∈ entries D, ∀ b ∈ entries D, p a.1 b.1 → p' a.1 b.1) :
    Pair f p' D' :=
  let ⟨a, ha, b, hb, ne, e, k⟩ := h; ⟨a, hD ha, b, hD hb, ne, e, hp a ha b hb k⟩
def near (f : C → V → T) (E : DB C V) (j : C) : Set V := {u | ∃ b ∈ entries E, f j u = f b.1 b.2}
theorem chance_near (hγ : 0 ≤ γ) (hf : ∀ x x' y', x ≠ x' → (chance {y | f x y = f x' y'} : ℝ) ≤ γ) (hE : E j = none) {s : ℕ}
    (hs : E.AtMost s) {S : Set V} (hS : S ⊆ near f E j) : (chance S : ℝ) ≤ s * γ := by
  refine (chance_mono hS).trans ?_
  have : (chance (near f E j) : ℝ) ≤ ∑ b ∈ entries E, (chance {y | f j y = f b.1 b.2} : ℝ) := by
    simp only [chance_eq]
    rw [← sum_div, sum_comm]
    refine div_le_div_of_nonneg_right (sum_le_sum fun u _ => ?_) (Nat.cast_nonneg _)
    split_ifs with h
    · obtain ⟨b, hb, e⟩ := h
      exact le_trans (by simp [e]) (single_le_sum (f := fun b : C × V => if u ∈ {y | f j y = f b.1 b.2} then (1 : ℝ) else 0)
        (fun _ _ => by positivity) hb)
    · positivity
  refine this.trans ((sum_le_card_nsmul _ _ _ fun b hb => hf _ _ _ (ne_of_mem hE hb).symm).trans ?_)
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast LinkRun.card_entries hs) hγ
theorem enters (hE : E j = none) (h0 : ¬ Pair f p E) (hp : ∀ a b, a ≠ j → b ≠ j → p' a b → p a b) (h : Pair f p' (E.put j u)) :
    ∃ b ∈ entries E, f j u = f b.1 b.2 ∧ (p' j b.1 ∨ p' b.1 j) := by
  obtain ⟨a, ha, b, hb, ne, e, k⟩ := h
  rcases (mem_put hE).1 ha with rfl | ha <;> rcases (mem_put hE).1 hb with rfl | hb
  · exact absurd rfl ne
  · exact ⟨b, hb, e, .inl k⟩
  · exact ⟨a, ha, e.symm, .inr k⟩
  · exact absurd ⟨a, ha, b, hb, ne, e, hp _ _ (ne_of_mem hE ha) (ne_of_mem hE hb) k⟩ h0
theorem rate_pair (hγ : 0 ≤ γ) (hf : ∀ x x' y', x ≠ x' → (chance {y | f x y = f x' y'} : ℝ) ≤ γ) (p : C → C → Prop) (Rc : DB C V)
    (s : ℕ) : Rate (ind (Pair f p)) (block (fun _ => True) Rc) s √(s * γ * 2) 0 := by
  rw [block_all]
  refine rate_mono (Pair f p) Rc s _ ?_ fun E j u _ hj h => h.mono (entries_put hj) fun _ _ _ _ => id
  have := bil_count (Cre (Pair f p) Rc s) (s * γ) 2 (by positivity) (fun E j u h => h.2.1) (fun E j => ?_) (fun D => ?_)
  · exact_mod_cast this
  · by_cases hne : ∃ u, Cre (Pair f p) Rc s E j u
    · obtain ⟨u0, hu0⟩ := hne
      refine chance_near hγ hf hu0.2.1 (LinkRun.atMost_of_put hu0.2.2.1) fun u hu => ?_
      obtain ⟨b, hb, e, -⟩ := enters hu.2.1 hu.2.2.2.1 (fun _ _ _ _ => id) hu.2.2.2.2
      exact ⟨b, hb, e⟩
    · have : {u | Cre (Pair f p) Rc s E j u} = (∅ : Set V) := Set.eq_empty_of_forall_notMem fun u hu => hne ⟨u, hu⟩
      rw [this, chance_empty]; positivity
  · by_cases hD : Pair f p D
    · obtain ⟨a, ha, b, hb, ne, e, k⟩ := hD
      refine (card_le_card (t := {a.1, b.1}) fun j hj => ?_).trans ((card_insert_le _ _).trans (by simp))
      obtain ⟨u, -, hcre⟩ := (mem_filter.1 hj).2
      by_contra hx
      simp only [mem_insert, mem_singleton, not_or] at hx
      exact hcre.2.2.2.1 ⟨a, mem_drop ha (Ne.symm hx.1), b, mem_drop hb (Ne.symm hx.2), ne, e, k⟩
    · rw [filter_eq_empty_iff.2 fun j _ => ?_]; · simp
      rintro ⟨u, hu, hcre⟩
      exact hD (LinkRun.put_drop hu ▸ hcre.2.2.2.2)
theorem not_start : ¬ Pair f p (fun _ => none) := fun ⟨_, ha, _⟩ => by cases LinkRun.mem_entries.1 ha
def Both (Rc : DB C V) (a b : C) : Prop := Rc a = none ∧ Rc b = none
def One (Rc : DB C V) (a b : C) : Prop := Rc a = none ∨ Rc b = none
omit [Fintype C] [Fintype V] [Nonempty V] in
theorem put_open {x : C} (h : x ≠ j) : (Rc.put j u) x = Rc x := by simp [DB.put, h]
def gone₂ (f : C → V → T) (Rc : DB C V) (j : C) (E : DB C V) : Set V := {u | ¬ Pair f (Both Rc) E ∧ Pair f (Both Rc) (E.put j u)}
def gone₁ (f : C → V → T) (Rc : DB C V) (j : C) (E : DB C V) : Set V :=
  {u | ¬ Pair f (One Rc) E ∧ Pair f (One Rc) (E.put j u) ∧ ¬ Pair f (One (Rc.put j u)) (E.put j u)}
def kept₁ (f : C → V → T) (Rc : DB C V) (j : C) (E : DB C V) : Set V :=
  {u | ¬ Pair f (One Rc) E ∧ Pair f (One (Rc.put j u)) (E.put j u)}
def new₀ (f : C → V → T) (j : C) (E : DB C V) : Set V := {u | ¬ Pair f (fun _ _ => True) E ∧ Pair f (fun _ _ => True) (E.put j u)}
theorem kept_enters (hE : E j = none) (h : u ∈ kept₁ f Rc j E) : ∃ b ∈ entries E, f j u = f b.1 b.2 ∧ Rc b.1 = none := by
  obtain ⟨b, hb, e, k⟩ := enters hE h.1 (fun a b ha hb k => by rwa [One, put_open ha, put_open hb] at k) h.2
  refine ⟨b, hb, e, ?_⟩
  have : (Rc.put j u) j ≠ none := by simp [DB.put]
  rw [← put_open (Rc := Rc) (u := u) (ne_of_mem hE hb)]
  rcases k with (k | k) | k | k
  exacts [absurd k this, k, k, absurd k this]
theorem kept_sub (hj : Rc j = none) (hE : E j = none) : kept₁ f Rc j E ⊆ gone₂ f Rc j E := fun u h => by
  obtain ⟨b, hb, e, k⟩ := kept_enters hE h
  exact ⟨fun x => h.1 (x.mono Subset.rfl fun _ _ _ _ y => .inl y.1),
    (j, u), (mem_put hE).2 (.inl rfl), b, entries_put hE hb, (ne_of_mem hE hb).symm, e, hj, k⟩
theorem new_sub (hj : Rc j = none) (hE : E j = none) : new₀ f j E ⊆ gone₁ f Rc j E ∪ gone₂ f Rc j E := fun u h => by
  have h1 : ¬ Pair f (One Rc) E := fun x => h.1 (x.mono Subset.rfl fun _ _ _ _ _ => trivial)
  by_cases k : Pair f (One (Rc.put j u)) (E.put j u)
  · exact .inr (kept_sub hj hE ⟨h1, k⟩)
  · obtain ⟨b, hb, e, -⟩ := enters hE h.1 (fun _ _ _ _ => id) h.2
    exact .inl ⟨h1, ⟨(j, u), (mem_put hE).2 (.inl rfl), b, entries_put hE hb, (ne_of_mem hE hb).symm, e, .inl hj⟩, k⟩
theorem weight_union (L L' : DB C V → Set V) (Ψ : St B C V) :
    weight Rc j (fun E => L E ∪ L' E) Ψ ≤ weight Rc j L Ψ + weight Rc j L' Ψ := by
  simp only [weight, ← sum_add_distrib]
  refine sum_le_sum fun b _ => sum_le_sum fun E _ => sum_le_sum fun u _ => ?_
  by_cases h : E j = none <;> by_cases a : u ∈ L E <;> by_cases a' : u ∈ L' E <;> simp [h, a, a']
def price (ε : ℝ) (φ : DB C V → C → St B C V → ℝ) (Rc : DB C V) (j : C) (Ψ : St B C V) : ℝ :=
  ε * (if (fun _ : C => true) j then nrm Ψ else 0) + 2 * √ε * if (fun _ : C => true) j then √(φ Rc j Ψ * nrm Ψ) else 0
theorem price_ge {ε w : ℝ} (hε : 0 ≤ ε) {φ : DB C V → C → St B C V → ℝ} {Ψ : St B C V} (h : w ≤ φ Rc j Ψ) :
    ε * nrm Ψ + 2 * √(ε * w * nrm Ψ) ≤ price ε φ Rc j Ψ := by
  have n0 := nrm_nonneg Ψ
  simp only [price, if_true]
  rw [mul_assoc, Real.sqrt_mul hε, mul_assoc 2]
  gcongr
theorem price_nonneg {ε : ℝ} (hε : 0 ≤ ε) (φ : DB C V → C → St B C V → ℝ) (Rc : DB C V) (j : C) (Ψ : St B C V) :
    0 ≤ price ε φ Rc j Ψ := by
  have n0 := nrm_nonneg Ψ
  simp only [price, if_true]; positivity
variable (hγ : 0 ≤ γ) (hf : ∀ x x' y', x ≠ x' → (chance {y | f x y = f x' y'} : ℝ) ≤ γ)
include hγ hf
theorem plan₂ : Plan (B := B) (fun _ => True) (fun _ => true) (fun _ => False) c n n (fun Rc => Pair f (Both Rc))
    √((c + n : ℕ) * γ * 2) 0 (fun _ _ _ => 0) fun Rc j Ψ => weight Rc j (gone₂ f Rc j) Ψ := by
  refine ⟨⟨by positivity, le_rfl, fun _ _ _ => ⟨le_rfl, weight_nonneg _ _⟩, fun _ _ => weight_zero _⟩, not_start,
    fun _ _ h => h.elim, fun Rc _ => rate_pair hγ hf _ Rc _, fun Rc j Ψ hj _ hA hT _ => ?_⟩
  have := call_three (Pair f (Both Rc)) (fun v => Pair f (Both (Rc.put j v))) Rc j c (fun _ => ∅) (fun _ => ∅) (gone₂ f Rc j)
    0 0 hj le_rfl le_rfl (fun E hE _ _ => ?_) Ψ hA hT
  · simpa using this
  by_cases h : Pair f (Both Rc) E
  · exact .inl ⟨h, fun u => h.mono (entries_put hE) fun _ _ _ _ => id, rfl, Set.eq_empty_of_forall_notMem fun u hu => hu.1 h⟩
  refine .inr ⟨by simp, by simp, by simp, ?_, fun u a => ?_, chance_empty.le, chance_empty.le⟩
  · rintro u ((a | a) | a)
    exacts [a.elim, a.elim, a.2]
  · obtain ⟨b, -, -, k⟩ := enters hE h (fun a b ha hb k => by rwa [Both, put_open ha, put_open hb] at k) a
    have : (Rc.put j u) j ≠ none := by simp [DB.put]
    exact (k.elim (this ·.1) (this ·.2)).elim
theorem plan₁ : Plan (B := B) (fun _ => True) (fun _ => true) (fun _ => False) c n n (fun Rc => Pair f (One Rc))
    √((c + n : ℕ) * γ * 2) 0 (price ((c + n : ℕ) * γ) fun Rc j Ψ => weight Rc j (gone₂ f Rc j) Ψ)
    fun Rc j Ψ => weight Rc j (gone₁ f Rc j) Ψ := by
  refine ⟨⟨by positivity, le_rfl, fun _ _ _ => ⟨price_nonneg (by positivity) _ _ _ _, weight_nonneg _ _⟩, fun _ _ => weight_zero _⟩,
    not_start, fun _ _ h => h.elim, fun Rc _ => rate_pair hγ hf _ Rc _, fun Rc j Ψ hj hR hA hT _ => ?_⟩
  have := call_three (Pair f (One Rc)) (fun v => Pair f (One (Rc.put j v))) Rc j c (fun _ => ∅) (kept₁ f Rc j) (gone₁ f Rc j)
    0 ((c + n : ℕ) * γ) hj le_rfl (by positivity) (fun E hE _ hL => ?_) Ψ hA hT
  · refine this.trans ?_
    rw [Real.sqrt_zero]
    exact add_le_add_left (Real.sqrt_le_sqrt (add_le_add_right
      (price_ge (by positivity) (weight_mono (fun E hE => kept_sub hj hE) Ψ)) _)) _
  by_cases h : Pair f (One Rc) E
  · exact .inl ⟨h, fun u => h.mono (entries_put hE) fun _ _ _ _ => id, Set.eq_empty_of_forall_notMem fun u hu => hu.1 h,
      Set.eq_empty_of_forall_notMem fun u hu => hu.1 h⟩
  refine .inr ⟨by simp, by simp, Set.disjoint_left.2 fun u a b => b.2.2 a.2, ?_, fun u a => .inr ⟨h, a⟩, chance_empty.le,
    chance_near hγ hf hE (atMost_of_loose (LinkRun.atMost_of_put (hR (Classical.arbitrary V)).1) hL (by omega)) fun u hu => ?_⟩
  · rintro u ((a | a) | a)
    exacts [a.elim, (kept_sub hj hE a).2.mono Subset.rfl fun _ _ _ _ y => .inl y.1, a.2.1]
  · obtain ⟨b, hb, e, -⟩ := kept_enters hE hu
    exact ⟨b, hb, e⟩
theorem plan₀ : Plan (B := B) (fun _ => True) (fun _ => true) (Clash f) c n n (fun _ => Pair f fun _ _ => True)
    √((c + n : ℕ) * γ * 2) 0
    (price ((c + n : ℕ) * γ) fun Rc j Ψ => 1 * weight Rc j (gone₁ f Rc j) Ψ + 1 * weight Rc j (gone₂ f Rc j) Ψ) fun _ _ _ => 0 := by
  refine ⟨⟨by positivity, le_rfl, fun _ _ _ => ⟨price_nonneg (by positivity) _ _ _ _, le_rfl⟩, fun _ _ => rfl⟩, not_start,
    fun Rc D ⟨a, ha, b, hb, ne, e⟩ hD => ⟨a, entries_mono hD ha, b, entries_mono hD hb, ne, e, trivial⟩,
    fun Rc _ => rate_pair hγ hf _ Rc _, fun Rc j Ψ hj hR hA hT _ => ?_⟩
  have := call_three (Pair f fun _ _ => True) (fun _ => Pair f fun _ _ => True) Rc j c (fun _ => ∅) (new₀ f j) (fun _ => ∅)
    0 ((c + n : ℕ) * γ) hj le_rfl (by positivity) (fun E hE _ hL => ?_) Ψ hA hT
  · rw [weight_empty, Real.sqrt_zero] at this
    refine this.trans (add_le_add_left (Real.sqrt_le_sqrt (add_le_add_right (price_ge (by positivity) ?_) _)) _)
    rw [one_mul, one_mul]
    exact (weight_mono (fun E hE => new_sub hj hE) Ψ).trans (weight_union _ _ Ψ)
  by_cases h : Pair f (fun _ _ => True) E
  · exact .inl ⟨h, fun u => h.mono (entries_put hE) fun _ _ _ _ => id, Set.eq_empty_of_forall_notMem fun u hu => hu.1 h, rfl⟩
  refine .inr ⟨by simp, by simp, by simp, ?_, fun u a => .inr ⟨h, a⟩, chance_empty.le,
    chance_near hγ hf hE (atMost_of_loose (LinkRun.atMost_of_put (hR (Classical.arbitrary V)).1) hL (by omega)) fun u hu => ?_⟩
  · rintro u ((a | a) | a)
    exacts [a.elim, a.2, a.elim]
  · obtain ⟨b, hb, e, -⟩ := enters hE hu.1 (fun _ _ _ _ => id) hu.2
    exact ⟨b, hb, e⟩
omit hγ hf
theorem total_price (t : Run B C V) (Ψ : St B C V) (hs : t.Sound fun _ => True) (hc : t.Fit (fun _ => true) Ψ c d n n) {ε y : ℝ}
    (hε : 0 ≤ ε) {φ : DB C V → C → St B C V → ℝ} (h0 : ∀ Rc j Ψ, 0 ≤ φ Rc j Ψ) (hy : 0 ≤ y)
    (h : √(t.total φ Ψ fun _ => none) ≤ y * √(nrm Ψ)) :
    √(t.total (price ε φ) Ψ fun _ => none) ≤ √(√(n * ε) ^ 2 + 2 * y * √(n * ε)) * √(nrm Ψ) := by
  obtain ⟨m1, m2⟩ := total_marked t Ψ (fun _ => none) hs hc φ h0
  have N0 := nrm_nonneg Ψ
  have e : t.total (price ε φ) Ψ (fun _ => none) = _ := total_lin ε (2 * √ε) _ _ t Ψ _
  rw [e, ← Real.sqrt_mul (by positivity), Real.sq_sqrt (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  generalize nrm Ψ = N at *
  have k : √(t.total φ Ψ (fun _ => none) * (n * N)) ≤ y * √n * N := by
    rw [Real.sqrt_mul' _ (by positivity), Real.sqrt_mul (by positivity)]
    calc _ ≤ y * √N * (√n * √N) := by gcongr
      _ = y * √n * (√N * √N) := by ring
      _ = _ := by rw [Real.mul_self_sqrt N0]
  refine (add_le_add (mul_le_mul_of_nonneg_left m1 hε) (mul_le_mul_of_nonneg_left (m2.trans k) (by positivity))).trans (le_of_eq ?_)
  rw [Real.sqrt_mul (by positivity)]; ring
theorem root_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : √(x + y) ≤ √x + √y :=
  Real.sqrt_le_iff.2 ⟨by positivity, by
    rw [add_sq, Real.sq_sqrt hx, Real.sq_sqrt hy]
    linarith [mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg x)) (Real.sqrt_nonneg y)]⟩
end ApartRun

open Common.Walk.ApartRun
theorem apart_run (t : Run B C V) (ψ : B → ℂ) (f : C → V → T) (γ : ℝ) (hγ : 0 ≤ γ)
    (hf : ∀ x x' y', x ≠ x' → (chance {y | f x y = f x' y'} : ℝ) ≤ γ) (hψ : ∑ b, ‖ψ b‖ ^ 2 ≤ 1)
    (hs : t.Sound fun _ => True) (hc : t.Fit (fun _ => true) (start ψ) c d n n) :
    t.chance ψ (Clash f) ≤ Quantum.apart c d n γ := by
  have w₂ := walk (plan₂ hγ hf) t ψ hs hc
  have w₁ := walk (plan₁ hγ hf) t ψ hs hc
  have w₀ := walk (plan₀ hγ hf) t ψ hs hc
  have eA : 2 * √((c + n : ℕ) * γ * 2) * √(d * c) + n * 0 = 2 * √(2 * d * c * (c + n) * γ) := by
    rw [mul_zero, add_zero, mul_assoc, ← Real.sqrt_mul (by positivity)]
    congr 2; push_cast; ring
  have eb : √(n * ((c + n : ℕ) * γ)) = √(n * (c + n) * γ) := by congr 1; push_cast; ring
  rw [eA, win_false, total_none, zero_add, Real.sqrt_zero, add_zero] at w₂
  rw [eA, win_false, zero_add] at w₁
  rw [eA, total_none, add_zero] at w₀
  have a0 : 0 ≤ 2 * √(2 * d * c * (c + n) * γ) := by positivity
  have b0 := Real.sqrt_nonneg (n * (c + n) * γ)
  have p₁ := total_price t _ hs hc (ε := (c + n : ℕ) * γ) (by positivity) (fun _ _ _ => weight_nonneg _ _) a0 w₂
  have y₁ := total_nonneg (φ := fun Rc j Ψ => weight Rc j (gone₁ f Rc j) Ψ) (fun _ _ _ => weight_nonneg _ _) t (start ψ) fun _ => none
  have y₂ := total_nonneg (φ := fun Rc j Ψ => weight Rc j (gone₂ f Rc j) Ψ) (fun _ _ _ => weight_nonneg _ _) t (start ψ) fun _ => none
  have hM : (0 : ℝ) < Fintype.card (C → V) := by exact_mod_cast Fintype.card_pos
  have hN : nrm (start ψ : St B C V) ≤ Fintype.card (C → V) := by
    simp only [nrm, start, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
    exact mul_le_of_le_one_right hM.le hψ
  have N0 := nrm_nonneg (start ψ : St B C V)
  have s0 := Real.sqrt_nonneg (nrm (start ψ : St B C V))
  rw [eb] at p₁
  have p₀ := total_price t _ hs hc (ε := (c + n : ℕ) * γ) (y := 3 * (2 * √(2 * d * c * (c + n) * γ)) + √(n * (c + n) * γ))
    (by positivity) (φ := fun Rc j Ψ => 1 * weight Rc j (gone₁ f Rc j) Ψ + 1 * weight Rc j (gone₂ f Rc j) Ψ)
    (fun _ _ _ => add_nonneg (mul_nonneg zero_le_one (weight_nonneg _ _)) (mul_nonneg zero_le_one (weight_nonneg _ _)))
    (by positivity) (by
      rw [total_lin, one_mul, one_mul]
      generalize 2 * √(2 * d * c * (c + n) * γ) = a at *
      generalize √(n * (c + n) * γ) = b at *
      have r : √(b ^ 2 + 2 * a * b) ≤ a + b := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq_nonneg a]⟩
      have r' := mul_le_mul_of_nonneg_right r s0
      exact (root_add y₁ y₂).trans (by linarith))
  rw [eb] at p₀
  unfold Run.chance Quantum.apart
  dsimp only
  generalize 2 * √(2 * d * c * (c + n) * γ) = a at *
  generalize √(n * (c + n) * γ) = b at *
  rw [show b ^ 2 + 2 * (3 * a + b) * b = 3 * b ^ 2 + 6 * a * b by ring] at p₀
  have w := (Real.sqrt_le_iff.1 (w₀.trans (add_le_add_right p₀ _))).2
  rw [← add_mul, mul_pow, Real.sq_sqrt N0] at w
  rw [div_le_iff₀ hM]
  exact w.trans (mul_le_mul_of_nonneg_left hN (sq_nonneg _))
end Common.Walk
