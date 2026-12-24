import Mathlib
/-! Probabilities by counting, and the search for a marked answer of a random function by classical queries. -/
open Finset
namespace Counting

/-- the probability of P for a uniform element of a finite type -/
noncomputable def prob {Ω : Type} (P : Ω → Prop) : ℝ := Nat.card {w // P w} / Nat.card Ω

theorem prob_mono {Ω : Type} [Finite Ω] {P Q : Ω → Prop} (h : ∀ w, P w → Q w) : prob P ≤ prob Q := by
  unfold prob; gcongr
  exact Nat.card_le_card_of_injective (fun a => ⟨a.1, h _ a.2⟩) fun a b e => Subtype.ext (Subtype.mk.inj e)

theorem prob_union {Ω α : Type} [Finite Ω] (S : Finset α) (P : α → Ω → Prop) :
    prob (fun w => ∃ a ∈ S, P a w) ≤ ∑ a ∈ S, prob (P a) := by
  classical
  have := Fintype.ofFinite Ω
  simp only [prob, ← sum_div, Nat.card_eq_fintype_card, Fintype.card_subtype]
  gcongr
  rw [show (univ.filter fun w => ∃ a ∈ S, P a w) = S.biUnion fun a => univ.filter (P a) by ext; simp]
  exact_mod_cast card_biUnion_le

theorem prob_or {Ω : Type} [Finite Ω] (P Q : Ω → Prop) : prob (fun w => P w ∨ Q w) ≤ prob P + prob Q := by
  simpa [add_comm] using prob_union (univ : Finset Bool) fun b w => if b then Q w else P w

theorem prob_snd {A B : Type} [Finite A] [Finite B] {P : A × B → Prop} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ a, prob (fun b => P (a, b)) ≤ c) : prob P ≤ c := by
  have := Fintype.ofFinite A
  rw [prob, Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype fun a b => P (a, b)), Nat.card_sigma, Nat.card_prod]
  push_cast
  rcases isEmpty_or_nonempty A with _ | _
  · simpa using hc
  rw [mul_comm, ← div_div, sum_div, div_le_iff₀ (by exact_mod_cast Nat.card_pos)]
  exact (sum_le_sum fun a _ => h a).trans (by simp [mul_comm])

theorem le_prob_snd {A B : Type} [Finite A] [Nonempty A] [Finite B] {P : A × B → Prop} {c : ℝ}
    (h : ∀ a, c ≤ prob (fun b => P (a, b))) : c ≤ prob P := by
  have := Fintype.ofFinite A
  rw [prob, Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype fun a b => P (a, b)), Nat.card_sigma, Nat.card_prod]
  push_cast
  rw [mul_comm, ← div_div, sum_div, le_div_iff₀ (by exact_mod_cast Nat.card_pos)]
  exact le_trans (by simp [mul_comm]) (sum_le_sum fun a _ => h a)

theorem prob_fst {A B : Type} [Finite A] [Finite B] {P : A × B → Prop} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ b, prob (fun a => P (a, b)) ≤ c) : prob P ≤ c := by
  have := prob_snd (P := fun w : B × A => P w.swap) hc h
  rwa [prob, Nat.card_congr ((Equiv.prodComm B A).subtypeEquiv (p := fun w => P w.swap) (q := P) fun _ => Iff.rfl),
    Nat.card_congr (Equiv.prodComm B A)] at this

/-- a uniform matrix sends a fixed vector to a fixed target with probability at most |range|^(-μ) -/
theorem prob_rows {G S : Type} [AddCommGroup G] [CommRing S] [Module S G] [Finite G] (f : G →ₗ[S] S) (μ : ℕ)
    (t : Fin μ → S) {c : ℕ} (hc0 : 0 < c) (hc : c ≤ Nat.card (LinearMap.range f)) :
    prob (fun M : Fin μ → G => ∀ i, f (M i) = t i) ≤ 1 / (c : ℝ) ^ μ := by
  have row : ∀ y, (Nat.card {g // f g = y} : ℝ) / Nat.card G ≤ 1 / c := by
    intro y
    have h1 : Nat.card {g // f g = y} ≤ Nat.card f.ker := by
      rcases isEmpty_or_nonempty {g // f g = y} with h | ⟨⟨g0, h0⟩⟩
      · simp
      · exact Nat.card_le_card_of_injective (fun a => ⟨a.1 - g0, by simp [a.2, h0]⟩)
          fun a b e => Subtype.ext (sub_left_injective (congrArg Subtype.val e))
    have h2 : Nat.card G = Nat.card f.range * Nat.card f.ker := by
      rw [Submodule.card_eq_card_quotient_mul_card f.ker, Nat.card_congr f.quotKerEquivRange.toEquiv, mul_comm]
    rw [div_le_div_iff₀ (by exact_mod_cast Nat.card_pos) (by exact_mod_cast hc0), one_mul, h2, mul_comm]
    exact_mod_cast Nat.mul_le_mul hc h1
  rw [prob, Nat.card_congr (Equiv.subtypePiEquivPi (p := fun i g => f g = t i)), Nat.card_pi, Nat.card_pi]
  push_cast
  rw [← prod_div_distrib, ← one_div_pow]
  exact (prod_le_prod₀ (fun _ _ => by positivity) fun i _ => row (t i)).trans (by simp)

/-- a deterministic algorithm that makes at most n queries -/
inductive Alg (X Y O : Type) : ℕ → Type
  | out {n} : O → Alg X Y O n
  | ask {n} : X → (Y → Alg X Y O n) → Alg X Y O (n + 1)

variable {X Y O : Type}
/-- its output with the oracle H -/
def Alg.run (H : X → Y) : {n : ℕ} → Alg X Y O n → O
  | _, .out o => o
  | _, .ask x k => (k (H x)).run H

variable [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y]

theorem prob_indep (x : X) (y : Y) (E : (X → Y) → Prop) (h : ∀ H y', E (Function.update H x y') ↔ E H) :
    prob (fun H => H x = y ∧ E H) = prob E / Fintype.card Y := by
  have e : {H // E H} ≃ Y × {H : X → Y // H x = y ∧ E H} :=
    { toFun := fun H => (H.1 x, ⟨Function.update H.1 x y, by simp, (h _ _).2 H.2⟩)
      invFun := fun p => ⟨Function.update p.2.1 x p.1, (h _ _).2 p.2.2.2⟩
      left_inv := fun H => by simp
      right_inv := fun ⟨y', H, h1, h2⟩ => by simp [← h1] }
  have : (Fintype.card Y : ℝ) ≠ 0 := by simp
  rw [prob, prob, Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card (α := Y)]; push_cast; field_simp

theorem prob_at (x : X) (y : Y) :
    prob (fun H : X → Y => H x = y) = 1 / Fintype.card Y := by
  have := prob_indep x y (fun _ => True) fun _ _ => Iff.rfl
  simpa [prob, div_self (show (Fintype.card Y : ℝ) ^ Fintype.card X ≠ 0 by positivity)] using this

variable (mark : X → Y → Prop) (ins : O → Finset X)
/-- a marked answer at an input that ρ does not fix, among the queries or the inputs named by the output -/
def hit (ρ : X → Option Y) (H : X → Y) : {n : ℕ} → Alg X Y O n → Prop
  | _, .out o => ∃ x ∈ ins o, ρ x = none ∧ mark x (H x)
  | _, .ask x k => (ρ x = none ∧ mark x (H x)) ∨ hit ρ H (k ((ρ x).getD (H x)))

theorem hit_update {ρ : X → Option Y} {x : X} {y : Y} (hρ : ρ x = some y) (H : X → Y) (y' : Y) {n} (t : Alg X Y O n) :
    hit mark ins ρ (Function.update H x y') t ↔ hit mark ins ρ H t := by
  induction t with
  | out o => exact exists_congr fun z => by by_cases e : z = x <;> simp [e, hρ]
  | ask z k ih => by_cases e : z = x <;> simp [hit, e, hρ, ih]

theorem hit_fix {ρ : X → Option Y} {x : X} (hρ : ρ x = none) {H : X → Y} (hm : ¬ mark x (H x)) {n} (t : Alg X Y O n) :
    hit mark ins ρ H t → hit mark ins (Function.update ρ x (some (H x))) H t := by
  induction t with
  | out o => exact Exists.imp fun z => by by_cases e : z = x <;> simp [e, hm]
  | ask z k ih => by_cases e : z = x <;> simp only [hit, e, hρ, Function.update_self, ne_eq, not_false_eq_true,
      Function.update_of_ne, Option.getD_none, Option.getD_some] <;> [tauto; exact Or.imp_right (ih _)]

theorem prob_mark (hm : ∀ x y y', mark x y → mark x y' → y = y') (x : X) :
    prob (fun H : X → Y => mark x (H x)) ≤ 1 / Fintype.card Y := by
  by_cases h : ∃ y, mark x y
  · obtain ⟨y, hy⟩ := h
    exact (prob_mono fun H h => hm _ _ _ h hy).trans (prob_at x y).le
  · have : IsEmpty {H : X → Y // mark x (H x)} := ⟨fun a => h ⟨_, a.2⟩⟩
    simp [prob]

theorem prob_hit (hm : ∀ x y y', mark x y → mark x y' → y = y') {K : ℕ} (hK : ∀ o, #(ins o) ≤ K) {n} (t : Alg X Y O n) :
    ∀ ρ, prob (fun H => hit mark ins ρ H t) ≤ (n + K) / Fintype.card Y := by
  have hY : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  induction t with
  | @out n o =>
    intro ρ
    refine (prob_union _ _).trans ((sum_le_sum fun x _ => (prob_mono fun H h => h.2).trans (prob_mark mark hm x)).trans ?_)
    rw [sum_const, nsmul_eq_mul, mul_one_div]; gcongr; exact_mod_cast (hK o).trans (Nat.le_add_left _ _)
  | @ask n x k ih =>
    intro ρ
    rcases e : ρ x with _ | y
    · calc _ ≤ prob fun H : X → Y => mark x (H x) ∨
            ∃ y ∈ univ, H x = y ∧ hit mark ins (Function.update ρ x (some y)) H (k y) := prob_mono fun H h => by
            by_cases c : mark x (H x)
            · exact .inl c
            · simp only [hit, e, c, and_false, false_or, Option.getD_none] at h
              exact .inr ⟨_, mem_univ _, rfl, hit_fix mark ins e c _ h⟩
        _ ≤ 1 / Fintype.card Y + ∑ _y : Y, (n + K : ℝ) / Fintype.card Y / Fintype.card Y := by
            refine (prob_or _ _).trans (add_le_add (prob_mark mark hm x) ((prob_union _ _).trans (sum_le_sum fun y _ => ?_)))
            rw [prob_indep x y _ fun H y' => hit_update mark ins (Function.update_self ..) H y' _]
            gcongr; exact ih y _
        _ = _ := by simp; field_simp; ring
    · refine (prob_mono fun H h => by simpa [hit, e] using h).trans ((ih y ρ).trans ?_)
      gcongr; simp

/-- Each input has at most one marked answer. An algorithm makes n queries to a uniform H, and its output names at
most K inputs. One of these has its marked answer with probability at most (n + K)/|Y|. -/
theorem search (hm : ∀ x y y', mark x y → mark x y' → y = y') {K : ℕ} (hK : ∀ o, #(ins o) ≤ K) {n} (t : Alg X Y O n) :
    prob (fun H : X → Y => ∃ x ∈ ins (t.run H), mark x (H x)) ≤ (n + K) / Fintype.card Y := by
  refine (prob_mono fun H h => ?_).trans (prob_hit mark ins hm hK t fun _ => none)
  induction t with
  | out o => simpa [hit, Alg.run] using h
  | ask x k ih => exact .inr (ih _ h)

/-- Queries count: with one query and one named input, a marked bit is found with probability 3/4, above (0 + 1)/2. -/
theorem one_query : prob (fun H : Bool → Bool => ∃ x ∈ ({(.ask true .out : Alg Bool Bool Bool 1).run H} :
    Finset Bool), H x = true) = 3 / 4 := by
  simp only [Alg.run, prob, mem_singleton, exists_eq_left, Nat.card_eq_fintype_card]
  rw [show Fintype.card {H : Bool → Bool // H (H true) = true} = 3 by decide]; norm_num
end Counting
#print axioms Counting.search
#print axioms Counting.one_query
