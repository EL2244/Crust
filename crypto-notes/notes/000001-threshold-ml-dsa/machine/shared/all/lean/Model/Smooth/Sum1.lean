import Model.Sign.Exp
set_option linter.unusedSectionVars false
namespace Sm
open Lean.Grind Sig Sig.Exp
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo

/-- The sum of f over the entries of a list. -/
noncomputable def lsum {α : Type} : List α → (α → ℝ) → ℝ
  | [], _ => 0
  | a :: l, f => f a + lsum l f

/-- B bounds every finite partial sum of f over S. -/
def SumLe {α : Type} (S : α → Prop) (f : α → ℝ) (B : ℝ) : Prop :=
  ∀ l : List α, l.Nodup → (∀ a ∈ l, S a) → lsum l f ≤ B

/-- f is nonnegative on S and its sum over S is s. -/
structure HasSum {α : Type} (S : α → Prop) (f : α → ℝ) (s : ℝ) : Prop where
  nn : ∀ a, S a → 0 ≤ f a
  ub : SumLe S f s
  least : ∀ U, SumLe S f U → s ≤ U

open Classical in
/-- The sum of f over S (0 where it does not exist). -/
noncomputable def tsum {α : Type} (S : α → Prop) (f : α → ℝ) : ℝ :=
  if h : ∃ s, HasSum S f s then Classical.choose h else 0

/-- The whole index type. -/
def All {α : Type} : α → Prop := fun _ => True

noncomputable def symSum (N : Nat) (f : Int → ℝ) : ℝ := sumTo (2 * N + 1) (fun i => f ((i : Int) - N))

variable {α β γ : Type} {f g : α → ℝ} {s t B : ℝ}

theorem small_gap (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n → ∀ g : ℝ, ((n : ℝ) + 1) * g ≤ C → g ≤ ε := by
  obtain ⟨N, hN⟩ := Real.archimedean (C * ε⁻¹)
  refine ⟨N, fun n hn g hg => ?_⟩
  have h1 : (N : ℝ) ≤ (n : ℝ) := Noise.cast_le hn
  have h2 : (0 : ℝ) ≤ (n : ℝ) := Noise.cast_nonneg n
  have h3 := Noise.mul_le_left (c := ε) (Std.le_of_lt hε) (show C * ε⁻¹ ≤ (n : ℝ) + 1 by grind)
  have h4 : ε * ε⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have h5 : ε * (C * ε⁻¹) = C := by grind
  apply Noise.le_of_mul_le (c := (n : ℝ) + 1) (by grind)
  grind

open Classical in
noncomputable def bis (P : ℝ → Prop) (a b : ℝ) : Nat → ℝ × ℝ
  | 0 => (a, b)
  | n + 1 =>
    if ∀ x, P x → x ≤ ((bis P a b n).1 + (bis P a b n).2) / 2 then
      ((bis P a b n).1, ((bis P a b n).1 + (bis P a b n).2) / 2)
    else (((bis P a b n).1 + (bis P a b n).2) / 2, (bis P a b n).2)

theorem bis_inv (P : ℝ → Prop) {a b : ℝ} (ha : P a) (hb : ∀ x, P x → x ≤ b) (n : Nat) :
    (∃ x, P x ∧ (bis P a b n).1 ≤ x) ∧ (∀ x, P x → x ≤ (bis P a b n).2) ∧
      ((n : ℝ) + 1) * ((bis P a b n).2 - (bis P a b n).1) ≤ b - a ∧ (bis P a b (n + 1)).2 ≤ (bis P a b n).2 := by
  have last : ∀ n, (∃ x, P x ∧ (bis P a b n).1 ≤ x) → (∀ x, P x → x ≤ (bis P a b n).2) →
      (bis P a b (n + 1)).2 ≤ (bis P a b n).2 := by
    intro n ⟨x, hx, h1⟩ h2
    have := h2 x hx
    rw [bis]; split
    · show ((bis P a b n).1 + (bis P a b n).2) / 2 ≤ _
      grind
    · exact Std.le_refl _
  induction n with
  | zero =>
    have e : ((0 : Nat) : ℝ) = 0 := Noise.cast_zero
    refine ⟨⟨a, ha, Std.le_refl _⟩, hb, ?_, last 0 ⟨a, ha, Std.le_refl _⟩ hb⟩
    show (((0 : Nat) : ℝ) + 1) * (b - a) ≤ b - a
    rw [e]; grind
  | succ n ih =>
    obtain ⟨⟨x, hx, h1⟩, h2, h3, -⟩ := ih
    have h4 := h2 x hx
    have h5 : (0 : ℝ) ≤ (n : ℝ) := Noise.cast_nonneg n
    have h6 := Noise.mul_nonneg' h5 (show 0 ≤ (bis P a b n).2 - (bis P a b n).1 by grind)
    have e : ((n + 1 : Nat) : ℝ) = (n : ℝ) + 1 := by rw [Noise.cast_add, Noise.cast_one]
    have key : (∃ x, P x ∧ (bis P a b (n + 1)).1 ≤ x) ∧ (∀ x, P x → x ≤ (bis P a b (n + 1)).2) ∧
        2 * ((bis P a b (n + 1)).2 - (bis P a b (n + 1)).1) = (bis P a b n).2 - (bis P a b n).1 := by
      rw [bis]; split
      · next h =>
        refine ⟨⟨x, hx, h1⟩, h, ?_⟩
        show 2 * (((bis P a b n).1 + (bis P a b n).2) / 2 - (bis P a b n).1) = _
        grind
      · next h =>
        refine ⟨?_, h2, ?_⟩
        · apply Classical.byContradiction; intro hc
          apply h; intro y hy
          apply Classical.byContradiction; intro hl
          apply hc
          refine ⟨y, hy, ?_⟩
          show ((bis P a b n).1 + (bis P a b n).2) / 2 ≤ y
          grind
        · show 2 * ((bis P a b n).2 - ((bis P a b n).1 + (bis P a b n).2) / 2) = _
          grind
    refine ⟨key.1, key.2.1, ?_, last _ key.1 key.2.1⟩
    have k := key.2.2
    rw [e]
    generalize (bis P a b (n + 1)).2 - (bis P a b (n + 1)).1 = u at *
    generalize (bis P a b n).2 - (bis P a b n).1 = w at *
    subst k
    grind

theorem exists_lub (P : ℝ → Prop) (hne : ∃ x, P x) (hb : ∃ B, ∀ x, P x → x ≤ B) :
    ∃ s, (∀ x, P x → x ≤ s) ∧ ∀ U, (∀ x, P x → x ≤ U) → s ≤ U := by
  obtain ⟨a, ha⟩ := hne
  obtain ⟨b, hb⟩ := hb
  have inv := bis_inv P ha hb
  have anti : ∀ n k, (bis P a b (n + k)).2 ≤ (bis P a b n).2 := by
    intro n k
    induction k with
    | zero => exact Std.le_refl _
    | succ k ih => exact Std.le_trans (inv (n + k)).2.2.2 ih
  obtain ⟨y, hy⟩ := Real.complete (fun n => (bis P a b n).2) (fun ε hε => by
    obtain ⟨N, hN⟩ := small_gap (b - a) hε
    refine ⟨N, fun m n hm _ => ?_⟩
    have h1 := anti N (m - N)
    rw [show N + (m - N) = m by omega] at h1
    obtain ⟨x, hx, h2⟩ := (inv N).1
    have h3 := (inv n).2.1 x hx
    have h4 := hN N (Nat.le_refl N) _ (inv N).2.2.1
    show (bis P a b m).2 - (bis P a b n).2 ≤ ε
    grind)
  have lim : IsLim (fun n => (bis P a b n).2) y := hy
  refine ⟨y, fun x hx => lim.ge 0 (fun n _ => (inv n).2.1 x hx), fun U hU => le_of_forall_pos (fun ε hε => ?_)⟩
  obtain ⟨N, hN⟩ := small_gap (b - a) hε
  have := lim.le (c := U + ε) N (fun n hn => by
    obtain ⟨x, hx, h2⟩ := (inv n).1
    have h3 := hU x hx
    have h4 := hN n hn _ (inv n).2.2.1
    show (bis P a b n).2 ≤ U + ε
    grind)
  grind

theorem exists_floor (x : ℝ) : ∃ n : Int, (n : ℝ) ≤ x ∧ x < (n : ℝ) + 1 := by
  obtain ⟨m, hm⟩ := Real.archimedean (-x)
  obtain ⟨k, hk⟩ := Real.archimedean (x + (m : ℝ) + 1)
  have key : ∀ j : Nat, x < (j : ℝ) - (m : ℝ) → ∃ n : Int, (n : ℝ) ≤ x ∧ x < (n : ℝ) + 1 := by
    intro j
    induction j with
    | zero => intro h; rw [Noise.cast_zero] at h; grind
    | succ j ih =>
      intro h
      rw [Noise.cast_add, Noise.cast_one] at h
      by_cases c : x < (j : ℝ) - (m : ℝ)
      · exact ih c
      · refine ⟨(j : Int) - (m : Int), ?_⟩
        rw [Ring.intCast_sub, Ring.intCast_natCast, Ring.intCast_natCast]
        constructor <;> grind
  exact key k (by grind)

theorem lsum_nil (f : α → ℝ) : lsum [] f = 0 := rfl
theorem lsum_cons (a : α) (l : List α) (f : α → ℝ) : lsum (a :: l) f = f a + lsum l f := rfl
theorem lsum_append (l m : List α) (f : α → ℝ) : lsum (l ++ m) f = lsum l f + lsum m f := by
  induction l with
  | nil => rw [List.nil_append, lsum_nil]; grind
  | cons a l ih => rw [List.cons_append, lsum_cons, lsum_cons, ih]; grind
theorem lsum_map (l : List β) (e : β → α) (f : α → ℝ) : lsum (l.map e) f = lsum l (fun b => f (e b)) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, lsum_cons, lsum_cons, ih]
theorem lsum_congr {l : List α} (h : ∀ a ∈ l, f a = g a) : lsum l f = lsum l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [lsum_cons, lsum_cons, h a List.mem_cons_self, ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]
theorem lsum_le {l : List α} (h : ∀ a ∈ l, f a ≤ g a) : lsum l f ≤ lsum l g := by
  induction l with
  | nil => exact Std.le_refl _
  | cons a l ih =>
    rw [lsum_cons, lsum_cons]
    exact OrderedAdd.add_le_add (h a List.mem_cons_self) (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))
theorem lsum_zero (l : List α) : lsum l (fun _ => (0 : ℝ)) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [lsum_cons, ih]; grind
theorem lsum_nonneg {l : List α} (h : ∀ a ∈ l, 0 ≤ f a) : 0 ≤ lsum l f := by
  have := lsum_le (f := fun _ => (0 : ℝ)) h
  rwa [lsum_zero] at this
theorem lsum_nonpos {l : List α} (h : ∀ a ∈ l, f a ≤ 0) : lsum l f ≤ 0 := by
  have := lsum_le (g := fun _ => (0 : ℝ)) h
  rwa [lsum_zero] at this
theorem lsum_add (l : List α) (f g : α → ℝ) : lsum l (fun a => f a + g a) = lsum l f + lsum l g := by
  induction l with
  | nil => rw [lsum_nil, lsum_nil, lsum_nil]; grind
  | cons a l ih => rw [lsum_cons, lsum_cons, lsum_cons, ih]; grind
theorem lsum_mul_left (l : List α) (c : ℝ) (f : α → ℝ) : lsum l (fun a => c * f a) = c * lsum l f := by
  induction l with
  | nil => rw [lsum_nil, lsum_nil]; grind
  | cons a l ih => rw [lsum_cons, lsum_cons, ih]; grind
theorem lsum_const (l : List α) (c : ℝ) : lsum l (fun _ => c) = (l.length : ℝ) * c := by
  induction l with
  | nil => rw [lsum_nil, List.length_nil, Noise.cast_zero]; grind
  | cons a l ih => rw [lsum_cons, ih, List.length_cons, Noise.cast_add, Noise.cast_one]; grind
theorem lsum_range (n : Nat) (f : Nat → ℝ) : lsum (List.range n) f = sumTo n f := by
  induction n with
  | zero => rw [sumTo_zero]; rfl
  | succ n ih => rw [List.range_succ, lsum_append, ih, sumTo_succ, lsum_cons, lsum_nil]; grind
theorem lsum_le_of_subset {l m : List α} (hl : l.Nodup) (h : ∀ a ∈ l, a ∈ m) (h0 : ∀ a ∈ m, 0 ≤ f a) :
    lsum l f ≤ lsum m f := by
  induction l generalizing m with
  | nil => exact lsum_nonneg h0
  | cons a l ih =>
    obtain ⟨m1, m2, rfl⟩ := List.append_of_mem (h a List.mem_cons_self)
    have hn := List.nodup_cons.1 hl
    have := ih (m := m1 ++ m2) hn.2 (fun b hb => by
        have hm := h b (List.mem_cons_of_mem _ hb)
        rcases List.mem_append.1 hm with h1 | h1
        · exact List.mem_append.2 (Or.inl h1)
        · rcases List.mem_cons.1 h1 with h2 | h2
          · exact absurd (h2 ▸ hb) hn.1
          · exact List.mem_append.2 (Or.inr h2))
      (fun b hb => h0 b (by
        rcases List.mem_append.1 hb with h1 | h1
        · exact List.mem_append.2 (Or.inl h1)
        · exact List.mem_append.2 (Or.inr (List.mem_cons_of_mem _ h1))))
    rw [lsum_append] at this
    rw [lsum_cons, lsum_append, lsum_cons]; grind

theorem lsum_filter (p : α → Bool) (l : List α) (f : α → ℝ) :
    lsum l f = lsum (l.filter p) f + lsum (l.filter (fun a => !p a)) f := by
  induction l with
  | nil => rw [List.filter_nil, List.filter_nil, lsum_nil]; grind
  | cons a l ih =>
    cases h : p a with
    | true =>
      rw [List.filter_cons_of_pos (by simp [h]), List.filter_cons_of_neg (by simp [h]), lsum_cons, lsum_cons, ih]; grind
    | false =>
      rw [List.filter_cons_of_neg (by simp [h]), List.filter_cons_of_pos (by simp [h]), lsum_cons, lsum_cons, ih]; grind

theorem exists_nodup (l : List α) : ∃ m : List α, m.Nodup ∧ ∀ a, a ∈ m ↔ a ∈ l := by
  induction l with
  | nil => exact ⟨[], List.nodup_nil, fun _ => Iff.rfl⟩
  | cons a l ih =>
    obtain ⟨m, hn, hm⟩ := ih
    by_cases h : a ∈ m
    · refine ⟨m, hn, fun b => ⟨fun hb => List.mem_cons_of_mem _ ((hm b).1 hb), fun hb => ?_⟩⟩
      rcases List.mem_cons.1 hb with e | e
      · exact e ▸ h
      · exact (hm b).2 e
    · refine ⟨a :: m, List.nodup_cons.2 ⟨h, hn⟩, fun b => ?_⟩
      rw [List.mem_cons, List.mem_cons, hm b]

theorem nodup_map_on {l : List β} {e : β → α} (hl : l.Nodup) (hi : ∀ b ∈ l, ∀ b' ∈ l, e b = e b' → b = b') :
    (l.map e).Nodup :=
  List.pairwise_map.2 (List.Pairwise.imp_of_mem (fun ha hb hne he => hne (hi _ ha _ hb he)) hl)

theorem nodup_of_map {l : List β} {e : β → α} (h : (l.map e).Nodup) : l.Nodup :=
  List.Pairwise.imp (fun hne he => hne (congrArg e he)) (List.pairwise_map.1 h)

theorem nodup_filter (p : α → Bool) {l : List α} (h : l.Nodup) : (l.filter p).Nodup := List.Pairwise.filter p h

end Sm
