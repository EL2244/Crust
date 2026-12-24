import Model.Smooth.Sum1
set_option linter.unusedSectionVars false
namespace Sm
open Lean.Grind Sig Sig.Exp
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo

variable {α β γ : Type} {S S' T : α → Prop} {f g : α → ℝ} {s t B : ℝ}

theorem SumLe.nonneg (h : SumLe S f B) : 0 ≤ B := h [] List.nodup_nil (fun _ ha => absurd ha List.not_mem_nil)
theorem SumLe.mono (h : SumLe S' g B) (hS : ∀ a, S a → S' a) (hf : ∀ a, S a → f a ≤ g a) : SumLe S f B :=
  fun l hl hm => Std.le_trans (lsum_le (fun a ha => hf a (hm a ha))) (h l hl (fun a ha => hS a (hm a ha)))
theorem SumLe.trans (h : SumLe S f s) (hs : s ≤ B) : SumLe S f B := fun l hl hm => Std.le_trans (h l hl hm) hs
theorem SumLe.term_le (h : SumLe S f B) {a : α} (ha : S a) : f a ≤ B := by
  have := h [a] (List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩) (fun b hb => by
    rw [List.mem_singleton.1 hb]; exact ha)
  rw [lsum_cons, lsum_nil] at this; grind
theorem SumLe.add (h : SumLe S f s) (k : SumLe S g t) : SumLe S (fun a => f a + g a) (s + t) :=
  fun l hl hm => by rw [lsum_add]; exact OrderedAdd.add_le_add (h l hl hm) (k l hl hm)
theorem SumLe.mul_left (h : SumLe S f s) {c : ℝ} (hc : 0 ≤ c) : SumLe S (fun a => c * f a) (c * s) :=
  fun l hl hm => by rw [lsum_mul_left]; exact Noise.mul_le_left hc (h l hl hm)
theorem SumLe.inj {T : β → Prop} (h : SumLe S f B) (e : β → α) (hS : ∀ b, T b → S (e b))
    (hi : ∀ b b', T b → T b' → e b = e b' → b = b') : SumLe T (fun b => f (e b)) B := by
  intro l hl hm
  rw [← lsum_map]
  refine h _ (nodup_map_on hl (fun b hb b' hb' => hi b b' (hm b hb) (hm b' hb'))) (fun a ha => ?_)
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
  exact hS b (hm b hb)
theorem SumLe.surj {T : β → Prop} (e : β → α) (h : SumLe T (fun b => f (e b)) B)
    (hs : ∀ a, S a → ∃ b, T b ∧ e b = a) : SumLe S f B := by
  intro l hl hm
  have key : ∀ l : List α, (∀ a ∈ l, S a) → ∃ m : List β, m.map e = l ∧ ∀ b ∈ m, T b := by
    intro l
    induction l with
    | nil => exact fun _ => ⟨[], rfl, fun _ hb => absurd hb List.not_mem_nil⟩
    | cons a l ih =>
      intro hm
      obtain ⟨m, e1, e2⟩ := ih (fun b hb => hm b (List.mem_cons_of_mem _ hb))
      obtain ⟨b, hb, e3⟩ := hs a (hm a List.mem_cons_self)
      refine ⟨b :: m, by rw [List.map_cons, e1, e3], fun c hc => ?_⟩
      rcases List.mem_cons.1 hc with e4 | e4
      · exact e4 ▸ hb
      · exact e2 c e4
  obtain ⟨m, rfl, hT⟩ := key l hm
  rw [lsum_map]
  exact h m (nodup_of_map hl) hT
theorem SumLe.union (h : SumLe S f s) (k : SumLe S' f t) (hT : ∀ a, T a → S a ∨ S' a) : SumLe T f (s + t) := by
  classical
  intro l hl hm
  rw [lsum_filter (fun a => decide (S a)) l f]
  refine OrderedAdd.add_le_add (h _ (nodup_filter _ hl) (fun a ha => ?_)) (k _ (nodup_filter _ hl) (fun a ha => ?_))
  · exact of_decide_eq_true (List.mem_filter.1 ha).2
  · have h1 := List.mem_filter.1 ha
    have h2 : ¬ S a := by simpa using h1.2
    exact (hT a (hm a h1.1)).resolve_left h2
theorem SumLe.of_supp (h : SumLe S' f B) (hS : ∀ a, S a → S' a ∨ f a ≤ 0) : SumLe S f B := by
  classical
  intro l hl hm
  rw [lsum_filter (fun a => decide (S' a)) l f]
  have h1 := h _ (nodup_filter (fun a => decide (S' a)) hl) (fun a ha => of_decide_eq_true (List.mem_filter.1 ha).2)
  have h2 : lsum (l.filter (fun a => !decide (S' a))) f ≤ 0 := lsum_nonpos (fun a ha => by
    have h1 := List.mem_filter.1 ha
    have h2 : ¬ S' a := by simpa using h1.2
    exact (hS a (hm a h1.1)).resolve_left h2)
  grind
theorem SumLe.sigma {T : α → β → Prop} {F : α → β → ℝ} (hF : ∀ a, S a → SumLe (T a) (F a) (g a))
    (h : SumLe S g B) : SumLe (fun p : α × β => S p.1 ∧ T p.1 p.2) (fun p => F p.1 p.2) B := by
  classical
  have key : ∀ A : List α, (∀ a ∈ A, S a) → ∀ l : List (α × β), l.Nodup → (∀ p ∈ l, p.1 ∈ A ∧ T p.1 p.2) →
      lsum l (fun p => F p.1 p.2) ≤ lsum A g := by
    intro A
    induction A with
    | nil =>
      intro _ l _ hm
      cases l with
      | nil => exact Std.le_refl _
      | cons p l => exact absurd (hm p List.mem_cons_self).1 List.not_mem_nil
    | cons a A ih =>
      intro hA l hl hm
      rw [lsum_filter (fun p => decide (p.1 = a)) l, lsum_cons]
      have fst : ∀ p ∈ l.filter (fun p => decide (p.1 = a)), p.1 = a :=
        fun p hp => of_decide_eq_true (List.mem_filter.1 hp).2
      apply OrderedAdd.add_le_add
      · rw [lsum_congr (g := fun p => F a p.2) (fun p hp => by rw [fst p hp]), ← lsum_map _ Prod.snd (F a)]
        refine hF a (hA a List.mem_cons_self) _ (nodup_map_on (nodup_filter _ hl) (fun p hp p' hp' e => ?_))
          (fun b hb => ?_)
        · exact Prod.ext ((fst p hp).trans (fst p' hp').symm) e
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hb
          have := (hm p (List.mem_filter.1 hp).1).2
          rwa [fst p hp] at this
      · refine ih (fun b hb => hA b (List.mem_cons_of_mem _ hb)) _ (nodup_filter _ hl) (fun p hp => ?_)
        have h1 := List.mem_filter.1 hp
        have h2 : ¬ p.1 = a := by simpa using h1.2
        exact ⟨(List.mem_cons.1 (hm p h1.1).1).resolve_left h2, (hm p h1.1).2⟩
  intro l hl hm
  obtain ⟨A, hn, hA⟩ := exists_nodup (l.map Prod.fst)
  have hS : ∀ a ∈ A, S a := fun a ha => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ((hA a).1 ha)
    exact (hm p hp).1
  exact Std.le_trans (key A hS l hl (fun p hp => ⟨(hA _).2 (List.mem_map.2 ⟨p, hp, rfl⟩), (hm p hp).2⟩)) (h A hn hS)
theorem SumLe.fibre {C : γ → Prop} {G : γ → ℝ} (π : α → γ) (hC : ∀ a, S a → C (π a))
    (hF : ∀ c, C c → SumLe (fun a => S a ∧ π a = c) f (G c)) (h : SumLe C G B) : SumLe S f B :=
  (SumLe.sigma (T := fun c a => S a ∧ π a = c) (F := fun _ a => f a) hF h).inj (fun a => (π a, a))
    (fun a ha => ⟨hC a ha, ha, rfl⟩) (fun _ _ _ _ e => congrArg Prod.snd e)

theorem exists_bound (l : List α) (m : α → Nat) : ∃ N, ∀ a ∈ l, m a ≤ N := by
  induction l with
  | nil => exact ⟨0, fun _ h => absurd h List.not_mem_nil⟩
  | cons a l ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨N + m a, fun b hb => ?_⟩
    rcases List.mem_cons.1 hb with e | e
    · rw [e]; omega
    · have := hN b e; omega

def symList (N : Nat) : List Int := (List.range (2 * N + 1)).map (fun i : Nat => (i : Int) - N)
theorem symList_nodup (N : Nat) : (symList N).Nodup := nodup_map_on List.nodup_range (fun _ _ _ _ e => by omega)
theorem mem_symList {N : Nat} {k : Int} (h : k.natAbs ≤ N) : k ∈ symList N :=
  List.mem_map.2 ⟨(k + N).toNat, List.mem_range.2 (by omega), by omega⟩
theorem lsum_symList (N : Nat) (f : Int → ℝ) : lsum (symList N) f = symSum N f := by
  rw [symList, lsum_map, lsum_range]; rfl

theorem sumLe_nat {f : Nat → ℝ} (h0 : ∀ n, 0 ≤ f n) (h : ∀ N, sumTo N f ≤ B) : SumLe All f B := by
  intro l hl _
  obtain ⟨N, hN⟩ := exists_bound l id
  have := lsum_le_of_subset (f := f) (m := List.range (N + 1)) hl
    (fun a ha => List.mem_range.2 (Nat.lt_succ_of_le (hN a ha))) (fun a _ => h0 a)
  rw [lsum_range] at this
  exact Std.le_trans this (h _)
theorem sumLe_int {f : Int → ℝ} (h0 : ∀ k, 0 ≤ f k) (h : ∀ N, symSum N f ≤ B) : SumLe All f B := by
  intro l hl _
  obtain ⟨N, hN⟩ := exists_bound l Int.natAbs
  have := lsum_le_of_subset (f := f) (m := symList N) hl (fun a ha => mem_symList (hN a ha)) (fun a _ => h0 a)
  rw [lsum_symList] at this
  exact Std.le_trans this (h _)
theorem pow_nonneg0 {r : ℝ} (h0 : 0 ≤ r) (n : Nat) : 0 ≤ r ^ n := by
  induction n with
  | zero => rw [Semiring.pow_zero]; grind
  | succ n ih => rw [Semiring.pow_succ]; exact Noise.mul_nonneg' ih h0
theorem sumLe_geom {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (h : 1 ≤ (1 - r) * B) : SumLe All (fun n : Nat => r ^ n) B :=
  sumLe_nat (pow_nonneg0 h0) (fun N => by
    have e := Noise.geom_sum r N
    have p := pow_nonneg0 h0 N
    apply Noise.le_of_mul_le (c := 1 - r) (by grind)
    grind)

theorem HasSum.unique (h : HasSum S f s) (k : HasSum S f t) : s = t :=
  Std.le_antisymm (h.least t k.ub) (k.least s h.ub)
theorem HasSum.tsum_eq (h : HasSum S f s) : tsum S f = s := by
  have ex : ∃ s, HasSum S f s := ⟨s, h⟩
  unfold tsum
  rw [dif_pos ex]
  exact (Classical.choose_spec ex).unique h
theorem HasSum.nonneg (h : HasSum S f s) : 0 ≤ s := h.ub.nonneg
theorem SumLe.hasSum (h : SumLe S f B) (h0 : ∀ a, S a → 0 ≤ f a) : HasSum S f (tsum S f) := by
  obtain ⟨s, h1, h2⟩ := exists_lub (fun x => ∃ l : List α, l.Nodup ∧ (∀ a ∈ l, S a) ∧ lsum l f = x)
    ⟨0, [], List.nodup_nil, fun _ ha => absurd ha List.not_mem_nil, rfl⟩
    ⟨B, fun x ⟨l, hl, hm, e⟩ => e ▸ h l hl hm⟩
  have k : HasSum S f s :=
    ⟨h0, fun l hl hm => h1 _ ⟨l, hl, hm, rfl⟩, fun U hU => h2 U (fun x ⟨l, hl, hm, e⟩ => e ▸ hU l hl hm)⟩
  rw [k.tsum_eq]; exact k
theorem SumLe.tsum_le (h : SumLe S f B) : tsum S f ≤ B := by
  unfold tsum
  split
  · next ex => exact (Classical.choose_spec ex).least B h
  · exact h.nonneg
theorem tsum_nonneg (S : α → Prop) (f : α → ℝ) : 0 ≤ tsum S f := by
  unfold tsum
  split
  · next ex => exact (Classical.choose_spec ex).nonneg
  · exact Std.le_refl _
theorem HasSum.approx (h : HasSum S f s) {ε : ℝ} (hε : 0 < ε) :
    ∃ l : List α, l.Nodup ∧ (∀ a ∈ l, S a) ∧ s ≤ lsum l f + ε := by
  apply Classical.byContradiction; intro hc
  have := h.least (s - ε) (fun l hl hm => by
    apply Classical.byContradiction; intro hn
    exact hc ⟨l, hl, hm, by grind⟩)
  grind
theorem HasSum.congr (h : HasSum S f s) (hS : ∀ a, S a ↔ S' a) (hf : ∀ a, S a → f a = g a) : HasSum S' g s :=
  ⟨fun a ha => hf a ((hS a).2 ha) ▸ h.nn a ((hS a).2 ha),
   h.ub.mono (fun a ha => (hS a).2 ha) (fun a ha => by rw [hf a ((hS a).2 ha)]; exact Std.le_refl _),
   fun U hU => h.least U (hU.mono (fun a ha => (hS a).1 ha) (fun a ha => by rw [hf a ha]; exact Std.le_refl _))⟩
theorem HasSum.le (h : HasSum S f s) (k : SumLe S' g t) (hS : ∀ a, S a → S' a) (hf : ∀ a, S a → f a ≤ g a) :
    s ≤ t := h.least t (k.mono hS hf)
theorem HasSum.term_le (h : HasSum S f s) {a : α} (ha : S a) : f a ≤ s := h.ub.term_le ha

end Sm
