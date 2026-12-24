import Refine.Seed.Proof.Session.Layout

/-! # What holds of each state that the machine reaches -/

namespace Refine.Seed.Session.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP varve Refine.Seed Refine.Seed.Session Classical
open Finset Refine.Seed.Proof Rust Result ControlFlow
open _root_.Seed (through hankel)
open _root_.Seed.Session (Member Point Pairs dom members dealers missing nodes runOf)
attribute [local irreducible] rising

variable (H : Calls) (st : setup.Setup) (π : Process)

/-- What holds of each state that the machine reaches. -/
structure Inv (m : Member (model st) (types st)) : Prop where
  joined : ∀ j, ∀ x ∈ m.joins j, j ∈ (model st).committee () ∧ x.1.length = 1568 ∧ H.kemValid x.1 ∧
    x.2.length = if st.plan.count.val = 0 then 2592 else 5184
  early : number m.last ≤ 1 → m.joins = fun _ => none
  enough : 2 ≤ number m.last → st.t.val ≤ #(members (env H st π) m) ∧
    m.joins π.me = some (H.kemKey (env H st π).seed, (env H st π).vk)
  held : ∀ i, (m.held i).isSome → i ∈ members (env H st π) m
  unheld : number m.last ≤ 2 → m.held = fun _ => none
  untold : number m.last ≤ 3 → m.tally = fun _ => (0, ∅)
  told : ∀ i, (∀ j ∈ (m.tally i).2, j ∈ members (env H st π) m ∧ j ≠ i) ∧ (m.held i = none → m.tally i = (0, ∅))
  counted : ∀ i, ∀ d ∈ m.counted i, ∃ y, m.held i = some (d, y)
  uncounted : number m.last ≤ 4 → m.counted = fun _ => none
  dealt : 5 ≤ number m.last → st.t.val ≤ #(dealers (env H st π) m)
  wanting : number m.last = 5 → missing (env H st π) m ≠ ∅
  unfiled : number m.last ≤ 5 ∨ missing (env H st π) m = ∅ → m.files = fun _ => none
  filed : ∀ h, ∀ y ∈ m.files h, h ∈ members (env H st π) m ∧ dom (p := model st) () y = missing (env H st π) m ∧
    ∀ j, ∀ c ∈ y j, c.1.length = 1568
  listed : 6 ≤ number m.last → missing (env H st π) m ≠ ∅ → #(dom (p := model st) () m.files) = 2 * st.f.val + 1
  passed : m.passed = decide (7 ≤ number m.last)
  coin : m.coin.isSome = decide (8 ≤ number m.last)
  table : m.table.isSome = decide (number m.last = 10)
  made : ∀ t ∈ m.table, ∃ g y, t = _root_.Seed.Session.tableOf (planOf H st π m) (env H st π) m g y

variable {H st π}

theorem card_low {n : ℕ} {M : Finset F} (h : n ≤ #M) : low n M ⊆ M ∧ #(low n M) = n := by
  refine ⟨fun j hj => mem_rising.1 (List.mem_of_mem_take (List.mem_toFinset.1 hj)), ?_⟩
  rw [← rising_length, rising_low, List.length_take, rising_length]; omega

open _root_.Seed.Session in
theorem inv_settle {m m' : Member (model st) (types st)} {y} {q} (h : Inv H st π m) (hn : number m.last = 3 ∨ number m.last = 4)
    {tl : F → ℕ × Finset F} (ht : ∀ i, (∀ j ∈ (tl i).2, j ∈ members (env H st π) m ∧ j ≠ i) ∧ (m.held i = none → tl i = (0, ∅)))
    {l} (e : settle q (env H st π) { m with last := l, tally := tl } = some (m', y)) : Inv H st π m' := by
  have f := h.unfiled (.inl (by omega))
  have p : m.passed = false := by rw [h.passed]; rcases hn with a | a <;> simp [a]
  have c : m.coin.isSome = false := by rw [h.coin]; rcases hn with a | a <;> simp [a]
  have t := h.table
  have cn : ∀ {P : F → _ → Bool} i, ∀ d ∈ ((m.held i).map (·.1)).filter (P i), ∃ y, m.held i = some (d, y) := fun i d hd => by
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 (Option.filter_eq_some_iff.1 hd).1
    exact ⟨z.2, hz⟩
  have tb : m.table = none := by rcases hn with a | a <;> simpa [a] using t
  unfold settle plain at e
  dsimp only at e
  split_ifs at e with a b <;> obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj e)
  all_goals
    refine ⟨h.joined, by simp [number], fun _ => h.enough (by omega), h.held, by simp [number], by simp [number], ht, cn,
      by simp [number], fun _ => not_lt.1 a, ?_, fun _ => f, by simp [f], ?_, ?_, ?_, ?_, by simp [tb]⟩
  · simp [number]
  · exact fun _ c => absurd b c
  · exact p
  · exact c
  · simp [tb, number]
  · exact fun _ => b
  · simp [number]
  · exact p
  · exact c
  · simp [tb, number]

open _root_.Seed.Session in
theorem inv_step {m m' : Member (model st) (types st)} {x y} (h : Inv H st π m) (e : next H st π m x = some (m', y)) :
    Inv H st π m' := by
  have p := h.passed
  have c := h.coin
  have t := h.table
  unfold next _root_.Seed.Session.round at e
  rcases hl : m.last with _ | s
  · rw [hl] at e
    simp only [hl, number] at p c t
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj e)
    have a : number m.last = 0 := by rw [hl]; rfl
    have tb : m.table = none := by simpa using t
    exact ⟨h.joined, fun _ => h.early (by omega), by simp [number], h.held, fun _ => h.unheld (by omega),
      fun _ => h.untold (by omega), h.told, h.counted, fun _ => h.uncounted (by omega), by simp [number], by simp [number],
      fun _ => h.unfiled (.inl (by omega)), h.filed, by simp [number], p, c, t, by simp [tb]⟩
  have tb : s ≠ .show → m.table = none := fun k => by cases s <;> simp_all [number]
  cases s <;> rw [hl] at e <;> simp only [hl, number] at p c t
  · -- deal
    have a : number m.last = 1 := by rw [hl]; rfl
    obtain ⟨k, e⟩ := Option.ite_none_right_eq_some.1 e
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj e)
    have u := h.unheld (by omega)
    have v := h.untold (by omega)
    have f := h.unfiled (.inl (by omega))
    refine ⟨fun j z hz => ?_, by simp [number], fun _ => k, by simp [u], fun _ => u, fun _ => v, by simp [v], h.counted,
      fun _ => h.uncounted (by omega), by simp [number], by simp [number], fun _ => f, by simp [f], by simp [number], p, c, t,
      by simp [tb]⟩
    simp only [Option.mem_def] at hz
    split at hz
    · rename_i ek vk w hw
      split_ifs at hz with k
      obtain rfl := Option.some.inj hz
      obtain ⟨z, -, hz⟩ := Option.bind_eq_some_iff.1 hw
      simp only [bodyOf, hl] at hz
      split_ifs at hz with k1 k2 k3 <;> cases hz <;> simp_all <;> omega
    · cases hz
  · -- state
    have a : number m.last = 2 := by rw [hl]; rfl
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj e)
    have v := h.untold (by omega)
    have u := h.uncounted (by omega)
    refine ⟨h.joined, by simp [number], fun _ => h.enough (by omega), fun i hi => ?_, by simp [number], fun _ => v,
      by simp [v], by simp [u], fun _ => u, by simp [number], by simp [number], fun _ => h.unfiled (.inl (by omega)),
      h.filed, by simp [number], p, c, t, by simp [tb]⟩
    by_contra k
    replace k : i ∉ members (env H st π) m := k
    simp only [Option.isSome_map] at hi
    unfold receive at hi
    split at hi
    · rw [if_pos k] at hi; cases hi
    · cases hi
  · -- answer
    have a : number m.last = 3 := by rw [hl]; rfl
    unfold answer at e
    dsimp only at e
    split_ifs at e with k
    · refine inv_settle h (.inl a) (fun i => ?_) e
      cases m.held i
      · exact ⟨by simp, fun _ => rfl⟩
      · exact ⟨fun j hj => by simp only [said, mem_erase, mem_filter] at hj; exact ⟨hj.2.1, hj.1⟩,
        fun k => (Option.some_ne_none _ k).elim⟩
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj e)
    refine ⟨h.joined, by simp [number], fun _ => h.enough (by omega), h.held, by simp [number], by simp [number], fun i => ?_,
      h.counted, fun _ => h.uncounted (by omega), by simp [number], by simp [number], fun _ => h.unfiled (.inl (by omega)),
      h.filed, by simp [number], p, c, t, by simp [tb]⟩
    dsimp only
    cases m.held i
    · exact ⟨by simp, fun _ => rfl⟩
    · exact ⟨fun j hj => by simp only [said, mem_erase, mem_filter] at hj; exact ⟨hj.2.1, hj.1⟩,
        fun k => (Option.some_ne_none _ k).elim⟩
  · -- file
    have a : number m.last = 4 := by rw [hl]; rfl
    refine inv_settle h (.inr a) (fun i => ⟨fun j hj => (h.told i).1 j (mem_filter.1 hj).1, fun k => ?_⟩) e
    simp [(h.told i).2 k]
  · -- echo
    have a : number m.last = 5 := by rw [hl]; rfl
    unfold echo at e
    dsimp only at e
    split_ifs at e with k
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj e)
    obtain ⟨l1, l2⟩ := card_low (not_lt.1 k)
    refine ⟨h.joined, by simp [number], fun _ => h.enough (by omega), h.held, by simp [number], by simp [number], h.told,
      h.counted, by simp [number], fun _ => h.dealt (by omega), by simp [number],
      fun k => k.elim (by simp [number]) fun k => absurd k (h.wanting a), fun i z hz => ?_, fun _ _ => ?_, p, c, t, by simp [tb]⟩
    · simp only [Option.mem_def] at hz
      split_ifs at hz with k
      split at hz
      · rename_i z' w hw
        split_ifs at hz with k
        obtain rfl := Option.some.inj hz
        refine ⟨k.1, k.2, fun j c hc => ?_⟩
        obtain ⟨u, -, hu⟩ := Option.bind_eq_some_iff.1 hw
        simp only [bodyOf, hl] at hu
        split_ifs at hu with k1 k2 <;> cases hu
        · cases hc
        · simp only [Option.mem_def] at hc
          split_ifs at hc with k3
          obtain rfl := Option.some.inj hc
          have := List.idxOf_lt_length_of_mem (mem_rising.2 k3)
          rw [rising_length] at this
          rw [List.length_take, List.length_drop, k2.2.1]
          have := Nat.mul_le_mul_left (1568 + packedLen (pairsLen st.plan)) (Nat.succ_le_of_lt this)
          rw [Nat.mul_succ] at this
          omega
      · cases hz
    · refine Eq.trans (congrArg _ ?_) l2
      ext i
      rw [mem_dom]
      constructor
      · rintro ⟨-, k⟩
        dsimp only at k
        split_ifs at k with a
        exacts [a, absurd k Bool.false_ne_true]
      · intro k
        obtain ⟨a, b⟩ := mem_dom.1 (l1 k)
        exact ⟨a, (congrArg Option.isSome (if_pos k)).trans b⟩
  · -- coin
    have a : number m.last = 6 := by rw [hl]; rfl
    unfold coin at e
    split_ifs at e with k <;> obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj e) <;>
    exact ⟨h.joined, by simp [number], fun _ => h.enough (by omega), h.held, by simp [number], by simp [number], h.told,
      h.counted, by simp [number], fun _ => h.dealt (by omega), by simp [number],
      fun k => h.unfiled (.inr (k.resolve_left (by simp [number]))), h.filed, fun _ => h.listed (by omega), rfl, c, t, by simp [tb]⟩
  · -- spread
    have a : number m.last = 7 := by rw [hl]; rfl
    obtain ⟨W, -, e⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨rfl, -⟩ := Prod.mk.inj e
    exact ⟨h.joined, by simp [number], fun _ => h.enough (by omega), h.held, by simp [number], by simp [number], h.told,
      h.counted, by simp [number], fun _ => h.dealt (by omega), by simp [number],
      fun k => h.unfiled (.inr (k.resolve_left (by simp [number]))), h.filed, fun _ => h.listed (by omega), p, rfl, t, by simp [tb]⟩
  · -- gather
    have a : number m.last = 8 := by rw [hl]; rfl
    obtain ⟨W, -, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj e)
    exact ⟨h.joined, by simp [number], fun _ => h.enough (by omega), h.held, by simp [number], by simp [number], h.told,
      h.counted, by simp [number], fun _ => h.dealt (by omega), by simp [number],
      fun k => h.unfiled (.inr (k.resolve_left (by simp [number]))), h.filed, fun _ => h.listed (by omega), p, c, t, by simp [tb]⟩
  · -- show
    have a : number m.last = 9 := by rw [hl]; rfl
    obtain ⟨W, -, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨g, -, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj e)
    exact ⟨h.joined, by simp [number], fun _ => h.enough (by omega), h.held, by simp [number], by simp [number], h.told,
      h.counted, by simp [number], fun _ => h.dealt (by omega), by simp [number],
      fun k => h.unfiled (.inr (k.resolve_left (by simp [number]))), h.filed, fun _ => h.listed (by omega), p, c, rfl,
      fun t ht => ⟨g, _, (Option.some.inj ht).symm⟩⟩
  · cases e

theorem inv_start : Inv H st π {} :=
  ⟨by simp, by simp, by simp [number], by simp, by simp, by simp, by simp, by simp, by simp, by simp [number],
      by simp [number], by simp, by simp, by simp [number], by simp [number], by simp [number], by simp [number], by simp⟩

theorem Reached.inv {m : Member (model st) (types st)} (h : Reached H st π m) : Inv H st π m := by
  induction h with
  | start => exact inv_start
  | step x _ e h => exact inv_step h e

end Refine.Seed.Session.Proof
