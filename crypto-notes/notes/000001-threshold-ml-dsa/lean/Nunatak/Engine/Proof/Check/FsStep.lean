import Nunatak.Engine.Proof.Check.FsFinal
/-! # Fiat-Shamir: what one new entry of the table can do

A new digest can make the table bad only if it meets a digest that the table already holds, as an answer or as the last
digest that a coin call read. A new coin answer can make it bad only if its chain was doomed before and is not after (the
round-by-round bound), or if it meets a first weight or a point that a coin call already named before it was drawn: a
*pending guess*. Each pending guess waits for one answer, so the potential that counts them grows by one guess a call. -/
noncomputable section
namespace Nunatak.Engine.Check
open Classical Finset Function Common
open scoped ENNReal

section Pending
variable {E X Dg : Type} [Field E] [Fintype E] [Fintype Dg] [Nonempty Dg] {nr : ℕ}

/-- The digests that the table gives as answers. -/
def digAns (T : Tab (FsAns X E Dg nr)) : Set Dg := {d | ∃ y, digAt T y = some d}

/-- The digests that come last in a coin call of the table. -/
def lastDigs (T : Tab (FsAns X E Dg nr)) : Set Dg := {d | ∃ gs cs, coinAt T gs cs ≠ none ∧ gs.getLast? = some d}

/-- Coin calls of the first level whose first call (on their first digest) is not in the table: each names a first weight. -/
def pendH (T : Tab (FsAns X E Dg nr)) : Set (List Dg × List E) :=
  {p | coinAt T p.1 p.2 ≠ none ∧ p.1.length = 2 ∧ p.2.length = 1 ∧ coinAt T (p.1.take 1) [] = none}

/-- Coin calls of a level from 2 to 5 whose call one level below is not in the table: each names that call's point. -/
def pendZ (T : Tab (FsAns X E Dg nr)) : Set (List Dg × List E) :=
  {p | coinAt T p.1 p.2 ≠ none ∧ 2 ≤ p.2.length ∧ p.2.length ≤ 5 ∧ p.1.length = p.2.length + 1 ∧
    coinAt T p.1.dropLast p.2.dropLast = none}

theorem coinAt_update_dig (T : Tab (FsAns X E Dg nr)) (y : X ⊕ (ℕ → E)) (d : Dg) (gs : List Dg) (cs : List E) :
    coinAt (update T (FsCall.dig y) (some d)) gs cs = coinAt T gs cs := by
  unfold coinAt; rw [update_of_ne (by simp)]

theorem digAt_update_coin (T : Tab (FsAns X E Dg nr)) (gs : List Dg) (cs : List E) (a : (Fin nr → E) × E)
    (y : X ⊕ (ℕ → E)) : digAt (update T (FsCall.coin gs cs) (some a)) y = digAt T y := by
  unfold digAt; rw [update_of_ne (by simp)]

theorem coinAt_update_coin (T : Tab (FsAns X E Dg nr)) (gs : List Dg) (cs : List E) (a : (Fin nr → E) × E)
    (gs' : List Dg) (cs' : List E) : coinAt (update T (FsCall.coin gs cs) (some a)) gs' cs' =
      if gs' = gs ∧ cs' = cs then some a else coinAt T gs' cs' := by
  by_cases h : gs' = gs ∧ cs' = cs
  · rw [if_pos h]; obtain ⟨rfl, rfl⟩ := h; unfold coinAt; rw [update_self]; rfl
  · rw [if_neg h]; unfold coinAt; rw [update_of_ne]; intro e; simp only [FsCall.coin.injEq] at e; exact h e

theorem digAt_update_dig (T : Tab (FsAns X E Dg nr)) (y : X ⊕ (ℕ → E)) (d : Dg) (y' : X ⊕ (ℕ → E)) :
    digAt (update T (FsCall.dig y) (some d)) y' = if y' = y then some d else digAt T y' := by
  by_cases h : y' = y
  · rw [if_pos h]; subst h; unfold digAt; rw [update_self]; rfl
  · rw [if_neg h]; unfold digAt; rw [update_of_ne]; intro e; simp only [FsCall.dig.injEq] at e; exact h e

/-- A new coin answer leaves at most one more pending guess of a first weight, beside those that it answers. -/
theorem pendH_update (T : Tab (FsAns X E Dg nr)) (gs : List Dg) (cs : List E) (hc : coinAt T gs cs = none)
    (a : (Fin nr → E) × E) :
    (pendH (update T (FsCall.coin gs cs) (some a))).encard + {p ∈ pendH T | p.1.take 1 = gs ∧ cs = []}.encard ≤
      (pendH T).encard + 1 := by
  set T' := update T (FsCall.coin gs cs) (some a)
  have hsub : pendH T' ∪ {p ∈ pendH T | p.1.take 1 = gs ∧ cs = []} ⊆ insert (gs, cs) (pendH T) := by
    rintro p (hp | hp)
    · by_cases e : p = (gs, cs)
      · exact Or.inl e
      · right
        obtain ⟨h1, h2, h3, h4⟩ := hp
        have hne : ¬ (p.1 = gs ∧ p.2 = cs) := fun ⟨e1, e2⟩ => e (Prod.ext e1 e2)
        rw [coinAt_update_coin, if_neg hne] at h1
        refine ⟨h1, h2, h3, ?_⟩
        rw [coinAt_update_coin] at h4
        by_cases h5 : p.1.take 1 = gs ∧ ([] : List E) = cs
        · rw [if_pos h5] at h4; exact absurd h4 (Option.some_ne_none _)
        · rw [if_neg h5] at h4; exact h4
    · exact Or.inr hp.1
  have hdis : Disjoint (pendH T') {p ∈ pendH T | p.1.take 1 = gs ∧ cs = []} := by
    rw [Set.disjoint_left]
    rintro p ⟨-, -, -, h4⟩ ⟨-, e1, e2⟩
    rw [coinAt_update_coin, if_pos ⟨e1, e2.symm⟩] at h4
    exact absurd h4 (Option.some_ne_none _)
  rw [← Set.encard_union_eq hdis]
  exact (Set.encard_le_encard hsub).trans (Set.encard_insert_le _ _)

/-- A new coin answer leaves at most one more pending guess of a point, beside those that it answers. -/
theorem pendZ_update (T : Tab (FsAns X E Dg nr)) (gs : List Dg) (cs : List E) (hc : coinAt T gs cs = none)
    (a : (Fin nr → E) × E) :
    (pendZ (update T (FsCall.coin gs cs) (some a))).encard +
      {p ∈ pendZ T | p.1.dropLast = gs ∧ p.2.dropLast = cs}.encard ≤ (pendZ T).encard + 1 := by
  set T' := update T (FsCall.coin gs cs) (some a)
  have hsub : pendZ T' ∪ {p ∈ pendZ T | p.1.dropLast = gs ∧ p.2.dropLast = cs} ⊆ insert (gs, cs) (pendZ T) := by
    rintro p (hp | hp)
    · by_cases e : p = (gs, cs)
      · exact Or.inl e
      · right
        obtain ⟨h1, h2, h3, h4, h5⟩ := hp
        have hne : ¬ (p.1 = gs ∧ p.2 = cs) := fun ⟨e1, e2⟩ => e (Prod.ext e1 e2)
        rw [coinAt_update_coin, if_neg hne] at h1
        refine ⟨h1, h2, h3, h4, ?_⟩
        rw [coinAt_update_coin] at h5
        by_cases h6 : p.1.dropLast = gs ∧ p.2.dropLast = cs
        · rw [if_pos h6] at h5; exact absurd h5 (Option.some_ne_none _)
        · rw [if_neg h6] at h5; exact h5
    · exact Or.inr hp.1
  have hdis : Disjoint (pendZ T') {p ∈ pendZ T | p.1.dropLast = gs ∧ p.2.dropLast = cs} := by
    rw [Set.disjoint_left]
    rintro p ⟨-, -, -, -, h5⟩ ⟨-, e1, e2⟩
    rw [coinAt_update_coin, if_pos ⟨e1, e2⟩] at h5
    exact absurd h5 (Option.some_ne_none _)
  rw [← Set.encard_union_eq hdis]
  exact (Set.encard_le_encard hsub).trans (Set.encard_insert_le _ _)

/-- The answers and last digests of a table number at most its entries. -/
theorem digAns_le (T : Tab (FsAns X E Dg nr)) : (digAns T).encard ≤ Tab.size T := by
  refine Set.encard_le_encard_of_injOn (f := fun d => if h : ∃ y, digAt T y = some d then FsCall.dig h.choose
    else FsCall.dig (.inr fun _ => 0)) (fun d hd => ?_) (fun d hd d' hd' e => ?_)
  · have hd1 : ∃ y, digAt T y = some d := hd
    simp only [Tab.dom, Set.mem_setOf_eq]
    rw [dif_pos hd1]
    have := hd1.choose_spec
    unfold digAt at this
    exact fun h0 => Option.some_ne_none _ (this.symm.trans h0)
  · have hd1 : ∃ y, digAt T y = some d := hd
    have hd2 : ∃ y, digAt T y = some d' := hd'
    simp only [dif_pos hd1, dif_pos hd2, FsCall.dig.injEq] at e
    have h1 := hd1.choose_spec
    have h2 := hd2.choose_spec
    rw [e] at h1
    rw [h1] at h2
    exact Option.some.inj h2

theorem lastDigs_le (T : Tab (FsAns X E Dg nr)) : (lastDigs T).encard ≤ Tab.size T := by
  refine Set.encard_le_encard_of_injOn (f := fun d => if h : ∃ gs cs, coinAt T gs cs ≠ none ∧ gs.getLast? = some d then
    FsCall.coin h.choose h.choose_spec.choose else FsCall.coin [] []) (fun d hd => ?_) (fun d hd d' hd' e => ?_)
  · have hd1 : ∃ gs cs, coinAt T gs cs ≠ none ∧ gs.getLast? = some d := hd
    simp only [Tab.dom, Set.mem_setOf_eq]
    rw [dif_pos hd1]
    exact hd1.choose_spec.choose_spec.1
  · have hd1 : ∃ gs cs, coinAt T gs cs ≠ none ∧ gs.getLast? = some d := hd
    have hd2 : ∃ gs cs, coinAt T gs cs ≠ none ∧ gs.getLast? = some d' := hd'
    simp only [dif_pos hd1, dif_pos hd2, FsCall.coin.injEq] at e
    have h1 := hd1.choose_spec.choose_spec.2
    have h2 := hd2.choose_spec.choose_spec.2
    rw [e.1] at h1
    rw [h1] at h2
    exact Option.some.inj h2

end Pending

section Lists
variable {E Dg : Type}

theorem gsOf_length (g : ℕ → Dg) (k : ℕ) : (gsOf g k).length = k + 1 := by simp [gsOf]
theorem csOf_length (h : E) (zs : ℕ → E) (k : ℕ) : (csOf h zs k).length = k := by
  unfold csOf; split_ifs with hk <;> simp <;> omega

theorem gsOf_succ (g : ℕ → Dg) (k : ℕ) : gsOf g (k + 1) = gsOf g k ++ [g (k + 1)] := by
  simp [gsOf, List.range_succ]

theorem csOf_succ (h : E) (zs : ℕ → E) (k : ℕ) (hk : 1 ≤ k) : csOf h zs (k + 1) = csOf h zs k ++ [zs (k - 1)] := by
  unfold csOf
  rw [if_neg (by omega), if_neg (by omega), show k + 1 - 1 = (k - 1) + 1 by omega, List.range_succ]
  simp

theorem gsOf_getLast (g : ℕ → Dg) (k : ℕ) : (gsOf g k).getLast? = some (g k) := by
  cases k with
  | zero => simp [gsOf]
  | succ k => rw [gsOf_succ]; simp

theorem gsOf_take (g : ℕ → Dg) (k : ℕ) : (gsOf g k).take 1 = gsOf g 0 := by
  simp [gsOf, List.take_one, List.range_succ_eq_map]

theorem gsOf_inj {g g' : ℕ → Dg} {k : ℕ} (e : gsOf g k = gsOf g' k) : ∀ i ≤ k, g i = g' i := by
  intro i hi
  have := List.getElem_of_eq e (show i < (gsOf g k).length by rw [gsOf_length]; omega)
  simpa [gsOf] using this

theorem csOf_inj {h h' : E} {zs zs' : ℕ → E} {k : ℕ} (hk : 1 ≤ k) (e : csOf h zs k = csOf h' zs' k) :
    h = h' ∧ ∀ i < k - 1, zs i = zs' i := by
  unfold csOf at e
  rw [if_neg (by omega), if_neg (by omega)] at e
  simp only [List.cons.injEq] at e
  refine ⟨e.1, fun i hi => ?_⟩
  have := List.getElem_of_eq e.2 (show i < ((List.range (k - 1)).map zs).length by simp; omega)
  simpa using this

end Lists

section Implications
variable {E K X Dg : Type} [Field E] [Fintype E] [CommRing K] [Fintype Dg] [Nonempty Dg]

/-- A new digest makes the table bad only if it meets an answer or a last digest of the table. -/
theorem bad_dig (φ : K →+* E) (nd : ℕ → E) (pr : List ℕ) (inst : X → FsInst K E) (T : Tab (FsAns X E Dg pr.length))
    (y : X ⊕ (ℕ → E)) (hy : digAt T y = none) (d : Dg) (hT : ¬ Bad φ nd pr inst T)
    (h' : Bad φ nd pr inst (update T (FsCall.dig y) (some d))) : d ∈ digAns T ∨ d ∈ lastDigs T := by
  rcases h' with ⟨y₁, y₂, d', hne, e₁, e₂⟩ | ⟨ℓ, hℓ, x, ms, g, w, zs, hin, hb⟩
  · rw [digAt_update_dig] at e₁ e₂
    by_cases h₁ : y₁ = y
    · rw [if_pos h₁] at e₁
      rw [if_neg (fun e => hne (h₁.trans e.symm))] at e₂
      exact Or.inl ⟨y₂, by rw [e₂, ← e₁]⟩
    · rw [if_neg h₁] at e₁
      by_cases h₂ : y₂ = y
      · rw [if_pos h₂] at e₂
        exact Or.inl ⟨y₁, by rw [e₁, ← e₂]⟩
      · rw [if_neg h₂] at e₂
        exact absurd (Or.inl ⟨y₁, y₂, d', hne, e₁, e₂⟩) hT
  · obtain ⟨h0, hms, ⟨z, hfirst⟩, hks⟩ := hin
    simp only [coinAt_update_dig] at hfirst hks
    by_cases hx : y = .inl x
    · subst hx
      rw [digAt_update_dig, if_pos rfl] at h0
      right
      exact ⟨gsOf g 0, [], by rw [hfirst]; simp, by rw [gsOf_getLast, Option.some.inj h0]⟩
    by_cases hm : ∃ i < ℓ, y = .inr (ms i)
    · obtain ⟨i, hi, rfl⟩ := hm
      have := hms i hi
      rw [digAt_update_dig, if_pos rfl] at this
      right
      obtain ⟨w', hw'⟩ := hks (i + 1) (by omega) (by omega)
      exact ⟨gsOf g (i + 1), _, by rw [hw']; simp, by rw [gsOf_getLast, Option.some.inj this]⟩
    · push Not at hm
      refine absurd (Or.inr ⟨ℓ, hℓ, x, ms, g, w, zs, ⟨?_, fun i hi => ?_, ⟨z, hfirst⟩, hks⟩, hb⟩) hT
      · rw [digAt_update_dig, if_neg (Ne.symm hx)] at h0; exact h0
      · have := hms i hi
        rw [digAt_update_dig, if_neg (Ne.symm (hm i hi))] at this; exact this

/-- A new coin answer makes the table bad only if it meets a pending guess, or if it is the last coin of a chain that it
takes from doomed to not doomed. -/
theorem bad_coin (φ : K →+* E) (nd : ℕ → E) (pr : List ℕ) (inst : X → FsInst K E) (T : Tab (FsAns X E Dg pr.length))
    (gs : List Dg) (cs : List E) (hc : coinAt T gs cs = none) (a : (Fin pr.length → E) × E) (hT : ¬ Bad φ nd pr inst T)
    (h' : Bad φ nd pr inst (update T (FsCall.coin gs cs) (some a))) :
    (cs = [] ∧ ∃ p ∈ pendH T, p.1.take 1 = gs ∧ p.2.head? = some (weights a.1 0)) ∨
    (∃ p ∈ pendZ T, p.1.dropLast = gs ∧ p.2.dropLast = cs ∧ p.2.getLast? = some a.2) ∨
    (∃ ℓ ≤ 5, ∃ x ms g w zs, InT pr.length (update T (FsCall.coin gs cs) (some a)) ℓ x ms g w zs ∧
      ChainBad φ nd pr inst ℓ x ms w zs ∧ gs = gsOf g ℓ ∧ cs = csOf (weights w 0) zs ℓ) := by
  rcases h' with ⟨y₁, y₂, d', hne, e₁, e₂⟩ | ⟨ℓ, hℓ, x, ms, g, w, zs, hin, hb⟩
  · rw [digAt_update_coin] at e₁ e₂
    exact absurd (Or.inl ⟨y₁, y₂, d', hne, e₁, e₂⟩) hT
  set h := weights w 0
  by_cases hk : ∃ k ≤ ℓ, gs = gsOf g k ∧ cs = csOf h zs k
  · obtain ⟨k, hkℓ, hgs, hcs⟩ := hk
    rcases (show k = ℓ ∨ k < ℓ by omega) with e | e
    · subst e; exact Or.inr (Or.inr ⟨k, hℓ, x, ms, g, w, zs, hin, hb, hgs, hcs⟩)
    · obtain ⟨h0, hms, ⟨z, hfirst⟩, hks⟩ := hin
      obtain ⟨w₁, hw₁⟩ := hks (k + 1) (by omega) (by omega)
      rw [coinAt_update_coin, if_neg (fun e' => by
        have := congrArg List.length e'.1; rw [hgs, gsOf_length, gsOf_length] at this; omega)] at hw₁
      by_cases k0 : k = 0
      · subst k0
        left
        refine ⟨by rw [hcs]; rfl, (gsOf g 1, csOf h zs 1), ⟨by rw [hw₁]; simp, gsOf_length _ _,
          show (csOf h zs 1).length = 1 from csOf_length _ _ _, ?_⟩,
          by rw [gsOf_take, hgs], ?_⟩
        · rw [gsOf_take, ← hgs]
          have hcs0 : cs = [] := by rw [hcs]; rfl
          rw [← hcs0]; exact hc
        · have ha : a = (w, z) := by
            rw [coinAt_update_coin, if_pos ⟨hgs.symm, by rw [hcs]; rfl⟩] at hfirst
            exact Option.some.inj hfirst
          simp [csOf, h, ha]
      · right; left
        have hzk := hks k (by omega) (by omega)
        obtain ⟨w₂, hw₂⟩ := hzk
        rw [coinAt_update_coin, if_pos ⟨hgs.symm, hcs.symm⟩] at hw₂
        refine ⟨(gsOf g (k + 1), csOf h zs (k + 1)), ⟨by rw [hw₁]; simp, by rw [csOf_length]; omega,
          by rw [csOf_length]; omega, by rw [gsOf_length, csOf_length], ?_⟩, ?_, ?_, ?_⟩
        · simp only
          rw [gsOf_succ, csOf_succ _ _ _ (by omega), List.dropLast_concat, List.dropLast_concat, ← hgs, ← hcs, hc]
        · simp only; rw [gsOf_succ, List.dropLast_concat, hgs]
        · simp only; rw [csOf_succ _ _ _ (by omega), List.dropLast_concat, hcs]
        · simp only; rw [csOf_succ _ _ _ (by omega), List.getLast?_concat, Option.some.inj hw₂]
  · push Not at hk
    obtain ⟨h0, hms, ⟨z, hfirst⟩, hks⟩ := hin
    refine absurd (Or.inr ⟨ℓ, hℓ, x, ms, g, w, zs, ⟨?_, fun i hi => ?_, ⟨z, ?_⟩, fun k h1 hkℓ => ?_⟩, hb⟩) hT
    · rw [digAt_update_coin] at h0; exact h0
    · have := hms i hi; rw [digAt_update_coin] at this; exact this
    · rw [coinAt_update_coin, if_neg (fun e => hk 0 (by omega) e.1.symm (by rw [← e.2]; rfl))] at hfirst; exact hfirst
    · obtain ⟨w', hw'⟩ := hks k h1 hkℓ
      rw [coinAt_update_coin, if_neg (fun e => hk k hkℓ e.1.symm e.2.symm)] at hw'
      exact ⟨w', hw'⟩

end Implications
end Nunatak.Engine.Check
