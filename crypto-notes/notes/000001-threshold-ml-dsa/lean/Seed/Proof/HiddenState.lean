import Seed.Statement.Game
import Seed.Proof.Tree
/-! # What the calls fix: facts on the states of the game -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Setup.Hide
open Classical Finset Common
variable {F S U V P K : Type} [Field F] {p : Setup F S U V P}

/-- The state that the calls xs leave, newest call first. -/
abbrev after (xs : List (p.Call K)) : p.State K := Tree.after (fun x σ => step σ Safe x) {} xs

/-- What later states keep. -/
structure Grows (σ σ' : p.State K) : Prop where
  corrupt : σ.corrupt ⊆ σ'.corrupt
  deal : ∀ s D, σ.deal s = some D → σ'.deal s = some D
  fix : ∀ s X, σ.fix s = some X → σ'.fix s = some X
  votes : σ.votes ⊆ σ'.votes
  tails : σ.tails ⊆ σ'.tails
  seedTests : σ.seedTests ⊆ σ'.seedTests
  tailTests : σ.tailTests ⊆ σ'.tailTests
  exposed : ∀ s, σ.exposed s ⊆ σ'.exposed s
  exposedTail : ∀ s, σ.exposedTail s ⊆ σ'.exposedTail s

theorem Grows.rfl (σ : p.State K) : Grows σ σ := by constructor <;> simp
theorem Grows.trans {a b c : p.State K} (h : Grows a b) (h' : Grows b c) : Grows a c :=
  ⟨h.1.trans h'.1, fun s D e => h'.2 s D (h.2 s D e), fun s X e => h'.3 s X (h.3 s X e), h.4.trans h'.4,
    h.5.trans h'.5, h.6.trans h'.6, h.7.trans h'.7, fun s => (h.8 s).trans (h'.8 s), fun s => (h.9 s).trans (h'.9 s)⟩

theorem grows_move (σ : p.State K) (x : p.Call K) : Grows σ (move σ x) := by
  cases x with
  | deal s D =>
    simp only [move]
    split_ifs with hc
    · refine ⟨subset_rfl, fun s' D' h => ?_, fun _ _ h => h, subset_rfl, subset_rfl, subset_rfl, subset_rfl,
        fun _ => subset_rfl, fun _ => subset_rfl⟩
      have : s' ≠ s := fun e => by subst e; simp [h] at hc
      simp [Function.update_of_ne this, h]
    · exact .rfl σ
  | fix s X =>
    simp only [move]
    by_cases hc : σ.deal s ≠ none ∧ σ.fix s = none ∧ FixOk σ s X
    · rw [if_pos hc]
      refine ⟨subset_rfl, fun _ _ h => h, fun s' X' h => ?_, subset_rfl, subset_rfl, subset_rfl, subset_rfl,
        fun _ => subset_rfl, fun _ => subset_rfl⟩
      have : s' ≠ s := fun e => by subst e; simp [h] at hc
      simp [Function.update_of_ne this, h]
    · rw [if_neg hc]; exact .rfl σ
  | _ => simp only [move]; (try split_ifs) <;> constructor <;> simp [subset_insert]

theorem grows_step (σ : p.State K) (x : p.Call K) : Grows σ (step σ Safe x) := by
  unfold step
  split_ifs
  · exact grows_move σ x
  · exact .rfl σ

theorem grows {xs ys : List (p.Call K)} (hs : ys <:+ xs) : Grows (after ys) (after xs) := by
  obtain ⟨l, rfl⟩ := hs
  induction l with
  | nil => exact .rfl _
  | cons x l ih => exact ih.trans (grows_step _ x)

theorem Grows.known {σ σ' : p.State K} (h : Grows σ σ') {n : Name F S P} (hn : Known σ n) : Known σ' n := by
  cases n with
  | own a => exact h.corrupt hn
  | capsule s j k => exact hn.imp (h.corrupt ·) (h.exposed s ·)

theorem corruptIn_mono {σ σ' : p.State K} (h : σ.corrupt ⊆ σ'.corrupt) (s : S) : corruptIn σ s ⊆ corruptIn σ' s :=
  fun _ hj => mem_filter.2 ⟨(mem_filter.1 hj).1, h (mem_filter.1 hj).2⟩

/-- What each state of a run meets on erasure and exposure. -/
structure Wipes (σ : p.State K) : Prop where
  cleared : ∀ s, σ.cleared s ⊆ σ.wiped s
  sub : ∀ s, σ.exposed s ⊆ σ.exposedTail s
  cor : ∀ s, σ.exposedTail s ⊆ corruptIn σ s

theorem Wipes.move {σ : p.State K} (h : Wipes σ) (x : p.Call K) : Wipes (move σ x) := by
  cases x with
  | corrupt a =>
    refine ⟨h.cleared, fun s j hj => ?_, fun s j hj => ?_⟩
    · rcases mem_union.1 hj with e | e
      · exact mem_union_left _ (h.sub s e)
      · obtain ⟨h1, h2⟩ := mem_filter.1 e
        exact mem_union_right _ (mem_filter.2 ⟨mem_sdiff.2 ⟨(mem_sdiff.1 h1).1,
          fun c => (mem_sdiff.1 h1).2 (h.cleared s c)⟩, h2⟩)
    · rcases mem_union.1 hj with e | e
      · exact corruptIn_mono (σ' := Setup.move σ (.corrupt a)) (subset_insert _ _) s (h.cor s e)
      · obtain ⟨h1, h2⟩ := mem_filter.1 e
        exact mem_filter.2 ⟨(mem_sdiff.1 h1).1, h2 ▸ mem_insert_self _ _⟩
  | erase s j all =>
    simp only [Setup.move]
    refine ⟨fun s' => ?_, h.sub, h.cor⟩
    by_cases e : s' = s
    · subst e
      cases all
      · simpa using (h.cleared s').trans (subset_insert _ _)
      · simpa using insert_subset_insert j (h.cleared s')
    · cases all <;> simpa [Function.update_of_ne e] using h.cleared s'
  | _ => simp only [Setup.move]; (try split_ifs) <;> first | exact h | exact ⟨h.1, h.2, h.3⟩

/-- What each state of a run meets on records, votes and tests. -/
structure Inv (σ : p.State K) : Prop where
  wipes : Wipes σ
  deal : ∀ s D, σ.deal s = some D → D.dealers ⊆ p.committee s ∧ D.base ⊆ D.dealers ∧ #D.base = p.T s ∧
    D.forged ⊆ corruptIn σ s
  fix : ∀ s X, σ.fix s = some X → X.listed ⊆ p.committee s
  votes : ∀ s v j, (s, v, j) ∈ σ.votes → j ∈ p.committee s
  apart : ∀ y ∈ σ.tails, y ∉ σ.tailTests
  seeds : ∀ y ∈ σ.seedTests, σ.deal y.1 ≠ none
  tails : ∀ y ∈ σ.tailTests, σ.deal y.1 ≠ none

theorem Inv.move {σ : p.State K} (h : Inv σ) (x : p.Call K) : Inv (move σ x) := by
  have g := grows_move σ x
  have keepDeal : ∀ s, σ.deal s ≠ none → (Setup.move σ x).deal s ≠ none := fun s hf => by
    obtain ⟨X, hX⟩ := Option.ne_none_iff_exists'.1 hf
    rw [g.deal s X hX]; simp
  refine ⟨h.wipes.move x, fun s D hD => ?_, fun s X hX => ?_, fun s v j hv => ?_, fun y hy hy' => ?_,
    fun y hy => ?_, fun y hy => ?_⟩
  · have old : σ.deal s = some D → D.dealers ⊆ p.committee s ∧ D.base ⊆ D.dealers ∧ #D.base = p.T s ∧
        D.forged ⊆ corruptIn (Setup.move σ x) s := fun e =>
      let ⟨a, b, c, d⟩ := h.deal s D e; ⟨a, b, c, d.trans (corruptIn_mono g.corrupt s)⟩
    cases x with
    | deal s' D' =>
      by_cases hc : σ.deal s' = none ∧ DealOk σ s' D'
      · by_cases e : s = s'
        · subst e
          have : D' = D := by simpa [Setup.move, hc] using hD
          subst this
          obtain ⟨a, b, c, d⟩ := hc.2
          exact ⟨a, b, c, d.trans (corruptIn_mono g.corrupt s)⟩
        · exact old (by simpa [Setup.move, hc, Function.update_of_ne e] using hD)
      · exact old (by simpa only [Setup.move, if_neg hc] using hD)
    | _ => exact old (by revert hD; simp only [Setup.move]; (try split_ifs) <;> exact id)
  · have old : σ.fix s = some X → X.listed ⊆ p.committee s := h.fix s X
    cases x with
    | fix s' X' =>
      by_cases hc : σ.deal s' ≠ none ∧ σ.fix s' = none ∧ FixOk σ s' X'
      · by_cases e : s = s'
        · subst e
          have : X' = X := by simpa [Setup.move, if_pos hc] using hX
          subst this
          exact hc.2.2.1
        · exact old (by simpa [Setup.move, if_pos hc, Function.update_of_ne e] using hX)
      · exact old (by simpa only [Setup.move, if_neg hc] using hX)
    | _ => exact old (by revert hX; simp only [Setup.move]; (try split_ifs) <;> exact id)
  · cases x with
    | vote s' v' j' =>
      simp only [Setup.move] at hv
      split_ifs at hv with hc
      · rcases mem_insert.1 hv with e | hv
        · cases e; exact hc.2
        · exact h.votes s v j hv
      · exact h.votes s v j hv
    | _ => exact h.votes s v j (by revert hv; simp only [Setup.move]; (try split_ifs) <;> exact id)
  · cases x with
    | tail s v =>
      simp only [Setup.move] at hy hy'
      split_ifs at hy hy' with hc
      · rcases mem_insert.1 hy with e | hy
        · exact hc.2 (e ▸ hy')
        · exact h.apart y hy hy'
      · exact h.apart y hy hy'
    | testTail s v =>
      simp only [Setup.move] at hy hy'
      split_ifs at hy hy' with hc
      · rcases mem_insert.1 hy' with e | hy'
        · exact hc.2 (e ▸ hy)
        · exact h.apart y hy hy'
      · exact h.apart y hy hy'
    | _ =>
      exact h.apart y (by revert hy; simp only [Setup.move]; (try split_ifs) <;> exact id)
        (by revert hy'; simp only [Setup.move]; (try split_ifs) <;> exact id)
  · cases x with
    | testSeed s v =>
      refine keepDeal _ ?_
      simp only [Setup.move] at hy
      split_ifs at hy with hc
      · rcases mem_insert.1 hy with e | hy
        · exact e ▸ hc
        · exact h.seeds y hy
      · exact h.seeds y hy
    | _ => exact keepDeal _ (h.seeds y (by revert hy; simp only [Setup.move]; (try split_ifs) <;> exact id))
  · cases x with
    | testTail s v =>
      refine keepDeal _ ?_
      simp only [Setup.move] at hy
      split_ifs at hy with hc
      · rcases mem_insert.1 hy with e | hy
        · exact e ▸ hc.1
        · exact h.tails y hy
      · exact h.tails y hy
    | _ => exact keepDeal _ (h.tails y (by revert hy; simp only [Setup.move]; (try split_ifs) <;> exact id))

theorem inv (xs : List (p.Call K)) : Inv (after xs) := by
  induction xs with
  | nil => exact ⟨⟨by simp [Tree.after], by simp [Tree.after], by simp [Tree.after]⟩,
      by simp [Tree.after], by simp [Tree.after], by simp [Tree.after], by simp [Tree.after], by simp [Tree.after],
      by simp [Tree.after]⟩
  | cons x xs ih =>
    show Inv (step (after xs) Safe x)
    unfold step
    split_ifs
    · exact ih.move x
    · exact ih

theorem safe (xs : List (p.Call K)) : (∀ y ∈ (after xs).seedTests, Safe (after xs) y.1 (p.row y.2) false) ∧
    ∀ y ∈ (after xs).tailTests, Safe (after xs) y.1 y.2 true := by
  induction xs with
  | nil => simp [Tree.after]
  | cons x xs ih =>
    show (∀ y ∈ (step (after xs) Safe x).seedTests, Safe (step (after xs) Safe x) y.1 (p.row y.2) false) ∧
      ∀ y ∈ (step (after xs) Safe x).tailTests, Safe (step (after xs) Safe x) y.1 y.2 true
    unfold step
    split_ifs with hc
    · exact hc
    · exact ih

/-- A held record of files came from one call, before which none was held. -/
theorem fix_origin {xs : List (p.Call K)} {s : S} {X : p.Fix K} (h : (after xs).fix s = some X) :
    ∃ ys, .fix s X :: ys <:+ xs ∧ (after ys).fix s = none ∧ (after (.fix s X :: ys)).fix s = some X := by
  induction xs with
  | nil => simp [Tree.after] at h
  | cons x xs ih =>
    by_cases hx : (after xs).fix s = none
    · have e : x = .fix s X := by
        have h' : (step (after xs) Safe x).fix s = some X := h
        unfold step at h'
        split_ifs at h'
        · cases x with
          | fix s' X' =>
            by_cases hc : (after xs).deal s' ≠ none ∧ (after xs).fix s' = none ∧ FixOk (after xs) s' X'
            · by_cases e : s = s'
              · subst e
                have : X' = X := by simpa [move, if_pos hc] using h'
                rw [this]
              · simp [move, if_pos hc, Function.update_of_ne e, hx] at h'
            · simp [move, if_neg hc, hx] at h'
          | _ => exfalso; revert h'; simp only [move]; (try split_ifs) <;> simp [hx]
        · simp [hx] at h'
      subst e
      exact ⟨xs, List.suffix_rfl, hx, h⟩
    · obtain ⟨X', hX'⟩ := Option.ne_none_iff_exists'.1 hx
      have : some X' = some X := ((grows_step _ x).fix s X' hX').symm.trans h
      obtain ⟨ys, h1, h2⟩ := ih (hX'.trans this)
      exact ⟨ys, h1.trans (List.suffix_cons x xs), h2⟩
end Seed.Setup.Hide
