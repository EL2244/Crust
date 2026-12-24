import Seed.Proof.UniqueHit
/-! # Uniqueness: a second value needs a false fit, and false fits are rare -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Uq
open Classical Finset Setup
open scoped ENNReal
variable {F S U V P K Y : Type} [Field F] {p : Setup F S U V P} {xs : List (p.Call K)} {N : ℕ} {ε : ℝ}
variable {ω : p.Draws K Y} {σ σ' : p.State K} {C C' : Finset (S × V × F × F × K)}

/-- In a sound session, a key of the calls C or an honest key fits falsely. -/
def Bad (ω : p.Draws K Y) (σ : p.State K) (C : Finset (S × V × F × F × K)) : Prop :=
  ∃ s ∈ σ.sound, ∃ D X v j h k, σ.deal s = some D ∧ σ.fix s = some X ∧ j ∈ p.committee s ∧ h ∈ places D X j ∧
    ((s, v, j, h, k) ∈ C ∨ k = trueKey ω s v j h) ∧ Falsely ω s D X v j h k

theorem bad_of_otherValue {rule : Rule p K} (h : OtherValue (after rule xs) ω) :
    Bad ω (after rule xs) (padCalls xs) := by
  obtain ⟨s, hs, D, hD, X, hX, v, signers, J, ks, hsub, hq, hpass, hne⟩ := h
  have hb := ((inv_after xs s).2.1 D hD).2.2.1
  by_contra hno
  refine hne ((through_congr (fun j hj => ?_) 0).trans (through_poly (poly_point ω s D v) (by omega) 0))
  obtain ⟨⟨hJ, hn, hfit⟩, hask⟩ := hpass j hj
  refine read_true ?_ fun h hh => by_contra fun hg => hno ⟨s, hs, D, X, v, j, h, ks j h, hD, hX, hsub hj, hJ hh,
    .inl (asked_subset (hask h hh)), falsely_of (hfit h hh) hg⟩
  by_cases hT : j ∈ D.dealers
  · exact .inl (eq_of_subset_of_card_le (by simpa only [places, if_pos hT] using hJ) (by simp [hn, hT]))
  · exact .inr (by simp [hn, hT])

theorem first_hit {rule : Rule p K} (h : Bad ω (after rule xs) (padCalls xs)) : ∃ x ys, x :: ys <:+ xs ∧
    ¬ Bad ω (after rule ys) (padCalls ys) ∧ Bad ω (after rule (x :: ys)) (padCalls (x :: ys)) := by
  induction xs with
  | nil => obtain ⟨s, hs, -⟩ := h; simp [after, Tree.after] at hs
  | cons x xs ih =>
    by_cases e : Bad ω (after rule xs) (padCalls xs)
    · obtain ⟨y, ys, hs, hy⟩ := ih e
      exact ⟨y, ys, hs.trans (List.suffix_cons _ _), hy⟩
    · exact ⟨x, xs, List.suffix_refl _, e, h⟩

variable [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype Y] [Nonempty Y]

/-- The keys that wait for their session's coin: calls made so far, and those of honest parties. -/
def waiting (N : ℕ) (σ : p.State K) (C : Finset (S × V × F × F × K)) : ℕ :=
  #{t ∈ C | σ.fix t.1 = none} + #{s | σ.fix s = none} * (Fintype.card V * N ^ 2)

/-- A call other than a valid record of files keeps the records of files and the sound sessions. -/
theorem fix_or_same (rule : Rule p K) (x : p.Call K) (xs : List (p.Call K)) :
    ((after rule (x :: xs)).fix = (after rule xs).fix ∧ (after rule (x :: xs)).sound = (after rule xs).sound) ∨
    ∃ s X, x = .fix s X ∧ (after rule xs).deal s ≠ none ∧ (after rule xs).fix s = none ∧ FixOk (after rule xs) s X ∧
      (after rule (x :: xs)).fix = Function.update (after rule xs).fix s X ∧
      (after rule (x :: xs)).sound = if #(corruptIn (after rule xs) s) ≤ p.f s then insert s (after rule xs).sound
        else (after rule xs).sound := by
  rcases after_cons (rule := rule) (x := x) (xs := xs) with e | e <;> rw [e]
  swap
  · exact .inl ⟨rfl, rfl⟩
  cases x with
  | fix s X =>
    by_cases hc : (after rule xs).deal s ≠ none ∧ (after rule xs).fix s = none ∧ FixOk (after rule xs) s X
    · exact .inr ⟨s, X, rfl, hc.1, hc.2.1, hc.2.2, by simp only [move, if_pos hc], by simp only [move, if_pos hc]⟩
    · exact .inl (by simp only [move, if_neg hc, and_self])
  | _ => refine .inl ?_; constructor <;> simp only [move] <;> split_ifs <;> rfl

theorem sound_fixed {rule : Rule p K} {s : S} (h : s ∈ (after rule xs).sound) : (after rule xs).fix s ≠ none := by
  induction xs with
  | nil => simp [after, Tree.after] at h
  | cons x xs ih =>
    rcases fix_or_same rule x xs with ⟨e1, e2⟩ | ⟨s', X, -, -, -, -, e1, e2⟩
    · rw [e1]; exact ih (e2 ▸ h)
    · rw [e1]
      by_cases e : s = s'
      · simp [e]
      · rw [Function.update_of_ne e]
        rw [e2] at h
        split_ifs at h
        · exact ih ((mem_insert.1 h).resolve_left e)
        · exact ih h

theorem deal_back {rule : Rule p K} {x : p.Call K} {s : S} {D : p.Deal} (hd : (after rule xs).deal s ≠ none)
    (h : (after rule (x :: xs)).deal s = some D) : (after rule xs).deal s = some D := by
  obtain ⟨D', hD'⟩ := Option.ne_none_iff_exists'.1 hd
  rw [hD', ← h, (le_cons x xs).2.1 s D' hD']

theorem hit_le (hp : p.Ok N ε) (rule : Rule p K) (real : Bool) (x : p.Call K) (A : Finset (p.Draws K Y))
    (hA : Shut rule real xs A) : ∃ m : ℕ,
    (#{ω ∈ A | ¬ Bad ω (after rule xs) (padCalls xs) ∧ Bad ω (after rule (x :: xs)) (padCalls (x :: xs))} : ℝ≥0∞) ≤
      m * ENNReal.ofReal ε * #A ∧ m + waiting N (after rule (x :: xs)) (padCalls (x :: xs)) ≤
        waiting N (after rule xs) (padCalls xs) + (show Bool from x matches .hashPad ..).toNat := by
  rcases fix_or_same rule x xs with ⟨e1, e2⟩ | ⟨s, X, rfl, hd, hX, hok, e1, e2⟩
  · have back : ∀ ω : p.Draws K Y, Bad ω (after rule (x :: xs)) (padCalls (x :: xs)) → Bad ω (after rule xs) (padCalls (x :: xs)) :=
      fun ω hb => by
        obtain ⟨s, hs, D, X, v, j, h, k, hD, hX, hr⟩ := hb
        rw [e1] at hX
        exact ⟨s, e2 ▸ hs, D, X, v, j, h, k, deal_back ((inv_after xs s).2.2 X hX).2 hD, hX, hr⟩
    by_cases hC : padCalls (x :: xs) = padCalls xs
    · refine ⟨0, ?_, by simp [waiting, e1, hC]⟩
      rw [filter_eq_empty_iff.2 fun ω _ e => e.1 (hC ▸ back ω e.2)]
      simp
    obtain ⟨s, v, j, h, k, rfl⟩ : ∃ s v j h k, x = .hashPad s v j h k := by
      cases x <;> first | exact ⟨_, _, _, _, _, rfl⟩ | exact absurd rfl hC
    have hx : (s, v, j, h, k) ∉ padCalls xs := fun e => hC (insert_eq_of_mem e)
    have key : ∀ ω : p.Draws K Y, ¬ Bad ω (after rule xs) (padCalls xs) →
        Bad ω (after rule xs) (padCalls (.hashPad s v j h k :: xs)) →
        ∃ D X, (after rule xs).deal s = some D ∧ (after rule xs).fix s = some X ∧ k ≠ trueKey ω s v j h ∧
          Falsely ω s D X v j h k := fun ω hn ⟨s', hs, D, X, v', j', h', k', hD, hX, hj, hh, ha, hb⟩ => by
      have h1 : ¬ ((s', v', j', h', k') ∈ padCalls xs ∨ k' = trueKey ω s' v' j' h') := fun ha' =>
        hn ⟨s', hs, D, X, v', j', h', k', hD, hX, hj, hh, ha', hb⟩
      rw [not_or] at h1
      obtain e := (mem_insert.1 (ha.resolve_right h1.2)).resolve_right h1.1
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e
      exact ⟨D, X, hD, hX, h1.2, hb⟩
    rcases hf : (after rule xs).fix s with _ | X
    · refine ⟨0, ?_, ?_⟩
      · rw [filter_eq_empty_iff.2 fun ω _ e => ?_]
        · simp
        · obtain ⟨D, X, -, hX, -⟩ := key ω e.1 (back ω e.2)
          simp [hf] at hX
      · simp only [waiting, e1, padCalls, filter_insert, hf, if_true, Bool.toNat_true, zero_add]
        have := card_insert_le (s, v, j, h, k) {t ∈ padCalls xs | (after rule xs).fix t.1 = none}
        omega
    · obtain ⟨D, hD⟩ := Option.ne_none_iff_exists'.1 ((inv_after xs s).2.2 X hf).2
      refine ⟨1, le_trans (Nat.cast_le.2 (card_le_card fun ω hω => ?_))
        (late_le (D := D) (X := X) hp real hx A hA), ?_⟩
      · obtain ⟨hω, hn, hy⟩ := mem_filter.1 hω
        obtain ⟨D', X', hD', hX', hb⟩ := key ω hn (back ω hy)
        obtain rfl : D = D' := Option.some.inj (hD.symm.trans hD')
        obtain rfl : X = X' := Option.some.inj (hf.symm.trans hX')
        exact mem_filter.2 ⟨hω, hb⟩
      · simp only [waiting, e1, padCalls, filter_insert, hf, reduceCtorEq, if_false, Bool.toNat_true]
        omega
  · obtain ⟨D, hD⟩ := Option.ne_none_iff_exists'.1 hd
    set T : Finset (S × V × F × F × K) := {t ∈ padCalls xs | t.1 = s}
    have hw : #T + Fintype.card V * N ^ 2 + waiting N (after rule (.fix s X :: xs)) (padCalls (.fix s X :: xs)) ≤
        waiting N (after rule xs) (padCalls xs) := by
      have h1 : #T + #{t ∈ padCalls xs | Function.update (after rule xs).fix s X t.1 = none} ≤
          #{t ∈ padCalls xs | (after rule xs).fix t.1 = none} := by
        rw [← card_union_of_disjoint (disjoint_left.2 fun t ht ht' => by
          have := (mem_filter.1 ht').2
          simp [(mem_filter.1 ht).2] at this)]
        refine card_le_card fun t ht => ?_
        rcases mem_union.1 ht with ht | ht
        · exact mem_filter.2 ⟨(mem_filter.1 ht).1, (mem_filter.1 ht).2 ▸ hX⟩
        · obtain ⟨ha, hf⟩ := mem_filter.1 ht
          by_cases e : t.1 = s
          · simp [e] at hf
          · exact mem_filter.2 ⟨ha, by simpa [Function.update_of_ne e] using hf⟩
      have h2 : #{s' | Function.update (after rule xs).fix s X s' = none} + 1 ≤ #{s' | (after rule xs).fix s' = none} := by
        refine card_lt_card ⟨fun s' hs' => ?_, fun hh => ?_⟩
        · have := (mem_filter.1 hs').2
          by_cases e : s' = s
          · simp [e] at this
          · simpa [Function.update_of_ne e] using this
        · simpa using hh (mem_filter.2 ⟨mem_univ s, hX⟩)
      have h3 := Nat.mul_le_mul_right (Fintype.card V * N ^ 2) h2
      simp only [waiting, e1, padCalls]
      rw [add_mul, one_mul] at h3
      omega
    have key : ∀ ω : p.Draws K Y, ¬ Bad ω (after rule xs) (padCalls xs) →
        Bad ω (after rule (.fix s X :: xs)) (padCalls (.fix s X :: xs)) → #(corruptIn (after rule xs) s) ≤ p.f s ∧
          ∃ t ∈ cands ω s D X T, Falsely ω s D X t.1 t.2.1 t.2.2.1 t.2.2.2 :=
      fun ω hn ⟨s', hs, D', X', v, j, h, k, hD', hX', hj, hh, ha, hb⟩ => by
        rw [e1] at hX'
        rw [e2] at hs
        by_cases e : s' = s
        · subst e
          obtain rfl : D = D' := Option.some.inj (hD.symm.trans (deal_back hd hD'))
          obtain rfl : X = X' := by simpa using hX'
          refine ⟨by_contra fun hf => sound_fixed (by rwa [if_neg hf] at hs) hX, (v, j, h, k), mem_union.2 (ha.imp
            (fun ha => mem_image.2 ⟨_, mem_filter.2 ⟨ha, rfl⟩, rfl⟩) fun ha => mem_image.2 ⟨(v, j, h), ?_, by rw [ha]⟩), hb⟩
          simp only [mem_product, mem_univ, true_and, mem_biUnion, mem_image]
          exact ⟨j, hj, h, hh, rfl⟩
        · rw [Function.update_of_ne e] at hX'
          refine (hn ⟨s', ?_, D', X', v, j, h, k, deal_back ((inv_after xs s').2.2 X' hX').2 hD', hX', hj, hh, ha,
            hb⟩).elim
          split_ifs at hs
          · exact (mem_insert.1 hs).resolve_left e
          · exact hs
    refine ⟨#T + Fintype.card V * N ^ 2, ?_, hw.trans (Nat.le_add_right _ _)⟩
    by_cases hf : #(corruptIn (after rule xs) s) ≤ p.f s
    · refine le_trans (Nat.cast_le.2 (card_le_card fun ω hω => ?_)) (early_le hp real hX hD hf hok.1 T A hA)
      obtain ⟨hω, hn, hy⟩ := mem_filter.1 hω
      exact mem_filter.2 ⟨hω, (key ω hn hy).2⟩
    · rw [filter_eq_empty_iff.2 fun ω _ e => hf (key ω e.1 e.2).1]
      simp
end Seed.Uq

namespace Seed.Setup
open Uq Classical
open scoped ENNReal
variable {F S U V P K Y : Type} [Field F] {p : Setup F S U V P} {N : ℕ} {ε : ℝ}
variable [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype Y] [Nonempty Y]

theorem unique (hp : p.Ok N ε) : p.Unique K Y N ε := fun rule real 𝒜 n hn => by
  have := Tree.hits_le (rep (Y := Y) rule real)
    (fun ω xs x => ¬ Bad ω (after rule xs) (padCalls xs) ∧ Bad ω (after rule (x :: xs)) (padCalls (x :: xs)))
    (fun _ _ => False) (fun xs => waiting N (after rule xs) (padCalls xs) * ENNReal.ofReal ε) (· matches .hashPad ..)
    (ENNReal.ofReal ε) (fun xs x A hA => by
      obtain ⟨m, h1, h2⟩ := hit_le hp rule real x A (.of_whole hA)
      refine (add_le_add (le_of_eq_of_le (by congr!) h1) le_rfl).trans ?_
      rw [← add_mul, ← add_mul, ← add_mul]
      gcongr ?_ * _ * _
      exact_mod_cast h2) (fun xs A _ => by simp) 𝒜 n hn
  have e := Tree.chance_eq (fun x σ => step σ rule x) {} (fun ω σ x => reply σ real ω x) 𝒜
    fun _ (ω : p.Draws K Y) σ => OtherValue σ ω
  refine e.trans_le ?_
  have h := (Tree.prob_mono (rep (Y := Y) rule real) 𝒜 (E := fun _ ω xs => OtherValue (after rule xs) ω)
    fun _ ω xs h => .inr (first_hit (bad_of_otherValue h))).trans this
  have w : waiting N (after rule ([] : List (p.Call K))) (padCalls ([] : List (p.Call K))) =
      Fintype.card S * Fintype.card V * N ^ 2 := by
    simp [waiting, after, Tree.after, padCalls, mul_assoc]
  rw [w, ← add_mul, ← Nat.cast_add, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at h
  refine (ENNReal.toReal_le_of_le_ofReal (mul_nonneg (Nat.cast_nonneg _) hp.1) h).trans_eq ?_
  push_cast
  ring
end Seed.Setup
