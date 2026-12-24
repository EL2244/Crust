import MoulinHelped.Proof.Selection.MidPost
import MoulinHelped.Witness.Controls.JudgePlan
open MoulinMajority
noncomputable section
namespace MoulinHelped.Ablation.Judge
open Classical Finset
variable {G : Setup}

theorem coverNil : CoverNil := by
  intro G z n
  cases h : z.cover [] n with
  | some U =>
    have hU := (z.least [] n).1 U (by simp [h])
    have h0 : #U ≤ 0 := hU.1.2 ∅ (fun e he => by simp at he)
    have hU0 : U = ∅ := card_eq_zero.1 (by omega)
    subst hU0
    have : (0 : ℤ) ≤ n := by simpa using hU.2
    simp [this]
  | none =>
    have := (z.least [] n).2 h ∅ (fun e he => by simp at he)
    simp only [card_empty, Nat.cast_zero] at this
    simp [show ¬ (0 : ℤ) ≤ n by omega]

def coverPref (W : Finset (Party G)) (l : List (Finset (Party G))) (n : ℤ) : Option (Finset (Party G)) :=
  if IsLeastCover l.toFinset W ∧ (#W : ℤ) ≤ n then some W
  else if h : ∃ U, IsLeastCover l.toFinset U ∧ (#U : ℤ) ≤ n then some h.choose else none
def pairsAny (U : Finset (Party G)) (l : List (Finset (Party G))) : List (Finset (Party G)) :=
  if h : ∃ M : List (Finset (Party G)), M ⊆ l ∧ M.Pairwise Disjoint ∧ ∀ i ∈ U, ∃ e ∈ M, i ∈ e then h.choose else []

theorem pairsAny_spec {l : List (Finset (Party G))} {U : Finset (Party G)} (h2 : ∀ e ∈ l, #e = 2)
    (hU : IsLeastCover l.toFinset U) :
    pairsAny U l ⊆ l ∧ (pairsAny U l).Pairwise Disjoint ∧ ∀ i ∈ U, ∃ e ∈ pairsAny U l, i ∈ e := by
  obtain ⟨M, hM, hpd, hcov⟩ := cover_matching l.toFinset (fun e he => h2 e (List.mem_toFinset.1 he)) U hU
  have hex : ∃ M : List (Finset (Party G)), M ⊆ l ∧ M.Pairwise Disjoint ∧ ∀ i ∈ U, ∃ e ∈ M, i ∈ e := by
    refine ⟨M.toList, fun e he => List.mem_toFinset.1 (hM (mem_toList.1 he)), ?_, fun i hi => ?_⟩
    · exact (nodup_toList M).pairwise_of_forall_ne fun a ha b hb hab => hpd (mem_toList.1 ha) (mem_toList.1 hb) hab
    · obtain ⟨e, he, hie⟩ := mem_biUnion.1 (hcov hi)
      exact ⟨e, mem_toList.2 he, hie⟩
  unfold pairsAny; rw [dif_pos hex]; exact hex.choose_spec

def searchPref (W : Finset (Party G)) : Search G where
  cover := coverPref W
  pairs := pairsAny
  least := fun l n => by
    refine ⟨fun U hU => ?_, fun h U hU => ?_⟩
    · unfold coverPref at hU
      split_ifs at hU with h1 h2
      · simp only [Option.mem_def, Option.some.injEq] at hU; subst hU; exact h1
      · simp only [Option.mem_def, Option.some.injEq] at hU; subst hU; exact h2.choose_spec
      · simp at hU
    · by_contra hn; push Not at hn
      obtain ⟨U', hU', hle⟩ := exists_leastCover_le l.toFinset U hU
      unfold coverPref at h
      split_ifs at h with h1 h2
      exact h2 ⟨U', hU', by omega⟩
  holds := fun _ _ h2 hU => pairsAny_spec h2 hU

theorem prefer : Prefer := fun G W => ⟨searchPref W, fun l n hW hn => by
  show coverPref W l n = some W
  unfold coverPref; rw [if_pos ⟨hW, hn⟩]⟩

theorem prep_nil (ρ : ℕ) {p : Selector G} (h : p.suspects = []) :
    p.prep ρ = { p with wide := p.wide ∧ 2 * p.blamed.length < G.f ρ } := by
  unfold Selector.prep; simp [h]

theorem outOf_plain (ρ : ℕ) (z : Search G) {p : Selector G} (hq : p.queue = []) (hs : p.suspects = []) :
    ({ p with wide := p.wide ∧ 2 * p.blamed.length < G.f ρ } : Selector G).outOf ρ z = p.blamed.toFinset := by
  unfold Selector.outOf; simp [hq, hs, leave]

theorem pickPlain : PickPlain := by
  intro G ρ p z hp hq hs hst hn
  rw [pick_split]
  simp only [prep_nil ρ hs, outOf_plain ρ z hq hs]
  simp [Selector.cand, hp, among, apart, places, hst, Option.filter]
  rw [coverNil, if_pos (by omega)]
  simp [Bound.pairs_nil]

theorem pickNone : PickNone := by
  intro G ρ p z hp hq hs hn
  rw [pick_split]
  simp only [prep_nil ρ hs, outOf_plain ρ z hq hs]
  simp [Selector.cand, hp, among, apart, places, Option.filter]
  rw [coverNil, if_neg (by omega)]
  simp

theorem rost43_on : (rost 4 3).members 0 = univ := by ext j; simp [Setup.members]

theorem least_one : IsLeastCover ([{0, 1}] : List (Finset (Party (rost 4 3)))).toFinset {1} := by
  refine ⟨fun e he => ?_, fun W hW => ?_⟩
  · simp only [List.toFinset_cons, List.toFinset_nil, insert_empty, mem_singleton] at he
    subst he; exact ⟨1, by simp⟩
  · obtain ⟨i, hi⟩ := hW {0, 1} (by simp)
    rw [card_singleton]; exact card_pos.2 ⟨i, (mem_inter.1 hi).2⟩

theorem pickPair : PickPair := by
  intro q z hp hq hs hn hst hw hz
  rw [pick_split]
  have hout : (q.prep 0).outOf 0 z = ∅ := by rw [prep_nil 0 hs, outOf_plain 0 z hq hs, hn]; rfl
  have hpp : (q.prep 0).disputes = [{0, 1}] := by rw [prep_pairs, hp]
  have hwd : (q.prep 0).wide = true := by rw [prep_nil 0 hs]; simp [hw, hn]
  have hst' : (q.prep 0).stuck = false := by rw [prep_stuck, hst]
  have ham : among [{0, 1}] (∅ : Finset (Party (rost 4 3))) = [{0, 1}] := by simp [among]
  have hap : apart [{0, 1}] = ([{0, 1}] : List (Finset (Party (rost 4 3)))) := by simp [apart]
  have hc1 : (q.prep 0).cand 0 z ∅ 1 = none := by
    have hr : among [{0, 1}] (({0, 1} : Finset (Party (rost 4 3))) ∪ ∅) = [] := by simp [among]
    simp only [Selector.cand, hpp, ham, hap, List.take, List.foldr, hr]
    rw [coverNil]; simp [places, rost43_on, Setup.minBatch]
  have hc0 : (q.prep 0).cand 0 z ∅ 0 = some ([] ++ z.pairs {1} [{0, 1}], (univ \ (∅ ∪ {1} ∪ ∅)).sort (· ≤ ·)) := by
    simp only [Selector.cand, hpp, ham, hap, List.take_zero, List.foldr_nil]
    rw [hz _ _ least_one (by simp [places, rost43_on, Setup.minBatch])]
    simp [rost43_on]
  simp only [hout, hpp, hwd, hst', ham, hap]
  simp [List.range_succ, hc1, hc0, Option.filter]
  have hset : (univ \ {1} : Finset (Party (rost 4 3))) = insert 0 (insert 2 {3}) := by
    ext x; fin_cases x <;> simp
  rw [hset, sort_insert (r := fun x1 x2 => x1 ≤ x2) (a := 0) (s := insert 2 {3})
      (fun b hb => by simp at hb; rcases hb with rfl | rfl <;> decide) (by decide),
    sort_insert (r := fun x1 x2 => x1 ≤ x2) (a := 2) (s := {3}) (fun b hb => by simp at hb; subst hb; decide) (by decide),
    sort_singleton]

end MoulinHelped.Ablation.Judge
