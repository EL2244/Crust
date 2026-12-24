import Refine.MoulinMajorityFull.Proof.ClaimStopsRare
import Refine.MoulinMajorityFull.Proof.LevelStopVal
import MoulinMajority.Proof.PostPlan
open Moulin.Engine MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Level
open Classical Finset Function Shared.Games Moulin.Proof Common

theorem prefix_le (N : ℕ) (h : 64 ≤ N) [inst : Fintype (Fin N → Fin 256)] (a : Fin 64 → Fin 256) :
    (PMF.uniformOfFintype (Fin N → Fin 256)).toOuterMeasure {v | ∀ i : Fin 64, nth v i = a i} ≤
      ENNReal.ofReal (1 / 2 ^ 512) := by
  have cN : @Fintype.card (Fin N → Fin 256) inst = 256 ^ N :=
    (@Fintype.card_congr _ _ inst Pi.instFintype (Equiv.refl _)).trans (by simp)
  let e : (Fin N → Fin 256) ≃ (Fin 64 → Fin 256) × (Fin (N - 64) → Fin 256) :=
    ((Equiv.arrowCongr (finCongr (Nat.add_sub_cancel' h)).symm (Equiv.refl _)).trans
      (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl _))).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  have ev : ∀ v i, (e v).1 i = nth v i := fun v i => by
    have hi : i.val < N := by omega
    simp only [nth, dif_pos hi]; rfl
  refine unif_card_le _ 512 ?_
  have c1 : Fintype.card {v : Fin N → Fin 256 // v ∈ {v : Fin N → Fin 256 | ∀ i : Fin 64, nth v i = a i}} =
      256 ^ (N - 64) := by
    rw [Fintype.card_congr (e.subtypeEquiv (p := fun v => v ∈ {v : Fin N → Fin 256 | ∀ i : Fin 64, nth v i = a i})
      (q := fun p => p.1 = a) fun v => by
        simp only [Set.mem_ofPred_eq]
        exact ⟨fun hv => funext fun i => (ev v i).trans (hv i), fun hv i => (ev v i).symm.trans (congrFun hv i)⟩)]
    rw [Fintype.card_congr (⟨fun p => p.1.2, fun b => ⟨(a, b), rfl⟩, fun p => by obtain ⟨⟨x, y⟩, hp⟩ := p; subst hp; rfl, fun b => rfl⟩ :
      {p : (Fin 64 → Fin 256) × (Fin (N - 64) → Fin 256) // p.1 = a} ≃ (Fin (N - 64) → Fin 256))]
    simp
  rw [c1, cN,
    show (2 : ℕ) ^ 512 = 256 ^ 64 from by rw [show (256 : ℕ) = 2 ^ 8 from rfl, ← pow_mul], ← pow_add, Nat.sub_add_cancel h]
theorem take_pre {v v' : Fin 256 → Fin 256} (h : (List.ofFn v).take 64 = (List.ofFn v').take 64) :
    ∀ i : Fin 64, nth v i = nth v' i := by
  intro i
  have := congrArg (fun l : List (Fin 256) => l[i.val]?) h
  have hi : i.val < 256 := by omega
  simp only [List.getElem?_take, List.getElem?_ofFn, i.isLt, if_true, dif_pos hi, Option.some.injEq] at this
  simp only [nth, dif_pos hi]
  exact this
theorem read_pre {v v' : MoulinMajority.Stream} (h : Stream.read v 0 192 = Stream.read v' 0 192) :
    ∀ i : Fin 64, nth v i = nth v' i := by
  intro i
  have := congrArg (fun l : List (Fin 256) => l[i.val]?) h
  have hi : i.val < 192 := by omega
  simp only [Stream.read, List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.some.injEq, zero_add] at this
  exact this

theorem markV_inr {z : Point} {v : z.Ans} {q : Point} (h : markV z v = .inr q) : q = z := by
  rcases z with (a | a | ⟨r, w⟩) | (a | ⟨l, a⟩ | ⟨c, l, a⟩)
  all_goals simp only [markV] at h
  all_goals first
    | (cases h; done)
    | (cases h; rfl)
    | (split_ifs at h with hl
       all_goals first | (cases h; done) | (cases h; rfl))
theorem markV_tag {z : Point} {v : z.Ans} {t : Fin 3} {b : Bytes} (h : markV z v = .inl (t, b)) :
    (t = 0 ∧ ∃ a, z = .inr (.hash a)) ∨ (t = 1 ∧ ∃ a, z = .inl (.h a)) ∨ (t = 2 ∧ ∃ a, z = .inr (.g (label "seed") a)) := by
  rcases z with (a | a | ⟨r, w⟩) | (a | ⟨l, a⟩ | ⟨c, l, a⟩)
  · simp only [markV, Sum.inl.injEq, Prod.mk.injEq] at h; exact .inr (.inl ⟨h.1.symm, a, rfl⟩)
  · simp only [markV] at h; cases h
  · simp only [markV] at h; cases h
  · simp only [markV, Sum.inl.injEq, Prod.mk.injEq] at h; exact .inl ⟨h.1.symm, a, rfl⟩
  · simp only [markV] at h
    split_ifs at h with hl
    simp only [Sum.inl.injEq, Prod.mk.injEq] at h; subst hl; exact .inr (.inr ⟨h.1.symm, a, rfl⟩)
  · simp only [markV] at h; cases h

theorem spreadP (p p' : Point) (ne : p ≠ p') (y' : p'.Ans) :
    (Point.dist p).toOuterMeasure {y | markV p y = markV p' y'} ≤ ENNReal.ofReal (1 / 2 ^ 512) := by
  by_cases hH : ∃ a b, p = .inl (.h a) ∧ p' = .inl (.h b)
  · obtain ⟨a, b, rfl, rfl⟩ := hH
    show (PMF.uniformOfFintype (Fin 256 → Fin 256)).toOuterMeasure _ ≤ _
    refine le_trans (MeasureTheory.measure_mono fun y hy => take_pre (v := y) (v' := y') ?_) (prefix_le 256 (by norm_num) fun i => nth y' i)
    simp only [markV, Set.mem_ofPred_eq, Sum.inl.injEq, Prod.mk.injEq, true_and] at hy
    exact hy
  by_cases hX : ∃ a b, p = .inr (.hash a) ∧ p' = .inr (.hash b)
  · obtain ⟨a, b, rfl, rfl⟩ := hX
    show (PMF.uniformOfFintype Dig).toOuterMeasure _ ≤ _
    refine le_trans (MeasureTheory.measure_mono (t := {y'}) fun y hy => ?_) ?_
    · simp only [markV, Set.mem_ofPred_eq, Sum.inl.injEq, Prod.mk.injEq, true_and] at hy
      exact List.ofFn_injective hy
    · refine unif_card_le {y'} 512 ?_
      rw [Set.card_singleton, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, one_mul,
        show (256 : ℕ) ^ 64 = (2 ^ 8) ^ 64 from rfl, ← pow_mul]
  by_cases hS : ∃ a b, p = .inr (.g (label "seed") a) ∧ p' = .inr (.g (label "seed") b)
  · obtain ⟨a, b, rfl, rfl⟩ := hS
    show (PMF.uniformOfFintype MoulinMajority.Stream).toOuterMeasure {y | markV (.inr (.g (label "seed") a)) y = markV (.inr (.g (label "seed") b)) y'} ≤ _
    have sub : {y : MoulinMajority.Stream | markV (.inr (.g (label "seed") a)) y = markV (.inr (.g (label "seed") b)) y'} ⊆
        {v : MoulinMajority.Stream | ∀ i : Fin 64, nth v i = nth y' i} := fun y hy => by
      simp only [markV, Set.mem_ofPred_eq, if_true, Sum.inl.injEq, Prod.mk.injEq, true_and] at hy
      exact read_pre hy
    exact le_trans (MeasureTheory.measure_mono sub) (prefix_le _ (by norm_num) _)
  have e : {y | markV p y = markV p' y'} = ∅ := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    cases hm : markV p y with
    | inr q =>
      have q1 := markV_inr hm
      rw [hm] at h
      exact ne (q1.symm.trans (markV_inr h.symm))
    | inl tb =>
      rw [hm] at h
      rcases markV_tag hm with ⟨t1, a, rfl⟩ | ⟨t1, a, rfl⟩ | ⟨t1, a, rfl⟩ <;>
        rcases markV_tag h.symm with ⟨t2, b, rfl⟩ | ⟨t2, b, rfl⟩ | ⟨t2, b, rfl⟩
      all_goals first
        | exact hX ⟨a, b, rfl, rfl⟩
        | exact hH ⟨a, b, rfl, rfl⟩
        | exact hS ⟨a, b, rfl, rfl⟩
        | (rw [t1] at t2; exact absurd t2 (by decide))
  rw [e, MeasureTheory.measure_empty]; exact zero_le
end Refine.MoulinMajorityFull.Level
