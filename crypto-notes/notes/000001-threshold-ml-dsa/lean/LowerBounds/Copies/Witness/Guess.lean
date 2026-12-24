import LowerBounds.Copies.Proof.Guess
/-! # The guesses are tight

A schedule draws a uniform set `D` of `f` parties, and lets each larger set that holds `D` finish. No `f` parties finish alone,
no batch is tied, and each fixed coalition finds the key with chance exactly `κ / C(N, f)`. So the factor in `TieForced`
cannot be lowered. A schedule that may read the coalition escapes the bound. For majorities, `2 f + 1` parties suffice, and
at a chance of one half the bound fails. -/
noncomputable section
namespace LowerBounds.Copies.Witness.Guess
open Classical Common Finset
open scoped ENNReal

/-- The sets of `f` parties. -/
abbrev Core (N f : ℕ) := {D : Finset (Fin N) // #D = f}

/-- Each batch can be finished by the sets that hold the core and one more party. -/
def cores (N f : ℕ) [Nonempty (Core N f)] (κ : ℝ≥0∞) : Batches N (Core N f) :=
  ⟨unif _, PMF.pure, fun D => {F | D.1 ⊂ F}, fun _ _ _ _ => κ⟩

variable {N f : ℕ} [Nonempty (Core N f)] {κ : ℝ≥0∞}

theorem cores_twinned : (cores N f κ).Twinned f κ :=
  ⟨fun _ _ _ h h' => lt_of_lt_of_le h h', fun _ _ _ _ _ => le_rfl⟩

theorem cores_split (hN : f + 2 ≤ N) (D : Core N f) : ∃ E, (cores N f κ).Splits D.1 D E := by
  have : 1 < #D.1ᶜ := by simp [card_compl, D.2]; omega
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 this
  have big : ∀ x ∈ D.1ᶜ, D.1 ⊂ D.1 ∪ {x} := fun x hx =>
    Finset.ssubset_iff_subset_ne.2 ⟨subset_union_left, fun e => mem_compl.1 hx (by rw [e]; simp)⟩
  exact ⟨({a}, {b}), by simpa using ha, by simpa using hb, by simpa using hab, big a ha, big b hb⟩

theorem cores_untied (hN : f + 2 ≤ N) (n : ℕ) (D : Core N f) : (cores N f κ).untied f (n + 1) D = 1 := by
  obtain ⟨E, h1, h2, hd, c1, c2⟩ := cores_split (κ := κ) hN D
  refine if_neg fun ht => ht ![D.1 ∪ E.1, D.1 ∪ E.2] (Fin.forall_fin_two.2 ⟨c1, c2⟩) D.1 D.2.le ?_
  have key : (D.1 ∪ E.1) ∩ (D.1 ∪ E.2) ⊆ D.1 := by
    rw [← union_inter_distrib_left, disjoint_iff_inter_eq_empty.1 hd, union_empty]
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact key
  · exact (inter_comm _ _).subset.trans key
  · exact absurd rfl hij

/-- A coalition other than the core never splits a batch. -/
theorem cores_other {C : Finset (Fin N)} (hC : #C = f) {D : Core N f} (h : D.1 ≠ C) :
    ∀ n, (cores N f κ).static C n D = 0
  | 0 => rfl
  | n + 1 => by
    rw [Batches.static, dif_neg]
    · exact (Common.mean_pure _ _).trans (cores_other hC h n)
    · rintro ⟨E, -, -, hd, c1, c2⟩
      refine h (eq_of_subset_of_card_le (fun x hx => by_contra fun hc => ?_) (by rw [hC, D.2]))
      exact disjoint_left.1 hd ((mem_union.1 (c1.1 hx)).resolve_left hc) ((mem_union.1 (c2.1 hx)).resolve_left hc)

/-- **Witness.** The premises of `TieForced` hold with `ε = κ / C(N, f)` and a batch that is surely untied, so the bound is met
with equality. No set of `f` parties finishes alone. -/
theorem tie_tight (hN : f + 2 ≤ N) (n : ℕ) :
    (cores N f κ).Twinned f κ ∧ mean (cores N f κ).start ((cores N f κ).untied f (n + 1)) = 1 ∧
    (∀ C, #C = f → mean (cores N f κ).start ((cores N f κ).static C (n + 1)) = κ / N.choose f) ∧
    ∀ D C, #C = f → C ∉ (cores N f κ).can D := by
  refine ⟨cores_twinned, ?_, fun C hC => ?_, fun D C hC h => ?_⟩
  · rw [funext (cores_untied hN n)]; exact Common.mean_const _ _
  · rw [show (cores N f κ).start = unif _ from rfl, Common.mean_unif, sum_eq_single (⟨C, hC⟩ : Core N f)
      (fun D _ h => cores_other hC (fun e => h (Subtype.ext e)) _) (by simp), Batches.static,
      dif_pos (cores_split hN ⟨C, hC⟩)]
    simp [cores, Fintype.card_finset_len]
  · exact absurd (card_lt_card h) (by rw [hC, D.2]; exact lt_irrefl _)

instance : Nonempty (Core 3 1) := ⟨⟨{0}, rfl⟩⟩

/-- **Control.** If the first state may depend on the coalition, each coalition can be kept out for ever, though no batch is
tied. -/
theorem tie_needs_blind (C : Finset (Fin 3)) (hC : #C = 1) :
    ∃ D, ∀ n, (cores 3 1 κ).static C n D = 0 ∧ (cores 3 1 κ).untied 1 (n + 1) D = 1 := by
  obtain ⟨D, h⟩ : ∃ D : Core 3 1, D.1 ≠ C := by
    by_cases e : C = {0}
    · exact ⟨⟨{1}, rfl⟩, by rw [e]; decide⟩
    · exact ⟨⟨{0}, rfl⟩, Ne.symm e⟩
  exact ⟨D, fun n => ⟨cores_other hC h n, cores_untied (N := 3) le_rfl n D⟩⟩

section Twins
variable {ℓ : ℕ} (s : Vec ℓ ℤ) (y : Vec ℓ Fq) (c : Bool → Fin 256 → ℤ)

/-- Three parties hold one prepared nonce, and each responds to the challenge that it is sent. -/
def shared : Prepared Unit Unit (Fin 3 ⊕ Bool) Unit (Option (Fin 256 → ℤ)) (Option (Response ℓ)) ℓ :=
  ⟨PMF.pure (), ⟨fun t => .inl (if t = 0 then 0 else if t = 1 then 1 else 2), fun _ _ a => PMF.pure ((), a.map fun c => (c, y + scale c (modq s)))⟩,
    fun _ _ => (), id, fun _ => s, fun _ => y, fun _ _ l => l.findSome? Option.join⟩

theorem shared_lone {W : Type} (g : Fin 3 ⊕ Bool → W) (a : W → Fin 256 → ℤ) (i : Fin 3 ⊕ Bool) (ω : Unit) :
    (shared s y).lone ⟨fun _ => g, fun _ _ _ h => h⟩ (fun _ w _ => some (a w)) none 3 i ω =
      PMF.pure (if ∃ x, g (.inl x) = g i then some (a (g i), y + scale (a (g i)) (modq s)) else none) := by
  by_cases h0 : g (.inl 0) = g i <;> by_cases h1 : g (.inl 1) = g i <;> by_cases h2 : g (.inl 2) = g i <;>
    simp [Prepared.lone, shared, Net.run, Net.tick, PMF.pure_map, Worlds.heard, Worlds.alone, Fin.exists_fin_succ, *]

/-- **Witness.** With the cores among three parties, the premises of `TwinsGiveKey` on service and on clashes hold with `p = 1` and
`δ = 0`. -/
theorem twins_met (hc : c false ≠ c true) (h1 : ∀ b, ∑ k, |c b k| ≤ 49) :
    (∀ C D E b, #C = 1 → C ∪ E ∈ (cores 3 1 κ).can D →
      (shared s y).Serves (beside E b) (fun _ _ => some (c b)) none 3 (.inr b) fun _ => 1) ∧
    ∀ E E', (shared s y).clash (Prepared.sets (beside E false) (beside E' true))
      (fun _ w => if w = some false then fun _ => some (c false) else fun _ => some (c true)) none 3
      (.inr false) (.inr true) = 0 := by
  refine ⟨fun C D E b hC h => ?_, fun E E' => ?_⟩
  · obtain ⟨x, hx⟩ : E.Nonempty := nonempty_iff_ne_empty.2 fun e =>
      absurd (card_lt_card h) (by rw [e, union_empty, hC, D.2]; exact lt_irrefl _)
    have e := fun ω => (shared_lone s y ((Prepared.sets (beside E b) ∅).world 0) (fun _ => c b) (.inr b) ω).trans
      (congrArg _ (if_pos ⟨x, by simp [Prepared.sets, beside, hx]⟩))
    refine ⟨fun ω => ?_, fun ω c' z h => ?_⟩
    · erw [Prepared.among, e ω]; simp
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((PMF.mem_support_pure_iff _ _).1 (e ω ▸ h)))
      exact ⟨h1 b, rfl⟩
  · have e := shared_lone s y ((Prepared.sets (beside E false) (beside E' true)).world 0)
      fun w => if w = some false then c false else c true
    have play : (fun (_ : Unit) (w : Option Bool) => if w = some false then
        fun _ : List (Option (Option (Response ℓ))) => some (c false) else fun _ => some (c true)) =
        fun _ w _ => some (if w = some false then c false else c true) := by
      funext _ w _; split_ifs <;> rfl
    rw [Prepared.clash, play]
    refine (Common.mean_pure _ _).trans ?_
    erw [e, e]
    simp only [both, PMF.pure_bind, PMF.pure_map, PMF.toOuterMeasure_pure_apply]
    refine if_neg ?_
    rintro ⟨c', z, z', h⟩
    have got {p : Prop} {_ : Decidable p} {u v : Response ℓ} (h : (if p then some u else none) = some v) : u.1 = v.1 := by
      split_ifs at h; rw [Option.some.inj h]
    have a := got (Prod.mk.inj h).1
    have b := got (Prod.mk.inj h).2
    simp [Prepared.sets, beside] at a b
    exact hc (a.trans b.symm)
end Twins

/-- The coalition forges exactly when it holds half of the parties that run. -/
def byHalf {N : ℕ} (C F : Finset (Fin N)) : ℝ≥0∞ := if #F ≤ 2 * #(C ∩ F) then 1 else 0

/-- **Witness.** When all of `2 f + 1` parties run, no coalition of `f` forges. -/
theorem majority_met (f : ℕ) (C : Finset (Fin (2 * f + 1))) (hC : #C = f) :
    mean (PMF.pure univ) (byHalf C) = 0 := by
  rw [Common.mean_pure, byHalf, if_neg]; simp [hC]

/-- **Control.** With two parties, of which one is drawn to run, each coalition of one forges with chance exactly one half. -/
theorem majority_needs_half (C : Finset (Fin 2)) (hC : #C = 1) :
    mean (unif (Fin 2)) (fun x => byHalf C {x}) = 1 / 2 := by
  obtain ⟨c, rfl⟩ := card_eq_one.1 hC
  rw [Common.mean_unif]
  have : ∑ x : Fin 2, byHalf {c} {x} = 1 := by
    rw [Fin.sum_univ_two]; fin_cases c <;> simp [byHalf]
  simp [this]
end LowerBounds.Copies.Witness.Guess
