import ExactSeeds.Statement.Circuits
import Common.Tools.Given
/-! # Places that are kept or dropped, and fill a part in order -/
noncomputable section
namespace ExactSeeds.Proof
open Classical Finset Common ExactSeeds.Lines
open scoped BigOperators ENNReal
variable {α β γ τ : Type}

/-- The values at the places that `K` marks, in order. -/
def marked {n : ℕ} (K : Fin n → Prop) (v : Fin n → β) : List β :=
  (List.ofFn fun i => if K i then some (v i) else none).reduceOption

theorem marked_succ {n : ℕ} (K : Fin (n + 1) → Prop) (v : Fin (n + 1) → β) :
    marked K v = if K 0 then v 0 :: marked (fun i => K i.succ) (fun i => v i.succ)
      else marked (fun i => K i.succ) fun i => v i.succ := by
  unfold marked
  rw [List.ofFn_succ]
  by_cases h : K 0 <;> simp [h]

theorem keptList_eq {n : ℕ} (keep : α → Prop) (val : α → β) (s : Fin n → α) :
    keptList keep val s = marked (fun i => keep (s i)) fun i => val (s i) := by
  induction n with
  | zero => simp [keptList, marked]
  | succ n ih =>
    rw [marked_succ, ← ih]
    unfold keptList
    rw [List.ofFn_succ]
    by_cases h : keep (s 0) <;> simp [h]

theorem marked_congr {n : ℕ} (K : Fin n → Prop) {v v' : Fin n → β} (h : ∀ i, K i → v i = v' i) :
    marked K v = marked K v' := by
  unfold marked
  congr 2
  funext i
  by_cases k : K i <;> simp [k, h i]

theorem card_succ {n : ℕ} (K : Fin (n + 1) → Prop) :
    #{i | K i} = #{i : Fin n | K i.succ} + if K 0 then 1 else 0 := by
  simp only [card_filter, Fin.sum_univ_succ]
  rw [add_comm]

theorem mean_unif_succ [Fintype γ] [Nonempty γ] (n : ℕ) (g : (Fin (n + 1) → γ) → ℝ≥0∞) :
    mean (unif (Fin (n + 1) → γ)) g = mean (unif γ) fun a => mean (unif (Fin n → γ)) fun v => g (Fin.cons a v) := by
  rw [← mean_unif_congr (Fin.consEquiv fun _ => γ) g, mean_unif_prod]
  rfl

theorem fill_cons (N : ℕ) (y : β) (l : List β) : fill (N + 1) (y :: l) = Fin.cons (some y) (fill N l) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j <;> simp [fill]

theorem cut_cons {N : ℕ} (c : ℕ) (y : Fin (N + 1) → β) :
    cut (c + 1) y = Fin.cons (some (y 0)) (cut c fun j => y j.succ) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j <;> simp [cut]

/-- Uniform values at a fixed set of places fill a part with uniform values. -/
theorem mean_marked [Fintype γ] [Nonempty γ] (f : γ → β) (n : ℕ) : ∀ (K : Fin n → Prop) (N : ℕ)
    (g : (Fin N → Option β) → ℝ≥0∞), (mean (unif (Fin n → γ)) fun v => g (fill N (marked K fun i => f (v i)))) =
      mean (unif (Fin N → γ)) fun y => g (cut #{i | K i} fun j => f (y j)) := by
  induction n with
  | zero =>
    intro K N g
    have e1 : ∀ v : Fin 0 → γ, fill N (marked K fun i => f (v i)) = fun _ => none := fun v => by
      funext j; simp [fill, marked]
    have e2 : ∀ y : Fin N → γ, cut #{i | K i} (fun j => f (y j)) = fun _ => none := fun y => by
      funext j; simp [cut]
    simp only [e1, e2, mean_const]
  | succ n ih =>
    intro K N g
    rw [mean_unif_succ, card_succ]
    simp only [marked_succ, Fin.cons_zero, Fin.cons_succ]
    by_cases h : K 0
    · simp only [if_pos h]
      cases N with
      | zero => simp only [Subsingleton.elim _ (Fin.elim0 : Fin 0 → Option β), mean_const]
      | succ N =>
        rw [mean_unif_succ]
        simp only [fill_cons, cut_cons, Fin.cons_zero, Fin.cons_succ]
        exact congrArg _ (funext fun a => ih _ N fun o => g (Fin.cons (some (f a)) o))
    · simp only [if_neg h, add_zero, mean_const]
      exact ih _ N g

/-- A draw `a` shows `sh a`. For each kept value of what shows, `code` and `build` match the draws that show it with all of `γ`. -/
structure Whole (sh : α → τ) (keep : τ → Prop) (code : α → γ) (build : τ → γ → α) : Prop where
  back : ∀ a, keep (sh a) → build (sh a) (code a) = a
  shows : ∀ a c, keep (sh a) → sh (build (sh a) c) = sh a
  codes : ∀ a c, keep (sh a) → code (build (sh a) c) = c

section Whole
variable {sh : α → τ} {keep : τ → Prop} {code : α → γ} {build : τ → γ → α} (W : Whole sh keep code build)
include W

/-- Swapping the code of each kept draw with a fresh value is a bijection. -/
theorem Whole.swap {ι : Type} : Function.Involutive fun x : (ι → α) × (ι → γ) =>
    (fun i => if keep (sh (x.1 i)) then build (sh (x.1 i)) (x.2 i) else x.1 i,
      fun i => if keep (sh (x.1 i)) then code (x.1 i) else x.2 i) := fun x => by
  ext i <;> by_cases h : keep (sh (x.1 i)) <;> simp [h, W.back, W.shows, W.codes]

/-- The codes of kept places fill a part with uniform values, independent of all that shows. -/
theorem Whole.mean_fill [Fintype α] [Nonempty α] [Fintype γ] [Nonempty γ] (f : γ → β) (val : α → β)
    (hval : ∀ a, keep (sh a) → val a = f (code a)) (n N : ℕ) (g : (Fin n → τ) → (Fin N → Option β) → ℝ≥0∞) :
    (mean (unif (Fin n → α)) fun s => g (fun i => sh (s i)) (fill N (keptList (fun a => keep (sh a)) val s))) =
      mean (unif (Fin n → α)) fun s => mean (unif (Fin N → γ)) fun y =>
        g (fun i => sh (s i)) (cut #{i | keep (sh (s i))} fun j => f (y j)) := by
  let F (x : (Fin n → α) × (Fin n → γ)) := g (fun i => sh (x.1 i)) (fill N (keptList (fun a => keep (sh a)) val x.1))
  have e := mean_unif_equiv (W.swap (ι := Fin n)).toPerm F
  rw [mean_unif_prod, mean_unif_prod] at e
  simp only [F, mean_const] at e
  rw [← e]
  refine congrArg _ (funext fun s => ?_)
  rw [← mean_marked f n _ N (g fun i => sh (s i))]
  refine congrArg _ (funext fun c => ?_)
  have hs : ∀ i, sh (if keep (sh (s i)) then build (sh (s i)) (c i) else s i) = sh (s i) := fun i => by
    by_cases h : keep (sh (s i)) <;> simp [h, W.shows]
  simp only [Function.Involutive.coe_toPerm, hs, keptList_eq]
  congr 2
  refine marked_congr _ fun i h => ?_
  rw [if_pos h, hval _ (by rwa [W.shows _ _ h]), W.codes _ _ h]

/-- The same as distributions. -/
theorem Whole.fill [Fintype α] [Nonempty α] [Fintype γ] [Nonempty γ] (f : γ → β) (val : α → β)
    (hval : ∀ a, keep (sh a) → val a = f (code a)) (n N : ℕ) :
    (unif (Fin n → α)).map (fun s => (fun i => sh (s i), fill N (keptList (fun a => keep (sh a)) val s))) =
      (unif (Fin n → α)).bind fun s => ((unif (Fin N → γ)).map fun y j => f (y j)).bind fun y =>
        pure (fun i => sh (s i), cut #{i | keep (sh (s i))} y) := ext_mean fun g => by
  simp only [mean_map, mean_bind, mean_pure']
  exact W.mean_fill f val hval n N fun t o => g (t, o)

/-- At one place, the value is uniform given a kept value of what shows. -/
theorem Whole.given [Fintype α] [Nonempty α] [Fintype γ] [Nonempty γ] (f : γ → β) (val : α → β)
    (hval : ∀ a, keep (sh a) → val a = f (code a)) (t : τ) (ht : keep t) (a₀ : α) (h₀ : sh a₀ = t) :
    (given (unif α) fun a => sh a = t).map val = (unif γ).map f := ext_mean fun g => by
  have hσ : Function.Involutive fun x : α × γ => if sh x.1 = t then (build t x.2, code x.1) else x := fun x => by
    by_cases h : sh x.1 = t
    · subst h; simp [W.back _ ht, W.shows _ _ ht, W.codes _ _ ht]
    · simp [h]
  have e := mean_unif_equiv hσ.toPerm fun x => if sh x.1 = t then g (val x.1) else 0
  rw [mean_unif_prod, mean_unif_prod] at e
  simp only [mean_const] at e
  have e' : (mean (unif α) fun a => if sh a = t then g (val a) else 0) =
      (unif α).toOuterMeasure {a | sh a = t} * mean (unif γ) fun c => g (f c) := by
    rw [← e, ← mean_ind, ← mean_mul_const]
    refine congrArg _ (funext fun a => ?_)
    by_cases h : sh a = t
    · subst h
      simp only [Function.Involutive.coe_toPerm, if_true, W.shows _ _ ht, ind_true, one_mul]
      exact congrArg _ (funext fun c => by rw [hval _ (by rwa [W.shows _ _ ht]), W.codes _ _ ht])
    · simp [h, ind_neg h]
  have z : (unif α).toOuterMeasure {a | sh a = t} ≠ 0 := event_ne_zero_iff.2 ⟨a₀, h₀, by simp⟩
  rw [mean_map, mean_map, ← ENNReal.mul_right_inj z (event_ne_top _ _), mul_mean_given, e']
end Whole

/-- The chance of an event under a uniform draw is a count. -/
theorem unif_event [Fintype α] [Nonempty α] (E : α → Prop) [DecidablePred E] :
    (unif α).toOuterMeasure {a | E a} = (#{a | E a} : ℕ) / Fintype.card α := by
  rw [← mean_ind, mean_unif, card_filter]
  congr 1
  push_cast
  exact sum_congr rfl fun a _ => by by_cases h : E a <;> simp [ind, h]

/-- Residues whose sum with `k` lies in a range that they cover are as many as the range has values. -/
theorem card_shift (m k a b : ℕ) [NeZero m] (ha : k ≤ a) (hb : b ≤ m + k) :
    #{s : ZMod m | a ≤ s.val + k ∧ s.val + k < b} = b - a := by
  rw [← Nat.card_Ico]
  refine card_nbij' (fun s => s.val + k) (fun x => ((x - k : ℕ) : ZMod m)) ?_ ?_ ?_ ?_
  · intro s hs; simpa using hs
  · intro x hx
    simp only [coe_Ico, Set.mem_Ico] at hx
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq]
    rw [ZMod.val_cast_of_lt (by omega)]; omega
  · intro s _; simp
  · intro x hx
    simp only [coe_Ico, Set.mem_Ico] at hx
    show ((x - k : ℕ) : ZMod m).val + k = x
    rw [ZMod.val_cast_of_lt (by omega)]; omega
end ExactSeeds.Proof
