import Quantum.Proof.WalkChain
import Quantum.Proof.WalkCollide
open Common Compressed
noncomputable section
set_option linter.unusedSectionVars false
open Classical Finset
namespace Graupel.Proof.Mixed
open Common.Walk
open Common.Walk.LinkRun (weight_nonneg weight_mono weight_empty weight_zero open_of_put chance_empty)
variable {C V B T : Type} [Fintype C] [Fintype V] [Nonempty V] [Fintype B] {f : C → V → T} {p p' r r' : C → Prop}
  {Rc D E : DB C V} {j : C} {u : V} {γ : ℝ} {c n : ℕ}

def Twin (f : C → V → T) (p p' : C → Prop) (D : DB C V) : Prop :=
  ∃ a ∈ entries D, ∃ b ∈ entries D, a.1 ≠ b.1 ∧ f a.1 a.2 = f b.1 b.2 ∧ p a.1 ∧ p' b.1
abbrev Both (f : C → V → T) (Rc : DB C V) := Twin f (Rc · = none) (Rc · = none)
abbrev One (f : C → V → T) (Rc : DB C V) := Twin f (Rc · = none) fun _ => True
abbrev Any (f : C → V → T) := Twin f (fun _ => True) fun _ => True
theorem Twin.mono (h : Twin f p p' D) (w : D.Within E) (l : ∀ x, p x → r x) (l' : ∀ x, p' x → r' x) : Twin f r r' E :=
  let ⟨a, ha, b, hb, ne, e, x, y⟩ := h
  ⟨a, mem_entries.2 (w _ _ (mem_entries.1 ha)), b, mem_entries.2 (w _ _ (mem_entries.1 hb)), ne, e, l _ x, l' _ y⟩
theorem Twin.put (h : Twin f p p' E) (hj : E j = none) (u : V) : Twin f p p' (E.put j u) :=
  h.mono (within_put hj u) (fun _ => id) fun _ => id
theorem entry_put {a : C × V} (h : a ∈ entries (E.put j u)) : a = (j, u) ∨ a ∈ entries E ∧ a.1 ≠ j := by
  rw [mem_entries] at h
  by_cases e : a.1 = j
  · exact .inl (Prod.ext e (by simpa [DB.put, e] using h.symm))
  · exact .inr ⟨mem_entries.2 (by simpa [DB.put, e] using h), e⟩
def near (f : C → V → T) (p : C → Prop) (E : DB C V) (j : C) : Set V := {u | ∃ a ∈ entries E, a.1 ≠ j ∧ f j u = f a.1 a.2 ∧ p a.1}
theorem Twin.new (h : Twin f p p' (E.put j u)) : Twin f p p' E ∨ (p j ∧ u ∈ near f p' E j) ∨ (p' j ∧ u ∈ near f p E j) := by
  obtain ⟨a, ha, b, hb, ne, e, x, y⟩ := h
  rcases entry_put ha with rfl | ⟨ha, ea⟩ <;> rcases entry_put hb with rfl | ⟨hb, eb⟩
  exacts [absurd rfl ne, .inr (.inl ⟨x, b, hb, eb, e, y⟩), .inr (.inr ⟨y, a, ha, ea, e.symm, x⟩), .inl ⟨a, ha, b, hb, ne, e, x, y⟩]
theorem twin_of_near (hj : E j = none) (h : u ∈ near f p' E j) (x : p j) : Twin f p p' (E.put j u) :=
  let ⟨a, ha, ne, e, y⟩ := h
  ⟨(j, u), mem_entries.2 (by simp [DB.put]), a, mem_entries.2 (within_put hj u _ _ (mem_entries.1 ha)), ne.symm, e, x, y⟩
variable (hf : ∀ x x' y', x ≠ x' → (chance {y | f x y = f x' y'} : ℝ) ≤ γ) (hγ : 0 ≤ γ)
include hf hγ
theorem chance_near {L : Set V} (hL : L ⊆ near f (fun _ => True) E j) {s : ℕ} (hs : E.AtMost s) : (chance L : ℝ) ≤ s * γ := by
  refine (chance_le_of_subset hL).trans ?_
  rw [chance_eq]
  calc _ ≤ (∑ u, ∑ a ∈ entries E with a.1 ≠ j, if f j u = f a.1 a.2 then (1 : ℝ) else 0) / Fintype.card V := by
        gcongr with u
        split_ifs with h
        · obtain ⟨a, ha, ne, e, -⟩ := h
          exact le_trans (by simp [e]) (single_le_sum (f := fun a : C × V => if f j u = f a.1 a.2 then (1 : ℝ) else 0)
            (fun _ _ => by positivity) (mem_filter.2 ⟨ha, ne⟩))
        · positivity
    _ ≤ ∑ a ∈ entries E with a.1 ≠ j, γ := by
        rw [sum_comm, sum_div]
        refine sum_le_sum fun a ha => le_of_eq_of_le ?_ (hf j a.1 a.2 (mem_filter.1 ha).2.symm)
        rw [chance_eq]; congr 1
    _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right ((Nat.cast_le.2 (card_filter_le ..)).trans (card_entries_le hs)) hγ
theorem rate_twin (s : ℕ) : Rate (ind (Twin f p p')) Rc s √(2 * s * γ) 0 := by
  refine rate_mono _ Rc s _ ?_ fun E j u _ hj h => h.put hj u
  refine Bil.mono (bil_count (Cre (Twin f p p') Rc s) (s * γ) 2 (by positivity) (fun E j u h => h.2.1) (fun E j => ?_) fun D => ?_)
    (fun _ _ _ h => h) (le_of_eq (by congr 1; push_cast; ring))
  · by_cases some : ∃ u, Cre (Twin f p p') Rc s E j u
    · obtain ⟨u, hu⟩ := some
      refine chance_near hf hγ (j := j) (fun v hv => ?_) (enc_put u hu.2.1 hu.2.2.1)
      rcases hv.2.2.2.2.new with h | ⟨-, a, ha, ne, e, -⟩ | ⟨-, a, ha, ne, e, -⟩
      exacts [absurd h hv.2.2.2.1, ⟨a, ha, ne, e, trivial⟩, ⟨a, ha, ne, e, trivial⟩]
    · rw [show {u | Cre (Twin f p p') Rc s E j u} = ∅ from Set.eq_empty_of_forall_notMem (not_exists.1 some), chance_empty]
      positivity
  · by_cases hD : Twin f p p' D
    · obtain ⟨a, ha, b, hb, ne, e⟩ := hD
      refine (card_le_card (t := {a.1, b.1}) fun j hj => ?_).trans card_le_two
      obtain ⟨u, -, h⟩ := (mem_filter.1 hj).2
      by_contra hx
      simp only [mem_insert, mem_singleton, not_or] at hx
      exact h.2.2.2.1 ⟨a, mem_entries.2 (by simp [DB.drop, Ne.symm hx.1, mem_entries.1 ha]), b,
        mem_entries.2 (by simp [DB.drop, Ne.symm hx.2, mem_entries.1 hb]), ne, e⟩
    · rw [filter_eq_empty_iff.2 fun j _ ⟨u, hu, h⟩ => hD (put_drop hu ▸ h.2.2.2.2)]; simp
omit hf hγ

theorem loose_le (hR : Rc.AtMost n) (hL : Loose Rc E c) : E.AtMost (c + n) :=
  (Set.encard_le_encard (t := {x | E x ≠ none ∧ Rc x = none} ∪ {x | Rc x ≠ none}) fun x hx => by
    by_cases h : Rc x = none; exacts [.inl ⟨hx, h⟩, .inr h]).trans ((Set.encard_union_le ..).trans (by push_cast; exact add_le_add hL hR))
def leftBoth (f : C → V → T) (Rc : DB C V) (j : C) (Ψ : St B C V) : ℝ :=
  weight Rc j (fun E => {u | ¬ Both f Rc E ∧ Both f Rc (E.put j u)}) Ψ
def leftOne (f : C → V → T) (Rc : DB C V) (j : C) (Ψ : St B C V) : ℝ :=
  weight Rc j (fun E => {u | ¬ One f Rc E ∧ One f Rc (E.put j u) ∧ ¬ One f (Rc.put j u) (E.put j u)}) Ψ
theorem weight_union {L L' L'' : DB C V → Set V} (h : ∀ E, E j = none → L E ⊆ L' E ∪ L'' E) (Ψ : St B C V) :
    weight Rc j L Ψ ≤ weight Rc j L' Ψ + weight Rc j L'' Ψ := by
  simp only [Walk.weight, ← sum_add_distrib]
  refine sum_le_sum fun b _ => sum_le_sum fun E _ => sum_le_sum fun u _ => ?_
  by_cases k : E j = none ∧ u ∈ L E
  · rcases h E k.1 k.2 with a | a <;> simp only [k, a, and_self, if_true, true_and]
    exacts [le_add_of_nonneg_right (by positivity), le_add_of_nonneg_left (by positivity)]
  · rw [if_neg k]; positivity
variable (hj : Rc j = none) {Ψ : St B C V} (hA : Agrees Rc Ψ) (hT : Thin Rc c Ψ)
include hj
theorem both_of_one (hE : E j = none) (h : ¬ One f Rc E) (h' : One f (Rc.put j u) (E.put j u)) :
    u ∈ near f (Rc · = none) E j ∧ ¬ Both f Rc E ∧ Both f Rc (E.put j u) := by
  rcases h'.new with k | ⟨k, -⟩ | ⟨-, a, ha, ne, e, k⟩
  · exact absurd (k.mono (fun _ _ => id) (fun x hx => (open_of_put hx).1) fun _ => id) h
  · exact absurd rfl (open_of_put k).2
  · have n : u ∈ near f (Rc · = none) E j := ⟨a, ha, ne, e, (open_of_put k).1⟩
    exact ⟨n, fun k => h (k.mono (fun _ _ => id) (fun _ => id) fun _ _ => trivial), twin_of_near hE n hj⟩
include hA hT
theorem call_both : ∑ v, pot (ind (Both f (Rc.put j v))) (Rc.put j v) (cut j v Ψ) + leftBoth f Rc j Ψ ≤ pot (ind (Both f Rc)) Rc Ψ := by
  have := call_three (Both f Rc) (fun v => Both f (Rc.put j v)) Rc j c (fun _ => ∅) (fun _ => ∅)
    (fun E => {u | ¬ Both f Rc E ∧ Both f Rc (E.put j u)}) 0 0 hj le_rfl le_rfl (fun E hE _ _ => ?_) Ψ hA hT
  · simp only [zero_mul, Real.sqrt_zero, mul_zero, add_zero] at this
    exact (Real.sqrt_le_sqrt_iff (pot_nonneg (ind_nonneg _) ..)).1 this
  by_cases h : Both f Rc E
  · exact .inl ⟨h, h.put hE, rfl, Set.eq_empty_of_forall_notMem fun u hu => hu.1 h⟩
  refine .inr ⟨by simp, by simp, by simp, fun u hu => by simp_all, fun u hu => ?_, chance_empty.le, chance_empty.le⟩
  rcases hu.new with k | ⟨k, -⟩ | ⟨k, -⟩
  exacts [absurd (k.mono (fun _ _ => id) (fun x hx => (open_of_put hx).1) fun x hx => (open_of_put hx).1) h,
    absurd rfl (open_of_put k).2, absurd rfl (open_of_put k).2]
include hf hγ
theorem call_one (hR : Rc.AtMost n) : ∑ v, pot (ind (One f (Rc.put j v))) (Rc.put j v) (cut j v Ψ) + leftOne f Rc j Ψ ≤
    pot (ind (One f Rc)) Rc Ψ + ((c + n) * γ * nrm Ψ + 2 * √((c + n) * γ * leftBoth f Rc j Ψ * nrm Ψ)) := by
  have := call_three (One f Rc) (fun v => One f (Rc.put j v)) Rc j c (fun _ => ∅)
    (fun E => {u | ¬ One f Rc E ∧ One f (Rc.put j u) (E.put j u)})
    (fun E => {u | ¬ One f Rc E ∧ One f Rc (E.put j u) ∧ ¬ One f (Rc.put j u) (E.put j u)}) 0 ((c + n) * γ) hj le_rfl
    (by positivity) (fun E hE _ hL => ?_) Ψ hA hT
  · have n0 := nrm_nonneg Ψ
    rw [Real.sqrt_zero, zero_mul, add_zero] at this
    refine ((Real.sqrt_le_sqrt_iff (add_nonneg (pot_nonneg (ind_nonneg _) ..) (by positivity))).1 this).trans ?_
    gcongr
    exact weight_mono (fun E hE u hu => (both_of_one hj hE hu.1 hu.2).2) Ψ
  by_cases h : One f Rc E
  · exact .inl ⟨h, h.put hE, Set.eq_empty_of_forall_notMem fun u hu => hu.1 h, Set.eq_empty_of_forall_notMem fun u hu => hu.1 h⟩
  refine .inr ⟨by simp, by simp, Set.disjoint_left.2 fun u a b => b.2.2 a.2, ?_, fun u hu => .inr ⟨h, hu⟩, chance_empty.le, ?_⟩
  · rintro u ((a | a) | a)
    exacts [a.elim, Twin.mono a.2 (fun _ _ => id) (fun x hx => (open_of_put hx).1) fun _ => id, a.2.1]
  · refine (chance_near hf hγ (j := j) (fun u hu => ?_) (loose_le hR hL)).trans_eq (by push_cast; rfl)
    obtain ⟨a, ha, ne, e, -⟩ := (both_of_one hj hE h hu.2).1
    exact ⟨a, ha, ne, e, trivial⟩
omit hf hγ hA hT in
theorem first_le (Ψ : St B C V) : weight Rc j (fun E => {u | ¬ Any f E ∧ Any f (E.put j u)}) Ψ ≤ leftBoth f Rc j Ψ + leftOne f Rc j Ψ := by
  refine weight_union (fun E hE u hu => ?_) Ψ
  have h : ¬ One f Rc E := fun k => hu.1 (k.mono (fun _ _ => id) (fun _ _ => trivial) fun _ => id)
  by_cases k : One f (Rc.put j u) (E.put j u)
  · exact .inl (both_of_one hj hE h k).2
  · exact .inr ⟨h, twin_of_near hE ((hu.2.new.resolve_left hu.1).elim (·.2) (·.2)) hj, k⟩
theorem call_any (hR : Rc.AtMost n) : ∑ v, pot (ind (Any f)) (Rc.put j v) (cut j v Ψ) ≤ pot (ind (Any f)) Rc Ψ +
    ((c + n) * γ * nrm Ψ + 2 * √((c + n) * γ * (leftBoth f Rc j Ψ + leftOne f Rc j Ψ) * nrm Ψ)) := by
  have := call_three (Any f) (fun _ => Any f) Rc j c (fun _ => ∅) (fun E => {u | ¬ Any f E ∧ Any f (E.put j u)}) (fun _ => ∅)
    0 ((c + n) * γ) hj le_rfl (by positivity) (fun E hE _ hL => ?_) Ψ hA hT
  · have n0 := nrm_nonneg Ψ
    rw [Real.sqrt_zero, zero_mul, add_zero, weight_empty, add_zero] at this
    refine ((Real.sqrt_le_sqrt_iff (add_nonneg (pot_nonneg (ind_nonneg _) ..) (by positivity))).1 this).trans ?_
    gcongr
    exact first_le hj Ψ
  by_cases h : Any f E
  · exact .inl ⟨h, h.put hE, Set.eq_empty_of_forall_notMem fun u hu => hu.1 h, rfl⟩
  refine .inr ⟨by simp, by simp, by simp, fun u hu => by simp_all, fun u hu => .inr ⟨h, hu⟩, chance_empty.le, ?_⟩
  refine (chance_near hf hγ (j := j) (fun u hu => ?_) (loose_le hR hL)).trans_eq (by push_cast; rfl)
  exact (hu.2.new.resolve_left h).elim (·.2) (·.2)
end Graupel.Proof.Mixed
