import SeedEngine.Statement.Plain
import SeedEngine.Proof.Tree
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-! Layouts of rows that separate false rows. -/
noncomputable section
namespace SeedEngine.Proof.Plain
open Finset Function Classical Common Setting
variable {G : Setting} {P : G.Program}

namespace Sep
variable {k : Kind G.H G.σ} {h : G.Hand}

theorem wire_mem (hv : P.Values h) (w : G.Wire k) (e : G.Replies) : P.wire w none h e ∈ k.W := by
  refine add_mem (add_mem (add_mem (sum_mem fun U _ => w.piece_mem _ _ _ _) ?_) ?_) (w.const_mem e)
  · refine sum_mem fun s _ => sum_mem fun c _ => ?_
    cases w.carried s c e with
    | none => exact zero_mem _
    | some m => exact m.value _ (hv.1 s c).1
  · refine sum_mem fun s _ => sum_mem fun l _ => ?_
    cases w.lasting s l e with
    | none => exact zero_mem _
    | some m => exact m.value _ (hv.2 s l)

theorem only_mem {R : Type} [CommRing R] (A : Subring R) (t s : G.σ) {x : R} (hx : x ∈ A) : only t x s ∈ A := by
  unfold only
  split_ifs
  exacts [hx, zero_mem _]

theorem linear_mem (hv : P.Values h) (ws : List (G.Wire k)) {c : G.σ → k.P} (hc : ∀ s, c s ∈ k.W) (e : G.Replies) :
    P.linear ws c none h e ∈ k.W := by
  refine list_sum_mem fun y hy => ?_
  obtain ⟨w, -, rfl⟩ := List.mem_map.1 hy
  exact mul_mem (hc _) (wire_mem hv w e)

theorem masked_mem (p : G.Place) (h : G.Hand) : P.masked p none h ∈ (G.kind (G.sort p)).W := by
  unfold Program.masked
  dsimp only
  split
  · refine sum_mem fun U _ => ?_
    unfold without
    split_ifs
    exacts [zero_mem _, (G.kind _).up_mem _]
  · exact sum_mem fun U _ => (G.kind _).up_mem _
  · exact sum_mem fun U _ => (G.kind _).up_mem _
  · exact zero_mem _

theorem sum_linear (ws : List (G.Wire k)) (o : Option G.H) (h : G.Hand) (e : G.Replies) :
    ∑ s, P.linear ws (only s 1) o h e = P.linear ws 1 o h e := by
  unfold Program.linear
  induction ws with
  | nil => simp
  | cons w ws ih =>
    simp only [List.map_cons, List.sum_cons, sum_add_distrib, ih]
    simp [only, ← sum_mul]
end Sep

/-- The value of the row of a form. -/
theorem formRow_value {k : Kind G.H G.σ} {c : CheckRing G.H G.σ} (ι : k.Into c) (φ : G.Form k) (y : G.σ → k.P)
    (o : Option G.H) (h : G.Hand) (e : G.Replies) :
    (P.formRow ι φ y o h e).value = ι.factor * ι.emb (P.form φ 1 o h e - ∑ s, y s) := by
  have key : ∀ l : List (G.Wire k × G.Wire k),
      ((l.map fun t => (t.1.slot, ι.factor * ι.emb (P.wire t.1 o h e), ι.emb (P.wire t.2 o h e))).map
        fun a => a.2.1 * a.2.2).sum =
      ι.factor * ι.emb (l.map fun t => (1 : G.σ → k.P) t.1.slot * (P.wire t.1 o h e * P.wire t.2 o h e)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons t l ih => simp only [List.map_cons, List.sum_cons, ih, Pi.one_apply, one_mul, map_add, map_mul]; ring
  unfold Row.value Program.formRow Program.form
  dsimp only
  rw [key, ← mul_sum, ← map_sum, sum_sub_distrib, Sep.sum_linear, ← mul_add, ← map_add, add_sub_assoc]

/-- The value of the row of a form lies in each subring that holds the factor and the images of values. -/
theorem formRow_mem {k : Kind G.H G.σ} {c : CheckRing G.H G.σ} (ι : k.Into c) (φ : G.Form k) {y : G.σ → k.P} {h : G.Hand}
    (hv : P.Values h) (hy : ∀ s, y s ∈ k.W) (e : G.Replies) {A : Subring c.Λ} (hf : ι.factor ∈ A)
    (hA : ∀ w ∈ k.W, ι.emb w ∈ A) : (P.formRow ι φ y none h e).value ∈ A := by
  rw [formRow_value]
  refine mul_mem hf (hA _ (sub_mem (add_mem (list_sum_mem fun z hz => ?_) (Sep.linear_mem hv _ (fun _ => one_mem _) e))
    (sum_mem fun s _ => hy s)))
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 hz
  exact mul_mem (one_mem _) (mul_mem (Sep.wire_mem hv _ e) (Sep.wire_mem hv _ e))

/-- The steps that end a layer, in any order. -/
theorem ends_iff {K : Type} [CommRing K] (pos : ℕ → ℕ) (c₀ : K) (p : ℕ → K × K) (z : ℕ → K) (d i : ℕ) :
    (i < parts d ∧ (Stage.afterAt pos c₀ p z i).Ends) ↔ ∃ k < d, i + 1 = parts (k + 1) := by
  refine ⟨fun ⟨lt, e⟩ => ⟨_, TreeAt.after_lt pos c₀ p z lt, ?_⟩, fun ⟨k, lt, e⟩ => ?_⟩
  · have := TreeAt.after_count pos c₀ p z i
    unfold Stage.Ends at e
    rw [LinkTree.parts_succ]
    omega
  · have : parts (k + 1) ≤ parts d := LinkTree.parts_mono lt
    obtain rfl : i = parts k + k := by rw [LinkTree.parts_succ] at e; omega
    have l := TreeAt.after_lengths pos c₀ p z (le_refl k)
    exact ⟨by omega, (l.1.trans l.2.symm).le⟩

/-- A line that does not lie in a ring has the empty row there. -/
theorem row_of_not_lies {c : G.Rg} {l : G.Line} (hl : ¬ P.Lies c l) (o : Option G.H) (W : G.World) (v : G.Seen) :
    P.row c o W v l = ⟨[], 0⟩ := by
  cases l with
  | place p =>
    unfold Program.row
    dsimp only
    split
    · rename_i e₁ e₂
      exact absurd ⟨.inl ⟨_, _, e₁⟩, by rw [e₂]; rfl⟩ hl
    · rename_i e₁ e₂
      exact absurd ⟨.inr ⟨_, _, _, e₁⟩, by rw [e₂]; rfl⟩ hl
    · rfl
  | claim n =>
    unfold Program.row
    dsimp only
    split
    · rename_i e₁ e₂
      exact absurd ⟨by rw [e₁]; rfl, by rw [e₂]; rfl⟩ hl
    · rfl
  | coin b =>
    cases c with
    | two => exact congrArg (Row.mk []) (if_neg fun e => hl ⟨rfl, e⟩)
    | odd => rfl
    | more r => rfl
  | layer j i =>
    cases c with
    | two => exact if_neg fun e => hl ⟨rfl, e.1, (ends_iff ..).1 e.2⟩
    | odd => rfl
    | more r => rfl
  | leaves j =>
    cases c with
    | two => exact congrArg (Row.mk []) (if_neg fun e => hl ⟨rfl, e⟩)
    | odd => rfl
    | more r => rfl

theorem value_of_not_lies {c : G.Rg} {l : G.Line} (hl : ¬ P.Lies c l) (o : Option G.H) (W : G.World) (v : G.Seen) :
    (P.row c o W v l).value = 0 := by
  rw [row_of_not_lies hl]
  simp [Row.value]

/-- The value of a row lies in the subring that its line names. -/
theorem value_mem {c : G.Rg} {A : Subring (G.ring c).Λ} {l : G.Line} (hA : P.Within c A l) {W : G.World}
    (hv : P.Values W.toHand) (v : G.Seen) : (P.row c none W v l).value ∈ A := by
  have empty : (⟨[], 0⟩ : G.Row (G.ring c).Λ).value ∈ A := by simp [Row.value]
  cases l with
  | place p =>
    have hy : ∀ s, (only (P.maskSlot p) (P.masked p none W.toHand) + only (P.maskSlot p) ((G.kind _).up (P.replies v p))) s ∈
        (G.kind (G.sort p)).W := fun s =>
      add_mem (Sep.only_mem _ _ _ (Sep.masked_mem p _)) (Sep.only_mem _ _ _ ((G.kind _).up_mem _))
    unfold Program.row
    dsimp only
    split
    · rename_i e₁ e₂
      exact formRow_mem _ _ hv hy _ (hA _ e₂).1 (hA _ e₂).2
    · rename_i e₁ e₂
      exact formRow_mem _ _ hv hy _ (hA _ e₂).1 (hA _ e₂).2
    · exact empty
  | claim n =>
    unfold Program.row
    dsimp only
    split
    · rename_i e₁ e₂
      exact formRow_mem _ _ hv (fun _ => zero_mem _) _ (hA _ e₂).1 (hA _ e₂).2
    · exact empty
  | coin b => exact (show A = ⊤ from hA) ▸ trivial
  | layer j i => exact (show A = ⊤ from hA) ▸ trivial
  | leaves j => exact (show A = ⊤ from hA) ▸ trivial

theorem pairsSeparate : PairsSeparate := by
  intro G P inj unit c W v _ a hs l hl
  by_cases h : P.Lies c l
  · rw [sum_eq_single_of_mem l (mem_filter.2 ⟨mem_univ _, hl⟩) fun l' hl' ne => ?_] at hs
    · exact (unit c l h).mul_right_eq_zero.1 hs
    · rw [value_of_not_lies fun h' => ne (inj c l' l h' h ((mem_filter.1 hl').2.trans hl.symm)), mul_zero]
  · exact value_of_not_lies h _ _ _

theorem basesSeparate : BasesSeparate := by
  intro G P groups c W v hv a hs l hl
  by_cases h : P.Lies c l
  · obtain ⟨A, hA, free⟩ := groups c a
    let d : {l // P.Lies c l ∧ P.pair l = a} → A := fun l => ⟨_, value_mem (hA l l.2.1 l.2.2) hv v⟩
    refine congrArg Subtype.val (Fintype.linearIndependent_iff.1 free d ?_ ⟨l, h, hl⟩)
    refine Eq.trans ?_ hs
    refine (sum_subtype (univ.filter fun l => P.Lies c l ∧ P.pair l = a) (by simp)
      fun l => (P.row c none W v l).value * P.scale c l).symm.trans ?_
    simp only [mul_comm (P.scale c _)]
    refine sum_subset (fun l' hl' => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hl').2.2⟩) fun l' hl' hn => ?_
    rw [value_of_not_lies fun h' => hn (mem_filter.2 ⟨mem_univ _, h', (mem_filter.1 hl').2⟩), zero_mul]
  · exact value_of_not_lies h _ _ _

end SeedEngine.Proof.Plain
