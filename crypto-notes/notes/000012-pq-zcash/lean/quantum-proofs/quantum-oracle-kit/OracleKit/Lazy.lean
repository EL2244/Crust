import OracleKit.QueryList
import OracleKit.Classical
/-! A branch depends on H only through the list of queries. -/
open Finset Classical Matrix DepthBound
open scoped BigOperators
noncomputable section
namespace OracleKit
variable {X Y M C : Type} {n T : ℕ} [Fintype X] [Fintype Y] [Fintype M] [AddCommGroup Y]

namespace Prog
variable {f f' : Cfg X Y M C n T → Log X Y → Op X Y M C n T → ℝ} {g g' : Cfg X Y M C n T → Log X Y → ℝ}
  {q : Cfg X Y M C n T → Op X Y M C n T → Prop}
theorem sumL_le (R : Cfg X Y M C n T → Log X Y → Prop) (Φ : Cfg X Y M C n T → Log X Y → ℝ)
    (keep : ∀ c L o e, q c o → R c L → R (c.next o e) (L.next c o)) (leaf : ∀ c L, R c L → g c L ≤ g' c L + Φ c L)
    (node : ∀ c L o, q c o → R c L → f c L o + ∑ e, Φ (c.next o e) (L.next c o) ≤ f' c L o + Φ c L) :
    ∀ (P : Prog X Y M C n T) (c L), P.All q c → R c L → P.sumL f g c L ≤ P.sumL f' g' c L + Φ c L := fun P => by
  induction P with
  | stop => exact fun c L _ r => leaf c L r
  | step o k ih =>
    intro c L a r
    have := sum_le_sum fun e (_ : e ∈ univ) => ih e _ _ (a.2 e) (keep c L o e a.1 r)
    rw [sum_add_distrib] at this
    simp only [sumL]; linarith [node c L o a.1 r]
theorem sumL_add : ∀ (P : Prog X Y M C n T) (c L),
    P.sumL (fun c L o => f c L o + f' c L o) (fun c L => g c L + g' c L) c L = P.sumL f g c L + P.sumL f' g' c L := fun P => by
  induction P with
  | stop => exact fun _ _ => rfl
  | step o k ih => intro c L; simp only [sumL, ih, sum_add_distrib]; ring
theorem sumL_free (f : Cfg X Y M C n T → Op X Y M C n T → ℝ) (g : Cfg X Y M C n T → ℝ) : ∀ (P : Prog X Y M C n T) (c L),
    P.sumL (fun c _ o => f c o) (fun c _ => g c) c L = P.sum f g c := fun P => by
  induction P with
  | stop => exact fun _ _ => rfl
  | step o k ih => intro c L; simp only [sumL, Prog.sum, ih]
theorem sumL_expect {ι : Type} [Fintype ι] (f : ι → Cfg X Y M C n T → Log X Y → Op X Y M C n T → ℝ)
    (g : ι → Cfg X Y M C n T → Log X Y → ℝ) : ∀ (P : Prog X Y M C n T) (c L),
    P.sumL (fun c L o => 𝔼 i, f i c L o) (fun c L => 𝔼 i, g i c L) c L = 𝔼 i, P.sumL (f i) (g i) c L := fun P => by
  induction P with
  | stop => exact fun _ _ => rfl
  | step o k ih => intro c L; simp only [sumL, ih, expect_add_distrib, expect_sum_comm]
end Prog

omit [Fintype X] [Fintype Y] [Fintype M] in
theorem query_same {O O' : X → Y} {inp : M → Fin n → Option X} {v : St Y M n T → ℂ}
    (h : ∀ w, v w ≠ 0 → Fits inp w → ∀ j x, inp w.2.1 j = some x → O x = O' x) : query O inp v = query O' inp v := by
  funext w
  unfold query
  split_ifs with a
  swap; · rfl
  by_cases s : ∀ j x, inp w.2.1 j = some x → O x = O' x
  · congr 3
    funext j
    cases k : inp w.2.1 j with
    | none => rfl
    | some x => simp only [Option.elim, s j x k]
  · have : ∀ η, v (⟨w.1 - wid (inp w.2.1), by omega⟩, w.2.1, η) = 0 := fun η =>
      by_contra fun z => s (h (⟨w.1 - wid (inp w.2.1), by omega⟩, w.2.1, η) z (by simp only [Fits]; omega))
    rw [this, this]
omit [Fintype X] in
theorem kraus_same {O O' G G' : X → Y} {o : Op X Y M C n T} {v : St Y M n T → ℂ}
    (h : ∀ w x, v w ≠ 0 → o.Hits {x} w → O x = O' x) (h' : ∀ a, o = .call a → G a = G' a) (e : o.Out) :
    o.kraus O G e v = o.kraus O' G' e v := by
  cases o with
  | round inp =>
    cases e
    · rfl
    · exact query_same fun w z f j x k => h w x z ⟨f, j, x, mem_singleton_self x, k⟩
  | call a => simp only [Op.kraus, h' a rfl]
  | _ => rfl
theorem alive_before {c : Cfg X Y M C n T} {o : Op X Y M C n T} {e : o.Out} {H H' : X → Y} (h : (c.next o e).ψ H H' ≠ 0) :
    c.ψ H H' ≠ 0 := fun z => h (by
  show o.kraus _ H' e (c.ψ H H') = 0
  rw [z]; exact map_zero (o.lin _ H' e))

/-- The condition of Classic at one node. -/
abbrev perm (_ : Cfg X Y M C n T) (o : Op X Y M C n T) : Prop :=
  ∀ V h, o = .act V h → ∀ c, ∃ σ : Equiv.Perm (M × (Fin n → Y)), ∀ v, V c *ᵥ v = v ∘ σ
structure Lazy (c : Cfg X Y M C n T) (L : Log X Y) : Prop where
  one : ∀ H H' w w', c.ψ H H' w ≠ 0 → c.ψ H H' w' ≠ 0 → w = w'
  size : ∀ H H' w, c.ψ H H' w ≠ 0 → #(L H H') ≤ w.1
  fst : ∀ H H' G, c.ψ H H' ≠ 0 → (∀ x ∈ L H H', G x = H x) → c.ψ G H' = c.ψ H H' ∧ L G H' = L H H'

variable {c : Cfg X Y M C n T} {L : Log X Y} {o : Op X Y M C n T}
theorem Lazy.grow (h : Lazy c L) (H H' : X → Y) {w} (z : c.ψ H H' w ≠ 0) :
    L.next c o H H' = L H H' ∨ ∃ inp, o = .round inp ∧ Fits inp w ∧ #(L.next c o H H') ≤ w.1 + wid (inp w.2.1) := by
  by_cases k : ∃ inp, o = .round inp ∧ Fits inp w
  · obtain ⟨inp, rfl, f⟩ := k
    refine Or.inr ⟨inp, rfl, f, (card_union_le _ _).trans (add_le_add (h.size H H' w z) ?_)⟩
    rw [← card_map ⟨some, Option.some_injective X⟩]
    refine le_trans (card_le_card fun v hv => ?_) (card_image_le (f := inp w.2.1))
    obtain ⟨x, hx, rfl⟩ := mem_map.1 hv
    obtain ⟨w', z', -, j, x', m, e⟩ := (mem_filter.1 hx).2.2
    obtain rfl := h.one H H' w w' z z'
    obtain rfl := mem_singleton.1 m
    exact mem_image.2 ⟨j, by simp [e], e⟩
  · refine Or.inl (union_eq_left.2 fun x hx => ?_)
    obtain ⟨w', z', a⟩ := (mem_filter.1 hx).2.2
    obtain rfl := h.one H H' w w' z z'
    cases o <;> first | exact a.elim | exact (k ⟨_, rfl, a.1⟩).elim
theorem Lazy.next (h : Lazy c L) (a : perm c o) (e : o.Out) : Lazy (c.next o e) (L.next c o) := by
  refine ⟨fun H H' => point_next a (h.one H H') e, fun H H' w z => ?_, fun H H' G z k => ?_⟩
  · obtain ⟨w₀, z₀⟩ := Function.ne_iff.1 (alive_before (Function.ne_iff.2 ⟨w, z⟩))
    rcases h.grow (o := o) H H' z₀ with k | ⟨inp, rfl, f, k⟩
    · rw [k]; exact kraus_cnt _ H' o e (h.size H H') w z
    cases e
    · simp only [Cfg.next, Op.kraus] at z
      have := (On.cut (Q := fun w => w = w₀) (fun w z => h.one H H' w w₀ z z₀) w z)
      exact absurd (this.1 ▸ f) this.2
    · have := query_on (p := fun k m => k = w₀.1 ∧ m = w₀.2.1)
        (fun w z => by rw [h.one H H' w w₀ z z₀]; exact ⟨rfl, rfl⟩) w z
      rw [← this.2.2] at k
      omega
  · obtain ⟨s, t⟩ := h.fst H H' G (alive_before z) fun x m => k x (mem_union_left _ m)
    refine ⟨?_, by simp only [Log.next, s, t]⟩
    simp only [Cfg.next, s]
    refine kraus_same (fun w x z b => ?_) (fun _ _ => rfl) e
    unfold merge
    split_ifs with r
    exacts [rfl, k x (mem_union_right _ (mem_filter.2 ⟨mem_univ _, r, w, z, b⟩))]
theorem lazy_start [Inhabited M] [Inhabited C] : Lazy (Cfg.start : Cfg X Y M C n T) fun _ _ => ∅ :=
  ⟨fun _ _ w w' a b => by
    simp only [Cfg.start, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at a b; rw [a, b],
   fun _ _ _ _ => Nat.zero_le _, fun _ _ _ _ _ => ⟨rfl, rfl⟩⟩
theorem Lazy.le (h : Lazy c L) {H H' : X → Y} (z : c.ψ H H' ≠ 0) : #(L H H') ≤ T := by
  obtain ⟨w, z⟩ := Function.ne_iff.1 z
  exact (h.size H H' w z).trans w.1.is_le
theorem wt_const {W : Type} [Fintype W] (p : Prop) (v : W → ℂ) : wt (fun _ => p) v = if p then nm v ^ 2 else 0 := by
  by_cases k : p <;> simp [wt, k, nm_sq]

end OracleKit
