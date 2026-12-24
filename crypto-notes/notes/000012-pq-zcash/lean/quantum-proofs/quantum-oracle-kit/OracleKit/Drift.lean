import OracleKit.Swap
import OracleKit.Round
/-! The difference of the two worlds of K3, step by step. -/
open Finset Classical Matrix DepthBound
open scoped BigOperators
noncomputable section
namespace OracleKit
variable {X Y M C : Type} {n T : ℕ} [Fintype X] [Fintype Y] [Fintype M] [AddCommGroup Y]

section steps
variable {O O' G G' : X → Y} {o : Op X Y M C n T}
theorem kraus_congr (e : o.Out) (v) (r : o.IsRound → O = O') (k : ∀ a, o = .call a → G a = G' a) :
    o.kraus O G e v = o.kraus O' G' e v := by
  cases o with
  | round inp => rw [r trivial]; cases e <;> rfl
  | call a => simp only [Op.kraus, k a rfl]
  | _ => rfl
theorem kraus_ne {e : o.Out} {v} {w} (h : o.kraus O G e v w ≠ 0) : ∃ w', v w' ≠ 0 ∧ (w'.1 : ℕ) ≤ w.1 := by
  by_contra k
  exact Nat.not_succ_le_self _ (kraus_cnt O G o e (k := w.1 + 1) (fun w' z => by_contra fun a => k ⟨w', z, by omega⟩) w h)
omit [Fintype X] [Fintype Y] [Fintype M] in
theorem query_ne {inp : M → Fin n → Option X} {v : St Y M n T → ℂ} {w} (h : query O inp v w ≠ 0) :
    ∃ w', v w' ≠ 0 ∧ w'.2.1 = w.2.1 ∧ w'.1 + wid (inp w.2.1) = w.1 := by
  unfold query at h
  split_ifs at h with k
  · exact ⟨_, h, rfl, by simp only; omega⟩
  · exact absurd rfl h
omit [Fintype X] in
theorem query_agree {S : Finset X} (ag : ∀ x ∉ S, O x = O' x) {inp : M → Fin n → Option X} {v : St Y M n T → ℂ}
    (h : On (¬ (Op.round inp : Op X Y M C n T).Hits S ·) v) : query O inp v = query O' inp v := by
  funext w
  unfold query
  split_ifs with k
  · by_cases s : ∃ j, ∃ x ∈ S, inp w.2.1 j = some x
    · have z : ∀ η, v (⟨w.1 - wid (inp w.2.1), by omega⟩, w.2.1, η) = 0 := fun η => by_contra fun a =>
        h _ a ⟨by have := w.1.2; simp only [Fits]; omega, s⟩
      rw [z, z]
    · congr; funext j
      cases e : inp w.2.1 j with
      | none => rfl
      | some x => simp only [Option.elim, ag x fun a => s ⟨j, x, a, e⟩]
  · rfl
theorem nn_iso (o : Op X Y M C n T) (O G : (X → Y) → (X → Y) → X → Y) (f : Fam X Y (St Y M n T)) :
    ∑ e, nn (fun H H' => o.kraus (O H H') (G H H') e (f H H')) = nn f := by
  simp only [nn, ← expect_sum_comm, kraus_iso]
theorem nn_smul {W : Type} [Fintype W] {a : ℝ} (a0 : 0 ≤ a) (f : Fam X Y W) : nn ((√a : ℂ) • f) = a * nn f := by
  simp only [nn, nm_sq, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt a0, ← mul_sum, mul_expect]
end steps

namespace Cfg
variable (c : Cfg X Y M C n T) (o : Op X Y M C n T) (e : o.Out)
/-- World L with the merged oracle. -/
def left : Fam X Y (St Y M n T) := fun H H' => c.ψ (merge c.cl H' H) (merge c.cl H' H)
/-- The step of world L, on families indexed as in world R. -/
def carry : Fam X Y (St Y M n T) →+ Fam X Y (St Y M n T) := AddMonoidHom.mk' (fun f H H' =>
  o.kraus (merge (c.next o e).cl H' H) (merge (c.next o e).cl H' H) e (sw ((c.next o e).cl \ c.cl) f H H'))
  fun _ _ => funext fun _ => funext fun _ => kraus_add _ _ _ _ _ _
theorem cl_sub : c.cl ⊆ (c.next o e).cl := by
  cases o <;> first | exact subset_rfl | exact subset_union_left
theorem rounds_le : c.rounds ≤ (c.next o e).rounds := by cases o <;> first | exact le_rfl | exact Nat.le_succ _
theorem closes_le : c.closes ≤ (c.next o e).closes := by cases o <;> first | exact le_rfl | exact Nat.le_succ _
theorem left_next : (c.next o e).left = c.carry o e c.left := by
  funext H H'
  have s := c.cl_sub o e
  have : merge c.cl (merge ((c.next o e).cl \ c.cl) H H') (merge ((c.next o e).cl \ c.cl) H' H)
      = merge (c.next o e).cl H' H := funext fun x => by
    by_cases a : x ∈ c.cl
    · simp [merge, a, s a]
    · simp [merge, a]
  show o.kraus (merge c.rel _ _) _ e _ = o.kraus _ _ e (c.ψ _ _)
  rw [merge_same, this]
theorem carry_same (h : (c.next o e).cl = c.cl) (f) :
    c.carry o e f = fun H H' => o.kraus (merge c.cl H' H) (merge c.cl H' H) e (f H H') := by
  show (fun H H' => o.kraus _ _ e (sw _ f H H')) = _
  rw [h, sdiff_self, bot_eq_empty, sw_empty]
theorem carry_iso (f) : ∑ e, nn (c.carry o e f) = nn f := by
  cases o with
  | close Z => exact (Fintype.sum_unique (ι := Unit) _).trans (nn_sw _ _)
  | coin E μ Z b b0 le =>
    refine (sum_congr rfl fun e _ => (nn_smul (μ.nonneg e) (sw _ f)).trans (by rw [nn_sw])).trans ?_
    exact (sum_mul ..).symm.trans ((congrArg (· * nn f) μ.total).trans (one_mul _))
  | _ => exact (sum_congr rfl fun e _ => congrArg nn (carry_same _ _ e rfl f)).trans (nn_iso ..)
theorem carry_ind {f} (h : Ind c.cl f) : Ind (c.next o e).cl (c.carry o e f) := fun H H' G k => by
  have a : merge (c.next o e).cl H' H = merge (c.next o e).cl G H := funext fun x => by
    unfold merge; split_ifs with m; exacts [k x m, rfl]
  have b : merge ((c.next o e).cl \ c.cl) H' H = merge ((c.next o e).cl \ c.cl) G H := funext fun x => by
    unfold merge; split_ifs with m; exacts [k x (mem_sdiff.1 m).1, rfl]
  show o.kraus _ _ e (f _ _) = o.kraus _ _ e (f _ _)
  rw [a, b, h _ _ (merge ((c.next o e).cl \ c.cl) H G) fun x m => by simp [merge, m, k x (c.cl_sub o e m)]]
theorem next_iso : ∑ e, nn (c.next o e).ψ = nn c.ψ := nn_iso o _ _ _
variable {c o}
theorem next_ind (r : c.rel ⊆ c.cl) (h : Ind c.cl c.ψ) (l : ∀ a, o = .call a → a ∈ c.cl) :
    Ind (c.next o e).cl (c.next o e).ψ := fun H H' G k => by
  have k' := fun x m => k x (c.cl_sub o e m)
  show o.kraus _ _ e _ = o.kraus _ _ e _
  rw [h H H' G k']
  exact kraus_congr e _ (fun _ => funext fun x => by unfold merge; split_ifs with m; exacts [k' x (r m), rfl])
    fun a m => k' a (l a m)
theorem next_rel (r : c.rel ⊆ c.cl) (l : ∀ Z, o = .release Z → Z ⊆ c.cl) : (c.next o e).rel ⊆ (c.next o e).cl := by
  refine subset_trans ?_ (c.cl_sub o e)
  cases o <;> first | exact r | exact union_subset r (l _ rfl)
end Cfg

/-- A height for the groups of errors, h before the step and h' after it, as a function of the counter. It never falls,
and it rises at an input in Cl ∖ Rel. -/
structure Rise (h : ℕ → ℕ) (N : ℕ) (c : Cfg X Y M C n T) (o : Op X Y M C n T) (h' : o.Out → ℕ → ℕ) : Prop where
  mono : ∀ e a a', a ≤ a' → h a ≤ h' e a'
  hit : ∀ H H' w, c.ψ H H' w ≠ 0 → o.Hits (c.cl \ c.rel) w → h w.1 < N ∧ ∀ e a', w.1 < a' → h w.1 < h' e a'

/-- The difference of the worlds, split by the source of the error. -/
structure Split (ht : ℕ → ℕ) (N₁ N : ℕ) (c : Cfg X Y M C n T) (y₁ y₂ : ℕ → Fam X Y (St Y M n T))
    (y₃ : Fam X Y (St Y M n T)) : Prop where
  sum : c.left - c.ψ = ∑ k ∈ range N₁, y₁ k + ∑ r ∈ range N, y₂ r + y₃
  high : ∀ k H H' w, y₁ k H H' w ≠ 0 → k < ht w.1
  late : ∀ r, c.closes ≤ r → y₂ r = 0
  ind : Ind c.cl y₃

variable {ht ht' : ℕ → ℕ} {N₁ N : ℕ} {c : Cfg X Y M C n T} {y₁ y₂ : ℕ → Fam X Y (St Y M n T)} {y₃ : Fam X Y (St Y M n T)}
theorem Split.next (h : ∀ a a', a ≤ a' → ht a ≤ ht' a') (s : Split ht N₁ N c y₁ y₂ y₃) {o : Op X Y M C n T} {e : o.Out}
    {ε₁ ε₂ : ℕ → Fam X Y (St Y M n T)} {ε₃ : Fam X Y (St Y M n T)}
    (sum : c.carry o e c.ψ - (c.next o e).ψ = ∑ k ∈ range N₁, ε₁ k + ∑ r ∈ range N, ε₂ r + ε₃)
    (high : ∀ k H H' w, ε₁ k H H' w ≠ 0 → k < ht' w.1)
    (late : ∀ r, (c.next o e).closes ≤ r → ε₂ r = 0) (ind : Ind (c.next o e).cl ε₃) :
    Split ht' N₁ N (c.next o e) (fun k => c.carry o e (y₁ k) + ε₁ k) (fun r => c.carry o e (y₂ r) + ε₂ r)
      (c.carry o e y₃ + ε₃) where
  sum := by
    have := congrArg (c.carry o e) s.sum
    rw [map_sub, map_add, map_add, map_sum, map_sum] at this
    rw [Cfg.left_next, sum_add_distrib, sum_add_distrib, ← sub_add_sub_cancel _ (c.carry o e c.ψ), this, sum]
    abel
  high k H H' w z := by
    by_cases a : ε₁ k H H' w = 0
    · obtain ⟨w', b, le⟩ := kraus_ne (show c.carry o e (y₁ k) H H' w ≠ 0 by simpa [a] using z)
      exact (s.high k _ _ w' b).trans_le (h _ _ le)
    · exact high k H H' w a
  late r le := by rw [s.late r ((c.closes_le o e).trans le), map_zero, late r le, add_zero]
  ind H H' G k := by simp only [Pi.add_apply, c.carry_ind o e s.ind H H' G k, ind H H' G k]

section round
variable (ht c) (inp : M → Fin n → Option X)
/-- The part of the state that a round of height k asks at a closed and unreleased point. -/
def hit (k : ℕ) : Fam X Y (St Y M n T) := fun H H' =>
  cut (fun w => (Op.round inp : Op X Y M C n T).Hits (c.cl \ c.rel) w ∧ ht w.1 = k) (c.ψ H H')
def err (e : Bool) (k : ℕ) : Fam X Y (St Y M n T) := fun H H' =>
  (Op.round inp : Op X Y M C n T).kraus (merge c.cl H' H) H' e (hit ht c inp k H H')
    - (Op.round inp : Op X Y M C n T).kraus (merge c.rel H' H) H' e (hit ht c inp k H H')
variable {ht c inp}
theorem hits_pos {S w} (h : (Op.round inp : Op X Y M C n T).Hits S w) : 0 < wid (inp w.2.1) := by
  obtain ⟨-, j, x, -, e⟩ := h
  exact card_pos.2 ⟨j, by simp [e]⟩
theorem err_ne {e k H H' w} (z : err ht c inp e k H H' w ≠ 0) : e = true ∧ ht (w.1 - wid (inp w.2.1)) = k ∧
    ∃ w', c.ψ H H' w' ≠ 0 ∧ (Op.round inp : Op X Y M C n T).Hits (c.cl \ c.rel) w' ∧ ht w'.1 = k ∧ (w'.1 : ℕ) < w.1 := by
  cases e with
  | false => exact absurd (sub_self _) z
  | true =>
    obtain ⟨O, a⟩ : ∃ O, query O inp (hit ht c inp k H H') w ≠ 0 := by_contra fun a => z <| by
      push Not at a
      exact sub_eq_zero.2 ((a _).trans (a _).symm)
    obtain ⟨w', b, m, s⟩ := query_ne a
    have b' := cut_on _ _ _ b
    have := m ▸ hits_pos b'.1
    exact ⟨rfl, by rw [← b'.2]; congr 1; omega, w', fun z => b (by simp [hit, cut, z]), b'.1, b'.2, by omega⟩
theorem err_sum (h : ∀ H H' w, c.ψ H H' w ≠ 0 → (Op.round inp : Op X Y M C n T).Hits (c.cl \ c.rel) w → ht w.1 < N₁)
    (r : c.rel ⊆ c.cl) (e : Bool) :
    c.carry (.round inp) e c.ψ - (c.next (.round inp) e).ψ = ∑ k ∈ range N₁, err ht c inp e k := by
  rw [Cfg.carry_same _ _ _ rfl]
  funext H H'
  cases e with
  | false => exact (sub_self _).trans (by rw [Finset.sum_apply, Finset.sum_apply]; exact (sum_eq_zero fun _ _ => sub_self _).symm)
  | true =>
    set o : Op X Y M C n T := .round inp
    have a : c.ψ H H' = ∑ k ∈ range N₁, hit ht c inp k H H' + cut (¬ o.Hits (c.cl \ c.rel) ·) (c.ψ H H') := by
      funext w
      simp only [hit, cut, Pi.add_apply, Finset.sum_apply]
      by_cases z : c.ψ H H' w = 0
      · simp [z]
      by_cases k : o.Hits (c.cl \ c.rel) w
      · rw [sum_eq_single_of_mem _ (mem_range.2 (h H H' w z k)) fun _ _ ne => by simp [Ne.symm ne]]
        simp [k, o]
      · simp [k, o]
    have b : o.lin (merge c.cl H' H) H' true (cut (¬ o.Hits (c.cl \ c.rel) ·) (c.ψ H H'))
        = o.lin (merge c.rel H' H) H' true (cut (¬ o.Hits (c.cl \ c.rel) ·) (c.ψ H H')) :=
      query_agree (S := c.cl \ c.rel) (fun x m => by
        by_cases k : x ∈ c.rel
        · simp [merge, k, r k]
        · simp [merge, k, show x ∉ c.cl from fun a => m (mem_sdiff.2 ⟨a, k⟩)]) (cut_on _ _)
    show o.lin (merge c.cl H' H) H' true (c.ψ H H') - o.lin (merge c.rel H' H) H' true (c.ψ H H') = _
    rw [a, map_add, map_add, b, map_sum, map_sum, add_sub_add_right_eq_sub, ← sum_sub_distrib, Finset.sum_apply,
      Finset.sum_apply]
    rfl
theorem err_cost (s : Split ht N₁ N c y₁ y₂ y₃) (k : ℕ) :
    ∑ e, nn (c.carry (.round inp) e (y₁ k) + err ht c inp e k) ≤ nn (y₁ k) + 4 * nn (hit ht c inp k) := by
  have a : ∀ e, nn (c.carry (.round inp) e (y₁ k) + err ht c inp e k)
      = nn (c.carry (.round inp) e (y₁ k)) + nn (err ht c inp e k) := fun e => by
    simp only [nn, ← expect_add_distrib]
    refine expect_congr rfl fun H _ => expect_congr rfl fun H' _ => nm_disj (Q := fun w => err ht c inp e k H H' w ≠ 0)
      (fun w z z' => ?_) fun _ z => z
    obtain ⟨rfl, b, -⟩ := err_ne z'
    rw [Cfg.carry_same _ _ _ rfl] at z
    obtain ⟨w', z, -, m⟩ := query_ne z
    have := s.high k _ _ _ z
    rw [← b, ← m, Nat.add_sub_cancel] at this
    exact lt_irrefl _ this
  have b : ∀ u v : St Y M n T → ℂ, nm (u - v) ^ 2 ≤ 2 * nm u ^ 2 + 2 * nm v ^ 2 := fun u v => by
    simp only [nm_sq, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun w _ => (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (u w) (v w)) 2).trans ?_
    nlinarith [sq_nonneg (‖u w‖ - ‖v w‖)]
  rw [sum_congr rfl fun e _ => a e, sum_add_distrib, Cfg.carry_iso]
  refine add_le_add le_rfl ?_
  have i₁ := nn_iso (.round inp : Op X Y M C n T) (fun H H' => merge c.cl H' H) (fun _ H' => H') (hit ht c inp k)
  have i₂ := nn_iso (.round inp : Op X Y M C n T) (fun H H' => merge c.rel H' H) (fun _ H' => H') (hit ht c inp k)
  rw [show 4 * nn (hit ht c inp k) = 2 * nn (hit ht c inp k) + 2 * nn (hit ht c inp k) by ring]
  nth_rw 1 [← i₁]; rw [← i₂, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  simp only [nn, mul_expect, ← expect_add_distrib]
  exact expect_le_expect fun H _ => expect_le_expect fun H' _ => b _ _
end round

end OracleKit
