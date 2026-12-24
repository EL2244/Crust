import DepthBound.Cell
import DepthBound.Reach
import Mathlib.Algebra.Order.Chebyshev
/-! Lemma 4: a walk across one class of positions. -/
open Finset Classical Matrix
noncomputable section
namespace DepthBound

variable {Pos X Sym Dg Y : Type} {h R : ℕ} [Fintype X] [Fintype Y] [Nonempty Y] {F : Format Pos X Sym Dg Y h R}
  {A : Finset X} {u : X → Matrix (Option Y) (Option Y) ℂ} {p : ℝ} {j : Fin h} {z : X}
  {N : X → Pos → Dg → Prop}

omit [Nonempty Y] in
/-- A bound for the registers of A' holds for a larger batch, if the predicate reads only those registers. -/
theorem lk_bat_sub {A' : Finset X} (s : A' ⊆ A) (c : ∀ x ∈ A, Con (u x)) {P Q : DB X Y → Prop} {d : ℝ}
    (hP : ∀ Γ Γ', (∀ x ∈ A', Γ x = Γ' x) → P Γ → P Γ') (k : Lk P (bat A' u) Q d) : Lk P (bat A u) Q d := by
  rw [← sdiff_union_of_subset s, bat_union sdiff_disjoint, ← zero_add d]
  exact Lk.mul (M := P) (K := fun _ => True) (con_bat fun x hx => c x (mem_sdiff.1 hx).1) (con_bat fun x hx => c x (s hx))
    le_rfl (fun _ _ _ _ => trivial)
    (lk_zero fun Γ Γ' ne q a => q.1 (hP Γ Γ' (fun x hx => bat_off ne x fun o => (mem_sdiff.1 o).2 hx) a)) k

omit [Fintype X] in
theorem Format.Flat.nonneg (fl : F.Flat p) : 0 ≤ p :=
  Thin.nonneg (J := fun y => F.dig y = F.dig (Classical.arbitrary Y)) (by unfold Thin; convert fl _)

variable (F N) in
/-- Ω: the walk from z is unambiguous in class j and above. -/
def Om (j : Fin h) (z : X) (Γ : DB X Y) : Prop :=
  ∀ x x', j ≤ F.cls (F.pos x) → F.Reach N Γ z x → F.Reach N Γ z x' → F.pos x = F.pos x' → x = x'
variable (F N) in
/-- The values whose digest the walk names at the position of x. -/
def Tgt (z : X) (Γ : DB X Y) (x : X) (y : Y) : Prop :=
  ∃ x', F.Reach N Γ z x' ∧ N x' (F.pos x) (F.dig y)
variable (F) in
abbrev At (A : Finset X) (b : Pos) : Finset X := A.filter fun x => F.pos x = b

section plain
omit [Fintype X] [Fintype Y] [Nonempty Y]
variable {Γ Γ' Γ0 : DB X Y} {x : X}
/-- Lemma 4(i). -/
theorem walk_omega_cl (lk : Links F N) (n : ¬ CL F Γ) : Om F N j z Γ := fun x x' _ k => unamb lk n k x'
theorem walk_omega_complete (c : F.Complete N Γ z) : Om F N j z Γ := fun x x' _ => c.1 x x'

variable (lk : Links F N) (hj : ∀ x ∈ A, F.cls (F.pos x) = j)
include lk hj
theorem off_up (o : Off A Γ0 Γ) (o' : Off A Γ0 Γ') (l : j ≤ F.cls (F.pos x)) (e : Γ x = Γ' x) (k : F.Reach N Γ z x) :
    F.Reach N Γ' z x := reach_up lk k (fun w hw => have n : w ∉ A := fun c => (l.trans_lt hw).ne (hj w c).symm
      (o w n).trans (o' w n).symm) e
theorem off_out (o : Off A Γ0 Γ) (o' : Off A Γ0 Γ') (l : j ≤ F.cls (F.pos x)) (n : x ∉ A) (k : F.Reach N Γ z x) :
    F.Reach N Γ' z x := off_up lk hj o o' l ((o x n).trans (o' x n).symm) k
theorem reach_tgt (hz : j < F.cls (F.pos z)) (o : Off A Γ0 Γ) (c : F.cls (F.pos x) = j) :
    F.Reach N Γ z x ↔ In (Tgt F N z Γ0 x) (Γ x) := by
  have up : ∀ {x' v}, N x' (F.pos x) v → j < F.cls (F.pos x') := fun a => c ▸ lk.lt a
  constructor
  · intro k
    rcases reach_cases k with e | ⟨x', y, k1, d, a⟩
    · exact absurd hz (by rw [← e, c]; exact lt_irrefl _)
    · exact ⟨y, d, x', off_out lk hj o (fun _ _ => rfl) (up a).le (fun m => (up a).ne (hj _ m).symm) k1, a⟩
  · rintro ⟨y, d, x', k1, a⟩
    exact (off_out lk hj (fun _ _ => rfl) o (up a).le (fun m => (up a).ne (hj _ m).symm) k1).down d a
end plain

omit [Fintype X] [Nonempty Y] in
theorem tgt_thin (lk : Links F N) (hj : ∀ x ∈ A, F.cls (F.pos x) = j) (fl : F.Flat p) {Γ0 Γ : DB X Y} (o : Off A Γ0 Γ) (om : Om F N j z Γ)
    (p0 : 0 ≤ p) {x : X} (c : F.cls (F.pos x) = j) : Thin (Tgt F N z Γ0 x) p := by
  by_cases k : ∃ y, Tgt F N z Γ0 x y
  · obtain ⟨y, x', k1, a⟩ := k
    refine le_trans (Nat.cast_le.2 (card_le_card fun y' hy => ?_)) (fl (F.dig y))
    obtain ⟨w, k2, a'⟩ := (mem_filter.1 hy).2
    have l : j < F.cls (F.pos x') := c ▸ lk.lt a
    have l' : j < F.cls (F.pos w) := c ▸ lk.lt a'
    have r1 := off_out lk hj (fun _ _ => rfl) o l.le (fun m => l.ne (hj _ m).symm) k1
    have r2 := off_out lk hj (fun _ _ => rfl) o l'.le (fun m => l'.ne (hj _ m).symm) k2
    obtain rfl : x' = w := om _ _ l.le r1 r2 (lk.one r1 r2 a a' fun u u' lt => om u u' (c ▸ lt).le)
    simp [lk.fn a' a]
  · unfold Thin
    rw [filter_false_of_mem fun y _ t => k ⟨y, t⟩]
    simp only [card_empty, Nat.cast_zero]; positivity

variable (lk : Links F N) (g : ∀ x ∈ A, Good (u x)) (fl : F.Flat p) (hj : ∀ x ∈ A, F.cls (F.pos x) = j)
  (hz : j < F.cls (F.pos z))
include lk g fl hj hz

/-- Lemma 4(ii). -/
theorem walk_omega_leave : Lk (fun Γ => ¬ Om F N j z Γ) (bat A u) (Om F N j z) √(21 * A.card * p) := by
  have p0 := fl.nonneg
  refine lk_off (Real.sqrt_nonneg _) fun Γ0 => ?_
  by_cases ex : ∃ Γ, Om F N j z Γ ∧ Off A Γ0 Γ
  swap
  · exact (lk_zero fun _ Γ' _ q => absurd ⟨Γ', q⟩ ex).le (Real.sqrt_nonneg _)
  obtain ⟨Γ1, om1, o1⟩ := ex
  have th : ∀ b, ∀ x ∈ At F A b, Thin (Tgt F N z Γ0 x) p := fun b x hx =>
    tgt_thin lk hj fl o1 om1 p0 (hj x (mem_filter.1 hx).1)
  let fx : Pos → Prop := fun b => ∃ x ∉ A, F.pos x = b ∧ F.cls (F.pos x) = j ∧ F.Reach N Γ0 z x
  let Ω : Pos → DB X Y → Prop := fun b Γ =>
    if fx b then NoM (At F A b) (Tgt F N z Γ0) Γ else OneM (At F A b) (Tgt F N z Γ0) Γ
  have e : 21 * (A.card : ℝ) * p = ∑ b ∈ A.image F.pos, 21 * ((At F A b).card : ℝ) * p := by
    rw [← sum_mul, ← mul_sum, card_eq_sum_card_image F.pos A]; push_cast; rfl
  rw [e]
  refine Lk.union _ (Pi := fun b Γ => ¬ Ω b Γ) (fun _ _ => by positivity) (fun Γ Γ' ne q n => ?_) fun b _ => ?_
  · have o : Off A Γ0 Γ := fun x hx => (bat_off ne x hx).trans (q.2 x hx)
    simp only [Om, not_forall] at n
    obtain ⟨x, x', l, k, k', e, ne⟩ := n
    have key : ∀ x x', j ≤ F.cls (F.pos x) → F.Reach N Γ z x → F.Reach N Γ z x' → F.pos x = F.pos x' → x ≠ x' → x ∈ A →
        ∃ b ∈ A.image F.pos, ¬ Ω b Γ := fun x x' _ k k' e ne m => by
      have mx : x ∈ At F A (F.pos x) := mem_filter.2 ⟨m, rfl⟩
      have i := (reach_tgt lk hj hz o (hj x m)).1 k
      refine ⟨_, mem_image_of_mem _ m, fun w => ?_⟩
      simp only [Ω] at w
      split_ifs at w with c
      · exact w x mx i
      · by_cases m' : x' ∈ A
        · exact ne (w x mx x' (mem_filter.2 ⟨m', e.symm⟩) i ((reach_tgt lk hj hz o (hj x' m')).1 k'))
        · have c' : F.cls (F.pos x') = j := e ▸ hj x m
          exact c ⟨x', m', e.symm, c', off_out lk hj o (fun _ _ => rfl) c'.ge m' k'⟩
    by_cases m : x ∈ A
    · exact key x x' l k k' e ne m
    by_cases m' : x' ∈ A
    · exact key x' x (e ▸ l) k' k e.symm (Ne.symm ne) m'
    exact absurd (q.1 x x' l (off_out lk hj o q.2 l m k) (off_out lk hj o q.2 (e ▸ l) m' k') e) ne
  · have gb : ∀ x ∈ At F A b, Good (u x) := fun x hx => g x (mem_filter.1 hx).1
    have rt := fun {Γ x} (o : Off A Γ0 Γ) (hx : x ∈ At F A b) => reach_tgt lk hj hz o (hj x (mem_filter.1 hx).1)
    by_cases c : fx b
    · simp only [Ω, if_pos c]
      refine lk_bat_sub (filter_subset (fun x => F.pos x = b) A) (fun x hx => (g x hx).con)
        (fun Γ Γ' a n w => n fun x hx => a x hx ▸ w x hx)
        (((slot_none gb (th b) p0).mono (fun _ _ _ _ a => a) fun Γ q x hx i => ?_).le
          (Real.sqrt_le_sqrt (by have : (0 : ℝ) ≤ (At F A b).card * p := by positivity
                                 nlinarith)))
      obtain ⟨x0, n0, e0, c0, k0⟩ := c
      exact n0 (q.1 x0 x c0.ge (off_out lk hj (fun _ _ => rfl) q.2 c0.ge n0 k0) ((rt q.2 hx).2 i)
        (e0.trans (mem_filter.1 hx).2.symm) ▸ (mem_filter.1 hx).1)
    · simp only [Ω, if_neg c]
      exact lk_bat_sub (filter_subset (fun x => F.pos x = b) A) (fun x hx => (g x hx).con)
        (fun Γ Γ' a n w => n fun x hx x' hx' => a x hx ▸ a x' hx' ▸ w x hx x' hx')
        ((slot_one gb (th b) p0).mono (fun _ _ _ _ a => a) fun Γ q x hx x' hx' i i' =>
          q.1 x x' (hj x (mem_filter.1 hx).1).ge ((rt q.2 hx).2 i) ((rt q.2 hx').2 i')
            ((mem_filter.1 hx).2.trans (mem_filter.1 hx').2.symm))

theorem walk_omega_enter : Lk (Om F N j z) (bat A u) (fun Γ => ¬ Om F N j z Γ) √(21 * A.card * p) := by
  have := (walk_omega_leave lk (fun x hx => (g x hx).adj) fl hj hz).adj (Real.sqrt_nonneg _)
  simpa only [bat_adj, conjTranspose_conjTranspose] using this

variable {G : DB X Y → Prop} (hG : ∀ Γ Γ', Same F N z Γ Γ' → Γ z = Γ' z → G Γ → G Γ')
include hG
/-- One position: inside Ω the predicate changes only if the match changes. -/
theorem walk_position {b : Pos} (hb : ∀ x ∈ A, F.pos x = b) (small : A.card * p ≤ 1 / 2 ^ 20) :
    Lk (fun Γ => G Γ ∧ Om F N j z Γ) (bat A u) (fun Γ => ¬ (G Γ ∧ Om F N j z Γ) ∧
      ∀ x x', F.pos x = b → F.pos x' = b → F.Reach N Γ z x → F.Reach N Γ z x' → x = x') √(6.03 * A.card * p) := by
  have p0 := fl.nonneg
  have zA : z ∉ A := fun m => hz.ne (hj z m).symm
  refine lk_off (Real.sqrt_nonneg _) fun Γ0 => ?_
  by_cases ex : ∃ Γ, Om F N j z Γ ∧ Off A Γ0 Γ
  swap
  · exact (lk_zero fun Γ Γ' ne q a => ex ⟨Γ, a.2, fun x hx => (bat_off ne x hx).trans (q.2 x hx)⟩).le (Real.sqrt_nonneg _)
  obtain ⟨Γ1, om1, o1⟩ := ex
  have rt := fun {Γ x} (o : Off A Γ0 Γ) (hx : x ∈ A) => reach_tgt lk hj hz o (hj x hx)
  have om : ∀ Γ, Off A Γ0 Γ → (∀ x x', F.pos x = b → F.pos x' = b → F.Reach N Γ z x → F.Reach N Γ z x' → x = x') →
      Om F N j z Γ := fun Γ o w x x' l k k' e => by
    by_cases c : F.pos x = b
    · exact w x x' c (e ▸ c) k k'
    · exact om1 x x' l (off_out lk hj o o1 l (fun m => c (hb x m)) k)
        (off_out lk hj o o1 (e ▸ l) (fun m => c (e ▸ hb x' m)) k') e
  have one : ∀ Γ, Off A Γ0 Γ → Om F N j z Γ → OneM A (Tgt F N z Γ0) Γ := fun Γ o w x hx x' hx' i i' =>
    w x x' (hj x hx).ge ((rt o hx).2 i) ((rt o hx').2 i') ((hb x hx).trans (hb x' hx').symm)
  have same : ∀ Γ Γ', Off A Γ0 Γ → Off A Γ0 Γ' → SameM A (Tgt F N z Γ0) Γ Γ' → G Γ → G Γ' := fun Γ Γ' o o' s =>
    hG _ _ (same_of fun x k _ => if m : x ∈ A then s x m (k.imp (rt o m).1 (rt o' m).1) else (o x m).trans (o' x m).symm)
      ((o z zA).trans (o' z zA).symm)
  by_cases c : ∃ x ∉ A, F.pos x = b ∧ j ≤ F.cls (F.pos x) ∧ F.Reach N Γ0 z x
  · obtain ⟨x0, n0, e0, c0, k0⟩ := c
    refine (lk_zero fun Γ Γ' ne q a => ?_).le (Real.sqrt_nonneg _)
    have o : Off A Γ0 Γ := fun x hx => (bat_off ne x hx).trans (q.2 x hx)
    have w := om Γ' q.2 q.1.2
    have no : ∀ Γ, Off A Γ0 Γ → Om F N j z Γ → ∀ x ∈ A, ¬ In (Tgt F N z Γ0 x) (Γ x) := fun Γ o w x hx i =>
      n0 (w x0 x c0 (off_out lk hj (fun _ _ => rfl) o c0 n0 k0) ((rt o hx).2 i) (e0.trans (hb x hx).symm) ▸ hx)
    exact q.1.1 ⟨same Γ Γ' o q.2 (fun x hx i => (i.elim (no Γ o a.2 x hx) (no Γ' q.2 w x hx)).elim) a.1, w⟩
  · refine ((slot_cells (G := G) (Γ0 := Γ0) g (fun x hx => tgt_thin lk hj fl o1 om1 p0 (hj x hx)) p0
      fun Γ Γ' o o' _ _ s => same Γ Γ' o o' s).mono (fun Γ Γ' ne q a => ⟨a.1, one Γ ?_ a.2⟩) fun Γ q => ?_).le
        (slot_num p0 (Nat.cast_nonneg _) small)
    · exact fun x hx => (bat_off ne x hx).trans (q.2 x hx)
    · have w := om Γ q.2 q.1.2
      exact ⟨⟨fun a => q.1.1 ⟨a, w⟩, one Γ q.2 w⟩, q.2⟩

variable (small : A.card * p ≤ 1 / 2 ^ 20)
include small
theorem walk_positions (S : Finset Pos) : Lk (fun Γ => G Γ ∧ Om F N j z Γ) (bat (A.filter fun x => F.pos x ∈ S) u)
    (fun Γ => ¬ G Γ ∧ Om F N j z Γ) (∑ b ∈ S, √(6.03 * (At F A b).card * p)) := by
  have p0 := fl.nonneg
  induction S using Finset.induction_on with
  | empty =>
    simp only [notMem_empty, filter_false, sum_empty]
    exact lk_zero fun Γ Γ' ne q a => q.1 ((funext fun x => bat_off ne x (notMem_empty x) : Γ = Γ') ▸ a.1)
  | insert b S hb ih =>
    have e : (A.filter fun x => F.pos x ∈ insert b S) = At F A b ∪ A.filter fun x => F.pos x ∈ S := by
      ext x; simp only [mem_filter, mem_insert, mem_union]; tauto
    have sub : ∀ x ∈ At F A b, x ∈ A := fun x hx => (mem_filter.1 hx).1
    rw [e, bat_union (A := At F A b) (disjoint_left.2 fun x a c => hb ((mem_filter.1 a).2 ▸ (mem_filter.1 c).2)), sum_insert hb]
    by_cases cb : F.cls b = j
    · refine Lk.mul (con_bat fun x hx => (g x (sub x hx)).con) (con_bat fun x hx => (g x (mem_filter.1 hx).1).con)
        (Real.sqrt_nonneg _) (fun Γ Γ' ne q x x' a a' k k' => ?_)
        (walk_position lk (fun x hx => g x (sub x hx)) fl (fun x hx => hj x (sub x hx)) hz hG
          (fun x hx => (mem_filter.1 hx).2) (le_trans (mul_le_mul_of_nonneg_right
            (Nat.cast_le.2 (card_filter_le _ _)) p0) small)) ih
      have t : ∀ {x}, F.pos x = b → F.Reach N Γ z x → F.Reach N Γ' z x := fun {x} a =>
        off_out lk (fun x hx => hj x (mem_filter.1 hx).1) (bat_off ne) (fun _ _ => rfl) (by rw [a, cb])
          fun m => hb (a ▸ (mem_filter.1 m).2)
      exact q.2 x x' (by rw [a, cb]) (t a k) (t a' k') (a.trans a'.symm)
    · have : At F A b = ∅ := filter_false_of_mem fun x hx a => cb (a ▸ hj x hx)
      rw [this, ← bat_union (disjoint_empty_left _), empty_union]
      exact ih.le (le_add_of_nonneg_left (Real.sqrt_nonneg _))

/-- Lemma 4(iii), with the number of positions that the batch touches. -/
theorem walk_omega_inside : Lk (fun Γ => G Γ ∧ Om F N j z Γ) (bat A u) (fun Γ => ¬ G Γ ∧ Om F N j z Γ)
    √(6.03 * (A.image F.pos).card * A.card * p) := by
  have p0 := fl.nonneg
  have := walk_positions lk g fl hj hz hG small (A.image F.pos)
  rw [filter_true_of_mem fun x hx => mem_image_of_mem _ hx] at this
  refine this.le (Real.le_sqrt_of_sq_le (sq_sum_le_card_mul_sum_sq.trans (le_of_eq ?_)))
  rw [sum_congr rfl fun b _ => Real.sq_sqrt (by positivity), ← sum_mul, ← mul_sum, card_eq_sum_card_image F.pos A]
  push_cast; ring

/-- Lemma 4(iv). -/
theorem walk_across [Fintype Pos] (hΩ : ∀ Γ, G Γ → Om F N j z Γ) :
    Lk G (bat A u) (fun Γ => ¬ G Γ) √((6.03 * Ncls F j + 21) * A.card * p) := by
  have p0 := fl.nonneg
  have c : ((A.image F.pos).card : ℝ) ≤ Ncls F j := Nat.cast_le.2 (card_le_card fun b hb => by
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hb
    exact mem_filter.2 ⟨mem_univ _, hj x hx⟩)
  refine (Lk.split (Q' := Om F N j z) (by positivity) (by positivity)
    ((walk_omega_inside lk g fl hj hz hG small).mono (fun Γ _ _ _ a => ⟨a, hΩ Γ a⟩) fun _ q => q)
    ((walk_omega_enter lk g fl hj hz).mono (fun Γ _ _ _ a => hΩ Γ a) fun _ q => q.2)).le (Real.sqrt_le_sqrt ?_)
  have : (0 : ℝ) ≤ A.card * p := by positivity
  nlinarith

end DepthBound
