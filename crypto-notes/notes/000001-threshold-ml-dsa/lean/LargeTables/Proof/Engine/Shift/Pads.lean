import LargeTables.Proof.Engine.Shift.Defs
import SeedEngine.Proof.Pads

/-! Sums of tables, and the solver for pads. -/
noncomputable section
namespace LargeTables
open Finset Function Classical Common SeedEngine
namespace Setting
variable {G : Setting} {C C' : Finset G.H}
namespace Table
variable (s t : G.Table)
@[simp] theorem add_deal : (s + t).deal = s.deal + t.deal := rfl
@[simp] theorem add_mac : (s + t).mac = s.mac + t.mac := rfl
@[simp] theorem add_list : (s + t).list = s.list + t.list := rfl
@[simp] theorem add_pad : (s + t).pad = s.pad + t.pad := rfl
@[simp] theorem add_level : (s + t).level = s.level + t.level := rfl
@[simp] theorem add_blind : (s + t).blind = s.blind + t.blind := rfl
@[simp] theorem zero_deal : (0 : G.Table).deal = 0 := rfl
@[simp] theorem zero_mac : (0 : G.Table).mac = 0 := rfl
@[simp] theorem zero_list : (0 : G.Table).list = 0 := rfl
@[simp] theorem zero_pad : (0 : G.Table).pad = 0 := rfl
@[simp] theorem zero_level : (0 : G.Table).level = 0 := rfl
@[simp] theorem zero_blind : (0 : G.Table).blind = 0 := rfl
theorem ext' {s t : G.Table} (a : s.deal = t.deal) (b : s.mac = t.mac) (c : s.list = t.list) (d : s.pad = t.pad) (e : s.level = t.level)
    (f : s.blind = t.blind) : s = t := by cases s; cases t; simp_all
theorem sum_parts {ι : Type} (I : Finset ι) (f : ι → G.Table) : (∑ i ∈ I, f i).deal = ∑ i ∈ I, (f i).deal ∧ (∑ i ∈ I, f i).mac = ∑ i ∈ I, (f i).mac ∧
    (∑ i ∈ I, f i).list = ∑ i ∈ I, (f i).list ∧ (∑ i ∈ I, f i).pad = ∑ i ∈ I, (f i).pad ∧ (∑ i ∈ I, f i).level = ∑ i ∈ I, (f i).level ∧
    (∑ i ∈ I, f i).blind = ∑ i ∈ I, (f i).blind := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih => simp only [sum_insert hi, add_deal, add_mac, add_list, add_pad, add_level, add_blind, ih, and_self]
/-- A hidden change passes through the mix. -/
theorem mix_add {s : G.Table} (h : s.Hidden C C') (t k : G.Table) : Table.mix C C' (t + s) k = Table.mix C C' t k + s := by
  have q {j l : G.H} (n : ¬ ∀ i ∈ s(j, l), i ∉ C) : j ∈ C ∨ l ∈ C := by
    by_contra c; push Not at c; exact n fun i hi => by rcases Sym2.mem_iff.1 hi with rfl | rfl; exacts [c.1, c.2]
  have r {a : Sym2 G.H} (n : ¬ ∀ i ∈ a, i ∉ C) : ∃ j ∈ a, j ∈ C := by push Not at n; exact n
  refine ext' ?_ ?_ ?_ ?_ ?_ ?_
  · funext g x; simp only [Table.mix, add_deal, Pi.add_apply]; split_ifs with c; exacts [rfl, by rw [h.deal g x c, add_zero]]
  · funext u g j l; simp only [Table.mix, add_mac, Pi.add_apply]; split_ifs with c; exacts [rfl, by rw [h.mac u g j l (q c), add_zero]]
  · funext u g j l; simp only [Table.mix, add_list, Pi.add_apply]; split_ifs with c; exacts [rfl, by rw [h.list u g j l (q c), add_zero]]
  · funext g a; simp only [Table.mix, add_pad, Pi.add_apply]; split_ifs with c; exacts [rfl, by rw [(h.pad g a (r c)).1, add_zero]]
  · funext g a; simp only [Table.mix, add_level, Pi.add_apply]; split_ifs with c; exacts [rfl, by rw [(h.pad g a (r c)).2.1, add_zero]]
  · funext g a; simp only [Table.mix, add_blind, Pi.add_apply]; split_ifs with c; exacts [rfl, by rw [(h.pad g a (r c)).2.2, add_zero]]
end Table

variable {β γ : Type} [AddCommGroup β] [AddCommGroup γ]
theorem signed_map (f : β →+ γ) (j l : G.H) (x : β) : f (signed j l x) = signed j l (f x) := by unfold signed; split_ifs <;> simp
theorem padded_add (j : G.H) (π π' : Sym2 G.H → β) : padded j (fun a => π a + π' a) = padded j π + padded j π' := by
  simp only [padded, SeedEngine.Proof.Pad.signed_add, sum_add_distrib]
theorem padded_zero (j : G.H) : padded j (fun _ => (0 : β)) = 0 := by simp only [padded, SeedEngine.Proof.Pad.signed_zero, sum_const_zero]
theorem padded_map (f : β →+ γ) (j : G.H) (π : Sym2 G.H → β) : padded j (fun a => f (π a)) = f (padded j π) := by
  simp only [padded, map_sum, signed_map]
theorem solve_map (f : β →+ γ) (l₀ : G.H) (a : G.H → β) (e : Sym2 G.H) : f (solve C l₀ a e) = solve C l₀ (fun j => f (a j)) e := by
  simp only [solve, map_sum]
  exact sum_congr rfl fun j _ => by split_ifs <;> simp [signed_map]
theorem solve_zero (l₀ : G.H) {a : G.H → β} (h : ∀ j ∉ C, a j = 0) (e : Sym2 G.H) : solve C l₀ a e = 0 :=
  sum_eq_zero fun j hj => by simp [h j (mem_compl.1 (mem_of_mem_erase hj)), SeedEngine.Proof.Pad.signed_zero]
theorem solve_congr (l₀ : G.H) {a a' : G.H → β} (h : ∀ j ∉ C, a j = a' j) : solve C l₀ a = solve C l₀ a' :=
  funext fun e => sum_congr rfl fun j hj => by rw [h j (mem_compl.1 (mem_of_mem_erase hj))]
theorem solve_quiet {l₀ : G.H} (h₀ : l₀ ∉ C) (a : G.H → β) {e : Sym2 G.H} (he : ∃ j ∈ e, j ∈ C) : solve C l₀ a e = 0 :=
  sum_eq_zero fun j hj => if_neg fun c => by
    obtain ⟨i, hi, hc⟩ := he
    rw [c] at hi
    rcases Sym2.mem_iff.1 hi with rfl | rfl
    exacts [mem_compl.1 (mem_of_mem_erase hj) hc, h₀ hc]
theorem solve_pair {l₀ j : G.H} (hj : j ∈ Cᶜ.erase l₀) (a : G.H → β) : solve C l₀ a s(j, l₀) = signed j l₀ (-a j) := by
  rw [solve, sum_eq_single_of_mem j hj fun i hi ne => if_neg fun c => ?_, if_pos rfl]
  rcases Sym2.eq_iff.1 c with c | c
  exacts [ne c.1.symm, ne_of_mem_erase hj c.1]
/-- The pads cancel a at each honest party but l₀. -/
theorem padded_solve {l₀ j : G.H} (hj : j ∉ C) (ne : j ≠ l₀) (a : G.H → β) : padded j (solve C l₀ a) = -a j := by
  rw [padded, sum_eq_single_of_mem l₀ (by simp [ne.symm]) fun l _ hl => ?_, solve_pair (by simp [hj, ne]), SeedEngine.Proof.Pad.signed_signed]
  rw [solve, sum_eq_zero fun i _ => if_neg fun c => ?_, SeedEngine.Proof.Pad.signed_zero]
  rcases Sym2.eq_iff.1 c with c | c
  exacts [hl c.2, ne c.1]
/-- At l₀ they give the sum of the others. -/
theorem padded_solve_self (l₀ : G.H) (a : G.H → β) : padded l₀ (solve C l₀ a) = ∑ j ∈ Cᶜ.erase l₀, a j := by
  rw [padded, ← sum_subset (s₁ := Cᶜ.erase l₀) (erase_subset_erase _ (subset_univ _)) fun l hl n => ?_]
  · refine sum_congr rfl fun l hl => ?_
    rw [Sym2.eq_swap, solve_pair hl]
    have := SeedEngine.Proof.Pad.signed_swap (ne_of_mem_erase hl) (signed l l₀ (-a l))
    rw [SeedEngine.Proof.Pad.signed_signed] at this
    exact (neg_add_eq_zero.1 this).symm
  · rw [solve, sum_eq_zero fun i hi => if_neg fun c => ?_, SeedEngine.Proof.Pad.signed_zero]
    rcases Sym2.eq_iff.1 c with c | c
    exacts [ne_of_mem_erase hi c.1.symm, n (c.2 ▸ hi)]
/-- If the changes sum to zero, the pads cancel them all. -/
theorem padded_solve_all {l₀ j : G.H} (h₀ : l₀ ∉ C) (hj : j ∉ C) {a : G.H → β} (h : ∑ l ∈ Cᶜ, a l = 0) : padded j (solve C l₀ a) = -a j := by
  by_cases ne : j = l₀
  · subst ne
    rw [padded_solve_self, eq_neg_iff_add_eq_zero, sum_erase_add _ _ (mem_compl.2 h₀), h]
  · exact padded_solve hj ne a
end Setting
end LargeTables
