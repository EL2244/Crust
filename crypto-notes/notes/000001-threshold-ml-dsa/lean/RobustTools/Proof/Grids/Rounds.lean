import RobustTools.Proof.Grids.Base
import RobustTools.Proof.FormsRounds
/-! A true account on grids has `Δ(j) = 0`, and each call frees a false one with chance at most `14/k` for each ring. -/
noncomputable section
namespace RobustTools
open Finset Function Classical Common Polynomial
open RobustTools.Checks (said coin depth Used Stops talk)
open RobustTools.Proof.Form (said_congr coin_congr said_last coin_last said_of_lt error_zero error_one mean_eval mean_coin)
open SeedEngine (Triple residues)
open SeedEngine.Proof (blinds fewRoots levelSound)
open SeedEngine.Proof.Check
open scoped ENNReal

namespace Grids.Form
variable {G : Checks} {S : Statement G} {t : G.Talk} {c : G.Rg}

theorem len_step (v : Valid S) {n : ℕ} (hn : n < (shape S c).blocks.length) :
    (∀ t h, (folded S t c h n).error (len S c n) = (folded S t c h n).error ((shape S c).blocks.getD n 0 * (S c).size (n + 1))) ∧
      len S c (n + 1) = (S c).size (n + 1) := by
  simp only [len, if_neg (blocks_ok v c hn).1, and_true]
  exact fun t h => (error_more _ (size_le (S c) (blocks_ok v c hn).2.1) (folded_zero h n)).symm

theorem plain_blocks (v : Valid S) (p : (shape S c).Plain) : (shape S c).blocks = [] := by simpa only [if_pos p] using (valid_at v c).2

/-- `Δ` from the error of the last claim. -/
theorem delta_eq (v : Valid S) (h : G.Held c) : delta S t c h = (folded S t c h (shape S c).blocks.length).error (len S c (shape S c).blocks.length) +
    if (shape S c).Plain then 0 else (coin t c (depth (shape S) + 1) - (folded S t c h (shape S c).blocks.length).Y () 0) *
      ((folded S t c h (shape S c).blocks.length).X () 0 - said t c (depth (shape S) + 1) 0) := by
  unfold delta
  split_ifs with p
  · rw [len, if_pos p, error_zero, add_zero]
  · rw [len_last v p, error_one]; ring

theorem part_level (h : G.Hand) {n m : ℕ} (hl : t.length = n + 1) (hn : n < (shape S c).blocks.length) (h1 : 1 ≤ m)
    (h2 : m + 1 < 2 * (shape S c).blocks.getD n 0) : part S t h c m = (folded S t c (h c) n).part (G.node c) ((shape S c).blocks.getD n 0)
      ((S c).size (n + 1)) (G.node c m) () - (h c).2 (.level n m) := by
  have := le_depth S c
  have d : n + 1 ≤ depth (shape S) := by omega
  simp only [part, Used, hl, Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, d, if_true, Nat.add_sub_cancel, h1, h2, and_self]

theorem part_last (h : G.Hand) (hl : t.length = depth (shape S) + 1) (p : ¬ (shape S c).Plain) :
    part S t h c 0 = (folded S t c (h c) (shape S c).blocks.length).X () 0 := by
  simp [part, Used, hl, p]

theorem true_error (ok : G.Ok) (v : Valid S) {h : G.Hand} (hl : t.length = depth (shape S) + 2)
    (hp : ∀ n (hn : n < t.length), t[n].1 = part S (t.take n) h) (s : Sound S h (part S [] h)) {n : ℕ} (hn : n ≤ (shape S c).blocks.length) :
    (folded S t c (h c) n).error (len S c n) = 0 := by
  have := le_depth S c
  induction n with
  | zero =>
    rw [first_error, said_of_lt (by omega), hp 0 (by omega), List.take_zero]
    exact List.sum_eq_zero fun z hz => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
      rw [s c y.1 (List.fst_mem_of_mem_zipIdx hy), mul_zero]
  | succ n ih =>
    obtain ⟨-, h1, h8⟩ := blocks_ok v c (n := n) hn
    rw [(len_step v hn).2, folded, cut_error, error_next_true (ok c).2.1 h1 h8, ← (len_step v hn).1, ih (by omega), mul_zero]
    intro m hm
    rw [said_of_lt (by omega), hp _ (by omega), part_level h (by simp; omega) hn (mem_Ico.1 hm).1 (by have := (mem_Ico.1 hm).2; omega),
      folded_take _ n.lt_succ_self, Fintype.sum_unique]
    exact add_sub_cancel ..

theorem gap_early (h : G.Held c) (hl : t.length ≤ depth (shape S) + 1) : slip S t c h =
    (folded S t c h (min (t.length - 1) (shape S c).blocks.length)).error (len S c (min (t.length - 1) (shape S c).blocks.length)) := if_pos hl

/-- The weights free false rows with chance at most `1/k`. -/
theorem first_step (own : Own G) (v : Valid S) (h : G.Held c) (e : G.Part) (no : ¬ (S c).Holds ((shape S c).wires h (e c))) :
    mean (unif G.Coins) (fun a => ind (slip S [(e, a)] c h = 0)) ≤ 1 / residues (G.K c) := by
  let row (i : Fin (S c).rows.length) := (S c).rows[i].eval (S c).right ((shape S c).wires h (e c))
  let place (i : Fin (S c).rows.length) := (G.pair c i).1
  let col (a : G.A c) := ∑ i with place i = a, row i
  have ne : col ≠ 0 := fun z => no fun q hq => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
    have := congrFun z (place ⟨i, hi⟩)
    rwa [show col _ = row ⟨i, hi⟩ from sum_eq_single _ (fun k hk ne => absurd (Fin.ext (own c (x₁ := k) (k.2.trans_le (valid_at v c).1)
      (x₂ := i) (hi.trans_le (valid_at v c).1) (mem_filter.1 hk).2)) ne) fun n => (n (mem_filter.2 ⟨mem_univ _, rfl⟩)).elim] at this
  have e' (a : G.Coins) : slip S [(e, a)] c h = ∑ p, (a c).1.1 p * col p := by
    rw [gap_early h (by simp), show min ([(e, a)].length - 1) (shape S c).blocks.length = 0 by simp, first_error]
    trans ∑ i, (a c).1.1 (place i) * row i
    · rw [← List.sum_ofFn]
      refine congrArg List.sum (List.ext_getElem (by simp) fun i _ _ => ?_)
      simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_ofFn, zero_add]
      rfl
    · simp only [col, mul_sum]
      rw [← sum_fiberwise univ place]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2]
  simp only [e']
  refine (mean_eval (X := fun c => ((G.A c → G.K c) × (G.B c → G.K c)) × G.K c) c fun a => ind (∑ p, a.1.1 p * col p = 0)).trans_le ?_
  rw [mean_unif_prod]
  simp only [mean_const]
  rw [mean_unif_prod]
  simp only [mean_const]
  exact (blinds _ _ col).2 ne 0

/-- A later call frees a false claim with chance at most `14/k`. -/
theorem later_step (ok : G.Ok) (v : Valid S) (h : G.Held c) (e : G.Part) (ne : t ≠ []) (no : slip S t c h ≠ 0) :
    mean (unif G.Coins) (fun a => ind (slip S (t ++ [(e, a)]) c h = 0)) ≤ 14 / residues (G.K c) := by
  have d := le_depth S c
  have pos := List.length_pos_of_ne_nil ne
  have same (k : ∀ a, slip S (t ++ [(e, a)]) c h = slip S t c h) :
      mean (unif G.Coins) (fun a => ind (slip S (t ++ [(e, a)]) c h = 0)) ≤ 14 / residues (G.K c) :=
    mean_le _ fun a _ => (ind_neg (k a ▸ no)).le.trans zero_le
  rcases lt_trichotomy t.length (depth (shape S) + 1) with l | l | l
  · by_cases k : t.length - 1 < (shape S c).blocks.length
    · obtain ⟨n, hn⟩ : ∃ n, t.length = n + 1 := ⟨t.length - 1, by omega⟩
      have k' : n < (shape S c).blocks.length := by omega
      obtain ⟨-, h1, h8⟩ := blocks_ok v c k'
      rw [gap_early h l.le, show min (t.length - 1) (shape S c).blocks.length = n by omega, (len_step v k').1] at no
      have e' (a : G.Coins) : slip S (t ++ [(e, a)]) c h = ((folded S t c h n).next (G.node c) ((shape S c).blocks.getD n 0)
          ((S c).size (n + 1)) () (fun m => h.2 (.level n m) + e c m) (a c).2).error ((S c).size (n + 1)) := by
        rw [gap_early h (by simp; omega), show min ((t ++ [(e, a)]).length - 1) (shape S c).blocks.length = n + 1 by simp; omega,
          (len_step v k').2, folded, cut_error, folded_append h (by omega), ← hn, said_last, coin_last]
      simp only [e']
      rw [mean_coin fun z => ind (((folded S t c h n).next (G.node c) _ _ () _ z).error _ = 0)]
      exact levelSound _ _ _ (ok c).2.1 _ _ h1 h8 _ _ _ (.inl no)
    · refine same fun a => ?_
      rw [gap_early h (by simp; omega), gap_early h l.le, show min (t.length - 1) (shape S c).blocks.length = (shape S c).blocks.length by omega,
        show min ((t ++ [(e, a)]).length - 1) (shape S c).blocks.length = (shape S c).blocks.length by simp; omega, folded_append h (by omega)]
  · rw [gap_early h l.le, show min (t.length - 1) (shape S c).blocks.length = (shape S c).blocks.length by omega] at no
    set D := folded S t c h (shape S c).blocks.length
    have e' (a : G.Coins) : slip S (t ++ [(e, a)]) c h = D.error (len S c (shape S c).blocks.length) +
        if (shape S c).Plain then 0 else ((a c).2 - D.Y () 0) * (D.X () 0 - e c 0) := by
      rw [Grids.slip, if_neg (by simp; omega), delta_eq v, folded_append h (by omega), ← l, said_last, coin_last]
    simp only [e']
    split_ifs with p
    · exact mean_le _ fun a _ => (ind_neg (by rwa [add_zero])).le.trans zero_le
    · rw [mean_coin fun z => ind (D.error _ + (z - D.Y () 0) * (D.X () 0 - e c 0) = 0)]
      let g : (G.K c)[X] := C (D.X () 0 - e c 0) * X + C (D.error (len S c (shape S c).blocks.length) - D.Y () 0 * (D.X () 0 - e c 0))
      have g0 : g ≠ 0 := fun z => by
        have a := congrArg (·.coeff 1) z
        have b := congrArg (·.coeff 0) z
        simp only [g, coeff_add, coeff_C_mul, coeff_X_one, coeff_X_zero, coeff_C_zero, coeff_C_succ, mul_one, add_zero, mul_zero, zero_add,
          coeff_zero] at a b
        exact no (by rwa [a, mul_zero, sub_zero] at b)
      refine le_trans (mean_ind_mono _ fun z _ k => ?_) ((fewRoots _ g 1 g0 natDegree_linear_le).trans (by gcongr; norm_num))
      rw [← k]; simp only [g, eval_add, eval_mul, eval_C, eval_X]; ring
  · refine same fun a => ?_
    rw [Grids.slip, Grids.slip, if_neg (by simp; omega), if_neg (by omega)]
    exact delta_congr h fun i hi => List.getElem?_append_left (by omega)
end Grids.Form
open Grids Grids.Form

theorem Grids.gridTrue : GridTrue := fun G S t h ok v hl hp s c => by
  have := le_depth S c
  rw [delta_eq v, true_error ok v hl hp s le_rfl, zero_add]
  split_ifs with p
  · rfl
  · rw [said_of_lt (by omega), hp _ (by omega), part_last h (by simp; omega) p, folded_take _ (by omega), sub_self, mul_zero]

theorem Grids.gridRounds : GridRounds := fun G S t h ok own v k => by
  refine ⟨fun ⟨_, l, c, no, z⟩ => ?_, fun e => ?_⟩
  · rcases k with rfl | k
    · simp at l
    · exact k c no (by rw [Grids.slip, if_neg (by omega), z])
  · refine le_trans (mean_mono _ (g' := fun a => ∑ c, ind (¬ (S c).Holds ((shape S c).wires (h c) (said (t ++ [(e, a)]) c 0)) ∧
      slip S (t ++ [(e, a)]) c (h c) = 0)) fun a _ => ?_) ((mean_sum ..).le.trans (sum_le_sum fun c _ => ?_))
    · refine (ind_mono fun no => ?_).trans (ind_exists_mem_le univ _)
      simpa [Caught] using no
    · by_cases ne : t = []
      · subst ne
        by_cases y : (S c).Holds ((shape S c).wires (h c) (e c))
        · exact mean_le _ fun a _ => (ind_neg fun w => w.1 y).le.trans zero_le
        · exact (mean_ind_mono _ fun a _ w => w.2).trans ((first_step own v (h c) e y).trans (by gcongr; norm_num))
      · have s (a) : said (t ++ [(e, a)]) c 0 = said t c 0 := said_congr (List.getElem?_append_left (List.length_pos_of_ne_nil ne))
        by_cases y : (S c).Holds ((shape S c).wires (h c) (said t c 0))
        · exact mean_le _ fun a _ => (ind_neg fun w => w.1 (s a ▸ y)).le.trans zero_le
        · exact (mean_ind_mono _ fun a _ w => w.2).trans (later_step ok v (h c) e ne (k.resolve_left ne c y))

end RobustTools
